pub(super) fn insert_allow_sorry_fields(
    out_json: &mut serde_json::Value,
    allow_sorry: bool,
    used_sorry: bool,
    sorry_decls: &[String],
) {
    if allow_sorry {
        if let Some(obj) = out_json.as_object_mut() {
            obj.insert("allow_sorry".to_string(), serde_json::Value::Bool(true));
            obj.insert(
                "used_sorry".to_string(),
                serde_json::Value::Bool(used_sorry),
            );
            obj.insert(
                "sorry_count".to_string(),
                serde_json::json!(sorry_decls.len()),
            );
            obj.insert("sorry_decls".to_string(), serde_json::json!(sorry_decls));
        }
    }
}

fn parse_last_int_literal(s: &str) -> Option<i128> {
    s.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter_map(|raw| {
            let tok = raw.replace('_', "");
            if let Some(h) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
                i128::from_str_radix(h, 16).ok()
            } else {
                tok.parse::<i128>().ok()
            }
        })
        .next_back()
}

fn strip_trailing_type_ascription(expr: &str) -> &str {
    let trimmed = expr.trim();
    [
        " : Prop",
        " : Type",
        " : Bool",
        " : Nat",
        " : Int",
        " : UInt64",
    ]
    .into_iter()
    .find_map(|s| trimmed.strip_suffix(s))
    .unwrap_or(trimmed)
    .trim()
}

/// Parse Lean 4 `type mismatch` error messages into structured `mismatch_diagnostics` JSON objects
/// containing `term`, `inferred_type`, `expected_type`, `inferred_rhs`, `expected_rhs`, and `numeric_delta`.
/// This allows LLM agents to immediately compute exact offset shifts (e.g., `+14` on EVM `pc` or stack depths)
/// in a single turn instead of burning 8–10 turns of trial-and-error.
pub fn extract_mismatch_diagnostics(err_text: &str) -> Vec<serde_json::Value> {
    let mut out = Vec::new();
    for chunk in err_text.split("type mismatch").skip(1) {
        let Some((term_part, after_has_type)) = chunk.split_once("has type") else {
            continue;
        };
        let Some((inferred_part, after_expected)) =
            after_has_type.split_once("but is expected to have type")
        else {
            continue;
        };
        let mut expected_lines = Vec::new();
        for line in after_expected.lines().map(str::trim) {
            if (line.is_empty() && !expected_lines.is_empty())
                || line.starts_with("<zygote")
                || line.contains(": error:")
                || line.contains(": warning:")
                || line.starts_with("---")
            {
                break;
            }
            if !line.is_empty() {
                expected_lines.push(line);
            }
        }
        let join_lines = |s: &str| {
            s.lines()
                .map(str::trim)
                .filter(|l| !l.is_empty())
                .collect::<Vec<_>>()
                .join(" ")
        };
        let (term, inferred_type, expected_type) = (
            join_lines(term_part),
            join_lines(inferred_part),
            expected_lines.join(" "),
        );
        if inferred_type.is_empty() || expected_type.is_empty() {
            continue;
        }
        let (inf_clean, exp_clean) = (
            strip_trailing_type_ascription(&inferred_type),
            strip_trailing_type_ascription(&expected_type),
        );
        let inf_rhs = inf_clean
            .rsplit_once('=')
            .map(|(_, r)| r.trim().to_string());
        let exp_rhs = exp_clean
            .rsplit_once('=')
            .map(|(_, r)| r.trim().to_string());
        let numeric_delta = match (&inf_rhs, &exp_rhs) {
            (Some(ir), Some(er)) => parse_last_int_literal(ir)
                .zip(parse_last_int_literal(er))
                .map(|(vi, ve)| ve - vi),
            _ => parse_last_int_literal(inf_clean)
                .zip(parse_last_int_literal(exp_clean))
                .filter(|(vi, ve)| vi != ve)
                .map(|(vi, ve)| ve - vi),
        };
        out.push(serde_json::json!({
            "term": term,
            "inferred_type": inferred_type,
            "expected_type": expected_type,
            "inferred_rhs": inf_rhs,
            "expected_rhs": exp_rhs,
            "numeric_delta": numeric_delta,
        }));
    }
    out
}

pub(super) fn format_mismatch_diagnostics_summary(diags: &[serde_json::Value]) -> String {
    let Some(d0) = diags.first() else {
        return String::new();
    };
    let term = d0.get("term").and_then(|v| v.as_str()).unwrap_or("?");
    let inf = d0
        .get("inferred_rhs")
        .or_else(|| d0.get("inferred_type"))
        .and_then(|v| v.as_str())
        .unwrap_or("?");
    let exp = d0
        .get("expected_rhs")
        .or_else(|| d0.get("expected_type"))
        .and_then(|v| v.as_str())
        .unwrap_or("?");
    let token_saver_line = if let Some(delta) = d0.get("numeric_delta").and_then(|v| v.as_i64()) {
        format!(
            "\n[TOKEN-SAVER FIX HINT] term=`{}` expected_rhs={} inferred_rhs={} numeric_delta={:+}",
            term, exp, inf, delta
        )
    } else {
        format!(
            "\n[TOKEN-SAVER FIX HINT] term=`{}` expected=`{}` inferred=`{}`",
            term, exp, inf
        )
    };
    serde_json::to_string(diags)
        .map(|j| {
            format!(
                "{}\n[turbo-lean mismatch_diagnostics] {}",
                token_saver_line, j
            )
        })
        .unwrap_or(token_saver_line)
}

/// One deterministic Lean 4 error hint: a stable `id`, a predicate over the (error, proof source)
/// pair, and the fix to suggest. Order is the emission order.
type HintRule = (&'static str, fn(&str, &str) -> bool, &'static str);

fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

fn has_word(text: &str, word: &str) -> bool {
    text.match_indices(word).any(|(i, _)| {
        let before = &text[..i];
        let after = &text[i + word.len()..];
        let prev = before.chars().next_back();
        let next = after.chars().next();
        // Treat `'word'` as single-quoted (as in Lean error messages) rather than primed idents,
        // avoid matching qualified names (`Foo.begin`) or namespace prefixes (`Proof.mk`),
        // and still match Rocq's trailing-dot `Qed.` / `Proof.` cleanly.
        let prev_is_opening_quote = prev == Some('\'')
            && !before[..before.len() - 1]
                .chars()
                .next_back()
                .is_some_and(is_ident_char);
        let prev_is_word = prev.is_some_and(|c| (is_ident_char(c) && !prev_is_opening_quote) || c == '.');
        let next_is_closing_quote = next == Some('\'') && prev_is_opening_quote;
        let next_is_word = next.is_some_and(|c| is_ident_char(c) && !next_is_closing_quote)
            || (next == Some('.')
                && after[1..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_alphanumeric() || c == '_'));
        !prev_is_word && !next_is_word
    })
}

fn under_binder(err: &str) -> bool {
    ["∀", "∃", "fun ", "λ", "Finset.sum", "∑", "∏"]
        .iter()
        .any(|b| err.contains(b))
}

const LEAN4_HINT_RULES: &[HintRule] = &[
    (
        "lean3_begin_end",
        |e, s| has_word(s, "begin") || e.contains("unknown identifier 'begin'"),
        "Lean 3 `begin ... end` blocks do not exist in Lean 4: write `:= by` followed by indented tactics.",
    ),
    (
        "rocq_qed",
        |e, s| {
            has_word(s, "Qed")
                || has_word(e, "Qed")
                || has_word(s, "Proof.")
                || has_word(e, "Proof.")
        },
        "`Qed.`/`Proof.` are Rocq syntax: Lean 4 proofs end with the last tactic of the `by` block.",
    ),
    (
        "lean3_intros",
        |e, s| has_word(s, "intros") || has_word(e, "intros"),
        "Prefer Lean 4 `intro x y` (named) or `intro _ _`; `intros` leaves inaccessible names.",
    ),
    (
        "split_vs_constructor",
        |e, s| e.contains("split failed") || (has_word(s, "split") && e.contains("∧")),
        "Lean 4 `split` splits `if`/`match`; use `constructor` (or `refine ⟨?_, ?_⟩`) for `∧`/`↔`.",
    ),
    (
        "rw_under_binder",
        |e, s| {
            (e.contains("motive is not type correct")
                || (e.contains("did not find instance of the pattern") && under_binder(e)))
                && !has_word(s, "simp_rw")
        },
        "`rw` cannot rewrite under binders (`∀`, `∃`, `fun`, `∑`): use `simp_rw [h]` or `simp only [h]`.",
    ),
    (
        "omega_casts",
        |e, _| {
            e.contains("omega could not prove the goal")
                && (e.contains('↑') || e.contains("Nat.cast") || e.contains("Int.ofNat") || e.contains(": ℤ") || e.contains(": ℝ"))
        },
        "`omega` sees casts as atoms: normalize first with `zify`/`push_cast` (or `Nat.cast_*` lemmas), or `exact_mod_cast`.",
    ),
    (
        "ring_vs_ring_nf",
        |e, _| e.contains("ring failed") || e.contains("Try this: ring_nf"),
        "`ring` closes only commutative-ring identities: use `ring_nf` to normalize, then `linarith`/`simp`/`omega` for the rest.",
    ),
    (
        "decide_vs_norm_num",
        |e, s| {
            // Lean v4.36.0 `Lean/Elab/Tactic/Decide.lean` messages.
            ((e.contains("failed to reduce") && e.contains("to `true` or `false`"))
                || (e.contains("proved that the proposition") && e.contains("is false"))
                || e.contains("maximum recursion depth"))
                && (has_word(s, "decide") || e.contains("decide"))
        },
        "`decide` needs a cheaply reducible `Decidable` instance: use `norm_num`/`simp` for numerals or large bounds.",
    ),
    (
        "missing_classical",
        |e, _| e.contains("failed to synthesize") && e.contains("Decidable"),
        "Missing `Decidable` instance: add `classical` at the start of the proof or `open scoped Classical` above it.",
    ),
];

/// Deterministic Lean 4 fix hints for an elaboration error, optionally refined by the proof
/// source. Each hint is `{"id", "hint"}` with a stable `id`; no hint is emitted twice.
pub fn lean4_error_hints(err: &str, proof_src: Option<&str>) -> Vec<serde_json::Value> {
    let src = proof_src.unwrap_or("");
    LEAN4_HINT_RULES
        .iter()
        .filter(|(_, matches, _)| matches(err, src))
        .map(|(id, _, hint)| serde_json::json!({ "id": id, "hint": hint }))
        .collect()
}

/// Longest prefix of `s` that fits in `max_bytes` and ends on a UTF-8 char boundary.
pub fn truncate_at_char_boundary(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

fn is_diag_header(line: &str) -> bool {
    line.contains(": error:")
        || line.contains(": error(")
        || line.contains(": warning:")
        || line.contains(": warning(")
        || line.starts_with("error:")
        || line.starts_with("warning:")
}

/// The tactic state (`⊢` goals with their hypotheses, all cases) reported in a Lean error, if
/// any: from just after the diagnostic header (or `unsolved goals`) preceding the first `⊢` up to
/// the next diagnostic header or turbo-lean marker.
pub fn extract_goal_state(err: &str) -> Option<String> {
    let lines: Vec<&str> = err.lines().collect();
    let turnstile = lines
        .iter()
        .position(|l| l.contains('⊢') && !is_diag_header(l))?;
    let start = lines[..turnstile]
        .iter()
        .rposition(|l| l.contains("unsolved goals") || is_diag_header(l))
        .map_or(0, |i| i + 1);
    let end = lines[turnstile..]
        .iter()
        .position(|l| {
            is_diag_header(l)
                || l.contains("[turbo-lean ")
                || l.contains("[TOKEN-SAVER FIX HINT]")
        })
        .map_or(lines.len(), |i| turnstile + i);
    let goal = lines[start..end].join("\n");
    let goal = goal.trim_matches('\n');
    (!goal.trim().is_empty()).then(|| goal.to_string())
}
