//! Compact Tactic Proof-State Diff Engine (`+` / `-` / `~`) for MCP Agent Loops (Wave 2A Pillar 3).
//!
//! Parses Lean 4 multi-goal tactic states (`case <tag>`, multi-binder hypotheses, `let` values,
//! multi-line types, and `⊢` targets), normalizes macro-hygiene daggers (`x✝¹` -> `x✝`), and emits
//! sub-millisecond compact `+` / `-` / `~` diffs across `turbo_agent_step`, `turbo_check_decl`,
//! `turbo_try_candidates`, and `pool.check`.

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

/// Maximum UTF-8 byte budget for compact `+`/`-`/`~` proof-state diff text in MCP responses.
pub const COMPACT_PROOF_DIFF_BYTES: usize = 1536;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedGoalBlock {
    pub case_tag: Option<String>,
    pub hyps: Vec<(String, String)>,
    pub target: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofStateDiff {
    pub before_goals: usize,
    pub after_goals: usize,
    pub closed_goals: usize,
    pub opened_goals: usize,
    pub added: usize,
    pub removed: usize,
    pub modified: usize,
    pub lines: Vec<String>,
    pub compact: String,
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Normalize trailing superscript digits after Lean's macro-hygiene dagger `✝` (`x✝¹` -> `x✝`).
pub fn normalize_hygiene_ident(ident: &str) -> String {
    let trimmed = ident.trim();
    let Some(dagger_byte) = trimmed.find('✝') else {
        return trimmed.to_string();
    };
    let after = dagger_byte + '✝'.len_utf8();
    let tail = &trimmed[after..];
    let is_sup_digit = |c: char| {
        matches!(
            c,
            '⁰' | '¹' | '²' | '³' | '⁴' | '⁵' | '⁶' | '⁷' | '⁸' | '⁹' | '0'..='9'
        )
    };
    if !tail.is_empty() && tail.chars().all(is_sup_digit) {
        trimmed[..after].to_string()
    } else {
        trimmed.to_string()
    }
}

fn is_valid_binder_token(tok: &str) -> bool {
    if tok.is_empty() || matches!(tok, ":" | ":=" | "⊢" | "case") {
        return false;
    }
    let mut chars = tok.chars();
    let first = chars.next().unwrap();
    (first.is_alphabetic() || first == '_' || first == '«')
        && chars.all(|c| {
            c.is_alphanumeric()
                || matches!(
                    c,
                    '_' | '\'' | '?' | '!' | '✝' | '«' | '»'
                        | '⁰' | '¹' | '²' | '³' | '⁴' | '⁵' | '⁶' | '⁷' | '⁸' | '⁹'
                )
        })
}

fn split_hyp_colon(line: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let bytes = line.as_bytes();
    for (idx, ch) in line.char_indices() {
        match ch {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth -= 1,
            ':' if depth == 0 && bytes.get(idx + 1) != Some(&b'=') => {
                let lhs = line[..idx].trim();
                let rhs = line[idx + 1..].trim();
                if !lhs.is_empty()
                    && lhs.split_whitespace().all(is_valid_binder_token)
                {
                    return Some((lhs, rhs));
                }
            }
            _ => {}
        }
    }
    None
}

/// Parse raw Lean tactic goal output (1 or more goals) into structured [`ParsedGoalBlock`]s.
pub fn parse_lean_goal_blocks(raw_goals: &str) -> Vec<ParsedGoalBlock> {
    if raw_goals.trim().is_empty() {
        return Vec::new();
    }
    let mut goals: Vec<ParsedGoalBlock> = Vec::new();
    let mut cur_case: Option<String> = None;
    let mut cur_hyps: Vec<(Vec<String>, String)> = Vec::new();
    let mut cur_target: Option<String> = None;

    let flush_goal = |goals: &mut Vec<ParsedGoalBlock>,
                      cur_case: &mut Option<String>,
                      cur_hyps: &mut Vec<(Vec<String>, String)>,
                      cur_target: &mut Option<String>| {
        if let Some(tgt) = cur_target.take() {
            let mut expanded_hyps = Vec::new();
            for (names, ty) in std::mem::take(cur_hyps) {
                let norm_ty = normalize_ws(&ty);
                for n in names {
                    expanded_hyps.push((n, norm_ty.clone()));
                }
            }
            goals.push(ParsedGoalBlock {
                case_tag: cur_case.take(),
                hyps: expanded_hyps,
                target: normalize_ws(&tgt),
            });
        }
    };

    for full_raw_line in raw_goals.lines() {
        let raw_line = match full_raw_line.find("[TurboLean.") {
            Some(0) => {
                if cur_target.is_some() {
                    flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
                }
                continue;
            }
            Some(idx) => &full_raw_line[..idx],
            None => full_raw_line,
        };
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            if cur_target.is_some() {
                flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
            }
            continue;
        }
        if trimmed.starts_with("unsolved goals")
            || trimmed.starts_with("declaration uses 'sorry'")
            || trimmed.starts_with("error:")
            || trimmed.starts_with("warning:")
        {
            if cur_target.is_some() {
                flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
            }
            continue;
        }
        if let Some(after_case) = trimmed.strip_prefix("case ") {
            if !after_case.contains(':') || after_case.split_whitespace().count() <= 4 {
                if cur_target.is_some() {
                    flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
                }
                let tag = after_case.trim().to_string();
                if !tag.is_empty() {
                    cur_case = Some(tag);
                }
                continue;
            }
        }
        if let Some(pos) = trimmed.find('⊢') {
            if pos == 0 {
                if cur_target.is_some() {
                    flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
                }
                cur_target = Some(trimmed['⊢'.len_utf8()..].trim().to_string());
                continue;
            }
        }
        if cur_target.is_some() {
            // If this non-indented line starts a new hypothesis (`x : T`), the previous goal finished!
            let is_indented = raw_line.starts_with("  ") || raw_line.starts_with('\t');
            if !is_indented && split_hyp_colon(trimmed).is_some() {
                flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
            } else if let Some(ref mut tgt) = cur_target {
                tgt.push(' ');
                tgt.push_str(trimmed);
                continue;
            }
        }
        if let Some((lhs, rhs)) = split_hyp_colon(trimmed) {
            let names: Vec<String> = lhs.split_whitespace().map(str::to_string).collect();
            cur_hyps.push((names, rhs.to_string()));
        } else if let Some((_, last_ty)) = cur_hyps.last_mut() {
            last_ty.push(' ');
            last_ty.push_str(trimmed);
        }
    }
    flush_goal(&mut goals, &mut cur_case, &mut cur_hyps, &mut cur_target);
    goals
}

fn format_case_prefix(tag: Option<&str>, show_case: bool) -> String {
    match (tag, show_case) {
        (Some(t), true) if !t.is_empty() => format!("[case {t}] "),
        _ => String::new(),
    }
}

/// Compute a structured & compact `+`/`-`/`~` diff between `before_goals_raw` and `after_goals_raw`
/// (`None` or empty `after_goals_raw` denotes that all goals were closed!).
pub fn compute_proof_state_diff(
    before_goals_raw: &str,
    after_goals_raw: Option<&str>,
) -> Option<ProofStateDiff> {
    let before = parse_lean_goal_blocks(before_goals_raw);
    if before.is_empty() {
        return None;
    }
    let after = after_goals_raw
        .map(parse_lean_goal_blocks)
        .unwrap_or_default();

    let show_case = before.len() > 1
        || after.len() > 1
        || before.iter().any(|g| g.case_tag.is_some())
        || after.iter().any(|g| g.case_tag.is_some());

    let mut lines: Vec<String> = Vec::new();
    let mut added = 0usize;
    let mut removed = 0usize;
    let mut modified = 0usize;
    let mut closed_goals = 0usize;
    let mut opened_goals = 0usize;

    if after.is_empty() {
        for bg in &before {
            let pref = format_case_prefix(bg.case_tag.as_deref(), show_case);
            lines.push(format!("- {pref}⊢ {}", bg.target));
            removed += 1;
            closed_goals += 1;
        }
        let compact_full = lines.join("\n");
        let compact =
            crate::check::truncate_at_char_boundary(&compact_full, COMPACT_PROOF_DIFF_BYTES)
                .to_string();
        return Some(ProofStateDiff {
            before_goals: before.len(),
            after_goals: 0,
            closed_goals,
            opened_goals: 0,
            added,
            removed,
            modified,
            lines,
            compact,
        });
    }

    // Align `before` and `after` goals by exact `case_tag` first, then in order for unmatched slots.
    let mut matched_after: Vec<Option<usize>> = vec![None; before.len()];
    let mut used_after: HashSet<usize> = HashSet::new();

    for (bi, bg) in before.iter().enumerate() {
        if let Some(ref btag) = bg.case_tag {
            if let Some(ai) = after
                .iter()
                .enumerate()
                .position(|(ai, ag)| !used_after.contains(&ai) && ag.case_tag.as_ref() == Some(btag))
            {
                matched_after[bi] = Some(ai);
                used_after.insert(ai);
            }
        }
    }
    for (bi, slot) in matched_after.iter_mut().enumerate() {
        if slot.is_none() {
            // Prefer exact target match before positional fallback so closing subgoal 1 of 2 reports `- subgoal 1` cleanly!
            if let Some(ai) = after.iter().enumerate().position(|(ai, ag)| {
                !used_after.contains(&ai) && ag.target == before[bi].target
            }) {
                *slot = Some(ai);
                used_after.insert(ai);
            }
        }
    }
    for slot in &mut matched_after {
        if slot.is_none() {
            if let Some(ai) = (0..after.len()).find(|ai| !used_after.contains(ai)) {
                *slot = Some(ai);
                used_after.insert(ai);
            }
        }
    }

    // 1. Diff closed & aligned goals
    for (bi, bg) in before.iter().enumerate() {
        let Some(ai) = matched_after[bi] else {
            let pref = format_case_prefix(bg.case_tag.as_deref(), show_case);
            lines.push(format!("- {pref}⊢ {}", bg.target));
            removed += 1;
            closed_goals += 1;
            continue;
        };
        let ag = &after[ai];
        let pref = format_case_prefix(
            ag.case_tag.as_deref().or(bg.case_tag.as_deref()),
            show_case,
        );
        if bg.case_tag != ag.case_tag {
            if let (Some(bt), Some(at)) = (&bg.case_tag, &ag.case_tag) {
                lines.push(format!("~ case {bt} ⇒ {at}"));
            }
        }
        diff_hypotheses(&bg.hyps, &ag.hyps, &pref, &mut lines, &mut added, &mut removed, &mut modified);
        if bg.target != ag.target {
            lines.push(format!("~ {pref}⊢ {} ⇒ {}", bg.target, ag.target));
            modified += 1;
        }
    }

    // 2. Newly opened subgoals
    let base_hyp_keys: HashSet<(String, String)> = before
        .first()
        .map(|g| {
            g.hyps
                .iter()
                .map(|(n, t)| (normalize_hygiene_ident(n), t.clone()))
                .collect()
        })
        .unwrap_or_default();
    for (ai, ag) in after.iter().enumerate() {
        if used_after.contains(&ai) {
            continue;
        }
        opened_goals += 1;
        let pref = format_case_prefix(ag.case_tag.as_deref(), true);
        for (hn, hty) in &ag.hyps {
            if !base_hyp_keys.contains(&(normalize_hygiene_ident(hn), hty.clone())) {
                lines.push(format!("+ {pref}{hn} : {hty}"));
                added += 1;
            }
        }
        lines.push(format!("+ {pref}⊢ {}", ag.target));
        added += 1;
    }

    if lines.is_empty() {
        lines.push("= (no proof-state change)".to_string());
    }
    let compact_full = lines.join("\n");
    let compact =
        crate::check::truncate_at_char_boundary(&compact_full, COMPACT_PROOF_DIFF_BYTES).to_string();

    Some(ProofStateDiff {
        before_goals: before.len(),
        after_goals: after.len(),
        closed_goals,
        opened_goals,
        added,
        removed,
        modified,
        lines,
        compact,
    })
}

fn diff_hypotheses(
    before_hyps: &[(String, String)],
    after_hyps: &[(String, String)],
    pref: &str,
    lines: &mut Vec<String>,
    added: &mut usize,
    removed: &mut usize,
    modified: &mut usize,
) {
    let mut before_by_key: HashMap<String, Vec<&(String, String)>> = HashMap::new();
    for item in before_hyps {
        before_by_key
            .entry(normalize_hygiene_ident(&item.0))
            .or_default()
            .push(item);
    }
    let mut after_by_key: HashMap<String, Vec<&(String, String)>> = HashMap::new();
    for item in after_hyps {
        after_by_key
            .entry(normalize_hygiene_ident(&item.0))
            .or_default()
            .push(item);
    }

    let mut seen_keys: HashSet<String> = HashSet::new();
    for (bname, _bty) in before_hyps {
        let key = normalize_hygiene_ident(bname);
        if !seen_keys.insert(key.clone()) {
            continue;
        }
        let b_list = before_by_key.get(&key).cloned().unwrap_or_default();
        let a_list = after_by_key.get(&key).cloned().unwrap_or_default();
        let common = b_list.len().min(a_list.len());
        for idx in 0..common {
            if b_list[idx].1 != a_list[idx].1 {
                lines.push(format!(
                    "~ {pref}{} : {} ⇒ {}",
                    a_list[idx].0, b_list[idx].1, a_list[idx].1
                ));
                *modified += 1;
            }
        }
        for extra_b in &b_list[common..] {
            lines.push(format!("- {pref}{} : {}", extra_b.0, extra_b.1));
            *removed += 1;
        }
        for extra_a in &a_list[common..] {
            lines.push(format!("+ {pref}{} : {}", extra_a.0, extra_a.1));
            *added += 1;
        }
    }

    for (aname, aty) in after_hyps {
        let key = normalize_hygiene_ident(aname);
        if seen_keys.contains(&key) {
            continue;
        }
        lines.push(format!("+ {pref}{aname} : {aty}"));
        *added += 1;
    }
}

// ============================================================================
// Per-`(file, decl)` Session Goal-State Tracker for Automatic Sequential Diffs
// ============================================================================

static SESSION_GOAL_TRACKER: OnceLock<Mutex<HashMap<(PathBuf, String), String>>> = OnceLock::new();

fn canonical_decl_tracker_key(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
) -> (PathBuf, String) {
    let resolved = if file.is_relative() {
        project_dir
            .map(|pd| pd.join(file))
            .unwrap_or_else(|| file.to_path_buf())
    } else {
        file.to_path_buf()
    };
    let canon = resolved.canonicalize().unwrap_or(resolved);
    let d = decl
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or("<file>")
        .to_string();
    (canon, d)
}

/// Resolve the prior goal state (`explicit_prior_goals` if provided, else the session's last
/// recorded open goal state for `(file, decl)`), compute [`ProofStateDiff`] against `current_goals`,
/// and update the session tracker (`current_goals` when `Some`, or clear when `ok == true`).
pub fn record_and_diff_session_goals(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
    explicit_prior_goals: Option<&str>,
    current_goals: Option<&str>,
    step_ok: bool,
) -> Option<ProofStateDiff> {
    let key = canonical_decl_tracker_key(file, decl, project_dir);
    let tracker = SESSION_GOAL_TRACKER.get_or_init(|| Mutex::new(HashMap::new()));
    let prior_owned: Option<String> = if let Some(exp) = explicit_prior_goals.filter(|s| !s.trim().is_empty()) {
        Some(exp.to_string())
    } else if let Ok(guard) = tracker.lock() {
        guard.get(&key).cloned()
    } else {
        None
    };

    let diff = prior_owned.as_deref().and_then(|prior| {
        if step_ok {
            compute_proof_state_diff(prior, None)
        } else if let Some(cur) = current_goals.filter(|s| !s.trim().is_empty()) {
            compute_proof_state_diff(prior, Some(cur))
        } else {
            None
        }
    });

    if let Ok(mut guard) = tracker.lock() {
        if step_ok {
            guard.remove(&key);
        } else if let Some(cur) = current_goals.filter(|s| !s.trim().is_empty()) {
            if guard.len() >= 2048 {
                guard.clear();
            }
            guard.insert(key, cur.to_string());
        }
    }
    diff
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn test_proof_state_diff_add_remove_modify_hygiene_and_subgoal_ops_under_1ms() {
        let before = "\
n m : Nat
h_unused : True
h_eq : n + 0 = m
x✝¹ : Nat
⊢ a + b + 0 = c";

        let after = "\
n m : Nat
h_eq : n = m
x✝² : Nat
h_pos : 0 < n
⊢ a + b = c";

        let t0 = Instant::now();
        for _ in 0..100 {
            let _ = compute_proof_state_diff(before, Some(after)).unwrap();
        }
        let per_100_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let budget_ms = if cfg!(debug_assertions) { 250.0 } else { 25.0 };
        assert!(
            per_100_ms < budget_ms,
            "100 proof-state diffs should complete in well under {budget_ms}ms (took {per_100_ms:.2}ms)"
        );

        let diff = compute_proof_state_diff(before, Some(after)).unwrap();
        assert_eq!(diff.before_goals, 1);
        assert_eq!(diff.after_goals, 1);
        assert_eq!(diff.removed, 1);
        assert_eq!(diff.added, 1);
        assert_eq!(diff.modified, 2);
        assert!(diff.compact.contains("- h_unused : True"), "{}", diff.compact);
        assert!(
            diff.compact.contains("~ h_eq : n + 0 = m ⇒ n = m"),
            "{}",
            diff.compact
        );
        assert!(diff.compact.contains("+ h_pos : 0 < n"), "{}", diff.compact);
        assert!(
            diff.compact.contains("~ ⊢ a + b + 0 = c ⇒ a + b = c"),
            "{}",
            diff.compact
        );
        // Hygiene dagger renumbering `x✝¹` -> `x✝²` with identical type `Nat` must NOT churn!
        assert!(
            !diff.compact.contains("x✝"),
            "hygiene dagger renumbering should not produce churn: {}",
            diff.compact
        );

        // Multi-goal induction split (`1 -> 2` goals) followed by closing `case zero` (`2 -> 1` goal)
        // followed by closing the proof (`1 -> 0` goals).
        let g0 = "n m : Nat\n⊢ n + m = m + n";
        let g_split = "\
case zero
m : Nat
⊢ 0 + m = m + 0

case succ
n m : Nat
ih : n + m = m + n
⊢ n + 1 + m = m + (n + 1)";
        let d_open = compute_proof_state_diff(g0, Some(g_split)).unwrap();
        assert_eq!(d_open.opened_goals, 1);
        assert!(
            d_open.compact.contains("+ [case succ] ih : n + m = m + n"),
            "{}",
            d_open.compact
        );
        assert!(
            d_open
                .compact
                .contains("+ [case succ] ⊢ n + 1 + m = m + (n + 1)"),
            "{}",
            d_open.compact
        );

        let g_after_zero = "\
case succ
n m : Nat
ih : n + m = m + n
⊢ n + 1 + m = m + (n + 1)";
        let d_close_one = compute_proof_state_diff(g_split, Some(g_after_zero)).unwrap();
        assert_eq!(d_close_one.closed_goals, 1);
        assert!(
            d_close_one
                .compact
                .contains("- [case zero] ⊢ 0 + m = m + 0"),
            "{}",
            d_close_one.compact
        );

        let d_done = compute_proof_state_diff(g_after_zero, None).unwrap();
        assert_eq!(d_done.after_goals, 0);
        assert_eq!(d_done.closed_goals, 1);
        assert!(
            d_done
                .compact
                .contains("- [case succ] ⊢ n + 1 + m = m + (n + 1)"),
            "{}",
            d_done.compact
        );
    }
}
