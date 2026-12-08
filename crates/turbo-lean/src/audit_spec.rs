//! Specification auditor extracted mechanically from gpu_fastcheck.rs.

use super::*;
use crate::splitter::skip_lean_lexeme;

fn scan_let_colon_eq(src: &str) -> Option<usize> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut p_depth = 0usize;
    while i < bytes.len() {
        if let Some(span) = skip_lean_lexeme(src, i) {
            i = span.end;
            continue;
        }
        let ch = src[i..].chars().next()?;
        match ch {
            '(' | '{' | '[' | '⟨' => p_depth += 1,
            ')' | '}' | ']' | '⟩' => p_depth = p_depth.saturating_sub(1),
            ':' if p_depth == 0 && bytes.get(i + 1) == Some(&b'=') => return Some(i),
            ';' if p_depth == 0 => return None,
            _ => {}
        }
        i += ch.len_utf8();
    }
    None
}

fn scan_let_rhs_terminator(src: &str) -> Option<(usize, usize)> {
    let mut i = 0usize;
    let mut p_depth = 0usize;
    while i < src.len() {
        if let Some(span) = skip_lean_lexeme(src, i) {
            i = span.end;
            continue;
        }
        let ch = src[i..].chars().next()?;
        match ch {
            '(' | '{' | '[' | '⟨' => p_depth += 1,
            ')' | '}' | ']' | '⟩' => p_depth = p_depth.saturating_sub(1),
            ';' | '\n' if p_depth == 0 => return Some((i, i + 1)),
            _ if p_depth == 0
                && i > 0
                && src.as_bytes()[i - 1].is_ascii_whitespace()
                && src[i..].starts_with("in")
                && src[i + 2..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_whitespace()) =>
            {
                return Some((i, i + 2));
            }
            _ => {}
        }
        i += ch.len_utf8();
    }
    None
}

pub(super) fn inline_stmt_let_bindings(stmt: &str) -> String {
    let mut cur = stmt.trim().to_string();
    for _ in 0..16 {
        let trimmed = cur.trim_start();
        let Some(after_let) = trimmed
            .strip_prefix("let")
            .filter(|r| r.starts_with(char::is_whitespace))
        else {
            break;
        };
        let rest = after_let.trim_start();
        let name_end = rest
            .find(|c: char| !is_ident_continue(c))
            .unwrap_or(rest.len());
        if name_end == 0 {
            break;
        }
        let var_name = &rest[..name_end];
        let after_name = &rest[name_end..];
        let Some(eq_idx) = scan_let_colon_eq(after_name) else {
            break;
        };
        let after_eq = after_name[eq_idx + 2..].trim_start();
        let Some((rhs_end, body_start)) = scan_let_rhs_terminator(after_eq) else {
            break;
        };
        let rhs = &after_eq[..rhs_end];
        let body = &after_eq[body_start..];
        let rhs_wrapped = format!("({})", rhs.trim());
        cur = replace_ident_boundary(body.trim(), var_name, &rhs_wrapped);
    }
    cur
}

/// Audit-only stripping: preserve literal text, byte offsets, and newlines.
/// The splitter's existing shared stripper deliberately retains its behavior.
fn strip_audit_comments(src: &str) -> String {
    let mut out = src.as_bytes().to_vec();
    let mut i = 0;
    while i < src.len() {
        if let Some(span) = skip_lean_lexeme(src, i) {
            if span.is_comment {
                for byte in &mut out[i..span.end] {
                    if *byte != b'\n' {
                        *byte = b' ';
                    }
                }
            }
            i = span.end;
        } else {
            i += src[i..].chars().next().unwrap().len_utf8();
        }
    }
    String::from_utf8(out).expect("masking comments preserves UTF-8")
}

pub(super) fn extract_all_lean_theorems(
    clean_src: &str,
    target_name: Option<&str>,
) -> Vec<ExtractedDecl> {
    let clean_src = strip_audit_comments(clean_src);
    let chars: Vec<char> = clean_src.chars().collect();
    let byte_offsets: Vec<usize> = clean_src.char_indices().map(|(offset, _)| offset).collect();
    let skip_literal_or_comment_at = |i: usize| {
        skip_lean_lexeme(&clean_src, byte_offsets[i])
            .filter(|span| span.is_comment || span.is_literal)
            .map(|span| byte_offsets.partition_point(|offset| *offset < span.end))
    };
    let skip_any_lexeme_at = |i: usize| {
        skip_lean_lexeme(&clean_src, byte_offsets[i])
            .map(|span| byte_offsets.partition_point(|offset| *offset < span.end))
    };
    let scan_dotted_name = |mut pos: usize, n: usize| -> (String, usize) {
        while pos < n && (chars[pos] == ' ' || chars[pos] == '\t') {
            pos += 1;
        }
        let start = pos;
        while pos < n {
            if chars[pos] == '«' {
                if let Some(end) = skip_any_lexeme_at(pos) {
                    pos = end;
                    continue;
                }
                break;
            }
            if is_ident_continue(chars[pos]) || chars[pos] == '.' {
                pos += 1;
            } else {
                break;
            }
        }
        let raw: String = chars[start..pos].iter().collect();
        (raw.trim_end_matches('.').to_string(), pos)
    };
    let is_line_command_start = |word_idx: usize| -> bool {
        let mut p = word_idx;
        while p > 0 && (chars[p - 1] == ' ' || chars[p - 1] == '\t') {
            p -= 1;
        }
        p == 0 || chars[p - 1] == '\n' || chars[p - 1] == ';'
    };
    let n = chars.len();
    let mut i = 0;
    let mut out = Vec::new();
    let mut scope_stack: Vec<crate::splitter::ScopeFrame> = Vec::new();

    while i < n {
        if let Some(end) = skip_literal_or_comment_at(i) {
            i = end;
            continue;
        }
        if chars[i] == '«' {
            if let Some(end) = skip_any_lexeme_at(i) {
                i = end;
                continue;
            }
        }
        if is_ident_start(chars[i]) {
            let start = i;
            while i < n && is_ident_continue(chars[i]) {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            if is_line_command_start(start) {
                if word == "namespace" && i < n && (chars[i] == ' ' || chars[i] == '\t') {
                    let (ns_name, next_i) = scan_dotted_name(i, n);
                    i = next_i;
                    for seg in crate::splitter::split_lean_name_components(&ns_name) {
                        scope_stack.push(crate::splitter::ScopeFrame {
                            kind: crate::splitter::ScopeKind::Namespace,
                            name: seg.to_string(),
                            open_span_idx: 0,
                        });
                    }
                    continue;
                } else if word == "section" {
                    let (sec_name, next_i) = if i < n && (chars[i] == ' ' || chars[i] == '\t') {
                        scan_dotted_name(i, n)
                    } else {
                        (String::new(), i)
                    };
                    i = next_i;
                    if sec_name.is_empty() {
                        scope_stack.push(crate::splitter::ScopeFrame {
                            kind: crate::splitter::ScopeKind::Section,
                            name: String::new(),
                            open_span_idx: 0,
                        });
                    } else {
                        for seg in crate::splitter::split_lean_name_components(&sec_name) {
                            scope_stack.push(crate::splitter::ScopeFrame {
                                kind: crate::splitter::ScopeKind::Section,
                                name: seg.to_string(),
                                open_span_idx: 0,
                            });
                        }
                    }
                    continue;
                } else if word == "mutual" && (i >= n || chars[i].is_whitespace()) {
                    scope_stack.push(crate::splitter::ScopeFrame {
                        kind: crate::splitter::ScopeKind::Mutual,
                        name: String::new(),
                        open_span_idx: 0,
                    });
                    continue;
                } else if word == "end" && (i >= n || chars[i].is_whitespace()) {
                    let (end_name, next_i) = if i < n && (chars[i] == ' ' || chars[i] == '\t') {
                        scan_dotted_name(i, n)
                    } else {
                        (String::new(), i)
                    };
                    i = next_i;
                    if end_name.is_empty() {
                        scope_stack.pop();
                    } else {
                        for seg in crate::splitter::split_lean_name_components(&end_name)
                            .into_iter()
                            .rev()
                        {
                            let canon = crate::splitter::canonical_lean_name_component(seg);
                            if let Some(pos) = scope_stack.iter().rposition(|f| {
                                crate::splitter::canonical_lean_name_component(&f.name) == canon
                            }) {
                                scope_stack.truncate(pos);
                            } else {
                                scope_stack.pop();
                            }
                        }
                    }
                    continue;
                }
            }
            if word == "theorem" || word == "lemma" {
                while i < n && chars[i].is_whitespace() {
                    i += 1;
                }
                let (raw_decl_name, next_i) = scan_dotted_name(i, n);
                if raw_decl_name.is_empty() {
                    continue;
                }
                i = next_i;
                let decl_name = crate::splitter::qualified_decl_name(&raw_decl_name, &scope_stack);
                let matches_filter = match target_name {
                    Some(t) if !t.is_empty() && t != "auto" => {
                        crate::splitter::decl_name_matches_target(&decl_name, t)
                    }
                    _ => true,
                };

                let mut binders = Vec::new();
                let mut found_colon = false;
                while i < n {
                    while i < n && chars[i].is_whitespace() {
                        i += 1;
                    }
                    if i >= n {
                        break;
                    }
                    if let Some(end) = skip_any_lexeme_at(i) {
                        i = end;
                        continue;
                    }
                    if chars[i] == ':' && (i + 1 >= n || chars[i + 1] != '=') {
                        i += 1;
                        found_colon = true;
                        break;
                    }
                    if chars[i] == ':' && i + 1 < n && chars[i + 1] == '=' {
                        break;
                    }
                    if chars[i] == '(' || chars[i] == '{' || chars[i] == '[' {
                        let open = chars[i];
                        let close = match open {
                            '(' => ')',
                            '{' => '}',
                            '[' => ']',
                            _ => unreachable!(),
                        };
                        i += 1;
                        let b_start = i;
                        let mut depth = 1usize;
                        while i < n && depth > 0 {
                            if let Some(end) = skip_any_lexeme_at(i) {
                                i = end;
                                continue;
                            }
                            if chars[i] == open {
                                depth += 1;
                            } else if chars[i] == close {
                                depth -= 1;
                            }
                            i += 1;
                        }
                        let inner: String = chars[b_start..i.saturating_sub(1)].iter().collect();
                        if open == '(' || open == '{' {
                            if let Some((vars_part, ty_part)) = split_top_level_colon(&inner) {
                                let var_names: Vec<String> = vars_part
                                    .split_whitespace()
                                    .map(|s| s.trim().to_string())
                                    .filter(|s| !s.is_empty())
                                    .collect();
                                if !var_names.is_empty() {
                                    binders.push((var_names, ty_part.trim().to_string()));
                                }
                            }
                        }
                    } else {
                        i += 1;
                    }
                }

                if !found_colon {
                    continue;
                }

                let stmt_start = i;
                let mut paren_depth = 0usize;
                let mut angle_depth = 0usize;
                let mut pending_let_assign = false;
                let mut stmt_end = n;
                while i < n {
                    if let Some(end) = skip_any_lexeme_at(i) {
                        i = end;
                        continue;
                    }
                    let c = chars[i];
                    if c == '(' || c == '{' || c == '[' {
                        paren_depth += 1;
                    } else if c == ')' || c == '}' || c == ']' {
                        paren_depth = paren_depth.saturating_sub(1);
                    } else if c == '⟨' {
                        angle_depth += 1;
                    } else if c == '⟩' {
                        angle_depth = angle_depth.saturating_sub(1);
                    } else if paren_depth == 0
                        && angle_depth == 0
                        && c == 'l'
                        && i + 3 < n
                        && chars[i + 1] == 'e'
                        && chars[i + 2] == 't'
                        && chars[i + 3].is_whitespace()
                        && (i == stmt_start || !is_ident_continue(chars[i - 1]))
                    {
                        pending_let_assign = true;
                        i += 3;
                        continue;
                    } else if paren_depth == 0
                        && angle_depth == 0
                        && c == ':'
                        && i + 1 < n
                        && chars[i + 1] == '='
                    {
                        if pending_let_assign {
                            pending_let_assign = false;
                            i += 2;
                            continue;
                        }
                        stmt_end = i;
                        break;
                    } else if paren_depth == 0 && angle_depth == 0 && c == '|' && i > stmt_start {
                        // Pattern-matching theorem without `:=`
                        let prev_nl = chars[stmt_start..i].contains(&'\n');
                        if prev_nl {
                            stmt_end = i;
                            break;
                        }
                    }
                    i += 1;
                }
                if matches_filter {
                    let prop_str: String = chars[stmt_start..stmt_end].iter().collect();
                    let trimmed = inline_stmt_let_bindings(prop_str.trim());
                    if !trimmed.is_empty() {
                        out.push(ExtractedDecl {
                            name: decl_name,
                            binders,
                            prop_str: trimmed,
                        });
                    }
                }
            }
        } else {
            i += 1;
        }
    }
    out
}

pub(super) fn split_at_first_top_level_assign(s: &str) -> Option<(&str, &str)> {
    // Case 2: multi-character ASCII Unicode-aware scan (needed when non-ASCII operators like `×`, `→`, `≈`, `≤` appear before `:=`)
    let chars: Vec<(usize, char)> = s.char_indices().collect();
    let mut depth = 0i32;
    let mut in_string = false;
    let mut i = 0usize;
    while i < chars.len() {
        let (byte_pos, c) = chars[i];
        if in_string {
            if c == '\\' {
                i += 2;
                continue;
            }
            if c == '"' {
                in_string = false;
            }
            i += 1;
            continue;
        }
        match c {
            '"' => in_string = true,
            '(' | '{' | '[' | '⟨' => depth += 1,
            ')' | '}' | ']' | '⟩' => depth = (depth - 1).max(0),
            ':' if depth == 0 && i + 1 < chars.len() && chars[i + 1].1 == '=' => {
                let after_eq = chars[i + 1].0 + chars[i + 1].1.len_utf8();
                return Some((&s[..byte_pos], &s[after_eq..]));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Extract 1-level local `def`/`abbrev` definitions (`name`, `params`, `body`) from clean Lean source
/// so `audit-spec` can delta-unfold predicate wrappers (e.g., `def Impossible (x : Nat) : Prop := x < 0`),
/// multi-line lowering definitions (`def evalLCNF ... :=\n  evalCode ...`), and tautological conclusion wrappers.
// Name, application parameters, body, and binder-type dependencies.
pub(super) fn extract_opened_namespaces(clean_src: &str) -> Vec<String> {
    let mut opened = Vec::new();
    for raw_line in clean_src.lines() {
        let mut line = raw_line.trim();
        if let Some(rest) = line.strip_prefix("scoped ") {
            line = rest.trim();
        }
        let Some(mut rest) = line.strip_prefix("open ") else {
            continue;
        };
        if let Some((before_in, _)) = rest.split_once(" in ") {
            rest = before_in;
        }
        for tok in rest.split_whitespace() {
            if matches!(tok, "scoped" | "hiding" | "renaming" | "in") || tok.starts_with('(') {
                break;
            }
            let ns = tok.trim_end_matches([',', ';']);
            if !ns.is_empty()
                && ns.chars().all(|c| c == '.' || is_ident_continue(c))
                && !opened.iter().any(|existing| existing == ns)
            {
                opened.push(ns.to_string());
            }
        }
    }
    opened
}
pub(super) type LocalDefUnfolding = (String, Vec<String>, String, String);

fn push_audit_scope_namespace(stack: &mut Vec<crate::splitter::ScopeFrame>, ns_name: &str) {
    for seg in crate::splitter::split_lean_name_components(ns_name) {
        if !seg.is_empty() {
            stack.push(crate::splitter::ScopeFrame {
                kind: crate::splitter::ScopeKind::Namespace,
                name: seg.to_string(),
                open_span_idx: 0,
            });
        }
    }
}

fn push_audit_scope_section(stack: &mut Vec<crate::splitter::ScopeFrame>, sec_name: &str) {
    if sec_name.is_empty() {
        stack.push(crate::splitter::ScopeFrame {
            kind: crate::splitter::ScopeKind::Section,
            name: String::new(),
            open_span_idx: 0,
        });
    } else {
        for seg in crate::splitter::split_lean_name_components(sec_name) {
            if !seg.is_empty() {
                stack.push(crate::splitter::ScopeFrame {
                    kind: crate::splitter::ScopeKind::Section,
                    name: seg.to_string(),
                    open_span_idx: 0,
                });
            }
        }
    }
}

fn pop_audit_scope_end(stack: &mut Vec<crate::splitter::ScopeFrame>, end_name: &str) {
    if end_name.is_empty() {
        stack.pop();
    } else {
        for seg in crate::splitter::split_lean_name_components(end_name)
            .into_iter()
            .rev()
        {
            let canon = crate::splitter::canonical_lean_name_component(seg);
            if let Some(pos) = stack
                .iter()
                .rposition(|f| crate::splitter::canonical_lean_name_component(&f.name) == canon)
            {
                stack.truncate(pos);
            } else {
                stack.pop();
            }
        }
    }
}

fn current_audit_namespace(stack: &[crate::splitter::ScopeFrame]) -> String {
    stack
        .iter()
        .filter(|f| matches!(f.kind, crate::splitter::ScopeKind::Namespace))
        .map(|f| crate::splitter::canonical_lean_name_component(f.name.as_str()))
        .collect::<Vec<_>>()
        .join(".")
}

fn consume_audit_decl_modifiers_and_attrs(src: &str, mut pos: usize, ln: &mut usize) -> usize {
    let bytes = src.as_bytes();
    let skip_ws_multiline = |mut p: usize, line_no: &mut usize| -> usize {
        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
            if bytes[p] == b'\n' {
                *line_no += 1;
            }
            p += 1;
        }
        p
    };
    loop {
        while pos < bytes.len() && matches!(bytes[pos], b' ' | b'\t' | b'\r') {
            pos += 1;
        }
        if pos + 1 < bytes.len() && &bytes[pos..pos + 2] == b"@[" {
            pos = skip_balanced_attr_brackets(src, pos, ln);
            pos = skip_ws_multiline(pos, ln);
            continue;
        }
        if pos < src.len() {
            let first = src[pos..].chars().next().unwrap();
            if is_ident_start(first) {
                let mut end = pos + first.len_utf8();
                while end < src.len() {
                    let c = src[end..].chars().next().unwrap();
                    if is_ident_continue(c) {
                        end += c.len_utf8();
                    } else {
                        break;
                    }
                }
                let kw = &src[pos..end];
                if matches!(
                    kw,
                    "private"
                        | "protected"
                        | "noncomputable"
                        | "partial"
                        | "unsafe"
                        | "scoped"
                        | "local"
                ) && (end >= bytes.len()
                    || bytes[end].is_ascii_whitespace()
                    || bytes.get(end..end + 2) == Some(b"@["))
                {
                    pos = skip_ws_multiline(end, ln);
                    continue;
                }
            }
        }
        break;
    }
    pos
}

pub(super) fn extract_local_def_unfoldings(clean_src: &str) -> Vec<LocalDefUnfolding> {
    let mut defs = Vec::new();
    let src = strip_audit_comments(clean_src);
    let bytes = src.as_bytes();
    let mut scope_stack: Vec<crate::splitter::ScopeFrame> = Vec::new();
    let mut line_start = 0usize;
    let mut line_no = 1usize;

    let skip_ws_inline = |mut pos: usize| -> usize {
        while pos < bytes.len() && matches!(bytes[pos], b' ' | b'\t' | b'\r') {
            pos += 1;
        }
        pos
    };
    let advance_to_next_line = |mut pos: usize, ln: &mut usize| -> usize {
        while pos < src.len() {
            if let Some(span) = skip_lean_lexeme(&src, pos) {
                if span.is_comment || span.is_literal {
                    *ln += src[pos..span.end].bytes().filter(|&b| b == b'\n').count();
                    pos = span.end;
                    continue;
                }
            }
            if bytes[pos] == b'\n' {
                *ln += 1;
                return pos + 1;
            }
            pos += src[pos..].chars().next().unwrap().len_utf8();
        }
        src.len()
    };

    while line_start < src.len() {
        let mut pos = skip_ws_inline(line_start);
        if pos >= src.len() {
            break;
        }
        if bytes[pos] == b'\n' {
            line_no += 1;
            line_start = pos + 1;
            continue;
        }
        if let Some(span) = skip_lean_lexeme(&src, pos) {
            if span.is_comment || span.is_literal {
                line_start = advance_to_next_line(pos, &mut line_no);
                continue;
            }
        }

        let mut cur_ln = line_no;
        pos = consume_audit_decl_modifiers_and_attrs(&src, pos, &mut cur_ln);
        if pos >= src.len() {
            break;
        }

        let mut kw_end = pos;
        while kw_end < src.len() {
            let c = src[kw_end..].chars().next().unwrap();
            if is_ident_continue(c) {
                kw_end += c.len_utf8();
            } else {
                break;
            }
        }
        let kw = &src[pos..kw_end];
        let boundary_ok = kw_end >= src.len()
            || src[kw_end..]
                .chars()
                .next()
                .is_some_and(|c| c.is_whitespace());

        if kw == "namespace" && boundary_ok {
            let ns_pos = skip_ws_inline(kw_end);
            let line_end = src[ns_pos..]
                .find('\n')
                .map(|off| ns_pos + off)
                .unwrap_or(src.len());
            let ns_name = src[ns_pos..line_end]
                .split_whitespace()
                .next()
                .unwrap_or("")
                .trim();
            if !ns_name.is_empty() {
                push_audit_scope_namespace(&mut scope_stack, ns_name);
            }
            line_no = cur_ln;
            line_start = advance_to_next_line(kw_end, &mut line_no);
            continue;
        }
        if kw == "section" && (kw_end >= src.len() || bytes[kw_end] == b'\n' || boundary_ok) {
            let sec_pos = skip_ws_inline(kw_end);
            let line_end = src[sec_pos..]
                .find('\n')
                .map(|off| sec_pos + off)
                .unwrap_or(src.len());
            let sec_name = src[sec_pos..line_end]
                .split_whitespace()
                .next()
                .unwrap_or("")
                .trim();
            push_audit_scope_section(&mut scope_stack, sec_name);
            line_no = cur_ln;
            line_start = advance_to_next_line(kw_end, &mut line_no);
            continue;
        }
        if kw == "mutual" && (kw_end >= src.len() || bytes[kw_end] == b'\n' || boundary_ok) {
            scope_stack.push(crate::splitter::ScopeFrame {
                kind: crate::splitter::ScopeKind::Mutual,
                name: String::new(),
                open_span_idx: 0,
            });
            line_no = cur_ln;
            line_start = advance_to_next_line(kw_end, &mut line_no);
            continue;
        }
        if kw == "end" && (kw_end >= src.len() || bytes[kw_end] == b'\n' || boundary_ok) {
            let end_pos = skip_ws_inline(kw_end);
            let line_end = src[end_pos..]
                .find('\n')
                .map(|off| end_pos + off)
                .unwrap_or(src.len());
            let end_name = src[end_pos..line_end]
                .split_whitespace()
                .next()
                .unwrap_or("")
                .trim();
            pop_audit_scope_end(&mut scope_stack, end_name);
            line_no = cur_ln;
            line_start = advance_to_next_line(kw_end, &mut line_no);
            continue;
        }

        if !matches!(kw, "def" | "abbrev") || !boundary_ok {
            line_no = cur_ln;
            line_start = advance_to_next_line(pos, &mut line_no);
            continue;
        }

        let first_line_end = src[kw_end..]
            .find('\n')
            .map(|off| kw_end + off)
            .unwrap_or(src.len());
        let mut combined = src[kw_end..first_line_end].trim().to_string();
        line_no = cur_ln + usize::from(first_line_end < src.len());
        let mut next_ls = if first_line_end < src.len() {
            first_line_end + 1
        } else {
            src.len()
        };

        // Gather continuation lines belonging to this `def`/`abbrev` up to the next top-level command
        while next_ls < src.len() {
            let nl_end = src[next_ls..]
                .find('\n')
                .map(|off| next_ls + off)
                .unwrap_or(src.len());
            let next_trim = src[next_ls..nl_end].trim();
            if next_trim.is_empty() {
                line_no += usize::from(nl_end < src.len());
                next_ls = if nl_end < src.len() {
                    nl_end + 1
                } else {
                    src.len()
                };
                break;
            }
            if matches!(next_trim, "end" | "section" | "mutual")
                || [
                    "def ",
                    "abbrev ",
                    "theorem ",
                    "lemma ",
                    "structure ",
                    "inductive ",
                    "class ",
                    "opaque ",
                    "axiom ",
                    "namespace ",
                    "end ",
                    "section ",
                    "mutual ",
                    "open ",
                    "import ",
                    "infix ",
                    "infixl",
                    "infixr",
                    "prefix ",
                    "postfix ",
                    "notation ",
                    "private ",
                    "protected ",
                    "scoped ",
                    "local ",
                    "partial ",
                    "unsafe ",
                    "@[",
                    "noncomputable ",
                    "#",
                ]
                .iter()
                .any(|p| next_trim.starts_with(p))
            {
                break;
            }
            combined.push(' ');
            combined.push_str(next_trim);
            line_no += usize::from(nl_end < src.len());
            next_ls = if nl_end < src.len() {
                nl_end + 1
            } else {
                src.len()
            };
        }
        line_start = next_ls;

        let Some((sig, body_raw)) = split_at_first_top_level_assign(&combined) else {
            continue;
        };
        if sig.ends_with(" where") || sig.contains(" where ") {
            continue;
        }
        let body = body_raw.trim();
        if body.is_empty()
            || body.starts_with("by ")
            || body.starts_with("do")
            || body.starts_with("Id.run")
            || body.ends_with(" do")
        {
            continue;
        }
        let mut name_end = 0;
        for (c_idx, c) in sig.char_indices() {
            if is_ident_continue(c) || c == '.' || c == '«' || c == '»' {
                name_end = c_idx + c.len_utf8();
            } else {
                break;
            }
        }
        if name_end == 0 {
            continue;
        }
        let raw_def_name = sig[..name_end].trim();
        let def_name = crate::splitter::qualified_decl_name(raw_def_name, &scope_stack);
        let after_name = sig[name_end..].trim();
        let mut params = Vec::new();
        let mut type_dependencies = String::new();
        let chars: Vec<char> = after_name.chars().collect();
        let mut i = 0;
        while i < chars.len() {
            while i < chars.len() && chars[i].is_whitespace() {
                i += 1;
            }
            if i >= chars.len()
                || (chars[i] == ':' && (i + 1 >= chars.len() || chars[i + 1] != '='))
            {
                break;
            }
            if chars[i] == '(' || chars[i] == '{' || chars[i] == '[' {
                let open = chars[i];
                let close = match open {
                    '(' => ')',
                    '{' => '}',
                    _ => ']',
                };
                i += 1;
                let b_start = i;
                let mut depth = 1usize;
                while i < chars.len() && depth > 0 {
                    if chars[i] == open {
                        depth += 1;
                    } else if chars[i] == close {
                        depth -= 1;
                    }
                    i += 1;
                }
                if open != '[' {
                    let inner: String = chars[b_start..i.saturating_sub(1)].iter().collect();
                    let binder = split_top_level_colon(&inner);
                    if let Some((_, ty)) = binder {
                        type_dependencies.push_str(ty);
                        type_dependencies.push(' ');
                    }
                    let vars_part = binder.map(|(v, _)| v).unwrap_or(inner.as_str());
                    let later_signature: String = chars[i..].iter().collect();
                    for v in vars_part.split_whitespace() {
                        // Inferred type parameters used by later parameter/result
                        // types are not runtime application arguments. Do not
                        // mistake their absence from an erased body for a stub.
                        // Unused ghost types and implicit value parameters stay
                        // subject to the ordinary unused-parameter policy.
                        if open == '{'
                            && binder.is_some_and(|(_, ty)| ty.trim() == "Type")
                            && replace_ident_boundary(&later_signature, v, "__TYPE__")
                                != later_signature
                        {
                            continue;
                        }
                        if !v.is_empty() {
                            params.push(v.to_string());
                        }
                    }
                }
            } else if is_ident_start(chars[i]) {
                let s = i;
                while i < chars.len() && is_ident_continue(chars[i]) {
                    i += 1;
                }
                params.push(chars[s..i].iter().collect());
            } else {
                i += 1;
            }
        }
        defs.push((def_name, params, body.to_string(), type_dependencies));
    }
    defs
}

fn replace_ident_in_interpolated_string(lit: &str, ident: &str, replacement: &str) -> String {
    let bytes = lit.as_bytes();
    if bytes.first() != Some(&b'"') || !lit.contains('{') {
        return lit.to_string();
    }
    let mut out = String::with_capacity(lit.len());
    out.push('"');
    let mut i = 1usize;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => {
                let end = (i + 2).min(bytes.len());
                out.push_str(&lit[i..end]);
                i = end;
            }
            b'"' => {
                out.push('"');
                i += 1;
                break;
            }
            b'{' => {
                out.push('{');
                i += 1;
                let expr_start = i;
                let mut depth = 1usize;
                while i < bytes.len() && depth > 0 {
                    if let Some(span) = skip_lean_lexeme(lit, i) {
                        i = span.end;
                        continue;
                    }
                    match bytes[i] {
                        b'{' => {
                            depth += 1;
                            i += 1;
                        }
                        b'}' => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                            i += 1;
                        }
                        _ => {
                            i += lit[i..].chars().next().unwrap().len_utf8();
                        }
                    }
                }
                let expr_slice = &lit[expr_start..i];
                out.push_str(&replace_ident_boundary(expr_slice, ident, replacement));
                if i < bytes.len() && bytes[i] == b'}' {
                    out.push('}');
                    i += 1;
                }
            }
            _ => {
                let ch = lit[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
            }
        }
    }
    if i < bytes.len() {
        out.push_str(&lit[i..]);
    }
    out
}

pub(super) fn replace_ident_boundary(haystack: &str, ident: &str, replacement: &str) -> String {
    if ident.is_empty() || ident == "_" || !haystack.contains(ident) {
        return haystack.to_string();
    }
    let id_bytes = ident.as_bytes();
    let id_first = id_bytes[0];
    let id_is_ascii = ident.is_ascii();
    let hs_bytes = haystack.as_bytes();
    let mut out = String::with_capacity(haystack.len());
    let mut i = 0usize;
    while i < haystack.len() {
        let b = hs_bytes[i];
        if matches!(b, b'-' | b'/' | b'\'' | b'"' | b'r' | 0xC2) {
            if matches!(b, b'"' | b'\'') && i >= 2 && hs_bytes[i - 1] == b'!' {
                let interp_tag_ok = haystack[..i - 1]
                    .chars()
                    .next_back()
                    .is_some_and(is_ident_continue);
                if b == b'"' && interp_tag_ok {
                    let mut j = i + 1;
                    while j < hs_bytes.len() {
                        match hs_bytes[j] {
                            b'\\' => j = (j + 2).min(hs_bytes.len()),
                            b'"' => {
                                j += 1;
                                break;
                            }
                            b'{' => {
                                j += 1;
                                let mut depth = 1usize;
                                while j < hs_bytes.len() && depth > 0 {
                                    if let Some(sp) = skip_lean_lexeme(haystack, j) {
                                        j = sp.end;
                                        continue;
                                    }
                                    match hs_bytes[j] {
                                        b'{' => {
                                            depth += 1;
                                            j += 1;
                                        }
                                        b'}' => {
                                            depth -= 1;
                                            j += 1;
                                        }
                                        _ => {
                                            j += haystack[j..].chars().next().unwrap().len_utf8();
                                        }
                                    }
                                }
                            }
                            _ => j += haystack[j..].chars().next().unwrap().len_utf8(),
                        }
                    }
                    out.push_str(&replace_ident_in_interpolated_string(
                        &haystack[i..j],
                        ident,
                        replacement,
                    ));
                    i = j;
                    continue;
                }
            }
            if let Some(span) = skip_lean_lexeme(haystack, i) {
                if span.is_comment || span.is_literal {
                    out.push_str(&haystack[i..span.end]);
                    i = span.end;
                    continue;
                }
            }
        }
        if b == id_first
            && i + id_bytes.len() <= hs_bytes.len()
            && &hs_bytes[i..i + id_bytes.len()] == id_bytes
        {
            let prev_ok = if i == 0 {
                true
            } else if hs_bytes[i - 1].is_ascii() {
                let pc = hs_bytes[i - 1] as char;
                !is_ident_continue(pc) && pc != '.'
            } else {
                haystack[..i]
                    .chars()
                    .next_back()
                    .is_none_or(|c| !is_ident_continue(c) && c != '.')
            };
            let after = i + id_bytes.len();
            let next_ok = if after == hs_bytes.len() {
                true
            } else if hs_bytes[after].is_ascii() {
                !is_ident_continue(hs_bytes[after] as char)
            } else {
                haystack[after..]
                    .chars()
                    .next()
                    .is_none_or(|c| !is_ident_continue(c))
            };
            if prev_ok && next_ok {
                out.push_str(replacement);
                i = after;
                continue;
            }
        }
        if b.is_ascii() {
            out.push(b as char);
            i += 1;
            if id_is_ascii && is_ident_continue(b as char) {
                while i < hs_bytes.len()
                    && hs_bytes[i].is_ascii()
                    && is_ident_continue(hs_bytes[i] as char)
                {
                    out.push(hs_bytes[i] as char);
                    i += 1;
                }
            }
        } else {
            let ch = haystack[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

pub(super) fn strip_balanced_outer_parens(s: &str) -> &str {
    let mut cur = s.trim();
    loop {
        if cur.starts_with('(') && cur.ends_with(')') && cur.len() >= 2 {
            let inner = &cur[1..cur.len() - 1];
            let mut depth = 0i32;
            let mut balanced = true;
            for c in inner.chars() {
                if c == '(' {
                    depth += 1;
                } else if c == ')' {
                    depth -= 1;
                    if depth < 0 {
                        balanced = false;
                        break;
                    }
                }
            }
            if balanced && depth == 0 {
                cur = inner.trim();
                continue;
            }
        }
        break;
    }
    cur
}

pub(super) fn split_top_level_conjuncts(expr: &str) -> Vec<String> {
    let s = strip_balanced_outer_parens(expr);
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut last = 0usize;
    let chars: Vec<(usize, char)> = s.char_indices().collect();
    let mut idx = 0usize;
    while idx < chars.len() {
        let (byte_pos, c) = chars[idx];
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = (depth - 1).max(0),
            '∧' if depth == 0 => {
                parts.push(s[last..byte_pos].trim().to_string());
                last = byte_pos + c.len_utf8();
            }
            '/' if depth == 0 && idx + 1 < chars.len() && chars[idx + 1].1 == '\\' => {
                parts.push(s[last..byte_pos].trim().to_string());
                last = chars[idx + 1].0 + chars[idx + 1].1.len_utf8();
                idx += 1;
            }
            _ => {}
        }
        idx += 1;
    }
    if last < s.len() {
        parts.push(s[last..].trim().to_string());
    }
    if parts.is_empty() {
        vec![s.to_string()]
    } else {
        parts
    }
}

pub(super) fn split_top_level_rel(expr: &str) -> Option<(String, String, &'static str)> {
    let chars: Vec<char> = expr.chars().collect();
    let n = chars.len();
    let (mut depth, mut i) = (0usize, 0usize);
    while i < n {
        match chars[i] {
            '(' | '{' | '[' | '⟨' => depth += 1,
            ')' | '}' | ']' | '⟩' => depth = depth.saturating_sub(1),
            '→' if depth == 0 => {
                let lhs: String = chars[..i].iter().collect();
                let rhs: String = chars[i + 1..].iter().collect();
                return Some((lhs.trim().to_string(), rhs.trim().to_string(), "→"));
            }
            '-' if depth == 0 && i + 1 < n && chars[i + 1] == '>' => {
                let lhs: String = chars[..i].iter().collect();
                let rhs: String = chars[i + 2..].iter().collect();
                return Some((lhs.trim().to_string(), rhs.trim().to_string(), "→"));
            }
            '≈' if depth == 0 => {
                let lhs: String = chars[..i].iter().collect();
                let rhs: String = chars[i + 1..].iter().collect();
                return Some((lhs.trim().to_string(), rhs.trim().to_string(), "≈"));
            }
            '↔' if depth == 0 => {
                let lhs: String = chars[..i].iter().collect();
                let rhs: String = chars[i + 1..].iter().collect();
                return Some((lhs.trim().to_string(), rhs.trim().to_string(), "↔"));
            }
            '<' if depth == 0 && i + 2 < n && chars[i + 1] == '-' && chars[i + 2] == '>' => {
                let lhs: String = chars[..i].iter().collect();
                let rhs: String = chars[i + 3..].iter().collect();
                return Some((lhs.trim().to_string(), rhs.trim().to_string(), "↔"));
            }
            '=' if depth == 0 => {
                let prev = if i > 0 { Some(chars[i - 1]) } else { None };
                let next = if i + 1 < n { Some(chars[i + 1]) } else { None };
                if matches!(prev, Some('!' | '<' | '>' | ':' | '='))
                    || matches!(next, Some('=' | '>'))
                {
                    i += 1;
                    continue;
                }
                let lhs: String = chars[..i].iter().collect();
                let rhs: String = chars[i + 1..].iter().collect();
                return Some((lhs.trim().to_string(), rhs.trim().to_string(), "="));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

pub(super) fn split_lean_app_args(rest: &str) -> Vec<String> {
    let mut args = Vec::new();
    let chars: Vec<char> = rest.trim().chars().collect();
    let n = chars.len();
    let mut i = 0usize;
    while i < n {
        while i < n && chars[i].is_whitespace() {
            i += 1;
        }
        if i >= n {
            break;
        }
        if matches!(chars[i], '(' | '{' | '[' | '⟨') {
            let open = chars[i];
            let close = match open {
                '(' => ')',
                '{' => '}',
                '[' => ']',
                _ => '⟩',
            };
            let start = i + 1;
            let mut depth = 1usize;
            i += 1;
            while i < n && depth > 0 {
                if chars[i] == open {
                    depth += 1;
                } else if chars[i] == close {
                    depth -= 1;
                }
                i += 1;
            }
            let inner: String = chars[start..i.saturating_sub(1)].iter().collect();
            args.push(inner.trim().to_string());
        } else {
            let start = i;
            let mut depth = 0usize;
            while i < n {
                if matches!(chars[i], '(' | '{' | '[' | '⟨') {
                    depth += 1;
                } else if matches!(chars[i], ')' | '}' | ']' | '⟩') {
                    depth = depth.saturating_sub(1);
                } else if depth == 0 && chars[i].is_whitespace() {
                    break;
                }
                i += 1;
            }
            let tok: String = chars[start..i].iter().collect();
            if !tok.is_empty() {
                args.push(tok);
            }
        }
    }
    args
}

pub(super) fn unfold_expr_single_step(expr: &str, local_defs: &[LocalDefUnfolding]) -> String {
    let inlined = inline_stmt_let_bindings(expr);
    let trimmed = strip_balanced_outer_parens(&inlined);
    let conjuncts = split_top_level_conjuncts(trimmed);
    if conjuncts.len() > 1 {
        return conjuncts
            .into_iter()
            .map(|c| unfold_expr_single_step(&c, local_defs))
            .collect::<Vec<_>>()
            .join(" ∧ ");
    }
    if let Some((lhs, rhs, op)) = split_top_level_rel(trimmed) {
        let u_lhs = unfold_expr_single_step(&lhs, local_defs);
        let u_rhs = unfold_expr_single_step(&rhs, local_defs);
        let fmt_l = if op == "→" && split_top_level_conjuncts(&u_lhs).len() > 1 {
            format!("({})", u_lhs)
        } else {
            u_lhs
        };
        let fmt_r = if op == "→" && split_top_level_conjuncts(&u_rhs).len() > 1 {
            format!("({})", u_rhs)
        } else {
            u_rhs
        };
        return format!("{} {} {}", fmt_l, op, fmt_r);
    }
    for ok_pfx in [
        ".ok ",
        ".ok(",
        "Except.ok ",
        "Except.ok(",
        "Option.some ",
        "Option.some(",
        "some ",
        "some(",
    ] {
        if let Some(inner) = trimmed.strip_prefix(ok_pfx) {
            let head_kw = ok_pfx.trim().trim_end_matches('(');
            let reconstructed = if ok_pfx.ends_with('(') {
                format!("({}", inner)
            } else {
                inner.trim().to_string()
            };
            let clean_inner = strip_balanced_outer_parens(&reconstructed);
            let u_inner = unfold_expr_single_step(clean_inner, local_defs);
            if u_inner != clean_inner {
                return format!("{} ({})", head_kw, u_inner);
            }
        }
    }
    for (def_name, params, body, _) in local_defs {
        if body.len() > 240 {
            continue;
        }
        let short = def_name.rsplit('.').next().unwrap_or(def_name.as_str());
        for cand in [def_name.as_str(), short] {
            if params.is_empty() && trimmed == cand {
                if replace_ident_boundary(body, short, "__SELF__") != *body
                    || replace_ident_boundary(body, def_name, "__SELF__") != *body
                {
                    break;
                }
                return body.clone();
            }
            if let Some(rest) = trimmed.strip_prefix(cand) {
                if rest.starts_with(char::is_whitespace) || rest.starts_with('(') {
                    if replace_ident_boundary(body, short, "__SELF__") != *body
                        || replace_ident_boundary(body, def_name, "__SELF__") != *body
                    {
                        break;
                    }
                    let args = split_lean_app_args(rest);
                    if args.len() == params.len() && !params.is_empty() {
                        let mut unfolded = body.clone();
                        for (p, a) in params.iter().zip(args.iter()) {
                            let u_arg = unfold_expr_single_step(a, local_defs);
                            let rep = if u_arg.contains(char::is_whitespace) {
                                format!("({})", u_arg)
                            } else {
                                u_arg
                            };
                            unfolded = replace_ident_boundary(&unfolded, p, &rep);
                        }
                        return unfolded;
                    }
                }
            }
        }
    }
    if let Some(space_idx) = trimmed.find(char::is_whitespace) {
        let head = &trimmed[..space_idx];
        let rest = &trimmed[space_idx..];
        let args = split_lean_app_args(rest);
        if !args.is_empty() {
            let mut any_changed = false;
            let mut u_args = Vec::with_capacity(args.len());
            for a in &args {
                let ua = unfold_expr_single_step(a, local_defs);
                if &ua != a {
                    any_changed = true;
                }
                if ua.contains(char::is_whitespace) {
                    u_args.push(format!("({})", ua));
                } else {
                    u_args.push(ua);
                }
            }
            if any_changed {
                return format!("{} {}", head, u_args.join(" "));
            }
        }
    }
    trimmed.to_string()
}

/// Transitive fixed-point delta unfolder (up to 16 hops with cycle detection) so multi-hop
/// local `def`/`abbrev` wrappers cannot hide vacuous preconditions or trivial postconditions.
pub(super) fn unfold_expr_one_level(expr: &str, local_defs: &[LocalDefUnfolding]) -> String {
    let mut cur = expr.trim().to_string();
    let mut seen = Vec::with_capacity(16);
    for _hop in 0..16 {
        if cur.len() > 2048 || seen.contains(&cur) {
            break;
        }
        seen.push(cur.clone());
        let next = unfold_expr_single_step(&cur, local_defs);
        if next == cur {
            break;
        }
        cur = next;
    }
    cur
}

pub(super) fn is_trivial_existential_mask(concl: &str) -> bool {
    let c = strip_balanced_outer_parens(concl);
    let rest = if let Some(r) = c.strip_prefix('∃') {
        r.trim()
    } else if let Some(r) = c.strip_prefix("Exists ") {
        r.trim()
            .trim_start_matches('(')
            .trim_start_matches("fun ")
            .trim()
    } else {
        return false;
    };
    let Some((binder_part, body_part)) = rest.split_once(',').or_else(|| rest.split_once("=>"))
    else {
        return false;
    };
    let b_clean = binder_part
        .trim()
        .trim_start_matches('(')
        .trim_end_matches(')');
    let binder_var = split_top_level_colon(b_clean)
        .map(|(v, _)| v.trim())
        .unwrap_or(b_clean)
        .split_whitespace()
        .next()
        .unwrap_or("");
    if binder_var.is_empty() || binder_var == "_" {
        return false;
    }
    let body = strip_balanced_outer_parens(body_part);
    if let Some((lhs, rhs, is_ne)) = split_top_level_eq(body) {
        if !is_ne {
            let l = strip_balanced_outer_parens(&lhs);
            let r = strip_balanced_outer_parens(&rhs);
            if l == binder_var && replace_ident_boundary(r, binder_var, "__CHK__") == r {
                return true;
            }
            if r == binder_var && replace_ident_boundary(l, binder_var, "__CHK__") == l {
                return true;
            }
        }
    }
    false
}

pub(super) fn is_syntactically_contradictory_hyp(hyp: &str) -> bool {
    let h = strip_balanced_outer_parens(strip_hypothesis_binder_name(hyp).trim());
    let conjuncts = split_top_level_conjuncts(h);
    if conjuncts.len() > 1 {
        if conjuncts
            .iter()
            .any(|c| is_syntactically_contradictory_hyp(c))
        {
            return true;
        }
        for i in 0..conjuncts.len() {
            for j in (i + 1)..conjuncts.len() {
                let ci = strip_balanced_outer_parens(&conjuncts[i]);
                let cj = strip_balanced_outer_parens(&conjuncts[j]);
                if cj == format!("¬{}", ci)
                    || cj == format!("¬({})", ci)
                    || ci == format!("¬{}", cj)
                    || ci == format!("¬({})", cj)
                {
                    return true;
                }
                if let (Some((l1, r1, ne1)), Some((l2, r2, ne2))) =
                    (split_top_level_eq(ci), split_top_level_eq(cj))
                {
                    if ne1 != ne2 && ((l1 == l2 && r1 == r2) || (l1 == r2 && r1 == l2)) {
                        return true;
                    }
                }
            }
        }
    }
    if matches!(
        h,
        "False" | "false" | "false = true" | "true = false" | "0 = 1" | "1 = 0"
    ) {
        return true;
    }
    for (op, is_strict) in [("<", true), ("≤", false), ("<=", false)] {
        if let Some((l, r)) = h.split_once(op) {
            let lt = l.trim();
            let rt = r.trim();
            if is_strict && (rt == "0" || lt == rt) {
                return true;
            }
            if !is_strict && lt == "1" && rt == "0" {
                return true;
            }
        }
    }
    if let Some((lhs, rhs, is_ne)) = split_top_level_eq(h) {
        let l = lhs.trim();
        let r = rhs.trim();
        if is_ne && l == r {
            return true;
        }
        if !is_ne {
            // Detect `a = Word256.add a Word256.one` or `a = a + 1`
            if r == format!("Word256.add {} Word256.one", l)
                || r == format!("{} + 1", l)
                || l == format!("Word256.add {} Word256.one", r)
                || l == format!("{} + 1", r)
            {
                return true;
            }
        }
    }
    false
}

#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct AuditSpecPathRule {
    pub glob_pattern: String,
    #[serde(default)]
    pub forbid_decl_kinds: Vec<String>,
    #[serde(default)]
    pub allow_decl_names: Vec<String>,
    #[serde(default)]
    pub forbid_namespaces: Vec<String>,
}

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawAuditSpecPathRuleBody {
    #[serde(default)]
    forbid_decl_kinds: Vec<String>,
    #[serde(default)]
    allow_decl_names: Vec<String>,
    #[serde(default)]
    forbid_namespaces: Vec<String>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawAuditSpecPathRuleItem {
    #[serde(alias = "glob", alias = "pattern")]
    glob_pattern: String,
    #[serde(default)]
    forbid_decl_kinds: Vec<String>,
    #[serde(default)]
    allow_decl_names: Vec<String>,
    #[serde(default)]
    forbid_namespaces: Vec<String>,
}

#[derive(Debug, Clone)]
enum RawAuditSpecPathRules {
    Map(std::collections::BTreeMap<String, RawAuditSpecPathRuleBody>),
    List(Vec<RawAuditSpecPathRuleItem>),
}

impl RawAuditSpecPathRules {
    fn from_json_value(val: serde_json::Value) -> Result<Self, String> {
        match val {
            serde_json::Value::Array(items) => {
                let mut out = Vec::with_capacity(items.len());
                for (idx, item) in items.into_iter().enumerate() {
                    let item: RawAuditSpecPathRuleItem = serde_json::from_value(item)
                        .map_err(|e| format!("invalid `[[audit_spec.path_rules]]` entry #{idx}: {e}"))?;
                    out.push(item);
                }
                Ok(Self::List(out))
            }
            serde_json::Value::Object(map) => {
                let mut out = std::collections::BTreeMap::new();
                for (glob, body) in map {
                    let body: RawAuditSpecPathRuleBody = serde_json::from_value(body)
                        .map_err(|e| format!("invalid `[audit_spec.path_rules.{glob:?}]` entry: {e}"))?;
                    out.insert(glob, body);
                }
                Ok(Self::Map(out))
            }
            other => Err(format!(
                "`path_rules` must be a table or an array of rule tables, found: {other}"
            )),
        }
    }
}

impl<'de> Deserialize<'de> for RawAuditSpecPathRules {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let val = serde_json::Value::deserialize(deserializer)?;
        Self::from_json_value(val).map_err(serde::de::Error::custom)
    }
}

fn normalized_audit_spec_key(name: &str) -> String {
    name.chars()
        .filter(|c| *c != '_' && *c != '-' && *c != ' ')
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

fn damerau_levenshtein(a: &[char], b: &[char]) -> usize {
    let (n, m) = (a.len(), b.len());
    if n == 0 {
        return m;
    }
    if m == 0 {
        return n;
    }
    let mut d = vec![vec![0usize; m + 1]; n + 1];
    for (i, row) in d.iter_mut().enumerate() {
        row[0] = i;
    }
    for j in 0..=m {
        d[0][j] = j;
    }
    for i in 1..=n {
        for j in 1..=m {
            let cost = usize::from(a[i - 1] != b[j - 1]);
            let mut v = (d[i - 1][j] + 1).min(d[i][j - 1] + 1).min(d[i - 1][j - 1] + cost);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                v = v.min(d[i - 2][j - 2] + 1);
            }
            d[i][j] = v;
        }
    }
    d[n][m]
}

/// A top-level table in a config document is a near miss of the accepted
/// `[audit_spec]`/`[audit-spec]` spellings when its name, lowercased and with
/// `_`/`-`/spaces removed, is within Damerau-Levenshtein distance 1 of
/// `auditspec` or `auditspecs`.
fn is_audit_spec_section_near_miss(name: &str) -> bool {
    let norm: Vec<char> = normalized_audit_spec_key(name).chars().collect();
    ["auditspec", "auditspecs"].iter().any(|target| {
        damerau_levenshtein(&norm, &target.chars().collect::<Vec<_>>()) <= 1
    })
}

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawAuditSpecSection {
    policy: Option<String>,
    reject_conjunct_tautologies: Option<bool>,
    reject_definitional_lowering_tautology: Option<bool>,
    reject_identity_stubs: Option<bool>,
    reject_unused_param_defs: Option<bool>,
    reject_size_only_parsers: Option<bool>,
    #[serde(default)]
    forbid_decl_kinds: Vec<String>,
    #[serde(default)]
    forbid_namespaces: Vec<String>,
    #[serde(alias = "path_overrides")]
    path_rules: Option<RawAuditSpecPathRules>,
    kernel: Option<bool>,
    proved_runs: Option<bool>,
    trusted_manifest: Option<PathBuf>,
}

impl RawAuditSpecSection {
    fn into_policy_config(self) -> Result<AuditSpecPolicyConfig> {
        let mut cfg = match self.policy.as_deref() {
            Some(p) => AuditSpecPolicyConfig::try_from_preset(p)?,
            None => AuditSpecPolicyConfig::default(),
        };
        if let Some(v) = self.reject_conjunct_tautologies {
            cfg.reject_conjunct_tautologies = v;
        }
        if let Some(v) = self.reject_definitional_lowering_tautology {
            cfg.reject_definitional_lowering_tautology = v;
        }
        if let Some(v) = self.reject_identity_stubs {
            cfg.reject_identity_stubs = v;
        }
        if let Some(v) = self.reject_unused_param_defs {
            cfg.reject_unused_param_defs = v;
        }
        if let Some(v) = self.reject_size_only_parsers {
            cfg.reject_size_only_parsers = v;
        }
        if let Some(v) = self.kernel {
            cfg.kernel = v;
        }
        if let Some(v) = self.proved_runs {
            cfg.proved_runs = v;
            if v {
                cfg.kernel = true;
            }
        }
        if let Some(p) = self.trusted_manifest {
            cfg.trusted_manifest = Some(p);
        }
        for item in self.forbid_decl_kinds {
            let trimmed = item.trim();
            if !trimmed.is_empty() && !cfg.forbid_decl_kinds.iter().any(|x| x == trimmed) {
                cfg.forbid_decl_kinds.push(trimmed.to_string());
            }
        }
        for item in self.forbid_namespaces {
            let trimmed = item.trim();
            if !trimmed.is_empty() && !cfg.forbid_namespaces.iter().any(|x| x == trimmed) {
                cfg.forbid_namespaces.push(trimmed.to_string());
            }
        }
        let parsed_rules: Vec<AuditSpecPathRule> = match self.path_rules {
            None => Vec::new(),
            Some(RawAuditSpecPathRules::Map(map)) => map
                .into_iter()
                .map(|(glob_pattern, body)| AuditSpecPathRule {
                    glob_pattern,
                    forbid_decl_kinds: body.forbid_decl_kinds,
                    allow_decl_names: body.allow_decl_names,
                    forbid_namespaces: body.forbid_namespaces,
                })
                .collect(),
            Some(RawAuditSpecPathRules::List(list)) => list
                .into_iter()
                .map(|item| AuditSpecPathRule {
                    glob_pattern: item.glob_pattern,
                    forbid_decl_kinds: item.forbid_decl_kinds,
                    allow_decl_names: item.allow_decl_names,
                    forbid_namespaces: item.forbid_namespaces,
                })
                .collect(),
        };
        for pr in parsed_rules {
            anyhow::ensure!(
                !pr.glob_pattern.trim().is_empty(),
                "audit_spec.path_rules entry must have a non-empty glob_pattern"
            );
            cfg.merge_path_rule(pr);
        }
        Ok(cfg)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct AuditSpecPolicyConfig {
    pub policy: String,
    pub reject_conjunct_tautologies: bool,
    pub reject_definitional_lowering_tautology: bool,
    pub reject_identity_stubs: bool,
    pub reject_unused_param_defs: bool,
    pub reject_size_only_parsers: bool,
    #[serde(default)]
    pub forbid_decl_kinds: Vec<String>,
    #[serde(default)]
    pub forbid_namespaces: Vec<String>,
    #[serde(default)]
    pub path_rules: Vec<AuditSpecPathRule>,
    /// Kernel-backed mode (`--kernel` / `kernel = true`): also replay each file's compiled
    /// `.olean` through the in-kernel auditor and fail closed unless the `.olean` is fresh.
    #[serde(default)]
    pub kernel: bool,
    /// Executable reachability + `twins` anti-legacy lint + line-locked `TRUSTED.md` gate
    /// (`--proved-runs` / `proved_runs = true`, implies `kernel = true`).
    #[serde(default)]
    pub proved_runs: bool,
    /// Optional explicit path to `TRUSTED.md` for `--proved-runs`.
    #[serde(default)]
    pub trusted_manifest: Option<PathBuf>,
    #[serde(skip)]
    pub config_root: Option<PathBuf>,
}

fn lexically_normalize_path(path: &Path) -> PathBuf {
    use std::path::Component;
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    };
    let mut out = PathBuf::new();
    for comp in abs.components() {
        match comp {
            Component::Prefix(p) => out.push(p.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() && !out.has_root() {
                    out.push("..");
                }
            }
            Component::Normal(seg) => out.push(seg),
        }
    }
    out
}

fn resolve_canonical_or_lexical_path(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| {
        if let Some(parent) = path.parent() {
            if let Some(name) = path.file_name() {
                if let Ok(canon_parent) = fs::canonicalize(if parent.as_os_str().is_empty() {
                    Path::new(".")
                } else {
                    parent
                }) {
                    return canon_parent.join(name);
                }
            }
        }
        lexically_normalize_path(path)
    })
}

impl Default for AuditSpecPolicyConfig {
    fn default() -> Self {
        Self::from_preset("default")
    }
}

impl AuditSpecPolicyConfig {
    pub fn try_from_preset(preset: &str) -> Result<Self> {
        match preset.trim().to_ascii_lowercase().as_str() {
            "default" => Ok(Self {
                policy: "default".to_string(),
                reject_conjunct_tautologies: true,
                reject_definitional_lowering_tautology: true,
                reject_identity_stubs: true,
                reject_unused_param_defs: true,
                reject_size_only_parsers: true,
                forbid_decl_kinds: Vec::new(),
                forbid_namespaces: Vec::new(),
                path_rules: Vec::new(),
                kernel: false,
                proved_runs: false,
                trusted_manifest: None,
                config_root: None,
            }),
            "permissive" => Ok(Self {
                policy: "permissive".to_string(),
                reject_conjunct_tautologies: false,
                reject_definitional_lowering_tautology: false,
                reject_identity_stubs: false,
                reject_unused_param_defs: false,
                reject_size_only_parsers: false,
                forbid_decl_kinds: Vec::new(),
                forbid_namespaces: Vec::new(),
                path_rules: Vec::new(),
                kernel: false,
                proved_runs: false,
                trusted_manifest: None,
                config_root: None,
            }),
            "strict-proofs" | "strict_proofs" | "strict" => Ok(Self {
                policy: "strict-proofs".to_string(),
                reject_conjunct_tautologies: true,
                reject_definitional_lowering_tautology: true,
                reject_identity_stubs: true,
                reject_unused_param_defs: true,
                reject_size_only_parsers: true,
                forbid_decl_kinds: Vec::new(),
                forbid_namespaces: Vec::new(),
                path_rules: vec![AuditSpecPathRule {
                    glob_pattern: "lean/**/Proofs/**".to_string(),
                    forbid_decl_kinds: vec!["inductive".to_string()],
                    allow_decl_names: vec!["SymExpr".to_string()],
                    forbid_namespaces: vec![
                        "ConLeche".to_string(),
                        "TurboLean.Kernel.ConLeche".to_string(),
                        "TurboLean.ElabAudit".to_string(),
                        "LCNF".to_string(),
                        "LeanMLIR".to_string(),
                        "LNSym".to_string(),
                    ],
                }],
                kernel: false,
                proved_runs: false,
                trusted_manifest: None,
                config_root: None,
            }),
            other => anyhow::bail!(
                "Unknown audit-spec policy preset `{}` (expected `default`, `permissive`, or `strict-proofs`)",
                other
            ),
        }
    }

    pub fn from_preset(preset: &str) -> Self {
        Self::try_from_preset(preset).unwrap_or_else(|_| {
            Self::try_from_preset("default").expect("`default` preset is valid")
        })
    }

    fn merge_path_rule(&mut self, pr: AuditSpecPathRule) {
        if let Some(existing) = self
            .path_rules
            .iter_mut()
            .find(|r| r.glob_pattern == pr.glob_pattern)
        {
            for (dst, src) in [
                (&mut existing.forbid_decl_kinds, pr.forbid_decl_kinds),
                (&mut existing.allow_decl_names, pr.allow_decl_names),
                (&mut existing.forbid_namespaces, pr.forbid_namespaces),
            ] {
                for item in src {
                    if !dst.contains(&item) {
                        dst.push(item);
                    }
                }
            }
        } else {
            self.path_rules.push(pr);
        }
    }

    pub fn try_load_for_target(
        file: &Path,
        policy_override: Option<&str>,
        config_path_override: Option<&Path>,
        extra_forbid_namespaces: &[String],
        extra_forbid_decl_kinds: &[String],
    ) -> Result<Self> {
        Self::try_load_for_target_with_project_dir(
            file,
            None,
            policy_override,
            config_path_override,
            extra_forbid_namespaces,
            extra_forbid_decl_kinds,
        )
    }

    pub fn try_load_for_target_with_project_dir(
        file: &Path,
        project_dir_fallback: Option<&Path>,
        policy_override: Option<&str>,
        config_path_override: Option<&Path>,
        extra_forbid_namespaces: &[String],
        extra_forbid_decl_kinds: &[String],
    ) -> Result<Self> {
        let discover_project_root = |target: &Path| -> Option<PathBuf> {
            if target.as_os_str().is_empty() {
                return None;
            }
            let start_dir: PathBuf = if target.is_dir() {
                resolve_canonical_or_lexical_path(target)
            } else {
                resolve_canonical_or_lexical_path(target)
                    .parent()
                    .map(Path::to_path_buf)
                    .or_else(|| std::env::current_dir().ok())?
            };
            for anc in start_dir.ancestors() {
                for marker in [
                    "audit-spec.toml",
                    ".audit-spec.toml",
                    "turbo-lean.toml",
                    ".turbo-lean.toml",
                    "lakefile.lean",
                    "lakefile.toml",
                ] {
                    if anc.join(marker).is_file() {
                        return Some(anc.to_path_buf());
                    }
                }
            }
            None
        };

        let mut loaded: Option<Self> = None;
        if let Some(p) = config_path_override {
            let txt = fs::read_to_string(p).with_context(|| {
                format!("Failed to read audit-spec config file {}", p.display())
            })?;
            let is_dedicated = p
                .file_name()
                .and_then(|n| n.to_str())
                .is_none_or(|n| n != "turbo-lean.toml" && n != ".turbo-lean.toml");
            let mut cfg = Self::try_parse_config_str_mode(&txt, is_dedicated)
                .with_context(|| format!("Invalid audit-spec config in {}", p.display()))?
                .ok_or_else(|| {
                    anyhow::anyhow!(
                        "Config file {} contains no `[audit_spec]`/`[audit-spec]` table or JSON policy object",
                        p.display()
                    )
                })?;
            let cfg_dir = resolve_canonical_or_lexical_path(p)
                .parent()
                .map(Path::to_path_buf);
            let target_abs =
                (!file.as_os_str().is_empty()).then(|| resolve_canonical_or_lexical_path(file));
            cfg.config_root = match (&cfg_dir, &target_abs) {
                (Some(cd), Some(tf)) if tf.starts_with(cd) => Some(cd.clone()),
                _ => discover_project_root(file).or(cfg_dir),
            };
            loaded = Some(cfg);
        } else if let Ok(ev) = std::env::var("TURBO_LEAN_AUDIT_SPEC_CONFIG") {
            let trimmed = ev.trim();
            if !trimmed.is_empty() {
                if trimmed.starts_with('{') || trimmed.contains('\n') || trimmed.contains('=') {
                    let mut cfg = Self::try_parse_config_str_mode(trimmed, true)
                        .context("Invalid inline TURBO_LEAN_AUDIT_SPEC_CONFIG")?
                        .ok_or_else(|| {
                            anyhow::anyhow!(
                                "Inline TURBO_LEAN_AUDIT_SPEC_CONFIG contains no `[audit_spec]`/`[audit-spec]` configuration"
                            )
                        })?;
                    cfg.config_root = discover_project_root(file);
                    loaded = Some(cfg);
                } else {
                    let env_path = Path::new(trimmed);
                    let txt = fs::read_to_string(env_path).with_context(|| {
                        format!(
                            "Failed to read TURBO_LEAN_AUDIT_SPEC_CONFIG path {}",
                            env_path.display()
                        )
                    })?;
                    let is_dedicated = env_path
                        .file_name()
                        .and_then(|n| n.to_str())
                        .is_none_or(|n| n != "turbo-lean.toml" && n != ".turbo-lean.toml");
                    let mut cfg = Self::try_parse_config_str_mode(&txt, is_dedicated)
                        .with_context(|| {
                            format!(
                                "Invalid audit-spec config in TURBO_LEAN_AUDIT_SPEC_CONFIG ({})",
                                env_path.display()
                            )
                        })?
                        .ok_or_else(|| {
                            anyhow::anyhow!(
                                "Config file {} from TURBO_LEAN_AUDIT_SPEC_CONFIG contains no `[audit_spec]`/`[audit-spec]` configuration",
                                env_path.display()
                            )
                        })?;
                    let cfg_dir = resolve_canonical_or_lexical_path(env_path)
                        .parent()
                        .map(Path::to_path_buf);
                    let target_abs = (!file.as_os_str().is_empty())
                        .then(|| resolve_canonical_or_lexical_path(file));
                    cfg.config_root = match (&cfg_dir, &target_abs) {
                        (Some(cd), Some(tf)) if tf.starts_with(cd) => Some(cd.clone()),
                        _ => discover_project_root(file).or(cfg_dir),
                    };
                    loaded = Some(cfg);
                }
            }
        }
        let search_ancestors_for_config = |canon: &Path| -> Result<Option<Self>> {
            for anc in canon.ancestors() {
                for (rel, allow_top_level) in [
                    ("audit-spec.toml", true),
                    (".audit-spec.toml", true),
                    ("turbo-lean.toml", false),
                    (".turbo-lean.toml", false),
                ] {
                    let cand = anc.join(rel);
                    if cand.is_file() {
                        let txt = fs::read_to_string(&cand).with_context(|| {
                            format!("Failed to read project config {}", cand.display())
                        })?;
                        if let Some(mut cfg) =
                            Self::try_parse_config_str_mode(&txt, allow_top_level)
                                .with_context(|| format!("Invalid config in {}", cand.display()))?
                        {
                            cfg.config_root = Some(anc.to_path_buf());
                            return Ok(Some(cfg));
                        }
                    }
                }
            }
            Ok(None)
        };
        if loaded.is_none() && !file.as_os_str().is_empty() {
            let start_dir: Option<PathBuf> = if file.is_dir() {
                Some(resolve_canonical_or_lexical_path(file))
            } else {
                let norm = resolve_canonical_or_lexical_path(file);
                norm.parent()
                    .filter(|p| p.exists())
                    .map(Path::to_path_buf)
                    .or_else(|| {
                        file.exists()
                            .then(|| std::env::current_dir().ok())
                            .flatten()
                    })
            };
            if let Some(canon) = start_dir {
                loaded = search_ancestors_for_config(&canon)?;
            }
        }
        if loaded.is_none() {
            if let Some(pd) = project_dir_fallback.filter(|p| !p.as_os_str().is_empty()) {
                let canon_pd = if pd.is_dir() {
                    resolve_canonical_or_lexical_path(pd)
                } else {
                    resolve_canonical_or_lexical_path(pd)
                        .parent()
                        .map(Path::to_path_buf)
                        .unwrap_or_else(|| resolve_canonical_or_lexical_path(pd))
                };
                if canon_pd.exists() {
                    loaded = search_ancestors_for_config(&canon_pd)?;
                }
            }
        }
        let mut cfg = loaded.unwrap_or_default();
        if cfg.config_root.is_none() {
            cfg.config_root = discover_project_root(file).or_else(|| {
                project_dir_fallback
                    .filter(|p| !p.as_os_str().is_empty())
                    .and_then(discover_project_root)
            });
        }
        if let Some(pol) = policy_override {
            let preset = Self::try_from_preset(pol)?;
            cfg.policy = preset.policy;
            cfg.reject_conjunct_tautologies = preset.reject_conjunct_tautologies;
            cfg.reject_definitional_lowering_tautology =
                preset.reject_definitional_lowering_tautology;
            cfg.reject_identity_stubs = preset.reject_identity_stubs;
            cfg.reject_unused_param_defs = preset.reject_unused_param_defs;
            cfg.reject_size_only_parsers = preset.reject_size_only_parsers;
            for pr in preset.path_rules {
                cfg.merge_path_rule(pr);
            }
        }
        for (dst, extras) in [
            (&mut cfg.forbid_namespaces, extra_forbid_namespaces),
            (&mut cfg.forbid_decl_kinds, extra_forbid_decl_kinds),
        ] {
            for item in extras.iter().map(|s| s.trim()).filter(|s| !s.is_empty()) {
                if !dst.iter().any(|x| x == item) {
                    dst.push(item.to_string());
                }
            }
        }
        Ok(cfg)
    }

    pub fn load_for_target(
        file: &Path,
        policy_override: Option<&str>,
        config_path_override: Option<&Path>,
        extra_forbid_namespaces: &[String],
        extra_forbid_decl_kinds: &[String],
    ) -> Self {
        Self::try_load_for_target(
            file,
            policy_override,
            config_path_override,
            extra_forbid_namespaces,
            extra_forbid_decl_kinds,
        )
        .unwrap_or_else(|err| {
            panic!("audit-spec policy config failed closed (never silently default): {err:#}")
        })
    }

    pub fn try_parse_config_str(text: &str) -> Result<Option<Self>> {
        Self::try_parse_config_str_mode(text, false)
    }

    pub fn try_parse_config_str_mode(
        text: &str,
        allow_top_level_toml: bool,
    ) -> Result<Option<Self>> {
        let trimmed = text.trim();
        if trimmed.is_empty() {
            if allow_top_level_toml {
                anyhow::bail!(
                    "dedicated audit-spec config is empty; expected an `[audit_spec]`/`[audit-spec]` table or a top-level policy object"
                );
            }
            return Ok(None);
        }
        if trimmed.starts_with('{') {
            let val: serde_json::Value =
                serde_json::from_str(trimmed).context("Malformed JSON audit-spec config")?;
            let obj = val
                .as_object()
                .ok_or_else(|| anyhow::anyhow!("Audit-spec JSON config must be a JSON object"))?;
            let has_underscore = obj.contains_key("audit_spec");
            let has_hyphen = obj.contains_key("audit-spec");
            anyhow::ensure!(
                !(has_underscore && has_hyphen),
                "Config cannot specify both `audit_spec` and `audit-spec`"
            );
            if has_underscore || has_hyphen {
                for key in obj.keys() {
                    anyhow::ensure!(
                        key == "audit_spec" || key == "audit-spec",
                        "JSON audit-spec config must not contain top-level entries other than the `audit_spec`/`audit-spec` object, found `{key}`"
                    );
                }
            }
            let target_val = if has_underscore {
                obj["audit_spec"].clone()
            } else if has_hyphen {
                obj["audit-spec"].clone()
            } else {
                val
            };
            let raw: RawAuditSpecSection = serde_json::from_value(target_val)
                .context("Invalid schema in JSON audit-spec config")?;
            return raw.into_policy_config().map(Some);
        }
        let doc: toml::Table =
            toml::from_str(trimmed).context("Malformed TOML in project/audit-spec config")?;
        for key in doc.keys() {
            if key == "audit_spec" || key == "audit-spec" {
                continue;
            }
            anyhow::ensure!(
                !is_audit_spec_section_near_miss(key),
                "near-miss `[audit_spec]` table `{key}` in TOML config; did you mean `[audit_spec]` or `[audit-spec]`? Refusing to silently ignore it"
            );
        }
        let has_underscore = doc.contains_key("audit_spec");
        let has_hyphen = doc.contains_key("audit-spec");
        anyhow::ensure!(
            !(has_underscore && has_hyphen),
            "TOML config cannot specify both `[audit_spec]` and `[audit-spec]`"
        );
        if (has_underscore || has_hyphen) && allow_top_level_toml {
            for key in doc.keys() {
                anyhow::ensure!(
                    key == "audit_spec" || key == "audit-spec",
                    "dedicated audit-spec config must not contain top-level entries other than the `[audit_spec]`/`[audit-spec]` table, found `{key}`"
                );
            }
        }
        let Some(sec_val) = doc
            .get("audit_spec")
            .or_else(|| doc.get("audit-spec"))
            .cloned()
            .or_else(|| allow_top_level_toml.then_some(toml::Value::Table(doc)))
        else {
            return Ok(None);
        };
        let raw: RawAuditSpecSection = sec_val
            .try_into()
            .context("Invalid schema in `[audit_spec]` TOML section")?;
        raw.into_policy_config().map(Some)
    }

    pub fn parse_config_str(text: &str) -> Option<Self> {
        match Self::try_parse_config_str(text) {
            Ok(cfg) => cfg,
            Err(err) => panic!(
                "audit-spec config failed closed (unknown keys are never silently ignored): {err:#}"
            ),
        }
    }

    pub fn effective_forbidden_for_path(
        &self,
        file: &Path,
    ) -> (Vec<String>, Vec<String>, Vec<String>) {
        let mut kinds = self.forbid_decl_kinds.clone();
        let mut allow_names = Vec::new();
        let mut namespaces = self.forbid_namespaces.clone();
        let raw_norm = file.to_string_lossy().replace('\\', "/");
        let resolved_abs =
            (!file.as_os_str().is_empty()).then(|| resolve_canonical_or_lexical_path(file));
        let mut candidate_paths: Vec<String> = Vec::with_capacity(3);
        if let (Some(root), Some(abs)) = (&self.config_root, &resolved_abs) {
            if let Ok(rel) = abs.strip_prefix(root) {
                candidate_paths.push(rel.to_string_lossy().replace('\\', "/"));
            }
        }
        if let Some(abs) = &resolved_abs {
            let abs_str = abs.to_string_lossy().replace('\\', "/");
            if !candidate_paths.contains(&abs_str) {
                candidate_paths.push(abs_str);
            }
        }
        if self.config_root.is_none() && !candidate_paths.contains(&raw_norm) {
            candidate_paths.push(raw_norm);
        }
        for rule in &self.path_rules {
            let pat_trimmed = rule.glob_pattern.trim();
            let rule_matches = if pat_trimmed.starts_with('/') {
                resolved_abs
                    .as_ref()
                    .map(|p| p.to_string_lossy().replace('\\', "/"))
                    .or_else(|| candidate_paths.first().cloned())
                    .is_some_and(|abs_s| path_matches_audit_glob(&abs_s, &rule.glob_pattern))
            } else if let (Some(root), Some(abs)) = (&self.config_root, &resolved_abs) {
                if let Ok(rel) = abs.strip_prefix(root) {
                    let rel_str = rel.to_string_lossy().replace('\\', "/");
                    path_matches_audit_glob(&rel_str, &rule.glob_pattern)
                } else {
                    let abs_str = abs.to_string_lossy().replace('\\', "/");
                    path_matches_audit_glob(&abs_str, &rule.glob_pattern)
                }
            } else {
                candidate_paths
                    .iter()
                    .any(|cand| path_matches_audit_glob(cand, &rule.glob_pattern))
            };
            if rule_matches {
                for k in &rule.forbid_decl_kinds {
                    if !kinds.iter().any(|x| x == k) {
                        kinds.push(k.clone());
                    }
                }
                for a in &rule.allow_decl_names {
                    if !allow_names.iter().any(|x| x == a) {
                        allow_names.push(a.clone());
                    }
                }
                for ns in &rule.forbid_namespaces {
                    if !namespaces.iter().any(|x| x == ns) {
                        namespaces.push(ns.clone());
                    }
                }
            }
        }
        (kinds, allow_names, namespaces)
    }
}

fn segment_glob_match(pat: &str, seg: &str) -> bool {
    let s: Vec<char> = seg.chars().collect();
    let p: Vec<char> = pat.chars().collect();
    let (mut si, mut pi) = (0usize, 0usize);
    let (mut star_pi, mut star_si) = (None::<usize>, 0usize);
    while si < s.len() {
        if pi < p.len() && (p[pi] == '?' || p[pi] == s[si]) {
            si += 1;
            pi += 1;
        } else if pi < p.len() && p[pi] == '*' {
            star_pi = Some(pi);
            pi += 1;
            star_si = si;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_si += 1;
            si = star_si;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}

fn match_audit_glob_segments(pat_segs: &[&str], path_segs: &[&str]) -> bool {
    if pat_segs.is_empty() {
        return path_segs.is_empty();
    }
    if pat_segs[0] == "**" {
        return match_audit_glob_segments(&pat_segs[1..], path_segs)
            || (!path_segs.is_empty() && match_audit_glob_segments(pat_segs, &path_segs[1..]));
    }
    if let Some(core) = pat_segs[0]
        .strip_prefix("**")
        .and_then(|s| s.strip_suffix("**"))
        .filter(|s| !s.is_empty())
    {
        return path_segs.iter().enumerate().any(|(idx, seg)| {
            *seg == core
                && (pat_segs.len() == 1
                    || match_audit_glob_segments(&pat_segs[1..], &path_segs[idx + 1..]))
        });
    }
    if path_segs.is_empty() {
        return false;
    }
    segment_glob_match(pat_segs[0], path_segs[0])
        && match_audit_glob_segments(&pat_segs[1..], &path_segs[1..])
}

pub(super) fn path_matches_audit_glob(path_str: &str, glob_pat: &str) -> bool {
    let pat_raw = glob_pat.trim().replace('\\', "/");
    let pat = pat_raw.trim_start_matches("./");
    if pat.is_empty() || pat == "**" {
        return true;
    }
    let path_norm = path_str.replace('\\', "/");
    let path_trimmed = path_norm.trim_start_matches("./");
    let path_segs: Vec<&str> = path_trimmed
        .split('/')
        .filter(|s| !s.is_empty() && *s != ".")
        .collect();
    if pat == "*" {
        return path_segs.len() <= 1;
    }
    let pat_segs: Vec<&str> = pat
        .split('/')
        .filter(|s| !s.is_empty() && *s != ".")
        .collect();
    if pat_segs.is_empty() || pat_segs.iter().all(|s| *s == "**") {
        return true;
    }
    if pat.starts_with('/') {
        return match_audit_glob_segments(&pat_segs, &path_segs);
    }
    // Relative globs match at the relative path root or anchored at a suffix boundary when `path_str`
    // is an absolute filesystem path (e.g. `/abs/repo/lean/Pkg/Proofs/Foo.lean` vs `lean/**/Proofs/**`).
    if match_audit_glob_segments(&pat_segs, &path_segs) {
        return true;
    }
    if path_trimmed.starts_with('/') {
        for start in 1..path_segs.len() {
            if match_audit_glob_segments(&pat_segs, &path_segs[start..]) {
                return true;
            }
        }
    }
    false
}

pub(super) fn is_single_conjunct_trivial(c: &str) -> bool {
    let ct = strip_balanced_outer_parens(c);
    if matches!(ct, "True" | "true" | "true = true" | "false = false") {
        return true;
    }
    if let Some((l, r, op)) = split_top_level_rel(ct) {
        let lt = strip_balanced_outer_parens(&l);
        let rt = strip_balanced_outer_parens(&r);
        if lt == rt {
            return true;
        }
        if op == "=" {
            for ok_pfx in [".ok", "Except.ok", "Option.some", "some"] {
                if let (Some(li), Some(ri)) = (lt.strip_prefix(ok_pfx), rt.strip_prefix(ok_pfx)) {
                    if strip_balanced_outer_parens(li) == strip_balanced_outer_parens(ri) {
                        return true;
                    }
                }
            }
        }
    }
    let no_sp = ct.replace(' ', "");
    matches!(no_sp.as_str(), "0≤" | "0<=")
        || ct.starts_with("0 ≤ ")
        || ct.starts_with("0 <= ")
        || is_trivial_existential_mask(ct)
}

pub(super) fn substitute_equational_hypotheses(
    conclusion: &str,
    hyp_strings: &[String],
    local_defs: &[LocalDefUnfolding],
) -> String {
    let mut cur = conclusion.to_string();
    let mut subs: Vec<(String, String)> = Vec::new();
    for h in hyp_strings {
        for conj in split_top_level_conjuncts(h) {
            if let Some((lhs, rhs, is_ne)) = split_top_level_eq(&conj) {
                if is_ne {
                    continue;
                }
                let l = strip_balanced_outer_parens(&lhs);
                let r = strip_balanced_outer_parens(&rhs);
                // Case 1: `.ok expr = .ok var` or `.ok var = .ok expr`
                for pfx in [".ok", "Except.ok", "Option.some", "some"] {
                    if let (Some(l_in), Some(r_in)) = (l.strip_prefix(pfx), r.strip_prefix(pfx)) {
                        let li = strip_balanced_outer_parens(l_in.trim());
                        let ri = strip_balanced_outer_parens(r_in.trim());
                        if ri.chars().all(is_ident_continue) && !ri.is_empty() && li != ri {
                            subs.push((ri.to_string(), li.to_string()));
                        } else if li.chars().all(is_ident_continue) && !li.is_empty() && li != ri {
                            subs.push((li.to_string(), ri.to_string()));
                        }
                    }
                }
                // Case 2: direct variable equality `var = expr` or `expr = var`
                if l.chars().all(is_ident_continue)
                    && !l.is_empty()
                    && !matches!(l, "true" | "false" | "True" | "False")
                    && l != r
                {
                    subs.push((l.to_string(), r.to_string()));
                } else if r.chars().all(is_ident_continue)
                    && !r.is_empty()
                    && !matches!(r, "true" | "false" | "True" | "False")
                    && l != r
                {
                    subs.push((r.to_string(), l.to_string()));
                }
            }
        }
    }
    if subs.is_empty() {
        return cur;
    }
    for _pass in 0..4 {
        let prev = cur.clone();
        for (var, expr) in &subs {
            let wrapped = if expr.contains(char::is_whitespace) {
                format!("({})", expr)
            } else {
                expr.clone()
            };
            cur = replace_ident_boundary(&cur, var, &wrapped);
        }
        cur = unfold_expr_one_level(&cur, local_defs);
        if cur == prev {
            break;
        }
    }
    cur
}

/// Recognize the conservative application/equality shape `f ... x ... = f ... y ...`.
/// Only universally bound, same-type, unconstrained variables may differ, and
/// every differing position must be absent from the resolved local definition.
/// This is a source-shape check, not a kernel proof or a token-occurrence waiver.
pub(super) fn relational_ignored_parameters(
    decl: &ExtractedDecl,
    conjunct: &str,
    local_defs: &[LocalDefUnfolding],
) -> Option<(String, Vec<usize>)> {
    let (lhs, rhs, false) = split_top_level_eq(strip_balanced_outer_parens(conjunct))? else {
        return None;
    };
    let lhs = split_lean_app_args(strip_balanced_outer_parens(&lhs));
    let rhs = split_lean_app_args(strip_balanced_outer_parens(&rhs));
    let head = lhs.first()?;
    if lhs.len() != rhs.len()
        || rhs.first()? != head
        || lhs == rhs
        || decl.binders.iter().any(|(names, _)| names.contains(head))
    {
        return None;
    }
    let mut candidates = local_defs
        .iter()
        .filter(|(name, _, _, _)| name == head || name.rsplit('.').next() == Some(head.as_str()));
    let (name, params, body, dependencies) = candidates.next()?;
    if candidates.next().is_some() || lhs.len() != params.len() + 1 {
        return None;
    }
    let binder_type = |arg: &str| {
        let mut matches = decl
            .binders
            .iter()
            .filter(|(names, _)| names.iter().any(|n| n == arg));
        let (_, ty) = matches.next()?;
        (matches.next().is_none() && is_known_binder_value_type(ty)).then_some(ty)
    };
    let segments = split_top_level_implications(&decl.prop_str);
    let constraints: Vec<&str> = decl
        .binders
        .iter()
        .filter(|(_, ty)| !is_known_binder_value_type(ty))
        .map(|(_, ty)| ty.as_str())
        .chain(
            segments
                .iter()
                .take(segments.len().saturating_sub(1))
                .map(String::as_str),
        )
        .collect();
    let mut varied = Vec::new();
    for (i, ((a, b), param)) in lhs[1..].iter().zip(&rhs[1..]).zip(params).enumerate() {
        if a == b {
            continue;
        }
        if binder_type(a)? != binder_type(b)?
            || replace_ident_boundary(body, param, "__USED__") != *body
            || replace_ident_boundary(dependencies, param, "__USED__") != *dependencies
            || constraints.iter().any(|h| {
                [a, b]
                    .iter()
                    .any(|v| replace_ident_boundary(h, v, "__BOUND__") != *h)
            })
        {
            return None;
        }
        varied.push(i);
    }
    (!varied.is_empty()).then(|| (name.clone(), varied))
}

pub(super) fn audit_referenced_local_defs_for_stubs(
    decl: &ExtractedDecl,
    unfolded_binder_types: &[(Vec<String>, String)],
    hyp_strings: &[String],
    unfolded_conclusion: &str,
    local_defs: &[LocalDefUnfolding],
    open_namespaces: &[String],
    policy: &AuditSpecPolicyConfig,
) -> Vec<String> {
    if !policy.reject_identity_stubs
        && !policy.reject_unused_param_defs
        && !policy.reject_size_only_parsers
    {
        return Vec::new();
    }
    let mut full_stmt = decl.prop_str.clone();
    for (_, ty) in &decl.binders {
        full_stmt.push(' ');
        full_stmt.push_str(ty);
    }
    for (_, ty) in unfolded_binder_types {
        full_stmt.push(' ');
        full_stmt.push_str(ty);
    }
    for h in hyp_strings {
        full_stmt.push(' ');
        full_stmt.push_str(h);
    }
    full_stmt.push(' ');
    full_stmt.push_str(unfolded_conclusion);

    // Collect transitively referenced local defs (up to 4 hops).
    // Match full qualified `def_name` everywhere, and only match unqualified `short` when
    // `short == def_name` (top-level), `def_ns` is brought into scope via `open`, or the
    // referencing declaration/helper's namespace shares a non-empty namespace prefix with
    // `def_name` (preventing a 1-letter helper `Foo.Bar.v` in an unrelated unopened sibling
    // directory from colliding with every binder `v` in `Root.Spec`, while resolving both
    // `open`-imported helpers and cross-namespace helper-internal calls).
    let decl_ns = decl.name.rsplit_once('.').map(|(ns, _)| ns).unwrap_or("");
    let ns_shares_prefix = |lhs: &str, rhs: &str| {
        lhs == rhs
            || lhs.starts_with(&format!("{rhs}."))
            || (!lhs.is_empty() && rhs.starts_with(&format!("{lhs}.")))
    };
    let mut visited = std::collections::HashSet::new();
    let mut frontier: Vec<(String, String)> = vec![(decl_ns.to_string(), full_stmt)];
    let mut referenced = Vec::new();
    for _hop in 0..4 {
        let mut next_frontier = Vec::new();
        for (def_name, params, body, dependencies) in local_defs {
            if visited.contains(def_name.as_str()) {
                continue;
            }
            let (def_ns, short) = def_name.rsplit_once('.').unwrap_or(("", def_name.as_str()));
            let opened_match = open_namespaces
                .iter()
                .any(|open_ns| ns_shares_prefix(open_ns, def_ns));
            let is_ref = frontier.iter().any(|(caller_ns, txt)| {
                let allow_short_match =
                    def_ns.is_empty() || opened_match || ns_shares_prefix(caller_ns, def_ns);
                replace_ident_boundary(txt, def_name, "__REF__") != *txt
                    || (allow_short_match && replace_ident_boundary(txt, short, "__REF__") != *txt)
            });
            if is_ref {
                visited.insert(def_name.clone());
                referenced.push((
                    def_name.as_str(),
                    params.as_slice(),
                    body.as_str(),
                    dependencies.as_str(),
                ));
                let mut combined_body = body.clone();
                if !dependencies.is_empty() {
                    combined_body.push(' ');
                    combined_body.push_str(dependencies);
                }
                next_frontier.push((def_ns.to_string(), combined_body));
            }
        }
        if next_frontier.is_empty() {
            break;
        }
        frontier = next_frontier;
    }

    let mut stub_findings = Vec::new();
    for (def_name, params, body, dependencies) in referenced {
        let short = def_name.rsplit('.').next().unwrap_or(def_name);
        let b_trim = strip_balanced_outer_parens(body);

        // 1. Identity stub: `def f (x : T) : T := x`
        if policy.reject_identity_stubs && params.len() == 1 {
            let p0 = params[0].trim();
            if !p0.is_empty() && b_trim == p0 && short != "id" {
                stub_findings.push(format!(
                    "{}: local def `{}` is an identity stub (`{} := {}`)",
                    decl.name, def_name, p0, b_trim
                ));
            }
        }

        // 2. Unused parameter in a referenced function/predicate:
        //    reject both underscore-prefixed parameters (`_code`) AND non-underscore parameters
        //    that never occur in `body`, UNLESS the theorem is a 2-call relational hyperproperty
        //    (`f ... v1 ... = f ... v2 ...`) where `f` is invoked on two distinct universally
        //    quantified binder variables `v1 != v2` specifically at that parameter index `p_idx`.
        if policy.reject_unused_param_defs && !params.is_empty() {
            let conclusions = split_top_level_implications(&decl.prop_str);
            let relations: Vec<_> =
                split_top_level_conjuncts(conclusions.last().map(String::as_str).unwrap_or(""))
                    .iter()
                    .filter_map(|c| relational_ignored_parameters(decl, c, local_defs))
                    .collect();
            for (p_idx, p) in params.iter().enumerate() {
                let pt = p.trim();
                let is_unused = !pt.is_empty()
                    && replace_ident_boundary(b_trim, pt, "__USED__") == b_trim
                    && replace_ident_boundary(dependencies, pt, "__USED__") == dependencies;
                if !is_unused
                    || relations
                        .iter()
                        .any(|(name, positions)| name == def_name && positions.contains(&p_idx))
                {
                    continue;
                }
                if pt.starts_with('_') {
                    stub_findings.push(format!(
                        "{}: local def `{}` ignores parameter `{}`",
                        decl.name, def_name, pt
                    ));
                } else {
                    stub_findings.push(format!(
                        "{}: local def `{}` never references parameter `{}` in its body",
                        decl.name, def_name, pt
                    ));
                }
            }
        }

        // 3. Size-only parser / empty-payload stub: e.g. `parseOleanShard` checking only `.size` and returning `decls := []`
        if policy.reject_size_only_parsers && params.len() == 1 {
            let p0 = params[0].trim();
            let checks_size = b_trim.contains(&format!("{}.size", p0));
            let uses_elements = b_trim.contains(&format!("{}.get", p0))
                || b_trim.contains(&format!("{}.data", p0))
                || b_trim.contains(&format!("{}.extract", p0))
                || b_trim.contains(&format!("{}.foldl", p0))
                || b_trim.contains(&format!("{}[", p0));
            let has_empty_list_field = b_trim.contains(":= []") || b_trim.contains(":=[]");
            if checks_size && !uses_elements && has_empty_list_field {
                stub_findings.push(format!(
                    "{}: local def `{}` is a size-only stub returning an empty collection without reading `{}` contents",
                    decl.name, def_name, p0
                ));
            }
        }
    }
    stub_findings
}

fn skip_balanced_attr_brackets(src: &str, start: usize, line_no: &mut usize) -> usize {
    let bytes = src.as_bytes();
    if bytes.get(start..start + 2) != Some(b"@[") {
        return start;
    }
    let mut i = start + 2;
    let mut depth = 1usize;
    while i < src.len() && depth > 0 {
        if let Some(span) = skip_lean_lexeme(src, i) {
            *line_no += src[i..span.end].bytes().filter(|&b| b == b'\n').count();
            i = span.end;
            continue;
        }
        let ch = src[i..].chars().next().unwrap();
        match ch {
            '[' => depth += 1,
            ']' => depth -= 1,
            '\n' => *line_no += 1,
            _ => {}
        }
        i += ch.len_utf8();
    }
    i
}

pub(super) fn audit_forbidden_scope_declarations(
    clean_src: &str,
    forbid_kinds: &[String],
    allow_decl_names: &[String],
    forbid_namespaces: &[String],
) -> Vec<String> {
    if forbid_kinds.is_empty() && forbid_namespaces.is_empty() {
        return Vec::new();
    }
    let src = strip_audit_comments(clean_src);
    let bytes = src.as_bytes();
    let mut violations = Vec::new();
    let mut scope_stack: Vec<crate::splitter::ScopeFrame> = Vec::new();
    let mut line_start = 0usize;
    let mut line_no = 1usize;
    let skip_ws_inline = |mut pos: usize| -> usize {
        while pos < bytes.len() && matches!(bytes[pos], b' ' | b'\t' | b'\r') {
            pos += 1;
        }
        pos
    };
    let skip_ws_multiline = |mut pos: usize, ln: &mut usize| -> usize {
        while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
            if bytes[pos] == b'\n' {
                *ln += 1;
            }
            pos += 1;
        }
        pos
    };
    let read_word_or_guillemet = |pos: usize| -> Option<(String, usize)> {
        if pos >= src.len() {
            return None;
        }
        if src[pos..].starts_with('«') {
            if let Some(span) = skip_lean_lexeme(&src, pos) {
                return Some((src[pos..span.end].to_string(), span.end));
            }
        }
        let first = src[pos..].chars().next()?;
        if !is_ident_start(first) {
            return None;
        }
        let mut end = pos + first.len_utf8();
        while end < src.len() {
            let c = src[end..].chars().next().unwrap();
            if is_ident_continue(c) {
                end += c.len_utf8();
            } else {
                break;
            }
        }
        Some((src[pos..end].to_string(), end))
    };
    let advance_to_next_line = |mut pos: usize, ln: &mut usize| -> usize {
        while pos < src.len() {
            if let Some(span) = skip_lean_lexeme(&src, pos) {
                if span.is_comment || span.is_literal {
                    *ln += src[pos..span.end].bytes().filter(|&b| b == b'\n').count();
                    pos = span.end;
                    continue;
                }
            }
            if bytes[pos] == b'\n' {
                *ln += 1;
                return pos + 1;
            }
            pos += src[pos..].chars().next().unwrap().len_utf8();
        }
        src.len()
    };

    while line_start < src.len() {
        let mut pos = skip_ws_inline(line_start);
        if pos >= src.len() {
            break;
        }
        if bytes[pos] == b'\n' {
            line_no += 1;
            line_start = pos + 1;
            continue;
        }
        if let Some(span) = skip_lean_lexeme(&src, pos) {
            if span.is_comment || span.is_literal {
                line_start = advance_to_next_line(pos, &mut line_no);
                continue;
            }
        }

        let mut cur_ln = line_no;
        pos = consume_audit_decl_modifiers_and_attrs(&src, pos, &mut cur_ln);

        let decl_ln = cur_ln;
        if let Some((kw, after_kw)) = read_word_or_guillemet(pos) {
            let boundary_ok = after_kw >= src.len()
                || src[after_kw..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_whitespace());
            if kw == "namespace" && boundary_ok {
                let ns_pos = skip_ws_inline(after_kw);
                let line_end = src[ns_pos..]
                    .find('\n')
                    .map(|off| ns_pos + off)
                    .unwrap_or(src.len());
                let ns = src[ns_pos..line_end]
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .trim();
                if !ns.is_empty() {
                    push_audit_scope_namespace(&mut scope_stack, ns);
                    let current_ns = current_audit_namespace(&scope_stack);
                    let canon_ns = crate::splitter::canonicalize_lean_name(ns);
                    for fns in forbid_namespaces {
                        let canon_forb = crate::splitter::canonicalize_lean_name(fns);
                        if current_ns == canon_forb
                            || canon_ns == canon_forb
                            || current_ns.starts_with(&format!("{}.", canon_forb))
                        {
                            violations.push(format!(
                                "L{}: forbidden namespace `{}` opened in restricted scope",
                                decl_ln, current_ns
                            ));
                            break;
                        }
                    }
                }
                line_no = cur_ln;
                line_start = advance_to_next_line(after_kw, &mut line_no);
                continue;
            }
            if kw == "section" && (after_kw >= src.len() || bytes[after_kw] == b'\n' || boundary_ok)
            {
                let sec_pos = skip_ws_inline(after_kw);
                let line_end = src[sec_pos..]
                    .find('\n')
                    .map(|off| sec_pos + off)
                    .unwrap_or(src.len());
                let sec_name = src[sec_pos..line_end]
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .trim();
                push_audit_scope_section(&mut scope_stack, sec_name);
                line_no = cur_ln;
                line_start = advance_to_next_line(after_kw, &mut line_no);
                continue;
            }
            if kw == "mutual" && (after_kw >= src.len() || bytes[after_kw] == b'\n' || boundary_ok)
            {
                scope_stack.push(crate::splitter::ScopeFrame {
                    kind: crate::splitter::ScopeKind::Mutual,
                    name: String::new(),
                    open_span_idx: 0,
                });
                line_no = cur_ln;
                line_start = advance_to_next_line(after_kw, &mut line_no);
                continue;
            }
            if kw == "end" && (after_kw >= src.len() || bytes[after_kw] == b'\n' || boundary_ok) {
                let end_pos = skip_ws_inline(after_kw);
                let line_end = src[end_pos..]
                    .find('\n')
                    .map(|off| end_pos + off)
                    .unwrap_or(src.len());
                let end_ns = src[end_pos..line_end]
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .trim();
                pop_audit_scope_end(&mut scope_stack, end_ns);
                line_no = cur_ln;
                line_start = advance_to_next_line(after_kw, &mut line_no);
                continue;
            }
            if boundary_ok {
                for fk in forbid_kinds {
                    let fk_trim = fk.trim();
                    if !fk_trim.is_empty() && kw == fk_trim {
                        let name_pos = skip_ws_multiline(after_kw, &mut cur_ln);
                        let line_end = src[name_pos..]
                            .find('\n')
                            .map(|off| name_pos + off)
                            .unwrap_or(src.len());
                        let decl_name =
                            if let Some((dn, mut dend)) = read_word_or_guillemet(name_pos) {
                                let mut full = dn;
                                while dend < line_end && bytes[dend] == b'.' {
                                    if let Some((seg, next_d)) = read_word_or_guillemet(dend + 1) {
                                        full.push('.');
                                        full.push_str(&seg);
                                        dend = next_d;
                                    } else {
                                        break;
                                    }
                                }
                                full
                            } else {
                                src[name_pos..line_end]
                                    .split(|c: char| {
                                        c.is_whitespace() || matches!(c, '(' | '{' | '[' | ':')
                                    })
                                    .next()
                                    .filter(|s| !s.is_empty())
                                    .unwrap_or("<anon>")
                                    .to_string()
                            };
                        let canon_decl = crate::splitter::canonical_lean_name_component(&decl_name);
                        let allowed = allow_decl_names.iter().any(|a| {
                            a == &decl_name
                                || crate::splitter::canonical_lean_name_component(a) == canon_decl
                        });
                        if !allowed {
                            violations.push(format!(
                                "L{}: forbidden `{}` declaration `{}` in restricted scope",
                                decl_ln, fk_trim, decl_name
                            ));
                        }
                    }
                }
            }
        }
        line_no = cur_ln;
        line_start = advance_to_next_line(pos, &mut line_no);
    }
    violations
}

/// Build specialized copies of `decl` that alias compatible value binders (`y := x`) or pin scalar
/// binders to concrete boundary constants (`0`, `1`), allowing `eval_extracted_decl_in_memory` to
/// find concrete satisfying assignments on measure-zero diagonal/relational preconditions (such as
/// injectivity `f x = f y → x = y`) without falsely flagging them as `vacuous_precondition`.
fn probe_diagonal_and_boundary_precondition_satisfiability(
    decl: &ExtractedDecl,
) -> Option<(u64, u64, String)> {
    let mut typed_params: Vec<(String, String)> = Vec::new();
    for (names, ty) in &decl.binders {
        if is_known_binder_value_type(ty) {
            let norm_ty = ty.trim().to_string();
            for n in names {
                typed_params.push((n.clone(), norm_ty.clone()));
            }
        }
    }
    if typed_params.is_empty() {
        return None;
    }

    let make_substituted_decl = |substs: &[(&str, &str)]| -> ExtractedDecl {
        let apply_all = |s: &str| -> String {
            let mut cur = s.to_string();
            for (from, to) in substs {
                cur = replace_ident_boundary(&cur, from, to);
            }
            cur
        };
        let mut new_binders: Vec<(Vec<String>, String)> = decl
            .binders
            .iter()
            .map(|(names, ty)| {
                if is_known_binder_value_type(ty) {
                    (names.clone(), ty.clone())
                } else {
                    (names.clone(), apply_all(ty))
                }
            })
            .collect();
        for (idx, (from, to)) in substs.iter().enumerate() {
            new_binders.push((vec![format!("__diag_eq_{idx}")], format!("{from} = {to}")));
        }
        ExtractedDecl {
            name: decl.name.clone(),
            binders: new_binders,
            prop_str: apply_all(&decl.prop_str),
        }
    };

    // 1. Pairwise equal-type diagonal specializations (`y := x`).
    if typed_params.len() >= 2 && typed_params.len() <= 12 {
        for i in 0..typed_params.len() {
            for j in (i + 1)..typed_params.len() {
                if typed_params[i].1 == typed_params[j].1 {
                    let lhs_var = typed_params[i].0.as_str();
                    let rhs_var = typed_params[j].0.as_str();
                    let specialized = make_substituted_decl(&[(rhs_var, lhs_var)]);
                    if let Some((d_rep, _, _)) = eval_extracted_decl_in_memory(&specialized, 256) {
                        if d_rep.satisfied_preconditions > 0 {
                            return Some((
                                d_rep.satisfied_preconditions,
                                d_rep.n_states,
                                format!("{}={}", rhs_var, lhs_var),
                            ));
                        }
                    }
                }
            }
        }
        // Full same-type collapse (`v_k := v_0` for all binders sharing a type).
        let mut collapse_substs: Vec<(&str, &str)> = Vec::new();
        for idx in 1..typed_params.len() {
            if let Some((canon, _)) = typed_params[..idx]
                .iter()
                .find(|(_, t)| *t == typed_params[idx].1)
            {
                collapse_substs.push((typed_params[idx].0.as_str(), canon.as_str()));
            }
        }
        if collapse_substs.len() >= 2 {
            let specialized = make_substituted_decl(&collapse_substs);
            if let Some((d_rep, _, _)) = eval_extracted_decl_in_memory(&specialized, 256) {
                if d_rep.satisfied_preconditions > 0 {
                    let label = collapse_substs
                        .iter()
                        .map(|(a, b)| format!("{}={}", a, b))
                        .collect::<Vec<_>>()
                        .join(",");
                    return Some((d_rep.satisfied_preconditions, d_rep.n_states, label));
                }
            }
        }
    }

    // 2. Single-parameter boundary specializations (`x := 0`, `x := 1`, `x := true`, `x := false`).
    let boundary_candidates_for_ty = |p_ty: &str| -> &'static [&'static str] {
        if p_ty == "Bool" {
            &["false", "true"]
        } else if p_ty.contains("256") {
            &["Word256.zero", "Word256.one"]
        } else {
            &["0", "1", "2"]
        }
    };
    for (p_name, p_ty) in &typed_params[..typed_params.len().min(6)] {
        for &lit in boundary_candidates_for_ty(p_ty) {
            let specialized = make_substituted_decl(&[(p_name.as_str(), lit)]);
            if let Some((b_rep, _, _)) = eval_extracted_decl_in_memory(&specialized, 64) {
                if b_rep.satisfied_preconditions > 0 {
                    return Some((
                        b_rep.satisfied_preconditions,
                        b_rep.n_states,
                        format!("{}={}", p_name, lit),
                    ));
                }
            }
        }
    }

    // 3. Pairwise boundary grid (`(x, y) in {0, 1, 2}^2`) for coupled relational preconditions
    // such as `x = 0 ∧ y = 1` or `x + 1 = y`.
    if typed_params.len() >= 2 {
        let cap = typed_params.len().min(5);
        for i in 0..cap {
            for j in (i + 1)..cap {
                let (lhs_name, lhs_ty) = (&typed_params[i].0, &typed_params[i].1);
                let (rhs_name, rhs_ty) = (&typed_params[j].0, &typed_params[j].1);
                for &l_lit in boundary_candidates_for_ty(lhs_ty) {
                    for &r_lit in boundary_candidates_for_ty(rhs_ty) {
                        let specialized = make_substituted_decl(&[
                            (lhs_name.as_str(), l_lit),
                            (rhs_name.as_str(), r_lit),
                        ]);
                        if let Some((b_rep, _, _)) = eval_extracted_decl_in_memory(&specialized, 32)
                        {
                            if b_rep.satisfied_preconditions > 0 {
                                return Some((
                                    b_rep.satisfied_preconditions,
                                    b_rep.n_states,
                                    format!("{}={},{}={}", lhs_name, l_lit, rhs_name, r_lit),
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

/// Check whether every equational hypothesis in `hyp_strings` shares at least oneuniversally
/// bound value parameter with `raw_conclusion_str` (indicating an injectivity or algebraic
/// cancellation theorem such as `f x = f y → x = y` rather than a definitional-lowering wrapper
/// `lower c = .ok tgt → evalSrc c = evalTgt tgt` where `tgt` is introduced solely to alias `lower c`).
fn is_coupled_injectivity_style_equality(
    decl: &ExtractedDecl,
    hyp_strings: &[String],
    raw_conclusion_str: &str,
) -> bool {
    let value_params: std::collections::HashSet<&str> = decl
        .binders
        .iter()
        .filter(|(_, ty)| is_known_binder_value_type(ty))
        .flat_map(|(names, _)| names.iter().map(|s| s.as_str()))
        .collect();
    if value_params.len() < 2 {
        return false;
    }
    let Some((c_lhs, c_rhs, false)) =
        split_top_level_eq(strip_balanced_outer_parens(raw_conclusion_str))
    else {
        return false;
    };
    let c_l = strip_balanced_outer_parens(&c_lhs);
    let c_r = strip_balanced_outer_parens(&c_rhs);
    // Conclusion is a direct equality between distinct value parameters (`x = y`) or tuple/field projections thereof.
    if c_l == c_r || !value_params.contains(c_l) || !value_params.contains(c_r) {
        return false;
    }
    // At least one hypothesis must equate composite applications (`f ...` = `f ...`), not a bare `x = y` tautology!
    hyp_strings.iter().any(|h| {
        split_top_level_conjuncts(h).into_iter().any(|conj| {
            let Some((hl, hr, false)) = split_top_level_eq(&conj) else {
                return false;
            };
            let hlt = strip_balanced_outer_parens(&hl);
            let hrt = strip_balanced_outer_parens(&hr);
            if (hlt == c_l && hrt == c_r) || (hlt == c_r && hrt == c_l) {
                return false;
            }
            let mentions_l = replace_ident_boundary(hlt, c_l, "__V__") != hlt
                || replace_ident_boundary(hrt, c_l, "__V__") != hrt;
            let mentions_r = replace_ident_boundary(hlt, c_r, "__V__") != hlt
                || replace_ident_boundary(hrt, c_r, "__V__") != hrt;
            mentions_l && mentions_r && (hlt.contains(' ') || hrt.contains(' '))
        })
    })
}

/// Probe whether the postcondition alone (with hypotheses dropped) is falsified by at least one
/// evaluated state in `eval_extracted_decl_in_memory`, returning a concrete refuting witness string
/// when found (`eval_refuted_postcondition(...)`).
fn probe_concrete_postcondition_refutation(
    decl: &ExtractedDecl,
    conclusion_str: &str,
) -> Option<String> {
    let value_binders: Vec<(Vec<String>, String)> = decl
        .binders
        .iter()
        .filter(|(_, ty)| is_known_binder_value_type(ty))
        .cloned()
        .collect();
    if value_binders.is_empty() {
        return None;
    }
    let post_only_decl = ExtractedDecl {
        name: decl.name.clone(),
        binders: value_binders,
        prop_str: conclusion_str.to_string(),
    };
    let (rep, _, _) = eval_extracted_decl_in_memory(&post_only_decl, 256)?;
    if rep.violations > 0 {
        if let Some(ce) = rep.counterexample {
            let assign = ce
                .bindings
                .iter()
                .map(|(k, v)| format!("{}={}", k, v))
                .collect::<Vec<_>>()
                .join(", ");
            return Some(format!(
                "eval_refuted_postcondition(violations={}/{}; {})",
                rep.violations, rep.n_states, assign
            ));
        }
        return Some(format!(
            "eval_refuted_postcondition(violations={}/{})",
            rep.violations, rep.n_states
        ));
    }
    None
}
/// Audit a single extracted theorem declaration for vacuous preconditions and postcondition tightness.
pub(super) fn audit_single_decl_spec(decl: &ExtractedDecl) -> (bool, bool, String) {
    audit_single_decl_spec_with_defs(decl, &[]).0
}

pub(super) fn audit_single_decl_spec_with_defs(
    decl: &ExtractedDecl,
    local_defs: &[LocalDefUnfolding],
) -> ((bool, bool, String), String, String) {
    let (res, pos_w, neg_w, _, _) = audit_single_decl_spec_full_with_policy(
        decl,
        local_defs,
        &AuditSpecPolicyConfig::default(),
    );
    (res, pos_w, neg_w)
}

#[allow(clippy::type_complexity)]
pub(super) fn audit_single_decl_spec_full_with_policy(
    decl: &ExtractedDecl,
    local_defs: &[LocalDefUnfolding],
    policy: &AuditSpecPolicyConfig,
) -> (
    (bool, bool, String),
    String,
    String,
    Vec<String>,
    Vec<String>,
) {
    audit_single_decl_spec_full_with_policy_and_opens(decl, local_defs, &[], policy)
}

#[allow(clippy::type_complexity)]
pub(super) fn audit_single_decl_spec_full_with_policy_and_opens(
    decl: &ExtractedDecl,
    local_defs: &[LocalDefUnfolding],
    open_namespaces: &[String],
    policy: &AuditSpecPolicyConfig,
) -> (
    (bool, bool, String),
    String,
    String,
    Vec<String>,
    Vec<String>,
) {
    let mut hyp_strings = Vec::new();
    for (_, ty) in &decl.binders {
        if !is_known_binder_value_type(ty) {
            hyp_strings.push(unfold_expr_one_level(ty, local_defs));
        }
    }
    let imp_segments = split_top_level_implications(&decl.prop_str);
    let raw_conclusion_str = imp_segments
        .last()
        .map(|s| s.trim().to_string())
        .unwrap_or_default();
    let mut conclusion_str = unfold_expr_one_level(&raw_conclusion_str, local_defs);
    for pre in &imp_segments[..imp_segments.len().saturating_sub(1)] {
        let stripped = strip_hypothesis_binder_name(pre);
        hyp_strings.push(unfold_expr_one_level(stripped, local_defs));
    }

    if policy.reject_definitional_lowering_tautology
        && !hyp_strings.is_empty()
        && !is_coupled_injectivity_style_equality(decl, &hyp_strings, &raw_conclusion_str)
    {
        conclusion_str =
            substitute_equational_hypotheses(&conclusion_str, &hyp_strings, local_defs);
    }

    let mut is_vacuous = hyp_strings
        .iter()
        .any(|h| is_syntactically_contradictory_hyp(h));

    // Check pairwise contradictory hypotheses (e.g. `h1 : a = b` and `h2 : a != b`)
    if !is_vacuous && hyp_strings.len() >= 2 {
        for i in 0..hyp_strings.len() {
            for j in (i + 1)..hyp_strings.len() {
                let hi = hyp_strings[i].trim();
                let hj = hyp_strings[j].trim();
                if hj == format!("¬{}", hi)
                    || hj == format!("¬({})", hi)
                    || hi == format!("¬{}", hj)
                    || hi == format!("¬({})", hj)
                {
                    is_vacuous = true;
                }
                if let (Some((l1, r1, ne1)), Some((l2, r2, ne2))) =
                    (split_top_level_eq(hi), split_top_level_eq(hj))
                {
                    if ne1 != ne2 && ((l1 == l2 && r1 == r2) || (l1 == r2 && r1 == l2)) {
                        is_vacuous = true;
                    }
                }
            }
        }
    }

    let mut unfolded_decl = decl.clone();
    if !local_defs.is_empty() {
        unfolded_decl.binders = decl
            .binders
            .iter()
            .map(|(ns, ty)| (ns.clone(), unfold_expr_one_level(ty, local_defs)))
            .collect();
        unfolded_decl.prop_str = imp_segments
            .iter()
            .map(|seg| unfold_expr_one_level(strip_hypothesis_binder_name(seg), local_defs))
            .collect::<Vec<_>>()
            .join(" → ");
    }

    let mut pos_witness = if hyp_strings.is_empty() {
        "unconstrained_domain(no_preconditions)".to_string()
    } else {
        "heuristic_unverified_precondition(non_executable_domain)".to_string()
    };
    let mut droppable_hyps = Vec::new();
    if !is_vacuous && !hyp_strings.is_empty() {
        if let Some((rep, _, _)) = eval_extracted_decl_in_memory(&unfolded_decl, 256) {
            let mut effective_satisfied = rep.satisfied_preconditions;
            if rep.vacuous_precondition_warning || rep.satisfied_preconditions == 0 {
                if let Some((diag_sat, diag_total, diag_label)) =
                    probe_diagonal_and_boundary_precondition_satisfiability(&unfolded_decl)
                {
                    effective_satisfied = diag_sat;
                    pos_witness = format!(
                        "satisfied_states={}/{} (diagonal_or_boundary: {})",
                        diag_sat, diag_total, diag_label
                    );
                } else {
                    is_vacuous = true;
                    pos_witness = format!("none(0/{}_sampled_states_satisfied)", rep.n_states);
                }
            } else {
                pos_witness = format!(
                    "satisfied_states={}/{}",
                    rep.satisfied_preconditions, rep.n_states
                );
            }
            if !is_vacuous && effective_satisfied > 0 {
                // Hypothesis-drop mutation probe: drop each non-value binder hypothesis one by one
                // and check whether the postcondition still holds across all 256 states and has no
                // variable overlap with the conclusion (indicating a redundant hypothesis).
                for (b_idx, (_, ty)) in unfolded_decl.binders.iter().enumerate() {
                    if !is_known_binder_value_type(ty) {
                        let mut mutated = unfolded_decl.clone();
                        mutated.binders.remove(b_idx);
                        if let Some((m_rep, _, _)) = eval_extracted_decl_in_memory(&mutated, 256) {
                            if m_rep.verified && m_rep.violations == 0 {
                                let mut hyp_vars = std::collections::HashSet::new();
                                let mut concl_vars = std::collections::HashSet::new();
                                let val_params: std::collections::HashSet<&str> = unfolded_decl
                                    .binders
                                    .iter()
                                    .filter(|(_, bt)| is_known_binder_value_type(bt))
                                    .flat_map(|(ns, _)| ns.iter().map(|s| s.as_str()))
                                    .collect();
                                if let Ok(h_ast) = parse_lean_expr_str(ty) {
                                    let _ =
                                        collect_expr_bound_vars(&h_ast, &val_params, &mut hyp_vars);
                                }
                                if let Ok(c_ast) = parse_lean_expr_str(&conclusion_str) {
                                    let _ = collect_expr_bound_vars(
                                        &c_ast,
                                        &val_params,
                                        &mut concl_vars,
                                    );
                                }
                                let disjoint =
                                    !hyp_vars.is_empty() && hyp_vars.is_disjoint(&concl_vars);
                                if disjoint
                                    || (rep.satisfied_preconditions > 0
                                        && m_rep.satisfied_preconditions
                                            > rep.satisfied_preconditions)
                                {
                                    droppable_hyps.push(format!("{}: {}", decl.name, ty.trim()));
                                }
                            }
                        }
                    }
                }
            }
        }
    } else if is_vacuous {
        pos_witness = "none(syntactically_contradictory_precondition)".to_string();
    }

    let concl_imp_segments = split_top_level_implications(&conclusion_str);
    let inner_concl = concl_imp_segments
        .last()
        .map(|s| s.trim())
        .unwrap_or(conclusion_str.as_str());
    let concl_conjuncts = split_top_level_conjuncts(inner_concl);
    let raw_concl_imp_segments = split_top_level_implications(&decl.prop_str);
    let raw_inner_concl = raw_concl_imp_segments
        .last()
        .map(|s| s.trim())
        .unwrap_or(decl.prop_str.as_str());
    let raw_concl_conjuncts = split_top_level_conjuncts(raw_inner_concl);
    let relational = |c: &str| relational_ignored_parameters(decl, c, local_defs).is_some();
    let has_conjunct_tautology = policy.reject_conjunct_tautologies
        && concl_conjuncts.len() > 1
        && concl_conjuncts.iter().enumerate().any(|(idx, c)| {
            is_single_conjunct_trivial(c)
                && !raw_concl_conjuncts
                    .get(idx)
                    .is_some_and(|raw| relational(raw))
        });
    let is_whole_trivial = (is_single_conjunct_trivial(inner_concl)
        || is_single_conjunct_trivial(&conclusion_str))
        && !relational(raw_inner_concl);
    let stub_findings = audit_referenced_local_defs_for_stubs(
        decl,
        &unfolded_decl.binders,
        &hyp_strings,
        &conclusion_str,
        local_defs,
        open_namespaces,
        policy,
    );
    let is_trivial_conclusion =
        is_whole_trivial || has_conjunct_tautology || !stub_findings.is_empty();

    let has_pos_witness = !is_vacuous;
    let has_neg_witness = !is_trivial_conclusion;
    let neg_witness = if has_neg_witness {
        if let Some(concrete_refutation) =
            probe_concrete_postcondition_refutation(&unfolded_decl, &conclusion_str)
        {
            concrete_refutation
        } else {
            format!(
                "heuristic_unverified_postcondition_non_trivial({})",
                conclusion_str
            )
        }
    } else if is_whole_trivial {
        "none(tautological_postcondition)".to_string()
    } else if !stub_findings.is_empty() {
        format!("none(referenced_stub_def: {})", stub_findings.join("; "))
    } else if has_conjunct_tautology {
        format!("none(conjunct_tautology_in: {})", conclusion_str)
    } else {
        "none(tautological_postcondition)".to_string()
    };
    let gate_ok = unsafe {
        crate::c_abi::turbo_spec_audit_witness_gate(
            u8::from(has_pos_witness),
            u8::from(has_neg_witness),
        ) != 0
    };
    let is_tight = gate_ok && !is_vacuous && !is_trivial_conclusion;
    let reason = if is_vacuous {
        "vacuous_precondition".to_string()
    } else if !stub_findings.is_empty() {
        "stubbed_definition_in_spec".to_string()
    } else if has_conjunct_tautology {
        "conjunct_tautological_postcondition".to_string()
    } else if is_trivial_conclusion {
        "trivial_tautological_postcondition".to_string()
    } else {
        "non_vacuous_and_tight".to_string()
    };
    (
        (is_vacuous, is_tight, reason),
        pos_witness,
        neg_witness,
        droppable_hyps,
        stub_findings,
    )
}

pub(super) fn extract_decls_fast(src: &str, decl_filter: Option<&str>) -> Vec<ExtractedDecl> {
    // Keep lexical context even for filtered declarations in large sources.
    extract_all_lean_theorems(src, decl_filter)
}

/// Schema version for the Blake3 content-addressed `audit-spec` per-file JSON cache.
pub const AUDIT_SPEC_CACHE_SCHEMA_VERSION: u32 = 23;

static AUDIT_SPEC_CACHE_TMP_SEQ: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(1);

fn cli_global_cache_dir_override() -> Option<PathBuf> {
    let mut args = std::env::args_os().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--" {
            break;
        }
        if arg == "--cache-dir" {
            if let Some(val) = args.next().filter(|v| !v.is_empty()) {
                return Some(PathBuf::from(val));
            }
        } else if let Some(s) = arg.to_str() {
            if let Some(rest) = s
                .strip_prefix("--cache-dir=")
                .filter(|v| !v.trim().is_empty())
            {
                return Some(PathBuf::from(rest.trim()));
            }
        }
    }
    None
}

fn ensure_private_cache_dir(dir: &Path) -> std::io::Result<PathBuf> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
        use std::path::Component;
        let abs = if dir.is_absolute() {
            dir.to_path_buf()
        } else {
            std::env::current_dir()?.join(dir)
        };
        let mut norm = PathBuf::new();
        for comp in abs.components() {
            match comp {
                Component::RootDir => norm.push(comp.as_os_str()),
                Component::CurDir => {}
                Component::ParentDir => {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::InvalidInput,
                        "audit-spec cache directory path must not contain `..` traversal",
                    ));
                }
                Component::Normal(seg) => norm.push(seg),
                Component::Prefix(p) => norm.push(p.as_os_str()),
            }
        }
        let euid = unsafe { libc::geteuid() };
        let root_meta = fs::symlink_metadata("/")?;
        if !root_meta.is_dir()
            || (root_meta.uid() != 0 && root_meta.uid() != euid)
            || (root_meta.mode() & 0o022 != 0 && root_meta.mode() & 0o1000 == 0)
        {
            return Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                "root directory failed ownership/mode check",
            ));
        }
        let mut cur = PathBuf::from("/");
        let mut created_any = false;
        let components: Vec<_> = norm
            .components()
            .filter_map(|c| match c {
                Component::Normal(seg) => Some(seg.to_os_string()),
                _ => None,
            })
            .collect();
        if components.is_empty() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "audit-spec cache directory cannot be `/`",
            ));
        }
        for (idx, seg) in components.iter().enumerate() {
            cur.push(seg);
            let is_leaf = idx + 1 == components.len();
            match fs::symlink_metadata(&cur) {
                Ok(meta) => {
                    if meta.file_type().is_symlink() || !meta.is_dir() {
                        return Err(std::io::Error::new(
                            std::io::ErrorKind::InvalidInput,
                            format!(
                                "audit-spec cache path `{}` must be a real directory (not a symlink)",
                                cur.display()
                            ),
                        ));
                    }
                    if created_any || is_leaf {
                        if meta.uid() != euid || (meta.mode() & 0o077) != 0 {
                            return Err(std::io::Error::new(
                                std::io::ErrorKind::PermissionDenied,
                                format!(
                                    "audit-spec cache directory `{}` must be owned by uid {} with 0700 permissions",
                                    cur.display(),
                                    euid
                                ),
                            ));
                        }
                    } else if (meta.uid() != 0 && meta.uid() != euid)
                        || (meta.mode() & 0o022 != 0 && meta.mode() & 0o1000 == 0)
                    {
                        return Err(std::io::Error::new(
                            std::io::ErrorKind::PermissionDenied,
                            format!(
                                "audit-spec cache ancestor `{}` has unsafe ownership or writable permissions",
                                cur.display()
                            ),
                        ));
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    created_any = true;
                    let mut builder = fs::DirBuilder::new();
                    builder.mode(0o700);
                    match builder.create(&cur) {
                        Ok(()) => {
                            let meta = fs::symlink_metadata(&cur)?;
                            if meta.file_type().is_symlink() || !meta.is_dir() || meta.uid() != euid
                            {
                                return Err(std::io::Error::new(
                                    std::io::ErrorKind::PermissionDenied,
                                    format!(
                                        "audit-spec cache directory `{}` failed post-create ownership/symlink validation",
                                        cur.display()
                                    ),
                                ));
                            }
                            if (meta.mode() & 0o077) != 0 {
                                fs::set_permissions(&cur, fs::Permissions::from_mode(0o700))?;
                            }
                        }
                        Err(ce) if ce.kind() == std::io::ErrorKind::AlreadyExists => {
                            let meta = fs::symlink_metadata(&cur)?;
                            if meta.file_type().is_symlink()
                                || !meta.is_dir()
                                || meta.uid() != euid
                                || (meta.mode() & 0o077) != 0
                            {
                                return Err(std::io::Error::new(
                                    std::io::ErrorKind::PermissionDenied,
                                    format!(
                                        "audit-spec cache directory `{}` failed raced-create validation",
                                        cur.display()
                                    ),
                                ));
                            }
                        }
                        Err(ce) => return Err(ce),
                    }
                }
                Err(e) => return Err(e),
            }
        }
        let dir_fd = fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_DIRECTORY)
            .open(&norm)?;
        let fd_meta = dir_fd.metadata()?;
        if !fd_meta.is_dir() || fd_meta.uid() != euid || (fd_meta.mode() & 0o077) != 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                "audit-spec cache directory failed O_NOFOLLOW/0700/uid verification",
            ));
        }
        Ok(norm)
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
        Err(std::io::Error::new(
            std::io::ErrorKind::Unsupported,
            "private audit-spec cache requires unix permissions",
        ))
    }
}

fn read_verified_audit_spec_cache_entry(cache_path: &Path) -> std::io::Result<Vec<u8>> {
    use std::io::Read;
    let parent = cache_path.parent().ok_or_else(|| {
        std::io::Error::new(std::io::ErrorKind::InvalidInput, "missing cache parent")
    })?;
    ensure_private_cache_dir(parent)?;
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    let mut f = opts.open(cache_path)?;
    let meta = f.metadata()?;
    if !meta.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "audit-spec cache entry is not a regular file",
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let euid = unsafe { libc::geteuid() };
        if meta.uid() != euid || (meta.mode() & 0o077) != 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                "audit-spec cache entry failed uid/0600 verification",
            ));
        }
    }
    let mut buf = Vec::with_capacity(meta.len().min(16 * 1024 * 1024) as usize);
    f.read_to_end(&mut buf)?;
    Ok(buf)
}

pub(super) fn resolve_audit_spec_cache_dir() -> Option<PathBuf> {
    if std::env::var("TURBO_LEAN_NO_AUDIT_CACHE")
        .ok()
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
    {
        return None;
    }
    let non_empty_env = |key: &str| -> Option<PathBuf> {
        std::env::var(key)
            .ok()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
    };
    if let Some(explicit) = non_empty_env("TURBO_LEAN_AUDIT_CACHE_DIR") {
        return ensure_private_cache_dir(&explicit).ok();
    }
    if let Some(cli_cache) = cli_global_cache_dir_override() {
        return ensure_private_cache_dir(&cli_cache.join("audit-spec-cache-v1")).ok();
    }
    if let Some(base) = crate::shm_cache::configured_cache_root_env() {
        return ensure_private_cache_dir(&base.join("audit-spec-cache-v1")).ok();
    }
    if let Some(staging_override) = non_empty_env("TURBO_LEAN_STAGING_DIR") {
        return ensure_private_cache_dir(&staging_override.join("audit-spec-cache-v1")).ok();
    }
    let staging = crate::shm_cache::staging_shm_dir().join("audit-spec-cache-v1");
    if let Ok(valid) = ensure_private_cache_dir(&staging) {
        return Some(valid);
    }
    #[cfg(unix)]
    let uid = unsafe { libc::geteuid() };
    #[cfg(not(unix))]
    let uid = 0u32;
    let tmp_root = fs::canonicalize(std::env::temp_dir()).unwrap_or_else(|_| std::env::temp_dir());
    ensure_private_cache_dir(&tmp_root.join(format!(
        "turbo-lean-audit-spec-cache-v2-{uid}-{}",
        crate::build_epoch_short()
    )))
    .ok()
}

pub(super) fn collect_external_local_def_lean_paths(src_path: &Path) -> Vec<PathBuf> {
    let mut paths = Vec::new();
    let Some(parent) = src_path.parent() else {
        return paths;
    };
    for p in crate::lake_build::collect_lean_files(parent) {
        if p != *src_path {
            paths.push(p);
        }
    }
    if let Some(grandparent) = parent.parent() {
        if let Ok(entries) = fs::read_dir(grandparent) {
            for p in entries
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("lean"))
            {
                if p != *src_path && !paths.contains(&p) {
                    paths.push(p);
                }
            }
        }
    }
    paths.sort();
    paths
}

pub(super) fn compute_audit_spec_cache_key_with_policy(
    decl_filter: Option<&str>,
    file_bytes: &[u8],
    policy: &AuditSpecPolicyConfig,
    forbid_kinds: &[String],
    allow_names: &[String],
    forbid_namespaces: &[String],
    local_defs_digest: &[u8; 32],
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"turbo-lean-audit-spec-cache:");
    hasher.update(&AUDIT_SPEC_CACHE_SCHEMA_VERSION.to_le_bytes());
    hasher.update(b":");
    hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    hasher.update(b":");
    let df = decl_filter.unwrap_or("");
    hasher.update(&(df.len() as u64).to_le_bytes());
    hasher.update(df.as_bytes());
    hasher.update(b":");
    if let Ok(pol_json) =
        serde_json::to_vec(&(policy, forbid_kinds, allow_names, forbid_namespaces))
    {
        hasher.update(&(pol_json.len() as u64).to_le_bytes());
        hasher.update(&pol_json);
        hasher.update(b":");
    }
    hasher.update(local_defs_digest);
    hasher.update(b":");
    hasher.update(&(file_bytes.len() as u64).to_le_bytes());
    hasher.update(file_bytes);
    hasher.finalize().to_hex().to_string()
}

pub(super) fn write_audit_spec_cache_atomic(target: &Path, report: &serde_json::Value) {
    use std::io::Write;
    let Some(parent) = target.parent() else {
        return;
    };
    let Ok(parent_norm) = ensure_private_cache_dir(parent) else {
        return;
    };
    let Some(file_name_os) = target.file_name() else {
        return;
    };
    let target_norm = parent_norm.join(file_name_os);
    let Ok(bytes) = serde_json::to_vec(report) else {
        return;
    };
    let file_name = file_name_os.to_string_lossy();
    let tid_str: String = format!("{:?}", std::thread::current().id())
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .collect();
    for _ in 0..16 {
        let seq = AUDIT_SPEC_CACHE_TMP_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let tmp_path = parent_norm.join(format!(
            ".{}.pid{}.{}.{}.tmp",
            file_name,
            std::process::id(),
            tid_str,
            seq
        ));
        let mut opts = fs::OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600).custom_flags(libc::O_NOFOLLOW);
        }
        match opts.open(&tmp_path) {
            Ok(mut f) => {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = f.set_permissions(fs::Permissions::from_mode(0o600));
                }
                let ok = f.write_all(&bytes).is_ok() && f.sync_all().is_ok();
                drop(f);
                if ok {
                    if fs::rename(&tmp_path, &target_norm).is_err() {
                        let _ = fs::remove_file(&tmp_path);
                    }
                } else {
                    let _ = fs::remove_file(&tmp_path);
                }
                return;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(_) => return,
        }
    }
}

fn build_audit_spec_error_report(
    file: &Path,
    decl_filter: Option<&str>,
    err_msg: impl Into<String>,
) -> serde_json::Value {
    let msg = err_msg.into();
    serde_json::json!({
        "status": "error",
        "ok": false,
        "verdict": "error",
        "error": msg,
        "policy": "error",
        "file": file.display().to_string(),
        "decl": decl_filter.unwrap_or("file"),
        "total_specs_audited": 0,
        "vacuous_specs": 0,
        "trivial_specs": 0,
        "tight_specs": 0,
        "vacuous": false,
        "vacuous_spec_names": [],
        "trivial_spec_names": [],
        "shadowed_constants": [],
        "forbidden_scope_decls": [],
        "stub_defs": [],
        "unused_private_decls": [],
        "horizontal_packing_warnings": [],
        "droppable_hypotheses": [],
        "warnings": [],
        "specs": [],
        "cache_hit": false,
        "elapsed_ms": 0.0,
        "ms": 0.0,
    })
}

/// Unified specification & hygiene audit across `file` (or `inline_src`):
/// - **Tier 1 (Blocking, `"ok": false` if any > 0)**: `vacuous_specs`, `trivial_specs`, `shadowed_constants`, `forbidden_scope_decls`, `stub_defs`.
/// - **Tier 2 (Advisory, `"warnings"` only, non-blocking)**: `unused_private_decls`, `horizontal_packing_warnings`.
pub fn audit_spec_file_or_source(
    file: &Path,
    inline_src: Option<&str>,
    decl_filter: Option<&str>,
) -> serde_json::Value {
    audit_spec_file_or_source_in_project(file, inline_src, decl_filter, None)
}

pub fn audit_spec_file_or_source_in_project(
    file: &Path,
    inline_src: Option<&str>,
    decl_filter: Option<&str>,
    project_dir: Option<&Path>,
) -> serde_json::Value {
    audit_spec_file_or_source_in_project_with_proved_runs(
        file,
        inline_src,
        decl_filter,
        project_dir,
        false,
        false,
        None,
    )
}

pub fn audit_spec_file_or_source_in_project_with_proved_runs(
    file: &Path,
    inline_src: Option<&str>,
    decl_filter: Option<&str>,
    project_dir: Option<&Path>,
    kernel_override: bool,
    proved_runs_override: bool,
    trusted_manifest_override: Option<&Path>,
) -> serde_json::Value {
    if inline_src.is_none()
        && (file.is_dir() || (file.is_file() && file.with_extension("").is_dir()))
    {
        return audit_spec_files_resolving_per_target_in_project_ext(
            &[file.to_path_buf()],
            decl_filter,
            project_dir,
            None,
            None,
            &[],
            &[],
            kernel_override,
            proved_runs_override,
            trusted_manifest_override,
        );
    }
    match AuditSpecPolicyConfig::try_load_for_target_with_project_dir(
        file,
        project_dir,
        None,
        None,
        &[],
        &[],
    ) {
        Ok(mut policy) => {
            policy.kernel |= kernel_override || proved_runs_override;
            policy.proved_runs |= proved_runs_override;
            if let Some(tm) = trusted_manifest_override {
                policy.trusted_manifest = Some(tm.to_path_buf());
            }
            audit_spec_file_or_source_with_policy(file, inline_src, decl_filter, &policy)
        }
        Err(err) => build_audit_spec_error_report(file, decl_filter, format!("{:#}", err)),
    }
}

pub fn audit_spec_file_or_source_with_policy(
    file: &Path,
    inline_src: Option<&str>,
    decl_filter: Option<&str>,
    policy: &AuditSpecPolicyConfig,
) -> serde_json::Value {
    audit_spec_file_or_source_with_policy_inner(file, inline_src, decl_filter, policy, true)
}

fn audit_spec_file_or_source_with_policy_inner(
    file: &Path,
    inline_src: Option<&str>,
    decl_filter: Option<&str>,
    policy: &AuditSpecPolicyConfig,
    expand_umbrella_subdir: bool,
) -> serde_json::Value {
    let mut report = audit_spec_file_or_source_lexical(
        file,
        inline_src,
        decl_filter,
        policy,
        expand_umbrella_subdir,
    );
    // The kernel verdict is recomputed on every run and never read from the lexical cache, so a
    // stale or tampered `.olean` cannot hide behind a cached source-level report.
    if policy.proved_runs && report["status"].as_str() != Some("error") {
        let pr_outcome = if inline_src.is_some() {
            ProvedRunsAuditOutcome::unresolved("inline source has no compiled `.olean`")
        } else {
            proved_runs_audit_compiled_file(file, policy)
        };
        pr_outcome.attach(&mut report);
    } else if policy.kernel && report["status"].as_str() != Some("error") {
        let kernel = if inline_src.is_some() {
            KernelAuditOutcome::unresolved("inline source has no compiled `.olean`")
        } else {
            kernel_audit_compiled_file(file)
        };
        kernel.attach(&mut report);
    }
    report
}

/// Freshness class of a file's compiled `.olean`, as the `PolicyGates.lean` gate sees it.
fn kernel_olean_state_label(st: crate::c_abi::KernelAuditOleanState) -> &'static str {
    use crate::c_abi::KernelAuditOleanState as S;
    match st {
        S::Missing => "missing",
        S::Stale => "stale",
        S::Tampered => "tampered",
        S::Fresh => "fresh",
    }
}

struct KernelAuditOutcome {
    module: Option<String>,
    olean: Option<PathBuf>,
    state: crate::c_abi::KernelAuditOleanState,
    reader_ok: bool,
    audited_modules: u32,
    violations: Vec<String>,
    error: Option<String>,
}

impl KernelAuditOutcome {
    fn unresolved(msg: impl Into<String>) -> Self {
        Self {
            module: None,
            olean: None,
            state: crate::c_abi::KernelAuditOleanState::Missing,
            reader_ok: false,
            audited_modules: 0,
            violations: Vec::new(),
            error: Some(msg.into()),
        }
    }

    fn apply_reply(&mut self, mod_name: &str, reply: crate::zygote::ZygoteAuditModulesReply) {
        let exact_audited =
            reply.audited.as_deref() == Some(std::slice::from_ref(&mod_name.to_string()));
        let has_sorry = reply.used_sorry || !reply.sorry_decls.is_empty();
        self.audited_modules = u32::from(exact_audited);
        self.violations = reply.violations;
        if has_sorry {
            let detail = if reply.sorry_decls.is_empty() {
                format!("[TurboLean.KernelGate] auditor reported `sorry` usage for `{mod_name}`")
            } else {
                format!(
                    "[TurboLean.KernelGate] auditor reported `sorry` declarations for `{mod_name}`: {}",
                    reply.sorry_decls.join(", ")
                )
            };
            self.violations.push(detail);
        }
        if !exact_audited {
            self.error = Some(format!(
                "auditor `audited` list {:?} did not match requested `{mod_name}`",
                reply.audited
            ));
        } else if reply.ok && !self.violations.is_empty() {
            self.error = Some(format!(
                "auditor returned contradictory `ok: true` with {} violation(s) for `{mod_name}`",
                self.violations.len()
            ));
        }
        self.reader_ok = reply.ok && exact_audited && !has_sorry && self.violations.is_empty();
    }

    fn admitted(&self) -> bool {
        crate::c_abi::verify_kernel_audit_admission(
            self.state,
            self.reader_ok,
            1,
            self.audited_modules,
            u32::try_from(self.violations.len()).unwrap_or(u32::MAX),
        )
    }

    fn attach(&self, report: &mut serde_json::Value) {
        let admitted = self.admitted();
        let mut ka = serde_json::json!({
            "module": self.module,
            "olean": self.olean.as_ref().map(|p| p.display().to_string()),
            "olean_state": kernel_olean_state_label(self.state),
            "reader_ok": self.reader_ok,
            "expected_modules": 1,
            "audited_modules": self.audited_modules,
            "violations": self.violations,
            "admitted": admitted,
        });
        if let Some(e) = &self.error {
            ka["error"] = serde_json::json!(e);
        }
        report["kernel_audit"] = ka;
        report["kernel_violations"] = serde_json::json!(self.violations);
        if !admitted {
            report["ok"] = serde_json::json!(false);
        }
    }
}

#[cfg(test)]
pub(crate) fn kernel_audit_olean_state_label_for_test(file: &Path) -> &'static str {
    kernel_olean_state_label(kernel_audit_compiled_file(file).state)
}

/// Kernel-backed witness for one source file: map it to its Lake module, classify the compiled
/// `.olean` (missing / tampered: artifact bytes disagree with `.hash` sidecars or trace outputs /
/// stale: trace source hash differs from the current source / fresh), and only for a fresh
/// `.olean` replay it through the in-kernel `--audit-modules` reader (axioms incl. `sorryAx`,
/// `Lean.ofReduceBool`/`Lean.trustCompiler`, `implemented_by`/`extern`, `unsafe`, `csimp`).
fn kernel_audit_compiled_file(file: &Path) -> KernelAuditOutcome {
    use crate::c_abi::KernelAuditOleanState as S;
    let Ok(src_raw) = fs::read_to_string(file) else {
        return KernelAuditOutcome::unresolved(format!("cannot read {}", file.display()));
    };
    let root = crate::lake_build::find_project_root(file);
    let cfg = match crate::module_builder::resolve_project_config(&root) {
        Ok(c) => c,
        Err(e) => {
            return KernelAuditOutcome::unresolved(format!(
                "no Lake project for {}: {e:#}",
                file.display()
            ))
        }
    };
    let abs = fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    let Some((_, spec)) = crate::module_builder::resolve_lean_file_to_workspace_target(&cfg, &abs)
    else {
        return KernelAuditOutcome::unresolved(format!(
            "{} is not a module of any Lake target",
            file.display()
        ));
    };
    let rel_slash = crate::module_builder::module_name_to_rel_slash(&spec.module_name);
    let olean_path = spec.build_lib_lean_dir.join(format!("{rel_slash}.olean"));
    let mut out = KernelAuditOutcome {
        module: Some(spec.module_name.clone()),
        olean: Some(olean_path.clone()),
        state: S::Missing,
        reader_ok: false,
        audited_modules: 0,
        violations: Vec::new(),
        error: None,
    };
    if !olean_path.is_file() {
        out.error = Some("compiled `.olean` not found: run `lake build` first".into());
        return out;
    }
    let header = crate::module_builder::parse_header_info(&src_raw);
    let needs_c = spec.emit_c_default || crate::module_builder::global_emit_c_enabled();
    // Tamper probe (`src_hash == false`) admits a Lake artifact-cache trace, whose artifacts
    // still bind to their outputs; freshness (`src_hash == true`) never does, because nothing
    // here recomputes its `depHash` from the source, so such an `.olean` is `stale`.
    let check = |src_hash: bool| {
        let verify = if src_hash {
            crate::module_builder::verify_module_lake_sidecars_inner_opts_ext
        } else {
            crate::module_builder::verify_module_lake_sidecars_dep_hash_recomputed_ext
        };
        verify(
            &olean_path,
            needs_c.then_some(spec.build_ir_dir.as_path()),
            &rel_slash,
            &src_raw,
            header.is_module,
            needs_c,
            src_hash,
            src_hash,
            !needs_c,
        )
    };
    if let Err(e) = check(false) {
        out.state = S::Tampered;
        out.error = Some(format!("{e:#}"));
        return out;
    }
    if let Err(e) = check(true) {
        out.state = S::Stale;
        out.error = Some(format!("{e:#}"));
        return out;
    }
    out.state = S::Fresh;
    let store = match crate::db::TurboStore::open(None) {
        Ok(s) => s,
        Err(e) => {
            out.error = Some(format!("cannot open turbo-lean store: {e:#}"));
            return out;
        }
    };
    let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, false);
        match crate::zygote::read_module_kernel_audit_reply(
        &store,
        &cfg,
        &spec.module_name,
        &lean_path_env,
    ) {
        Ok(reply) => out.apply_reply(&spec.module_name, reply),
        Err(e) => out.error = Some(format!("{e:#}")),
    }
    out
}

#[derive(Debug, Clone)]
struct TrustedManifestPin {
    decl: String,
    kind: String,
    rel_file: String,
    start_line: usize,
    end_line: usize,
}

fn compute_normalized_line_slice_hash(lines: &[&str], start_line: usize, end_line: usize, algo: &str) -> String {
    let mut buf = String::new();
    for line in &lines[start_line - 1..end_line] {
        buf.push_str(line.trim_end_matches('\r'));
        buf.push('\n');
    }
    if algo == "sha256" {
        use sha2::{Digest, Sha256};
        let mut h = Sha256::new();
        h.update(buf.as_bytes());
        format!("{:x}", h.finalize())
    } else {
        blake3::hash(buf.as_bytes()).to_hex().to_string()
    }
}

fn parse_and_verify_trusted_manifest(
    project_root: &Path,
    manifest_path: &Path,
) -> (
    Vec<TrustedManifestPin>,
    Vec<String>,
    bool,
    Vec<crate::zygote::ProvedRunsCertPinInput>,
    Vec<crate::zygote::ProvedRunsCertSliceInput>,
) {
    let mut valid_pins = Vec::new();
    let mut violations = Vec::new();
    let mut cert_pins = Vec::new();
    let mut cert_slices = Vec::new();
    let mut manifest_parse_ok = true;
    let raw = match fs::read_to_string(manifest_path) {
        Ok(s) => s,
        Err(e) => {
            violations.push(format!(
                "[TurboLean.ProvedRuns] cannot read TRUSTED.md manifest `{}`: {e}",
                manifest_path.display()
            ));
            return (valid_pins, violations, false, cert_pins, cert_slices);
        }
    };

    const ALLOWED_PIN_KINDS: &[&str] = &["extern", "implemented_by", "unsafe", "partial", "axiom"];
    let mut in_table = false;
    for (idx, raw_line) in raw.lines().enumerate() {
        let ln = idx + 1;
        let trimmed = raw_line.trim();
        if !trimmed.starts_with('|') {
            in_table = false;
            continue;
        }
        let inner = trimmed.trim_start_matches('|').trim_end_matches('|');
        let cols: Vec<String> = inner
            .split('|')
            .map(|c| c.trim().trim_matches('`').trim().to_string())
            .collect();
        if cols.len() < 4 {
            if in_table {
                manifest_parse_ok = false;
                violations.push(format!(
                    "[TurboLean.ProvedRuns] malformed TRUSTED.md table row at {}:L{ln} (expected >= 4 columns: Decl | Kind | Location | Hash)",
                    manifest_path.display()
                ));
            }
            continue;
        }
        if cols
            .iter()
            .all(|c| !c.is_empty() && c.chars().all(|ch| matches!(ch, '-' | ':' | ' ')))
        {
            continue;
        }
        if cols[0].eq_ignore_ascii_case("decl") && cols[1].eq_ignore_ascii_case("kind") {
            in_table = true;
            continue;
        }
        in_table = true;
        let decl = cols[0].clone();
        let kind = cols[1].to_ascii_lowercase();
        let loc = cols[2].clone();
        let hash_spec = cols[3].to_ascii_lowercase();
        if decl.is_empty() {
            manifest_parse_ok = false;
            violations.push(format!(
                "[TurboLean.ProvedRuns] empty Decl in TRUSTED.md at {}:L{ln}",
                manifest_path.display()
            ));
            continue;
        }
        if !ALLOWED_PIN_KINDS.contains(&kind.as_str()) {
            manifest_parse_ok = false;
            violations.push(format!(
                "[TurboLean.ProvedRuns] invalid or unwaiverable Kind `{kind}` for `{decl}` in TRUSTED.md at {}:L{ln} (allowed: extern, implemented_by, unsafe, partial, axiom)",
                manifest_path.display()
            ));
            continue;
        }
        let Some((rel_raw, line_spec)) = loc.rsplit_once(":L") else {
            manifest_parse_ok = false;
            violations.push(format!(
                "[TurboLean.ProvedRuns] invalid Location `{loc}` for `{decl}` in TRUSTED.md at {}:L{ln} (expected `<rel_path>:L<start>-L<end>`)",
                manifest_path.display()
            ));
            continue;
        };
        let rel_file = rel_raw.trim().replace('\\', "/");
        if rel_file.is_empty()
            || rel_file.starts_with('/')
            || Path::new(&rel_file)
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir | std::path::Component::RootDir))
        {
            manifest_parse_ok = false;
            violations.push(format!(
                "[TurboLean.ProvedRuns] unsafe path `{rel_file}` in TRUSTED.md at {}:L{ln}",
                manifest_path.display()
            ));
            continue;
        }
        let (start_line, end_line) = match line_spec.split_once('-') {
            Some((s_str, e_str)) => {
                let s = s_str.trim().parse::<usize>().unwrap_or(0);
                let e = e_str.trim().trim_start_matches('L').parse::<usize>().unwrap_or(0);
                (s, e)
            }
            None => {
                let s = line_spec.trim().parse::<usize>().unwrap_or(0);
                (s, s)
            }
        };
        if start_line == 0 || end_line < start_line {
            manifest_parse_ok = false;
            violations.push(format!(
                "[TurboLean.ProvedRuns] invalid line span `:L{line_spec}` for `{decl}` in TRUSTED.md at {}:L{ln}",
                manifest_path.display()
            ));
            continue;
        }
        let (hash_algo, expected_hash) = if let Some(h) = hash_spec.strip_prefix("blake3:") {
            ("blake3".to_string(), h.trim().to_string())
        } else if let Some(h) = hash_spec.strip_prefix("sha256:") {
            ("sha256".to_string(), h.trim().to_string())
        } else {
            ("blake3".to_string(), hash_spec.trim().to_string())
        };
        if expected_hash.len() != 64 || !expected_hash.bytes().all(|b| b.is_ascii_hexdigit()) {
            manifest_parse_ok = false;
            violations.push(format!(
                "[TurboLean.ProvedRuns] malformed 64-hex digest `{hash_spec}` for `{decl}` in TRUSTED.md at {}:L{ln}",
                manifest_path.display()
            ));
            continue;
        }

        // Record the syntactically well-formed pin in `cert_pins` so the runtime-executed
        // `TurboLean.ProvedRuns.verifyProvedRunsCertificate` checks `pinFreshOnDisk` and
        // `pinMatchesDecl` directly against the live `cert_slices` observed on disk!
        cert_pins.push(crate::zygote::ProvedRunsCertPinInput {
            decl: decl.clone(),
            kind: kind.clone(),
            rel_file: rel_file.clone(),
            start_line,
            end_line,
            expected_hash: format!("{hash_algo}:{expected_hash}"),
        });

        let target_path = project_root.join(&rel_file);
        let Ok(file_text) = fs::read_to_string(&target_path) else {
            violations.push(format!(
                "[TurboLean.ProvedRuns] TRUSTED.md target file `{rel_file}` missing or unreadable for `{decl}` ({}:L{ln})",
                manifest_path.display()
            ));
            continue;
        };
        let file_lines: Vec<&str> = file_text.split('\n').collect();
        // `split('\n')` on trailing-newline files yields one empty trailing element; strip it when counting lines.
        let effective_len = if file_lines.last() == Some(&"") && file_lines.len() > 1 {
            file_lines.len() - 1
        } else {
            file_lines.len()
        };
        if end_line > effective_len {
            violations.push(format!(
                "[TurboLean.ProvedRuns] TRUSTED.md line span `{rel_file}:L{start_line}-L{end_line}` exceeds file length ({effective_len} lines) for `{decl}`"
            ));
            continue;
        }
        let actual_hash =
            compute_normalized_line_slice_hash(&file_lines[..effective_len], start_line, end_line, &hash_algo);
        let mut raw_slice = String::new();
        for l in &file_lines[start_line - 1..end_line] {
            raw_slice.push_str(l);
            raw_slice.push('\n');
        }
        let clean_slice = strip_audit_comments(&raw_slice);
        let short_decl = decl.rsplit('.').next().unwrap_or(decl.as_str());
        let mentions_decl = !short_decl.is_empty() && clean_slice.contains(short_decl);
        cert_slices.push(crate::zygote::ProvedRunsCertSliceInput {
            rel_file: rel_file.clone(),
            start_line,
            end_line,
            actual_hash: format!("{hash_algo}:{actual_hash}"),
            mentioned_decls: if mentions_decl {
                vec![decl.clone()]
            } else {
                Vec::new()
            },
        });
        if actual_hash != expected_hash {
            violations.push(format!(
                "[TurboLean.ProvedRuns] TRUSTED.md line-lock hash drift for `{decl}` at `{rel_file}:L{start_line}-L{end_line}`: expected {hash_algo}:{expected_hash}, actual {hash_algo}:{actual_hash}"
            ));
            continue;
        }
        if !mentions_decl {
            violations.push(format!(
                "[TurboLean.ProvedRuns] TRUSTED.md stale or spoofed pin for `{decl}`: `{short_decl}` not found in `{rel_file}:L{start_line}-L{end_line}`"
            ));
            continue;
        }

        valid_pins.push(TrustedManifestPin {
            decl,
            kind,
            rel_file,
            start_line,
            end_line,
        });
    }
    (valid_pins, violations, manifest_parse_ok, cert_pins, cert_slices)
}

fn extract_audited_computational_decl_names(src_raw: &str) -> Vec<String> {
    let clean = crate::splitter::strip_lean_comments(src_raw);
    let clean_no_str = crate::splitter::strip_string_literals(&clean);
    let mut ns_stack: Vec<(bool, String)> = Vec::new();
    let mut decls: Vec<String> = Vec::new();
    for line in clean_no_str.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        if let Some(rest) = t.strip_prefix("namespace ") {
            let ns = rest.split_whitespace().next().unwrap_or("").trim();
            if !ns.is_empty() {
                ns_stack.push((true, ns.to_string()));
            }
            continue;
        }
        if let Some(rest) = t.strip_prefix("section") {
            if rest.is_empty() || rest.starts_with(char::is_whitespace) {
                let sec = rest.split_whitespace().next().unwrap_or("").trim().to_string();
                ns_stack.push((false, sec));
                continue;
            }
        }
        if t == "end" || t.starts_with("end ") {
            let _ = ns_stack.pop();
            continue;
        }
        // Strip leading attributes / modifiers (`@[...]`, `public`, `private`, `protected`, `partial`, `unsafe`, `noncomputable`, `scoped`, `local`).
        let mut cur = t;
        while cur.starts_with("@[") {
            if let Some(idx) = cur.find(']') {
                cur = cur[idx + 1..].trim_start();
            } else {
                break;
            }
        }
        loop {
            let mut stripped_any = false;
            for kw in [
                "public ",
                "private ",
                "protected ",
                "partial ",
                "unsafe ",
                "noncomputable ",
                "scoped ",
                "local ",
                "meta ",
            ] {
                if let Some(r) = cur.strip_prefix(kw) {
                    cur = r.trim_start();
                    stripped_any = true;
                }
            }
            if !stripped_any {
                break;
            }
        }
        for decl_kw in ["def ", "abbrev ", "opaque ", "axiom "] {
            if let Some(after) = cur.strip_prefix(decl_kw) {
                let raw_nm: String = after
                    .trim_start()
                    .chars()
                    .take_while(|&c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '!' | '?'))
                    .collect();
                let raw_nm = raw_nm.trim_matches('.').to_string();
                if !raw_nm.is_empty() {
                    let ns_prefix: Vec<&str> = ns_stack
                        .iter()
                        .filter(|(is_ns, s)| *is_ns && !s.is_empty())
                        .map(|(_, s)| s.as_str())
                        .collect();
                    let full = if ns_prefix.is_empty() {
                        raw_nm
                    } else {
                        format!("{}.{}", ns_prefix.join("."), raw_nm)
                    };
                    if !decls.contains(&full) {
                        decls.push(full);
                    }
                }
                break;
            }
        }
    }
    decls
}

fn split_twin_stem(short_name: &str) -> (String, Option<&'static str>) {
    const TWIN_SUFFIXES: &[&str] = &[
        "_unverified",
        "Unverified",
        "_legacy",
        "Legacy",
        "_fast",
        "Fast",
        "_slow",
        "Slow",
        "_impl",
        "Impl",
        "_spec",
        "Spec",
        "_old",
        "Old",
        "_new",
        "New",
        "_ref",
        "Ref",
        "_v1",
        "V1",
        "_v2",
        "V2",
    ];
    for &suf in TWIN_SUFFIXES {
        if let Some(stem) = short_name.strip_suffix(suf) {
            if !stem.is_empty() && stem != "ctorIdx" {
                return (stem.to_ascii_lowercase(), Some(suf));
            }
        }
    }
    (short_name.to_ascii_lowercase(), None)
}

fn extract_twin_pair_candidates(src_raw: &str) -> Vec<(String, String)> {
    let decls = extract_audited_computational_decl_names(src_raw);
    if decls.len() < 2 {
        return Vec::new();
    }
    let mut pairs = Vec::new();
    for i in 0..decls.len() {
        for j in (i + 1)..decls.len() {
            let d1 = &decls[i];
            let d2 = &decls[j];
            let ns1 = d1.rsplit_once('.').map(|(p, _)| p).unwrap_or("");
            let ns2 = d2.rsplit_once('.').map(|(p, _)| p).unwrap_or("");
            if ns1 != ns2 {
                continue;
            }
            let s1 = d1.rsplit('.').next().unwrap_or(d1.as_str());
            let s2 = d2.rsplit('.').next().unwrap_or(d2.as_str());
            let (stem1, suf1) = split_twin_stem(s1);
            let (stem2, suf2) = split_twin_stem(s2);
            if stem1 == stem2 && (suf1.is_some() || suf2.is_some()) {
                pairs.push((d1.clone(), d2.clone()));
            }
        }
    }
    pairs
}

fn detect_unbridged_twins(
    rel_label: &str,
    src_raw: &str,
    kernel_twin_pairs: &[(String, String, String, String)],
    csimp_pairs: &[(String, String, String)],
    equiv_bridges: &[(String, String, String)],
) -> Vec<String> {
    let lexical_pairs = extract_twin_pair_candidates(src_raw);
    if kernel_twin_pairs.is_empty() && lexical_pairs.is_empty() {
        return Vec::new();
    }
    // Build symmetric + transitive equivalence graph strictly over EXACT canonical kernel names
    // (never stripping namespaces or module prefixes to short segments, so `Shadow.f = Shadow.g`
    // or an imported bridge can never satisfy an unrelated `f` / `g` sibling pair).
    let mut adj: std::collections::HashMap<String, Vec<String>> = std::collections::HashMap::new();
    let mut add_edge = |a: &str, b: &str| {
        if !a.is_empty() && !b.is_empty() && a != b {
            adj.entry(a.to_string()).or_default().push(b.to_string());
            adj.entry(b.to_string()).or_default().push(a.to_string());
        }
    };
    for (f, t, _) in csimp_pairs {
        add_edge(f, t);
    }
    for (l, r, _) in equiv_bridges {
        add_edge(l, r);
    }
    let are_bridged = |d1: &str, d2: &str| -> bool {
        if d1.is_empty() || d2.is_empty() {
            return false;
        }
        let mut visited: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut stack: Vec<String> = vec![d1.to_string()];
        while let Some(cur) = stack.pop() {
            if cur == d2 {
                return true;
            }
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(neigh) = adj.get(&cur) {
                for nxt in neigh {
                    if !visited.contains(nxt) {
                        stack.push(nxt.clone());
                    }
                }
            }
        }
        false
    };

    let mut all_pairs: Vec<(String, String, String, String)> = Vec::new();
    let mut covered_user: std::collections::HashSet<(String, String)> =
        std::collections::HashSet::new();
    let mut seen_canon: std::collections::HashSet<(String, String)> =
        std::collections::HashSet::new();
    for (bc, tc, bu, tu) in kernel_twin_pairs {
        let c_key = if bc <= tc {
            (bc.clone(), tc.clone())
        } else {
            (tc.clone(), bc.clone())
        };
        if seen_canon.insert(c_key) {
            let u_key = if bu <= tu {
                (bu.clone(), tu.clone())
            } else {
                (tu.clone(), bu.clone())
            };
            covered_user.insert(u_key);
            all_pairs.push((bc.clone(), tc.clone(), bu.clone(), tu.clone()));
        }
    }
    for (d1, d2) in &lexical_pairs {
        let u_key = if d1 <= d2 {
            (d1.clone(), d2.clone())
        } else {
            (d2.clone(), d1.clone())
        };
        if !covered_user.contains(&u_key) && seen_canon.insert(u_key) {
            all_pairs.push((d1.clone(), d2.clone(), d1.clone(), d2.clone()));
        }
    }

    let mut violations = Vec::new();
    for (b_canon, t_canon, b_disp, t_disp) in &all_pairs {
        if !are_bridged(b_canon, t_canon) {
            violations.push(format!(
                "[TurboLean.ProvedRuns] twins lint: disconnected sibling declarations `{b_disp}` and `{t_disp}` in `{rel_label}` lack a universal extensional in-kernel equivalence theorem or `@[csimp]` bridge"
            ));
        }
    }
    violations
}

struct ProvedRunsAuditOutcome {
    module: Option<String>,
    olean: Option<PathBuf>,
    state: crate::c_abi::KernelAuditOleanState,
    reader_ok: bool,
    certificate_verified: bool,
    root_mode: String,
    entry_roots: Vec<String>,
    reachable_count: usize,
    trusted_manifest_path: Option<PathBuf>,
    trusted_pins_verified: usize,
    violations: Vec<String>,
    twins_violations: Vec<String>,
    error: Option<String>,
}

impl ProvedRunsAuditOutcome {
    fn unresolved(msg: impl Into<String>) -> Self {
        Self {
            module: None,
            olean: None,
            state: crate::c_abi::KernelAuditOleanState::Missing,
            reader_ok: false,
            certificate_verified: false,
            root_mode: String::new(),
            entry_roots: Vec::new(),
            reachable_count: 0,
            trusted_manifest_path: None,
            trusted_pins_verified: 0,
            violations: Vec::new(),
            twins_violations: Vec::new(),
            error: Some(msg.into()),
        }
    }

    fn admitted(&self) -> bool {
        matches!(self.state, crate::c_abi::KernelAuditOleanState::Fresh)
            && self.reader_ok
            && self.certificate_verified
            && self.error.is_none()
            && self.violations.is_empty()
            && self.twins_violations.is_empty()
    }

    fn attach(&self, report: &mut serde_json::Value) {
        let admitted = self.admitted();
        let mut all_violations = self.violations.clone();
        all_violations.extend(self.twins_violations.iter().cloned());
        let mut ka = serde_json::json!({
            "module": self.module,
            "olean": self.olean.as_ref().map(|p| p.display().to_string()),
            "olean_state": kernel_olean_state_label(self.state),
            "reader_ok": self.reader_ok,
            "expected_modules": 1,
            "audited_modules": u32::from(self.reader_ok),
            "violations": all_violations,
            "admitted": admitted,
        });
        let mut pr = serde_json::json!({
            "module": self.module,
            "olean_state": kernel_olean_state_label(self.state),
            "root_mode": self.root_mode,
            "entry_roots": self.entry_roots,
            "reachable_count": self.reachable_count,
            "certificate_verified": self.certificate_verified,
            "trusted_manifest": self.trusted_manifest_path.as_ref().map(|p| p.display().to_string()),
            "trusted_pins_verified": self.trusted_pins_verified,
            "violations": self.violations,
            "twins_violations": self.twins_violations,
            "admitted": admitted,
        });
        if let Some(e) = &self.error {
            ka["error"] = serde_json::json!(e);
            pr["error"] = serde_json::json!(e);
        }
        report["kernel_audit"] = ka;
        report["kernel_violations"] = serde_json::json!(all_violations);
        report["proved_runs"] = pr;
        report["twins_violations"] = serde_json::json!(self.twins_violations);
        if !admitted {
            report["ok"] = serde_json::json!(false);
        }
    }
}

fn verify_one_workspace_spec_fresh(
    spec: &crate::module_builder::DiscoveredModuleSpec,
) -> std::result::Result<(), (crate::c_abi::KernelAuditOleanState, String)> {
    use crate::c_abi::KernelAuditOleanState as S;
    let src_raw = fs::read_to_string(&spec.src_path)
        .map_err(|e| (S::Missing, format!("cannot read {}: {e}", spec.src_path.display())))?;
    let rel_slash = crate::module_builder::module_name_to_rel_slash(&spec.module_name);
    let olean_path = spec.build_lib_lean_dir.join(format!("{rel_slash}.olean"));
    if !olean_path.is_file() {
        return Err((
            S::Missing,
            format!(
                "compiled `.olean` not found for `{}`: run `turbo-lean build` or `lake build` first",
                spec.module_name
            ),
        ));
    }
    let header = crate::module_builder::parse_header_info(&src_raw);
    let needs_c = spec.emit_c_default || crate::module_builder::global_emit_c_enabled();
    let check = |src_hash: bool| {
        let verify = if src_hash {
            crate::module_builder::verify_module_lake_sidecars_inner_opts_ext
        } else {
            crate::module_builder::verify_module_lake_sidecars_dep_hash_recomputed_ext
        };
        verify(
            &olean_path,
            needs_c.then_some(spec.build_ir_dir.as_path()),
            &rel_slash,
            &src_raw,
            header.is_module,
            needs_c,
            src_hash,
            src_hash,
            !needs_c,
        )
    };
    if let Err(e) = check(false) {
        return Err((S::Tampered, format!("{e:#}")));
    }
    if let Err(e) = check(true) {
        return Err((S::Stale, format!("{e:#}")));
    }
    Ok(())
}

fn proved_runs_audit_compiled_file(
    file: &Path,
    policy: &AuditSpecPolicyConfig,
) -> ProvedRunsAuditOutcome {
    use crate::c_abi::KernelAuditOleanState as S;
    let Ok(src_raw) = fs::read_to_string(file) else {
        return ProvedRunsAuditOutcome::unresolved(format!("cannot read {}", file.display()));
    };
    let root = crate::lake_build::find_project_root(file);
    let cfg = match crate::module_builder::resolve_project_config(&root) {
        Ok(c) => c,
        Err(e) => {
            return ProvedRunsAuditOutcome::unresolved(format!(
                "no Lake project for {}: {e:#}",
                file.display()
            ))
        }
    };
    let abs = fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    let Some((_, spec)) = crate::module_builder::resolve_lean_file_to_workspace_target(&cfg, &abs)
    else {
        return ProvedRunsAuditOutcome::unresolved(format!(
            "{} is not a module of any Lake target",
            file.display()
        ));
    };
    let rel_slash = crate::module_builder::module_name_to_rel_slash(&spec.module_name);
    let olean_path = spec.build_lib_lean_dir.join(format!("{rel_slash}.olean"));
    let mut out = ProvedRunsAuditOutcome {
        module: Some(spec.module_name.clone()),
        olean: Some(olean_path),
        state: S::Missing,
        reader_ok: false,
        certificate_verified: false,
        root_mode: String::new(),
        entry_roots: Vec::new(),
        reachable_count: 0,
        trusted_manifest_path: None,
        trusted_pins_verified: 0,
        violations: Vec::new(),
        twins_violations: Vec::new(),
        error: None,
    };

    if let Err((bad_state, msg)) = verify_one_workspace_spec_fresh(&spec) {
        out.state = bad_state;
        out.error = Some(msg);
        return out;
    }

    // Build workspace module map (`module_name -> (WorkspaceModuleSpec, project_rel_posix_path)`)
    // and verify freshness across all workspace dependencies in `spec.module_name`'s DAG closure
    // so an uncompiled edit to an imported `FFI.lean` cannot desync from `TRUSTED.md`!
    let all_specs = crate::module_builder::discover_all_package_module_specs(&cfg.root_pkg, true);
    let canon_proj_root =
        fs::canonicalize(&cfg.root_pkg.pkg_root).unwrap_or_else(|_| cfg.root_pkg.pkg_root.clone());
    let mut mod_to_spec: std::collections::HashMap<String, crate::module_builder::DiscoveredModuleSpec> =
        std::collections::HashMap::new();
    let mut mod_to_rel_file: std::collections::HashMap<String, String> =
        std::collections::HashMap::new();
    let mut cert_mods: Vec<String> = Vec::new();
    for ws_spec in all_specs {
        let canon_src = fs::canonicalize(&ws_spec.src_path).unwrap_or_else(|_| ws_spec.src_path.clone());
        if let Ok(rel) = canon_src.strip_prefix(&canon_proj_root) {
            let rel_posix = rel.to_string_lossy().replace('\\', "/");
            if rel_posix.starts_with("certs/")
                || rel_posix.contains("/certs/")
                || rel_posix.starts_with("Certs/")
                || rel_posix.contains("/Certs/")
            {
                if ws_spec
                    .build_lib_lean_dir
                    .join(format!(
                        "{}.olean",
                        crate::module_builder::module_name_to_rel_slash(&ws_spec.module_name)
                    ))
                    .is_file()
                    && !cert_mods.contains(&ws_spec.module_name)
                {
                    cert_mods.push(ws_spec.module_name.clone());
                }
            }
            mod_to_rel_file.insert(ws_spec.module_name.clone(), rel_posix);
        }
        mod_to_spec.insert(ws_spec.module_name.clone(), ws_spec);
    }

    // Walk workspace import closure from `spec.module_name` (+ built `cert_mods`) and verify every
    // workspace `.olean` in the cone is fresh against its current `.lean` source on disk.
    let mut cone_seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut cone_stack: Vec<String> = vec![spec.module_name.clone()];
    cone_stack.extend(cert_mods.iter().cloned());
    while let Some(cur_mod) = cone_stack.pop() {
        if !cone_seen.insert(cur_mod.clone()) {
            continue;
        }
        if let Some(ws_spec) = mod_to_spec.get(&cur_mod) {
            if let Err((bad_state, msg)) = verify_one_workspace_spec_fresh(ws_spec) {
                out.state = bad_state;
                out.error = Some(msg);
                return out;
            }
            if let Ok(s) = fs::read_to_string(&ws_spec.src_path) {
                let hdr = crate::module_builder::parse_header_info(&s);
                for imp in hdr.imports {
                    if mod_to_spec.contains_key(&imp) && !cone_seen.contains(&imp) {
                        cone_stack.push(imp);
                    }
                }
            }
        }
    }

    out.state = S::Fresh;
    let store = match crate::db::TurboStore::open(None) {
        Ok(s) => s,
        Err(e) => {
            out.error = Some(format!("cannot open turbo-lean store: {e:#}"));
            return out;
        }
    };
    // Resolve and verify line-locked `TRUSTED.md` manifest BEFORE invoking `--proved-runs-audit`
    // so the concrete pins, live disk slices, and twin candidates are passed directly into Lean's
    // runtime-executed `TurboLean.ProvedRuns.verifyProvedRunsCertificate` decision procedure!
    let resolved_manifest: Option<(PathBuf, bool)> = match &policy.trusted_manifest {
        Some(explicit) => {
            let p = if explicit.is_absolute() {
                explicit.clone()
            } else if let Some(ref cfg_root) = policy.config_root {
                cfg_root.join(explicit)
            } else {
                canon_proj_root.join(explicit)
            };
            Some((p, true))
        }
        None => {
            let default_md = canon_proj_root.join("TRUSTED.md");
            default_md.exists().then_some((default_md, false))
        }
    };
    let (valid_pins, pin_violations, manifest_parse_ok, cert_pins, cert_slices) =
        if let Some((manifest_path, _)) = resolved_manifest {
            out.trusted_manifest_path = Some(manifest_path.clone());
            let (pins, p_viols, parse_ok, c_pins, c_slices) =
                parse_and_verify_trusted_manifest(&canon_proj_root, &manifest_path);
            out.trusted_pins_verified = pins.len();
            (pins, p_viols, parse_ok, c_pins, c_slices)
        } else {
            (Vec::new(), Vec::new(), true, Vec::new(), Vec::new())
        };

    let twin_candidates = extract_twin_pair_candidates(&src_raw);
    let cert_ctx = crate::zygote::ProvedRunsCertInputContext {
        manifest_parse_ok,
        mod_files: mod_to_rel_file
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect(),
        pins: cert_pins,
        slices: cert_slices,
        twin_pairs: twin_candidates
            .iter()
            .map(|(b, t)| crate::zygote::ProvedRunsCertTwinInput {
                base_decl: b.clone(),
                twin_decl: t.clone(),
            })
            .collect(),
    };

    let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, false);
    let reply = match crate::zygote::read_proved_runs_kernel_audit_reply(
        &store,
        &cfg,
        std::slice::from_ref(&spec.module_name),
        &cert_mods,
        &cert_ctx,
        &lean_path_env,
    ) {
        Ok(r) => r,
        Err(e) => {
            out.error = Some(format!("{e:#}"));
            return out;
        }
    };

    out.reader_ok = true;
    out.certificate_verified = reply.certificate_verified;
    out.root_mode = reply.root_mode.clone();
    out.entry_roots = reply.entry_roots.clone();
    out.reachable_count = reply.reachable_count;
    out.violations.extend(reply.unwaiverable_violations.clone());
    out.violations.extend(pin_violations);

    for b in &reply.trust_bypasses {
        let expected_rel = mod_to_rel_file.get(&b.module).map(String::as_str);
        let short_user = b
            .user_decl
            .rsplit('.')
            .next()
            .unwrap_or(b.user_decl.as_str());
        let matched = valid_pins.iter().any(|pin| {
            if pin.kind != b.kind {
                return false;
            }
            let Some(exp_rel) = expected_rel else {
                return false;
            };
            if pin.rel_file != exp_rel {
                return false;
            }
            let name_ok = pin.decl == b.user_decl
                || pin.decl == b.decl
                || pin.decl == format!("{}.{}", b.module, b.user_decl)
                || pin.decl == short_user;
            if !name_ok {
                return false;
            }
            if b.line == 0 || !(pin.start_line <= b.line && b.line <= pin.end_line) {
                return false;
            }
            true
        });
        if !matched {
            let loc_hint = match (expected_rel, b.line) {
                (Some(r), ln) if ln > 0 => format!(" at `{r}:L{ln}`"),
                (Some(r), _) => format!(" in `{r}` (missing kernel source line range)"),
                _ => format!(" in module `{}`", b.module),
            };
            let detail_suffix = if b.detail.is_empty() {
                String::new()
            } else {
                format!(" (`{}`)", b.detail)
            };
            out.violations.push(format!(
                "[TurboLean.ProvedRuns] unapproved reachable `{}` bypass `{}`{}{}: add a line-locked pin in TRUSTED.md",
                b.kind, b.user_decl, detail_suffix, loc_hint
            ));
        }
    }

    let rel_label = mod_to_rel_file
        .get(&spec.module_name)
        .cloned()
        .unwrap_or_else(|| file.display().to_string());
    out.twins_violations = detect_unbridged_twins(
        &rel_label,
        &src_raw,
        &reply.kernel_twin_pairs,
        &reply.csimp_pairs,
        &reply.equiv_bridges,
    );

    if !out.certificate_verified && out.violations.is_empty() && out.twins_violations.is_empty() {
        out.violations.push(
            "[TurboLean.ProvedRuns] formal ProvedRuns certificate verifier (`TurboLean.ProvedRuns.verifyProvedRunsCertificate`) rejected the extracted environment snapshot"
                .to_string(),
        );
    }

    out
}

fn audit_spec_file_or_source_lexical(
    file: &Path,
    inline_src: Option<&str>,
    decl_filter: Option<&str>,
    policy: &AuditSpecPolicyConfig,
    expand_umbrella_subdir: bool,
) -> serde_json::Value {
    let t0 = Instant::now();
    let (eff_forbid_kinds, eff_allow_names, eff_forbid_namespaces) =
        policy.effective_forbidden_for_path(file);
    let mut cache_target_path: Option<PathBuf> = None;
    let mut preloaded_file_src: Option<String> = None;
    let mut preloaded_external_local_defs: Option<(Vec<LocalDefUnfolding>, Vec<String>)> = None;
    if inline_src.is_none()
        && file.is_file()
        && (!expand_umbrella_subdir || !file.with_extension("").is_dir())
    {
        if let Ok(file_bytes) = fs::read(file) {
            if let Ok(file_src) = String::from_utf8(file_bytes.clone()) {
                let clean_file_src = strip_audit_comments(&file_src);
                let mut local_defs = extract_local_def_unfoldings(&clean_file_src);
                let mut open_ns = extract_opened_namespaces(&clean_file_src);
                for p in collect_external_local_def_lean_paths(file) {
                    if let Ok(sib_src) = fs::read_to_string(&p) {
                        let clean_sib = strip_audit_comments(&sib_src);
                        local_defs.extend(extract_local_def_unfoldings(&clean_sib));
                        for ons in extract_opened_namespaces(&clean_sib) {
                            if !open_ns.contains(&ons) {
                                open_ns.push(ons);
                            }
                        }
                    }
                }
                if let Some(cache_dir) = resolve_audit_spec_cache_dir() {
                    let mut ld_hasher = blake3::Hasher::new();
                    for (name, params, body, type_deps) in &local_defs {
                        ld_hasher.update(&(name.len() as u64).to_le_bytes());
                        ld_hasher.update(name.as_bytes());
                        ld_hasher.update(&(params.len() as u64).to_le_bytes());
                        for p in params {
                            ld_hasher.update(&(p.len() as u64).to_le_bytes());
                            ld_hasher.update(p.as_bytes());
                        }
                        ld_hasher.update(&(body.len() as u64).to_le_bytes());
                        ld_hasher.update(body.as_bytes());
                        ld_hasher.update(&(type_deps.len() as u64).to_le_bytes());
                        ld_hasher.update(type_deps.as_bytes());
                    }
                    ld_hasher.update(&(open_ns.len() as u64).to_le_bytes());
                    for ons in &open_ns {
                        ld_hasher.update(&(ons.len() as u64).to_le_bytes());
                        ld_hasher.update(ons.as_bytes());
                    }
                    let ld_digest = *ld_hasher.finalize().as_bytes();
                    let hex_hash = compute_audit_spec_cache_key_with_policy(
                        decl_filter,
                        &file_bytes,
                        policy,
                        &eff_forbid_kinds,
                        &eff_allow_names,
                        &eff_forbid_namespaces,
                        &ld_digest,
                    );
                    let cache_path = cache_dir.join(format!("{}.json", hex_hash));
                    if let Ok(cached_bytes) = read_verified_audit_spec_cache_entry(&cache_path) {
                        if let Ok(mut cached_val) =
                            serde_json::from_slice::<serde_json::Value>(&cached_bytes)
                        {
                            let elapsed_ms =
                                (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
                            if let Some(obj) = cached_val.as_object_mut() {
                                obj.insert(
                                    "file".to_string(),
                                    serde_json::json!(file.display().to_string()),
                                );
                                obj.insert("elapsed_ms".to_string(), serde_json::json!(elapsed_ms));
                                obj.insert("ms".to_string(), serde_json::json!(elapsed_ms));
                                obj.insert("cache_hit".to_string(), serde_json::json!(true));
                            }
                            return cached_val;
                        }
                    }
                    cache_target_path = Some(cache_path);
                }
                preloaded_file_src = Some(file_src);
                preloaded_external_local_defs = Some((local_defs, open_ns));
            }
        }
    }

    let sources: Vec<(PathBuf, String)> = if let Some(s) = inline_src {
        vec![(file.to_path_buf(), s.to_string())]
    } else if file.is_dir() {
        let v: Vec<(PathBuf, String)> = crate::lake_build::collect_lean_files(file)
            .into_iter()
            .filter_map(|p| fs::read_to_string(&p).ok().map(|s| (p, s)))
            .collect();
        if v.is_empty() {
            let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
            return serde_json::json!({
                "status": "error",
                "ok": false,
                "verdict": "error",
                "error": format!("No readable Lean files found in {}", file.display()),
                "file": file.display().to_string(),
                "decl": decl_filter.unwrap_or("file"),
                "elapsed_ms": elapsed_ms,
                "ms": elapsed_ms,
            });
        }
        v
    } else {
        if !file.exists() {
            let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
            return serde_json::json!({
                "status": "error",
                "ok": false,
                "verdict": "error",
                "error": format!("Failed to read {}: path does not exist", file.display()),
                "file": file.display().to_string(),
                "decl": decl_filter.unwrap_or("file"),
                "elapsed_ms": elapsed_ms,
                "ms": elapsed_ms,
            });
        }
        let mut v: Vec<(PathBuf, String)> = match preloaded_file_src
            .or_else(|| fs::read_to_string(file).ok())
        {
            Some(s) => vec![(file.to_path_buf(), s)],
            None => {
                let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
                return serde_json::json!({
                    "status": "error",
                    "ok": false,
                    "verdict": "error",
                    "error": format!("Failed to read {}", file.display()),
                    "file": file.display().to_string(),
                    "decl": decl_filter.unwrap_or("file"),
                    "elapsed_ms": elapsed_ms,
                    "ms": elapsed_ms,
                });
            }
        };
        if expand_umbrella_subdir {
            let sub_dir = file.with_extension("");
            if sub_dir.is_dir() {
                v.extend(
                    crate::lake_build::collect_lean_files(&sub_dir)
                        .into_iter()
                        .filter_map(|p| fs::read_to_string(&p).ok().map(|s| (p, s))),
                );
            }
        }
        v
    };

    let mut total_specs_audited = 0usize;
    let mut vacuous_specs = 0usize;
    let mut trivial_specs = 0usize;
    let mut tight_specs = 0usize;
    let mut vacuous_spec_names = Vec::new();
    let mut trivial_spec_names = Vec::new();
    let mut shadowed_constants = Vec::new();
    let mut forbidden_scope_decls = Vec::new();
    let mut stub_defs = Vec::new();
    let mut unused_private_decls = Vec::new();
    let mut horizontal_packing_warnings = Vec::new();
    let mut droppable_hypotheses = Vec::new();
    let mut spec_details = Vec::new();

    for (src_path, src) in &sources {
        let (sh, un_priv, horiz) = crate::splitter::audit_source_declarations(src, decl_filter);
        shadowed_constants.extend(sh);
        unused_private_decls.extend(un_priv);
        horizontal_packing_warnings.extend(horiz);
        let clean_src = strip_audit_comments(src);
        let (path_forbid_kinds, path_allow_names, path_forbid_namespaces) =
            policy.effective_forbidden_for_path(src_path);
        for v in audit_forbidden_scope_declarations(
            &clean_src,
            &path_forbid_kinds,
            &path_allow_names,
            &path_forbid_namespaces,
        ) {
            if !forbidden_scope_decls.contains(&v) {
                forbidden_scope_decls.push(v);
            }
        }
        let (local_defs, open_namespaces) =
            if let Some(preloaded) = preloaded_external_local_defs.take() {
                preloaded
            } else {
                let mut defs = extract_local_def_unfoldings(&clean_src);
                let mut opens = extract_opened_namespaces(&clean_src);
                if inline_src.is_none() && src_path.is_file() {
                    for p in collect_external_local_def_lean_paths(src_path) {
                        if let Ok(sib_src) = fs::read_to_string(&p) {
                            let clean_sib = strip_audit_comments(&sib_src);
                            defs.extend(extract_local_def_unfoldings(&clean_sib));
                            for ons in extract_opened_namespaces(&clean_sib) {
                                if !opens.contains(&ons) {
                                    opens.push(ons);
                                }
                            }
                        }
                    }
                }
                (defs, opens)
            };

        for d in extract_decls_fast(src, decl_filter) {
            total_specs_audited += 1;
            let ((is_vacuous, is_tight, reason), pos_witness, neg_witness, drop_hyps, decl_stubs) =
                audit_single_decl_spec_full_with_policy_and_opens(
                    &d,
                    &local_defs,
                    &open_namespaces,
                    policy,
                );
            droppable_hypotheses.extend(drop_hyps.iter().cloned());
            for st in &decl_stubs {
                if !stub_defs.contains(st) {
                    stub_defs.push(st.clone());
                }
            }
            let is_trivial = !is_vacuous && !is_tight;
            if is_vacuous {
                vacuous_specs += 1;
                vacuous_spec_names.push(d.name.clone());
            } else if is_trivial {
                trivial_specs += 1;
                trivial_spec_names.push(d.name.clone());
            } else {
                tight_specs += 1;
            }
            spec_details.push(serde_json::json!({
                "decl": d.name,
                "vacuous": is_vacuous,
                "trivial": is_trivial,
                "tight": is_tight,
                "assessment": reason,
                "pos_witness": pos_witness,
                "neg_witness": neg_witness,
                "droppable_hypotheses": drop_hyps,
                "stub_defs": decl_stubs,
            }));
        }
    }

    let mut warnings: Vec<String> = unused_private_decls
        .iter()
        .map(|u| format!("unused_private_decl: {}", u))
        .collect();
    warnings.extend(
        horizontal_packing_warnings
            .iter()
            .map(|h| format!("horizontal_packing: {}", h)),
    );
    warnings.extend(
        droppable_hypotheses
            .iter()
            .map(|dh| format!("droppable_hypothesis: {}", dh)),
    );
    let decl_missing =
        decl_filter.is_some_and(|df| !df.trim().is_empty()) && total_specs_audited == 0;
    if total_specs_audited == 0 {
        if let Some(df) = decl_filter.filter(|df| !df.trim().is_empty()) {
            warnings.push(format!(
                "decl_not_found: declaration `{}` was not found in {}",
                df,
                file.display()
            ));
        } else {
            warnings.push(format!(
                "no_specs_found: 0 theorem/lemma specifications recognized in {}",
                file.display()
            ));
        }
    }
    let tier1_clean = !decl_missing
        && vacuous_specs == 0
        && trivial_specs == 0
        && shadowed_constants.is_empty()
        && forbidden_scope_decls.is_empty()
        && stub_defs.is_empty();
    let verdict = if decl_missing {
        "decl_not_found"
    } else if total_specs_audited == 0 {
        "no_specs_found"
    } else {
        "specs_audited"
    };
    let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
    let report = serde_json::json!({
        "status": "ok",
        "ok": tier1_clean,
        "verdict": verdict,
        "policy": policy.policy,
        "file": file.display().to_string(),
        "decl": decl_filter.unwrap_or("file"),
        "total_specs_audited": total_specs_audited,
        "vacuous_specs": vacuous_specs,
        "trivial_specs": trivial_specs,
        "tight_specs": tight_specs,
        "vacuous": vacuous_specs > 0,
        "vacuous_spec_names": vacuous_spec_names,
        "trivial_spec_names": trivial_spec_names,
        "shadowed_constants": shadowed_constants,
        "forbidden_scope_decls": forbidden_scope_decls,
        "stub_defs": stub_defs,
        "unused_private_decls": unused_private_decls,
        "horizontal_packing_warnings": horizontal_packing_warnings,
        "droppable_hypotheses": droppable_hypotheses,
        "warnings": warnings,
        "specs": spec_details,
        "cache_hit": false,
        "elapsed_ms": elapsed_ms,
        "ms": elapsed_ms,
    });
    if let Some(ref cache_path) = cache_target_path {
        write_audit_spec_cache_atomic(cache_path, &report);
    }
    report
}

fn aggregate_audit_spec_reports(
    per_file_reports: Vec<serde_json::Value>,
    decl_filter: Option<&str>,
    fallback_policy_label: Option<&str>,
    t0: Instant,
) -> serde_json::Value {
    let mut total_specs_audited = 0usize;
    let mut vacuous_specs = 0usize;
    let mut trivial_specs = 0usize;
    let mut tight_specs = 0usize;
    let mut vacuous_spec_names = Vec::new();
    let mut trivial_spec_names = Vec::new();
    let mut shadowed_constants = Vec::new();
    let mut forbidden_scope_decls = Vec::new();
    let mut stub_defs = Vec::new();
    let mut unused_private_decls = Vec::new();
    let mut horizontal_packing_warnings = Vec::new();
    let mut droppable_hypotheses = Vec::new();
    let mut warnings = Vec::new();
    let mut spec_details = Vec::new();
    let mut file_labels = Vec::new();
    let mut policy_labels: Vec<String> = Vec::new();
    let mut cache_hits = 0usize;
    let mut kernel_files = 0usize;
    let mut kernel_rejected = 0usize;
    let mut kernel_violations: Vec<serde_json::Value> = Vec::new();
    let mut proved_runs_files = 0usize;
    let mut proved_runs_rejected = 0usize;
    let mut proved_runs_all_certs_verified = true;
    let mut proved_runs_root_mode = String::new();
    let mut proved_runs_entry_roots: Vec<serde_json::Value> = Vec::new();
    let mut proved_runs_reachable_max = 0usize;
    let mut proved_runs_pins_max = 0usize;
    let mut proved_runs_violations: Vec<serde_json::Value> = Vec::new();
    let mut twins_violations: Vec<serde_json::Value> = Vec::new();

    let has_decl_filter = decl_filter.is_some_and(|df| !df.trim().is_empty());
    let mut any_report_error = false;
    let mut error_messages = Vec::new();
    let mut decl_not_found_warnings = Vec::new();
    for rep in &per_file_reports {
        if rep["status"].as_str() == Some("error")
            || (rep["ok"].as_bool() == Some(false) && rep["verdict"].as_str() == Some("error"))
        {
            any_report_error = true;
            if let Some(em) = rep["error"].as_str() {
                error_messages.push(em.to_string());
            }
        }
        if let Some(f) = rep["file"].as_str() {
            file_labels.push(f.to_string());
        }
        if let Some(p) = rep["policy"].as_str() {
            if !policy_labels.iter().any(|x| x == p) {
                policy_labels.push(p.to_string());
            }
        }
        if rep["cache_hit"].as_bool() == Some(true) {
            cache_hits += 1;
        }
        if let Some(ka) = rep.get("kernel_audit") {
            kernel_files += 1;
            if ka["admitted"].as_bool() != Some(true) {
                kernel_rejected += 1;
            }
            if let Some(arr) = rep["kernel_violations"].as_array() {
                kernel_violations.extend(arr.iter().cloned());
            }
        }
        if let Some(pr) = rep.get("proved_runs") {
            proved_runs_files += 1;
            if pr["admitted"].as_bool() != Some(true) {
                proved_runs_rejected += 1;
            }
            if pr["certificate_verified"].as_bool() != Some(true) {
                proved_runs_all_certs_verified = false;
            }
            if let Some(rm) = pr["root_mode"].as_str() {
                if proved_runs_root_mode.is_empty() || rm == "entrypoints" {
                    proved_runs_root_mode = rm.to_string();
                }
            }
            if let Some(roots) = pr["entry_roots"].as_array() {
                for r in roots {
                    if !proved_runs_entry_roots.contains(r) {
                        proved_runs_entry_roots.push(r.clone());
                    }
                }
            }
            proved_runs_reachable_max = proved_runs_reachable_max
                .max(pr["reachable_count"].as_u64().unwrap_or(0) as usize);
            proved_runs_pins_max = proved_runs_pins_max
                .max(pr["trusted_pins_verified"].as_u64().unwrap_or(0) as usize);
            if let Some(pv) = pr["violations"].as_array() {
                for v in pv {
                    if !proved_runs_violations.contains(v) {
                        proved_runs_violations.push(v.clone());
                    }
                }
            }
            if let Some(arr) = rep["twins_violations"].as_array() {
                twins_violations.extend(arr.iter().cloned());
            }
        }
        total_specs_audited += rep["total_specs_audited"].as_u64().unwrap_or(0) as usize;
        vacuous_specs += rep["vacuous_specs"].as_u64().unwrap_or(0) as usize;
        trivial_specs += rep["trivial_specs"].as_u64().unwrap_or(0) as usize;
        tight_specs += rep["tight_specs"].as_u64().unwrap_or(0) as usize;
        if let Some(arr) = rep["vacuous_spec_names"].as_array() {
            vacuous_spec_names.extend(arr.iter().cloned());
        }
        if let Some(arr) = rep["trivial_spec_names"].as_array() {
            trivial_spec_names.extend(arr.iter().cloned());
        }
        if let Some(arr) = rep["shadowed_constants"].as_array() {
            shadowed_constants.extend(arr.iter().cloned());
        }
        if let Some(arr) = rep["forbidden_scope_decls"].as_array() {
            forbidden_scope_decls.extend(arr.iter().cloned());
        }
        if let Some(arr) = rep["stub_defs"].as_array() {
            stub_defs.extend(arr.iter().cloned());
        }
        if let Some(arr) = rep["unused_private_decls"].as_array() {
            unused_private_decls.extend(arr.iter().cloned());
        }
        if let Some(arr) = rep["horizontal_packing_warnings"].as_array() {
            horizontal_packing_warnings.extend(arr.iter().cloned());
        }
        if let Some(arr) = rep["droppable_hypotheses"].as_array() {
            droppable_hypotheses.extend(arr.iter().cloned());
        }
        if let Some(arr) = rep["warnings"].as_array() {
            for w in arr {
                if has_decl_filter && w.as_str().is_some_and(|s| s.starts_with("decl_not_found:")) {
                    decl_not_found_warnings.push(w.clone());
                } else {
                    warnings.push(w.clone());
                }
            }
        }
        if let Some(arr) = rep["specs"].as_array() {
            spec_details.extend(arr.iter().cloned());
        }
    }

    let batch_decl_missing = has_decl_filter && total_specs_audited == 0;
    if batch_decl_missing {
        warnings.extend(decl_not_found_warnings);
    }

    let tier1_clean = !any_report_error
        && !batch_decl_missing
        && kernel_rejected == 0
        && proved_runs_rejected == 0
        && twins_violations.is_empty()
        && vacuous_specs == 0
        && trivial_specs == 0
        && shadowed_constants.is_empty()
        && forbidden_scope_decls.is_empty()
        && stub_defs.is_empty();
    let all_cache_hit = !per_file_reports.is_empty() && cache_hits == per_file_reports.len();
    let batch_verdict = if any_report_error {
        "error"
    } else if batch_decl_missing {
        "decl_not_found"
    } else if total_specs_audited == 0 {
        "no_specs_found"
    } else {
        "specs_audited"
    };
    if !any_report_error && total_specs_audited == 0 && warnings.is_empty() {
        if let Some(df) = decl_filter.filter(|df| !df.trim().is_empty()) {
            warnings.push(serde_json::json!(format!(
                "decl_not_found: declaration `{}` was not found in {}",
                df,
                file_labels.join(", ")
            )));
        } else {
            warnings.push(serde_json::json!(format!(
                "no_specs_found: 0 theorem/lemma specifications recognized in {}",
                file_labels.join(", ")
            )));
        }
    }
    let summary_policy = if policy_labels.len() == 1 {
        policy_labels.remove(0)
    } else if policy_labels.len() > 1 {
        "mixed".to_string()
    } else {
        fallback_policy_label.unwrap_or("default").to_string()
    };
    let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
    let mut out = serde_json::json!({
        "status": if any_report_error { "error" } else { "ok" },
        "ok": tier1_clean,
        "verdict": batch_verdict,
        "policy": summary_policy,
        "file": file_labels.join(", "),
        "files": file_labels,
        "file_reports": per_file_reports,
        "decl": decl_filter.unwrap_or("file"),
        "total_specs_audited": total_specs_audited,
        "vacuous_specs": vacuous_specs,
        "trivial_specs": trivial_specs,
        "tight_specs": tight_specs,
        "vacuous": vacuous_specs > 0,
        "vacuous_spec_names": vacuous_spec_names,
        "trivial_spec_names": trivial_spec_names,
        "shadowed_constants": shadowed_constants,
        "forbidden_scope_decls": forbidden_scope_decls,
        "stub_defs": stub_defs,
        "unused_private_decls": unused_private_decls,
        "horizontal_packing_warnings": horizontal_packing_warnings,
        "droppable_hypotheses": droppable_hypotheses,
        "warnings": warnings,
        "specs": spec_details,
        "cache_hit": all_cache_hit,
        "cache_hits": cache_hits,
        "elapsed_ms": elapsed_ms,
        "ms": elapsed_ms,
    });
    if !error_messages.is_empty() {
        out["error"] = serde_json::json!(error_messages.join("; "));
    }
    if kernel_files > 0 {
        out["kernel_audit"] = serde_json::json!({
            "files": kernel_files,
            "admitted": kernel_files - kernel_rejected,
            "rejected": kernel_rejected,
        });
        out["kernel_violations"] = serde_json::json!(kernel_violations);
    }
    if proved_runs_files > 0 {
        out["proved_runs"] = serde_json::json!({
            "files": proved_runs_files,
            "admitted_files": proved_runs_files - proved_runs_rejected,
            "rejected_files": proved_runs_rejected,
            "root_mode": proved_runs_root_mode,
            "entry_roots": proved_runs_entry_roots,
            "reachable_count": proved_runs_reachable_max,
            "certificate_verified": proved_runs_all_certs_verified,
            "trusted_pins_verified": proved_runs_pins_max,
            "violations": proved_runs_violations,
            "twins_violations": twins_violations,
            "admitted": proved_runs_rejected == 0 && proved_runs_all_certs_verified && twins_violations.is_empty(),
        });
        out["twins_violations"] = serde_json::json!(twins_violations);
    }
    out
}

fn expand_audit_spec_targets(files: &[PathBuf]) -> Vec<(PathBuf, Option<String>)> {
    let mut expanded = Vec::with_capacity(files.len());
    let mut seen_paths = std::collections::HashSet::new();
    let mut push_unique_file = |p: PathBuf, out: &mut Vec<(PathBuf, Option<String>)>| {
        let key = fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
        if seen_paths.insert(key) {
            out.push((p, None));
        }
    };
    for f in files {
        if f.is_dir() {
            let sub = crate::lake_build::collect_lean_files(f);
            if sub.is_empty() {
                expanded.push((
                    f.clone(),
                    Some(format!("No readable Lean files found in {}", f.display())),
                ));
            } else {
                for p in sub {
                    push_unique_file(p, &mut expanded);
                }
            }
        } else {
            push_unique_file(f.clone(), &mut expanded);
            if f.is_file() {
                let sub_dir = f.with_extension("");
                if sub_dir.is_dir() {
                    for p in crate::lake_build::collect_lean_files(&sub_dir) {
                        push_unique_file(p, &mut expanded);
                    }
                }
            }
        }
    }
    expanded
}

fn run_audit_spec_batch_with<F>(
    files: &[PathBuf],
    decl_filter: Option<&str>,
    fallback_policy_label: Option<&str>,
    audit_one: F,
) -> serde_json::Value
where
    F: Fn(&Path, bool) -> serde_json::Value + Sync,
{
    if files.len() == 1 && !files[0].is_dir() && !files[0].with_extension("").is_dir() {
        return audit_one(&files[0], false);
    }
    let t0 = Instant::now();
    let targets = expand_audit_spec_targets(files);
    if targets.len() == 1 {
        let (f, maybe_err) = &targets[0];
        if let Some(err_msg) = maybe_err {
            return build_audit_spec_error_report(f, decl_filter, err_msg.clone());
        }
    }
    let targets_slice = targets.as_slice();
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(targets_slice.len().max(1));
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let per_file_reports: Vec<serde_json::Value> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                let next_ref = &next_idx;
                let audit_ref = &audit_one;
                s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if i >= targets_slice.len() {
                            break;
                        }
                        let (f, maybe_err) = &targets_slice[i];
                        let rep = if let Some(err_msg) = maybe_err {
                            build_audit_spec_error_report(f, decl_filter, err_msg.clone())
                        } else {
                            audit_ref(f, false)
                        };
                        local.push((i, rep));
                    }
                    local
                })
            })
            .collect();
        let mut indexed: Vec<(usize, serde_json::Value)> = handles
            .into_iter()
            .flat_map(|h| h.join().unwrap_or_default())
            .collect();
        indexed.sort_by_key(|(i, _)| *i);
        indexed.into_iter().map(|(_, r)| r).collect()
    });
    aggregate_audit_spec_reports(per_file_reports, decl_filter, fallback_policy_label, t0)
}

fn audit_spec_files_resolving_per_target(
    files: &[PathBuf],
    decl_filter: Option<&str>,
    policy_override: Option<&str>,
    config_override: Option<&Path>,
    forbid_namespaces: &[String],
    forbid_decl_kinds: &[String],
    kernel_override: bool,
) -> serde_json::Value {
    audit_spec_files_resolving_per_target_in_project_ext(
        files,
        decl_filter,
        None,
        policy_override,
        config_override,
        forbid_namespaces,
        forbid_decl_kinds,
        kernel_override,
        false,
        None,
    )
}

#[allow(dead_code)]
fn audit_spec_files_resolving_per_target_in_project(
    files: &[PathBuf],
    decl_filter: Option<&str>,
    project_dir: Option<&Path>,
    policy_override: Option<&str>,
    config_override: Option<&Path>,
    forbid_namespaces: &[String],
    forbid_decl_kinds: &[String],
    kernel_override: bool,
) -> serde_json::Value {
    audit_spec_files_resolving_per_target_in_project_ext(
        files,
        decl_filter,
        project_dir,
        policy_override,
        config_override,
        forbid_namespaces,
        forbid_decl_kinds,
        kernel_override,
        false,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn audit_spec_files_resolving_per_target_in_project_ext(
    files: &[PathBuf],
    decl_filter: Option<&str>,
    project_dir: Option<&Path>,
    policy_override: Option<&str>,
    config_override: Option<&Path>,
    forbid_namespaces: &[String],
    forbid_decl_kinds: &[String],
    kernel_override: bool,
    proved_runs_override: bool,
    trusted_manifest_override: Option<&Path>,
) -> serde_json::Value {
    run_audit_spec_batch_with(files, decl_filter, policy_override, |f, expand_umbrella| {
        match AuditSpecPolicyConfig::try_load_for_target_with_project_dir(
            f,
            project_dir,
            policy_override,
            config_override,
            forbid_namespaces,
            forbid_decl_kinds,
        ) {
            Ok(mut pol) => {
                pol.kernel |= kernel_override || proved_runs_override;
                pol.proved_runs |= proved_runs_override;
                if let Some(tm) = trusted_manifest_override {
                    pol.trusted_manifest = Some(tm.to_path_buf());
                }
                audit_spec_file_or_source_with_policy_inner(
                    f,
                    None,
                    decl_filter,
                    &pol,
                    expand_umbrella,
                )
            }
            Err(err) => build_audit_spec_error_report(f, decl_filter, format!("{:#}", err)),
        }
    })
}

/// Audit theorem specifications across multiple `files` concurrently, resolving project/policy
/// configuration independently for each target file so multi-file batches are permutation-invariant.
pub fn audit_spec_files(files: &[PathBuf], decl_filter: Option<&str>) -> serde_json::Value {
    audit_spec_files_resolving_per_target(files, decl_filter, None, None, &[], &[], false)
}

pub fn audit_spec_files_with_policy(
    files: &[PathBuf],
    decl_filter: Option<&str>,
    policy: &AuditSpecPolicyConfig,
) -> serde_json::Value {
    run_audit_spec_batch_with(
        files,
        decl_filter,
        Some(&policy.policy),
        |f, expand_umbrella| {
            audit_spec_file_or_source_with_policy_inner(
                f,
                None,
                decl_filter,
                policy,
                expand_umbrella,
            )
        },
    )
}

/// Audit theorem specifications in `files` for vacuous preconditions and postcondition tightness.
pub fn run_audit_spec_command(
    files: &[PathBuf],
    decl_filter: Option<&str>,
    json_mode: bool,
) -> Result<()> {
    run_audit_spec_command_with_options(
        files,
        decl_filter,
        json_mode,
        None,
        None,
        &[],
        &[],
        false,
        false,
    )
}

pub fn apply_require_nonempty_to_audit_report(
    report: &mut serde_json::Value,
    require_nonempty: bool,
) {
    if !require_nonempty {
        return;
    }
    if let Some(reps) = report
        .get_mut("file_reports")
        .and_then(|v| v.as_array_mut())
    {
        for r in reps {
            if r.get("total_specs_audited").and_then(|v| v.as_u64()) == Some(0) {
                if let Some(ro) = r.as_object_mut() {
                    ro.insert("ok".to_string(), serde_json::json!(false));
                }
            }
        }
    }
    let zero_total = report.get("total_specs_audited").and_then(|v| v.as_u64()) == Some(0);
    let any_sub_failed = report
        .get("file_reports")
        .and_then(|v| v.as_array())
        .is_some_and(|arr| {
            arr.iter()
                .any(|r| r.get("ok").and_then(|v| v.as_bool()) == Some(false))
        });
    if zero_total || any_sub_failed {
        if let Some(obj) = report.as_object_mut() {
            obj.insert("ok".to_string(), serde_json::json!(false));
            if zero_total
                && !matches!(
                    obj.get("verdict").and_then(|v| v.as_str()),
                    Some("error" | "decl_not_found")
                )
            {
                obj.insert("verdict".to_string(), serde_json::json!("no_specs_found"));
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub fn run_audit_spec_command_with_options(
    files: &[PathBuf],
    decl_filter: Option<&str>,
    json_mode: bool,
    policy_override: Option<&str>,
    config_override: Option<&Path>,
    forbid_namespaces: &[String],
    forbid_decl_kinds: &[String],
    require_nonempty: bool,
    kernel: bool,
) -> Result<()> {
    run_audit_spec_command_with_proved_runs(
        files,
        decl_filter,
        json_mode,
        policy_override,
        config_override,
        forbid_namespaces,
        forbid_decl_kinds,
        require_nonempty,
        kernel,
        false,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn run_audit_spec_command_with_proved_runs(
    files: &[PathBuf],
    decl_filter: Option<&str>,
    json_mode: bool,
    policy_override: Option<&str>,
    config_override: Option<&Path>,
    forbid_namespaces: &[String],
    forbid_decl_kinds: &[String],
    require_nonempty: bool,
    kernel: bool,
    proved_runs: bool,
    trusted_manifest: Option<&Path>,
) -> Result<()> {
    if files.is_empty() {
        let msg = "No files provided to audit-spec";
        if json_mode {
            let err_rep = build_audit_spec_error_report(Path::new(""), decl_filter, msg);
            println!("{}", serde_json::to_string_pretty(&err_rep)?);
            std::process::exit(1);
        }
        anyhow::bail!("{msg}");
    }
    if let Some(pol) = policy_override {
        if let Err(err) = AuditSpecPolicyConfig::try_from_preset(pol) {
            let msg = format!("{:#}", err);
            if json_mode {
                let err_rep = build_audit_spec_error_report(&files[0], decl_filter, &msg);
                println!("{}", serde_json::to_string_pretty(&err_rep)?);
                std::process::exit(1);
            }
            anyhow::bail!("Specification audit error: {msg}");
        }
    }
    for f in files {
        if !f.exists() {
            let msg = format!("Failed to read {}: path does not exist", f.display());
            if json_mode {
                let err_rep = build_audit_spec_error_report(f, decl_filter, &msg);
                println!("{}", serde_json::to_string_pretty(&err_rep)?);
                std::process::exit(1);
            }
            anyhow::bail!("{msg}");
        }
    }
    let first_file = &files[0];
    let mut report = audit_spec_files_resolving_per_target_in_project_ext(
        files,
        decl_filter,
        None,
        policy_override,
        config_override,
        forbid_namespaces,
        forbid_decl_kinds,
        kernel,
        proved_runs,
        trusted_manifest,
    );
    apply_require_nonempty_to_audit_report(&mut report, require_nonempty);
    let ok_flag = report["ok"].as_bool() == Some(true);
    if crate::mcp::should_emit_cli_telemetry() {
        let decl_label = decl_filter.map(String::from).unwrap_or_else(|| {
            if files.len() == 1 {
                first_file
                    .file_name()
                    .map(|s| s.to_string_lossy().to_string())
                    .unwrap_or_else(|| first_file.display().to_string())
            } else {
                format!("batch({})", files.len())
            }
        });
        let proj_dir = if first_file.is_dir() {
            first_file.as_path()
        } else {
            first_file.parent().unwrap_or_else(|| Path::new("."))
        };
        crate::mcp::emit_cli_telemetry_event(
            Some(proj_dir),
            true,
            serde_json::json!({
                "schema": "turbo-lean.telemetry.v1",
                "tool_name": "audit_spec",
                "command": "audit-spec",
                "policy": report["policy"],
                "decl_name": decl_label,
                "file_path": report["file"],
                "status": if ok_flag { "ok" } else { "failed" },
                "accepted": ok_flag,
                "total_specs_audited": report["total_specs_audited"],
                "tight_specs": report["tight_specs"],
                "vacuous_specs": report["vacuous_specs"],
                "trivial_specs": report["trivial_specs"],
                "shadowed_constants_count": report["shadowed_constants"].as_array().map_or(0, Vec::len),
                "forbidden_scope_decls_count": report["forbidden_scope_decls"].as_array().map_or(0, Vec::len),
                "stub_defs_count": report["stub_defs"].as_array().map_or(0, Vec::len),
                "elapsed_ms": report["elapsed_ms"],
            }),
            "turbo_lean_events.jsonl",
        );
    }
    if json_mode {
        println!("{}", serde_json::to_string_pretty(&report)?);
        if !ok_flag {
            std::process::exit(1);
        }
    } else {
        if let Some(err_str) = report["error"].as_str() {
            anyhow::bail!("Specification audit error: {}", err_str);
        }
        println!(
            "[turbo-lean] AUDIT-SPEC ({}) on {}: ok={} verdict={} audited={} tight={} vacuous={} trivial={} shadowed={} forbidden_scope={} stubs={} warnings={} ({:.3} ms)",
            report["policy"].as_str().unwrap_or("default"),
            report["file"].as_str().unwrap_or_default(),
            report["ok"],
            report["verdict"].as_str().unwrap_or("specs_audited"),
            report["total_specs_audited"],
            report["tight_specs"],
            report["vacuous_specs"],
            report["trivial_specs"],
            report["shadowed_constants"].as_array().map_or(0, Vec::len),
            report["forbidden_scope_decls"].as_array().map_or(0, Vec::len),
            report["stub_defs"].as_array().map_or(0, Vec::len),
            report["warnings"].as_array().map_or(0, Vec::len),
            report["elapsed_ms"].as_f64().unwrap_or(0.0),
        );
        anyhow::ensure!(
            ok_flag,
            "Specification audit failed on {} (verdict={}, audited={}, vacuous={}, trivial={}, shadowed={}, forbidden_scope={}, stubs={})",
            report["file"].as_str().unwrap_or_default(),
            report["verdict"].as_str().unwrap_or("specs_audited"),
            report["total_specs_audited"],
            report["vacuous_specs"],
            report["trivial_specs"],
            report["shadowed_constants"].as_array().map_or(0, Vec::len),
            report["forbidden_scope_decls"].as_array().map_or(0, Vec::len),
            report["stub_defs"].as_array().map_or(0, Vec::len),
        );
    }
    Ok(())
}

#[cfg(test)]
mod kernel_audit_tests {
    use super::*;
    use crate::c_abi::KernelAuditOleanState as S;

    fn outcome(state: S, reader_ok: bool, audited: u32, violations: &[&str]) -> KernelAuditOutcome {
        KernelAuditOutcome {
            module: Some("App.Main".into()),
            olean: None,
            state,
            reader_ok,
            audited_modules: audited,
            violations: violations.iter().map(|v| v.to_string()).collect(),
            error: None,
        }
    }

    #[test]
    fn kernel_audit_outcome_admits_only_a_clean_fresh_audit() {
        let mut rep = serde_json::json!({"ok": true});
        outcome(S::Fresh, true, 1, &[]).attach(&mut rep);
        assert_eq!(rep["ok"], true);
        assert_eq!(rep["kernel_audit"]["admitted"], true);
        assert_eq!(rep["kernel_audit"]["olean_state"], "fresh");

        for o in [
            outcome(S::Missing, true, 1, &[]),
            outcome(S::Stale, true, 1, &[]),
            outcome(S::Tampered, true, 1, &[]),
            outcome(S::Fresh, false, 1, &[]),
            outcome(S::Fresh, true, 0, &[]),
            outcome(
                S::Fresh,
                true,
                1,
                &["[TurboLean.KernelGate] custom axiom `a`"],
            ),
            KernelAuditOutcome::unresolved("no project"),
        ] {
            let mut rep = serde_json::json!({"ok": true});
            o.attach(&mut rep);
            assert_eq!(rep["ok"], false, "{rep}");
            assert_eq!(rep["kernel_audit"]["admitted"], false, "{rep}");
            assert_eq!(rep["kernel_violations"], serde_json::json!(o.violations));
        }
    }

    #[test]
    fn kernel_audit_rejection_fails_the_batch_aggregate() {
        let mut good = serde_json::json!({"ok": true, "status": "ok", "file": "A.lean",
            "total_specs_audited": 1, "tight_specs": 1});
        outcome(S::Fresh, true, 1, &[]).attach(&mut good);
        let mut bad = serde_json::json!({"ok": true, "status": "ok", "file": "B.lean",
            "total_specs_audited": 1, "tight_specs": 1});
        outcome(S::Stale, true, 1, &[]).attach(&mut bad);
        let agg = aggregate_audit_spec_reports(vec![good.clone(), bad], None, None, Instant::now());
        assert_eq!(agg["ok"], false, "{agg}");
        assert_eq!(agg["kernel_audit"]["rejected"], 1);
        let agg_ok =
            aggregate_audit_spec_reports(vec![good.clone(), good], None, None, Instant::now());
        assert_eq!(agg_ok["ok"], true, "{agg_ok}");
        assert_eq!(agg_ok["kernel_audit"]["admitted"], 2);
    }

    #[test]
    fn kernel_key_is_strict_toml() {
        let raw: RawAuditSpecSection = toml::from_str("kernel = true").unwrap();
        assert!(raw.into_policy_config().unwrap().kernel);
        assert!(toml::from_str::<RawAuditSpecSection>("kernal = true").is_err());
        assert!(!AuditSpecPolicyConfig::default().kernel);
    }

    #[test]
    fn kernel_audit_apply_reply_rejects_violations_sorry_and_mismatched_audited() {
        let fresh_outcome = || KernelAuditOutcome {
            module: Some("App.Main".into()),
            olean: None,
            state: S::Fresh,
            reader_ok: false,
            audited_modules: 0,
            violations: Vec::new(),
            error: None,
        };

        // Positive control: clean exact reply admits.
        let mut clean = fresh_outcome();
        clean.apply_reply(
            "App.Main",
            crate::zygote::ZygoteAuditModulesReply {
                ok: true,
                audited: Some(vec!["App.Main".into()]),
                ..Default::default()
            },
        );
        let mut rep = serde_json::json!({"ok": true});
        clean.attach(&mut rep);
        assert_eq!(rep["ok"], true);
        assert_eq!(rep["kernel_audit"]["admitted"], true);

        // Negative controls: `ok: true` with violations, `used_sorry`, `sorry_decls`,
        // or missing/mismatched/extra `audited` entries must ALL fail closed.
        let bad_replies = [
            (
                "ok:true with non-empty violations",
                crate::zygote::ZygoteAuditModulesReply {
                    ok: true,
                    audited: Some(vec!["App.Main".into()]),
                    violations: vec!["[TurboLean.KernelGate] custom axiom `a`".into()],
                    ..Default::default()
                },
            ),
            (
                "used_sorry:true with ok:true",
                crate::zygote::ZygoteAuditModulesReply {
                    ok: true,
                    audited: Some(vec!["App.Main".into()]),
                    used_sorry: true,
                    ..Default::default()
                },
            ),
            (
                "non-empty sorry_decls with ok:true",
                crate::zygote::ZygoteAuditModulesReply {
                    ok: true,
                    audited: Some(vec!["App.Main".into()]),
                    sorry_decls: vec!["App.Main.t".into()],
                    ..Default::default()
                },
            ),
            (
                "mismatched audited module name",
                crate::zygote::ZygoteAuditModulesReply {
                    ok: true,
                    audited: Some(vec!["App.Other".into()]),
                    ..Default::default()
                },
            ),
            (
                "extra audited entry alongside requested module",
                crate::zygote::ZygoteAuditModulesReply {
                    ok: true,
                    audited: Some(vec!["App.Main".into(), "App.Other".into()]),
                    ..Default::default()
                },
            ),
            (
                "duplicate audited entries",
                crate::zygote::ZygoteAuditModulesReply {
                    ok: true,
                    audited: Some(vec!["App.Main".into(), "App.Main".into()]),
                    ..Default::default()
                },
            ),
            (
                "missing audited field",
                crate::zygote::ZygoteAuditModulesReply {
                    ok: true,
                    audited: None,
                    ..Default::default()
                },
            ),
        ];

        for (label, reply) in bad_replies {
            let mut o = fresh_outcome();
            o.apply_reply("App.Main", reply);
            let mut rep = serde_json::json!({"ok": true});
            o.attach(&mut rep);
            assert!(!o.reader_ok, "{label}: reader_ok must be false");
            assert_eq!(rep["ok"], false, "{label}: {rep}");
            assert_eq!(rep["kernel_audit"]["admitted"], false, "{label}: {rep}");
        }
    }
}

#[cfg(test)]
mod lexer_tests {
    use super::*;

    #[test]
    fn cert_checker_diagnostic_is_not_a_theorem() {
        let src = r#"
/-!
Checker fixture: comments and diagnostics mentioning `theorem` / `lemma`
(e.g. `the referenced formal theorem or validation rule`) must not be lexed
as top-level theorem declarations.
-/
def checkTheoremRef (ref : String) (registered : Bool) : Except String Unit :=
  if registered then
    .ok ()
  else
    .error s!"certificate claims verified status, but theorem '{ref}' is not in verifiedTheoremRegistry"

/-- Emit a complete zero-dependency theorem declaration and JSON receipt. -/
def formatReceipt (name : String) : String :=
  s!"theorem {name} : True := by trivial"
"#;
        assert!(extract_all_lean_theorems(src, None).is_empty());
    }

    #[test]
    fn theorem_lexer_skips_strings_and_nested_comments() {
        let src = r#"
def quote : Char := '"'
def message (x : String) := s!"claims a theorem '{x}' is missing"
def escaped := "quote: \" theorem fake : False := by contradiction"
-- theorem lineComment : False := by contradiction
/- theorem blockComment : False := by
  /- lemma nestedComment : False := by contradiction -/
  contradiction -/
theorem actual (x : Nat) : x = x := by rfl
lemma actualToo : True := by trivial
"#;
        let decls = extract_all_lean_theorems(src, None);
        assert_eq!(
            decls.iter().map(|d| d.name.as_str()).collect::<Vec<_>>(),
            ["actual", "actualToo"]
        );
        assert!(extract_all_lean_theorems(src, Some("fake")).is_empty());
        let large_src = format!("{}{}", " ".repeat(9000), src);
        assert!(extract_decls_fast(&large_src, Some("fake")).is_empty());
        assert_eq!(
            extract_decls_fast(&large_src, Some("actual"))[0].name,
            "actual"
        );
    }

    fn assert_only_actual(prefix: &str) {
        let src = format!("{prefix}\ntheorem actual : True := by trivial\n");
        let clean = strip_audit_comments(&src);
        assert_eq!(clean.len(), src.len());
        assert_eq!(clean.matches('\n').count(), src.matches('\n').count());
        for text in [&src, &clean] {
            let decls = extract_all_lean_theorems(text, None);
            assert_eq!(
                decls.iter().map(|d| d.name.as_str()).collect::<Vec<_>>(),
                ["actual"],
                "source: {text}"
            );
            assert_eq!(decls[0].prop_str, "True");
        }
        let large = format!("{}{src}", " ".repeat(9000));
        assert!(extract_decls_fast(&large, Some("fake")).is_empty());
        assert_eq!(extract_decls_fast(&large, Some("actual"))[0].name, "actual");
    }

    #[test]
    fn raw_embedded_quote_does_not_create_a_theorem() {
        assert_only_actual(
            r##"def message := r#"quoted " theorem fake : False := by contradiction"#"##,
        );
    }

    #[test]
    fn raw_trailing_backslash_does_not_hide_a_theorem() {
        assert_only_actual(r##"def message := r#"text\"#"##);
    }

    #[test]
    fn raw_two_hashes_require_the_full_closing_delimiter() {
        assert_only_actual(
            r###"def message := r##"text"# "theorem fake : False := by contradiction"##"###,
        );
    }

    #[test]
    fn raw_strings_support_any_hash_count_and_literal_backslashes() {
        for count in [0, 1, 2, 3, 16, 64] {
            let hashes = "#".repeat(count);
            assert_only_actual(&format!(
                "def message := r{hashes}\"theorem fake : False := by contradiction\\\"{hashes}"
            ));
        }
    }

    #[test]
    fn raw_comment_markers_are_preserved_by_audit_stripping() {
        for prefix in [
            r##"def message := r#"quoted " -- theorem fake : False := by contradiction"#"##,
            r##"def message := r#"quoted " /- theorem fake : False := by contradiction"#"##,
            r###"def message := r##"quoted "# /- -- theorem fake : False := by contradiction"##"###,
        ] {
            assert_eq!(strip_audit_comments(prefix), prefix);
            assert_only_actual(prefix);
        }
    }

    #[test]
    fn audit_lexer_handles_regular_strings_and_character_literals() {
        assert_only_actual(
            r##"
def quote : Char := '"'
def apostrophe : Char := '\''
def slash : Char := '\\'
def unicode : Char := 'λ'
def message := "escaped \" theorem fake : False := by contradiction -- /-"
def diagnostic (x : String) := s!"theorem '{x}' is missing"
"##,
        );
    }

    #[test]
    fn audit_lexer_skips_line_nested_block_and_doc_comments() {
        assert_only_actual(
            r##"
-- r#" '"' theorem fake : False := by contradiction
/- " r#" theorem fake : False := by contradiction
   /- lemma fake : False := by contradiction -/ -/
/-- theorem fake : False := by contradiction /- nested -/ -/
/-! lemma fake : False := by contradiction -/
"##,
        );
        let src = "-- λ theorem fake\n/- α\n /- β -/ -/";
        assert_eq!(
            strip_audit_comments(src),
            src.chars()
                .map(|c| {
                    if c == '\n' {
                        "\n".to_string()
                    } else {
                        " ".repeat(c.len_utf8())
                    }
                })
                .collect::<String>()
        );
    }

    #[test]
    fn theorem_literals_do_not_change_binder_or_statement_boundaries() {
        let src = r##"
theorem actual (x : String := r#") theorem fake : False :="#) :
  r#":= theorem fake : False :="# = r#":= theorem fake : False :="# := by rfl
theorem actualToo : True := by trivial
"##;
        let decls = extract_all_lean_theorems(src, None);
        assert_eq!(
            decls.iter().map(|d| d.name.as_str()).collect::<Vec<_>>(),
            ["actual", "actualToo"]
        );
        assert_eq!(
            decls[0].prop_str,
            r##"r#":= theorem fake : False :="# = r#":= theorem fake : False :="#"##
        );
    }

    #[test]
    fn unterminated_literals_and_comments_do_not_expose_theorems() {
        for src in [
            "\"theorem fake : False := by contradiction",
            "r###\"theorem fake : False := by contradiction\"##",
            "/- theorem fake : False := by contradiction /- nested -/",
        ] {
            assert!(extract_all_lean_theorems(src, None).is_empty());
        }
    }

    #[test]
    fn audit_spec_qualifies_namespaced_theorems_and_filters() {
        let src = r#"
namespace A
section Hidden
def msg := "
end A
"
theorem bad (n : Nat) : True := by trivial
theorem «good.one» (n : Nat) : n + 0 = n := by simp
end Hidden
end A
theorem bad (n : Nat) : n = n := by rfl
"#;
        let all = extract_decls_fast(src, None);
        assert_eq!(
            all.iter().map(|d| d.name.as_str()).collect::<Vec<_>>(),
            ["A.bad", "A.«good.one»", "bad"]
        );
        let a_bad = audit_spec_file_or_source(Path::new("NsAudit.lean"), Some(src), Some("A.bad"));
        assert_eq!(a_bad["ok"].as_bool(), Some(false));
        assert_eq!(a_bad["total_specs_audited"].as_u64(), Some(1));
        assert_eq!(a_bad["trivial_specs"].as_u64(), Some(1));

        let root_bad =
            audit_spec_file_or_source(Path::new("NsAudit.lean"), Some(src), Some("_root_.bad"));
        assert_eq!(root_bad["total_specs_audited"].as_u64(), Some(1));
        assert_eq!(root_bad["specs"][0]["decl"].as_str(), Some("bad"));

        let good =
            audit_spec_file_or_source(Path::new("NsAudit.lean"), Some(src), Some("A.«good.one»"));
        assert_eq!(good["ok"].as_bool(), Some(true));
        assert_eq!(good["total_specs_audited"].as_u64(), Some(1));
    }

    #[test]
    fn audit_spec_canonical_temp_cache_coupled_injectivity_and_pairwise_boundary_probe() {
        #[cfg(unix)]
        {
            let root = std::env::temp_dir().join(format!(
                "turbo_audit_symlink_tmp_{}_{}",
                std::process::id(),
                crate::pack::next_tmp_id()
            ));
            let real_tmp = root.join("real_tmp");
            let sym_tmp = root.join("sym_tmp");
            fs::create_dir_all(&real_tmp).unwrap();
            std::os::unix::fs::symlink(&real_tmp, &sym_tmp).unwrap();
            let _env_guard = crate::pack::tests::env_test_lock()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let prev_home = std::env::var_os("TURBO_LEAN_HOME");
            let prev_xdg = std::env::var_os("XDG_CACHE_HOME");
            let prev_user_home = std::env::var_os("HOME");
            let prev_tmp = std::env::var_os("TMPDIR");
            std::env::remove_var("TURBO_LEAN_HOME");
            std::env::remove_var("XDG_CACHE_HOME");
            std::env::remove_var("HOME");
            std::env::set_var("TMPDIR", &sym_tmp);
            let cache_dir = resolve_audit_spec_cache_dir();
            match prev_home {
                Some(v) => std::env::set_var("TURBO_LEAN_HOME", v),
                None => std::env::remove_var("TURBO_LEAN_HOME"),
            }
            match prev_xdg {
                Some(v) => std::env::set_var("XDG_CACHE_HOME", v),
                None => std::env::remove_var("XDG_CACHE_HOME"),
            }
            match prev_user_home {
                Some(v) => std::env::set_var("HOME", v),
                None => std::env::remove_var("HOME"),
            }
            match prev_tmp {
                Some(v) => std::env::set_var("TMPDIR", v),
                None => std::env::remove_var("TMPDIR"),
            }
            assert!(
                cache_dir.is_some(),
                "resolve_audit_spec_cache_dir must canonicalize symlinked TMPDIR before private-dir check"
            );
            let _ = fs::remove_dir_all(&root);
        }

        // Coupled injectivity equality (`encode x = encode y -> x = y`) is non-vacuous & tight,
        // not falsely rejected as a definitional lowering tautology.
        let inj_src = "\
def encode (n : Nat) : Nat := n + 1
theorem encode_injective (x y : Nat) (h : encode x = encode y) : x = y := by
  unfold encode at h
  omega
";
        let inj_rep = audit_spec_file_or_source(
            Path::new("InjectivityProbe.lean"),
            Some(inj_src),
            Some("encode_injective"),
        );
        assert_eq!(inj_rep["ok"].as_bool(), Some(true), "{inj_rep}");
        assert_eq!(inj_rep["tight_specs"].as_u64(), Some(1), "{inj_rep}");
        assert_eq!(inj_rep["trivial_specs"].as_u64(), Some(0), "{inj_rep}");

        // Pairwise distinct boundary probing (`(1, 2)`) certifies preconditions like `0 < x ∧ x < y`.
        let pair_src = "\
theorem strict_chain_step (x y : Nat) (hx : 0 < x) (hxy : x < y) : 2 ≤ y := by
  omega
";
        let pair_rep = audit_spec_file_or_source(
            Path::new("PairwiseBoundaryProbe.lean"),
            Some(pair_src),
            Some("strict_chain_step"),
        );
        assert_eq!(pair_rep["ok"].as_bool(), Some(true), "{pair_rep}");
        assert_eq!(pair_rep["vacuous_specs"].as_u64(), Some(0), "{pair_rep}");
        assert_eq!(pair_rep["tight_specs"].as_u64(), Some(1), "{pair_rep}");

        // Transitive multi-hop delta unfolding (up to 16 hops with cycle detection) catches
        // 10-hop local `def`/`abbrev` chains hiding vacuous preconditions or trivial postconditions.
        let ten_hop_src = "\
def h0 (x : Nat) : Prop := x < 0
def h1 (x : Nat) : Prop := h0 x
def h2 (x : Nat) : Prop := h1 x
def h3 (x : Nat) : Prop := h2 x
def h4 (x : Nat) : Prop := h3 x
def h5 (x : Nat) : Prop := h4 x
def h6 (x : Nat) : Prop := h5 x
def h7 (x : Nat) : Prop := h6 x
def h8 (x : Nat) : Prop := h7 x
def h9 (x : Nat) : Prop := h8 x
theorem ten_hop_vacuous (x : Nat) (h : h9 x) : x = x + 1 := by
  unfold h9 h8 h7 h6 h5 h4 h3 h2 h1 h0 at h
  omega
";
        let ten_hop_rep = audit_spec_file_or_source(
            Path::new("TenHopVacuous.lean"),
            Some(ten_hop_src),
            Some("ten_hop_vacuous"),
        );
        assert_eq!(ten_hop_rep["ok"].as_bool(), Some(false), "{ten_hop_rep}");
        assert_eq!(
            ten_hop_rep["vacuous_specs"].as_u64(),
            Some(1),
            "{ten_hop_rep}"
        );
    }

    #[test]
    fn audit_spec_toml_strict_table_accepts_known_keys() {
        let cfg = AuditSpecPolicyConfig::try_parse_config_str(
            "[audit_spec]\npolicy = \"default\"\nreject_identity_stubs = true\nforbid_decl_kinds = [\"axiom\"]\n",
        )
        .expect("a strict `[audit_spec]` table with known keys must parse")
        .expect("`[audit_spec]` table must yield a config");
        assert!(cfg.reject_identity_stubs);
        assert_eq!(cfg.forbid_decl_kinds, vec!["axiom"]);
    }

    #[test]
    fn audit_spec_toml_typo_key_fails_closed() {
        let err = AuditSpecPolicyConfig::try_parse_config_str(
            "[audit_spec]\npolicy = \"default\"\nreject_identity_stub = true\n",
        )
        .expect_err("a misspelled `[audit_spec]` key must fail closed, never be silently ignored");
        let msg = format!("{err:#}");
        assert!(
            msg.contains("reject_identity_stub"),
            "clear error must name the unknown key: {msg}"
        );
    }

    #[test]
    fn audit_spec_toml_typo_key_wrappers_fail_closed() {
        let typo_toml = "[audit_spec]\npolicy = \"default\"\nreject_identity_stub = true\n";
        // The convenience parse wrapper must fail closed on the same typo key
        // instead of silently flattening the error into `None` (fail-open).
        let wrapper = std::panic::catch_unwind(|| {
            AuditSpecPolicyConfig::parse_config_str(typo_toml)
        });
        match wrapper {
            Ok(Some(cfg)) => panic!("typo-key config silently parsed as {cfg:?}"),
            Ok(None) => {
                panic!("parse_config_str silently ignored a typo key in [audit_spec]")
            }
            Err(payload) => {
                let msg = panic_message(&payload);
                assert!(
                    msg.contains("reject_identity_stub"),
                    "fail-closed error must name the typo key, got: {msg}"
                );
            }
        }

        // The file-based convenience loader must not silently degrade a
        // project config with a typo key to the default policy.
        let root = std::env::temp_dir().join(format!(
            "turbo_a1_audit_spec_typo_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&root).unwrap();
        let spec = root.join("Spec.lean");
        fs::write(&spec, "theorem good_spec (n : Nat) (h : n > 0) : n >= 1 := by omega\n").unwrap();
        fs::write(root.join("turbo-lean.toml"), typo_toml).unwrap();
        let loaded = std::panic::catch_unwind(|| {
            AuditSpecPolicyConfig::load_for_target(&spec, None, None, &[], &[])
        });
        match loaded {
            Ok(cfg) => {
                let _ = fs::remove_dir_all(&root);
                panic!(
                    "load_for_target silently degraded a typo'd turbo-lean.toml to default policy {:?}",
                    cfg.policy
                )
            }
            Err(_) => {}
        }
        let _ = fs::remove_dir_all(&root);
    }

    fn panic_message(payload: &Box<dyn std::any::Any + Send>) -> String {
        payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or("")
            .to_string()
    }

    #[test]
    fn audit_spec_project_toml_near_miss_table_name_fails_closed() {
        for name in ["audit_specs", "audit-spce", "auditspecs"] {
            let err = AuditSpecPolicyConfig::try_parse_config_str(&format!("[{name}]\nx = 1\n"))
                .expect_err("a near-miss `[audit_spec]` table name in a project config must fail closed, never be silently ignored");
            let msg = format!("{err:#}");
            assert!(
                msg.contains(name),
                "clear error must name the near-miss table `{name}`: {msg}"
            );
        }
    }

    #[test]
    fn audit_spec_project_toml_unrelated_tables_still_accepted() {
        let cfg = AuditSpecPolicyConfig::try_parse_config_str(
            "[axioms]\nallow = [\"*._native.bv_decide.ax_*\"]\n\n[csimp]\nallow = []\n",
        )
        .expect("unrelated top-level tables in a project config must still be accepted");
        assert!(cfg.is_none(), "no `[audit_spec]` table means no config");
    }

    #[test]
    fn audit_spec_dedicated_toml_sibling_top_level_keys_fail_closed() {
        for (extra, name) in [("[unrelated]\nx = 1\n", "unrelated"), ("stray = true\n", "stray")] {
            let text = format!("[audit_spec]\npolicy = \"default\"\n{extra}");
            let err = AuditSpecPolicyConfig::try_parse_config_str_mode(&text, true).expect_err(
                "a dedicated audit-spec config with top-level entries beside `[audit_spec]` must fail closed, never be silently ignored",
            );
            let msg = format!("{err:#}");
            assert!(
                msg.contains(name),
                "clear error must name the sibling entry `{name}`: {msg}"
            );
        }
    }

    #[test]
    fn audit_spec_json_sibling_top_level_keys_fail_closed() {
        for (extra, name) in [
            ("\"unrelated\": true", "unrelated"),
            ("\"stray\": {\"allow\": []}", "stray"),
            ("\"audit_specs\": true", "audit_specs"),
        ] {
            let text =
                format!("{{\"audit_spec\": {{\"policy\": \"default\"}}, {extra}}}");
            let err = AuditSpecPolicyConfig::try_parse_config_str(&text).expect_err(
                "a JSON audit-spec config with top-level entries beside the `audit_spec`/`audit-spec` object must fail closed, never be silently ignored",
            );
            let msg = format!("{err:#}");
            assert!(
                msg.contains(name),
                "clear error must name the sibling entry `{name}`: {msg}"
            );
        }

        // A near-miss with no exact `audit_spec`/`audit-spec` key already fails
        // closed at the top level via `deny_unknown_fields`.
        let near = AuditSpecPolicyConfig::try_parse_config_str(
            "{\"audit-specs\": {\"policy\": \"default\"}}",
        )
        .expect_err("a near-miss `audit-specs` JSON key must fail closed");
        assert!(
            format!("{near:#}").contains("audit-specs"),
            "clear error must name the near-miss key: {near:#}"
        );

        // The file loader must fail closed on the same typo'd JSON config
        // instead of silently running the audit with the parsed policy.
        let root = std::env::temp_dir().join(format!(
            "turbo_a1j_audit_spec_json_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&root).unwrap();
        let spec = root.join("Spec.lean");
        fs::write(&spec, "theorem good_spec (n : Nat) (h : n > 0) : n >= 1 := by omega\n").unwrap();
        let cfg_path = root.join("audit-spec.json");
        fs::write(&cfg_path, "{\"audit_spec\": {\"policy\": \"default\"}, \"reject_identity_stub\": true}\n")
            .unwrap();
        let err = AuditSpecPolicyConfig::try_load_for_target(
            &spec,
            None,
            Some(&cfg_path),
            &[],
            &[],
        )
        .expect_err(
            "a JSON config whose top level has an entry beside `audit_spec` must fail closed in the loader",
        );
        let msg = format!("{err:#}");
        assert!(
            msg.contains("reject_identity_stub"),
            "fail-closed loader error must name the sibling key, got: {msg}"
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn audit_spec_path_rules_typo_key_error_names_the_key() {
        for text in [
            "[audit_spec]\n[[audit_spec.path_rules]]\nglob_pattern = \"src/**\"\nforbid_decl_kind = [\"axiom\"]\n",
            "[audit_spec]\n[audit_spec.path_rules.\"src/**\"]\nforbid_decl_kind = [\"axiom\"]\n",
        ] {
            let err = AuditSpecPolicyConfig::try_parse_config_str(text).expect_err(
                "a typo key inside path_rules must fail closed",
            );
            let msg = format!("{err:#}");
            assert!(
                msg.contains("forbid_decl_kind"),
                "error must name the offending key `forbid_decl_kind`: {msg}"
            );
        }
    }

    #[test]
    fn audit_spec_dedicated_empty_config_fails_closed() {
        let err = AuditSpecPolicyConfig::try_parse_config_str_mode("", true).expect_err(
            "an empty dedicated audit-spec config file must fail closed instead of being silently skipped during discovery",
        );
        let msg = format!("{err:#}");
        assert!(msg.contains("empty"), "clear error must say the config is empty: {msg}");
    }

    #[test]
    fn audit_spec_project_empty_config_still_yields_none() {
        let cfg = AuditSpecPolicyConfig::try_parse_config_str_mode("", false)
            .expect("an empty project turbo-lean.toml without `[audit_spec]` stays valid");
        assert!(cfg.is_none(), "no `[audit_spec]` table means no config");
    }

    #[test]
    fn audit_spec_path_rules_valid_map_and_list_still_accepted() {
        let map_form = "[audit_spec]\n[audit_spec.path_rules.\"src/**\"]\nforbid_decl_kinds = [\"axiom\"]\n";
        let cfg = AuditSpecPolicyConfig::try_parse_config_str(map_form)
            .expect("valid map-form path_rules must keep parsing")
            .expect("config expected");
        assert_eq!(cfg.path_rules.len(), 1);
        assert_eq!(cfg.path_rules[0].glob_pattern, "src/**");
        let list_form = "[audit_spec]\n[[audit_spec.path_rules]]\nglob_pattern = \"lean/**/Proofs/**\"\nallow_decl_names = [\"SymExpr\"]\n";
        let cfg = AuditSpecPolicyConfig::try_parse_config_str(list_form)
            .expect("valid list-form path_rules must keep parsing")
            .expect("config expected");
        assert_eq!(cfg.path_rules.len(), 1);
        assert_eq!(cfg.path_rules[0].glob_pattern, "lean/**/Proofs/**");
    }

    #[test]
    fn audit_spec_dedicated_toml_section_alone_still_accepted() {
        let cfg = AuditSpecPolicyConfig::try_parse_config_str_mode(
            "[audit_spec]\npolicy = \"default\"\n",
            true,
        )
        .expect("a dedicated config holding only `[audit_spec]` must keep parsing");
        assert!(cfg.is_some(), "the `[audit_spec]` table must yield a config");
    }
}


