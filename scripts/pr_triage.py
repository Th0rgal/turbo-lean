#!/usr/bin/env python3
"""Zero-checkout PR triage engine & reusable workflow sync verifier for turbo-lean.

Reads PR metadata, patches, base-SHA `turbo-lean.toml`, base-SHA `ROADMAP.md`
(`<!-- active-globs: ... -->`), and open sibling PR files strictly via the
GitHub REST API (`gh api`) with ZERO `actions/checkout` steps, so
`pull_request_target` never checks out or executes untrusted fork code.

CLI modes:
  - `python3 scripts/pr_triage.py --self-test`
  - `python3 scripts/pr_triage.py --check-workflow-sync`
  - `python3 scripts/pr_triage.py --sync-workflow`
  - `python3 scripts/pr_triage.py --run-from-env` (used inside GitHub Actions)
"""
from __future__ import annotations

# === BEGIN EMBEDDED PR TRIAGE ENGINE ===
import argparse
import base64
import dataclasses
import json
import os
import re
import subprocess
import sys
import tomllib
import urllib.parse
from pathlib import Path
from typing import Any, Callable

STICKY_COMMENT_MARKER = "<!-- turbo-lean-pr-triage -->"

TRUST_TIER_DOCS_ONLY = "docs_only"
TRUST_TIER_MECHANICAL_ONLY = "mechanical_only"
TRUST_TIER_SPEC_OR_TCB_DELTA = "spec_or_tcb_delta"

DEFAULT_MAX_MECHANICAL_NET_LOC = 400
DEFAULT_MAX_MECHANICAL_FILES = 12

IMPLICIT_PROTECTED_PATHS: tuple[str, ...] = (
    "turbo-lean.toml",
    "**/turbo-lean.toml",
    ".github/**",
    "CODEOWNERS",
    ".github/CODEOWNERS",
    "TRUSTED.md",
    "**/TRUSTED.md",
    "lean-toolchain",
    "**/lean-toolchain",
    "lakefile.lean",
    "**/lakefile.lean",
    "lakefile.toml",
    "**/lakefile.toml",
    "lake-manifest.json",
    "**/lake-manifest.json",
    "Cargo.toml",
    "**/Cargo.toml",
    "Cargo.lock",
    "**/Cargo.lock",
    "build.rs",
    "**/build.rs",
    "**/*.c",
    "**/*.h",
    "c/**",
    "CMakeLists.txt",
    "**/CMakeLists.txt",
    "Makefile",
    "**/Makefile",
    "Dockerfile*",
    "**/Dockerfile*",
    "flake.nix",
    "flake.lock",
    "*.sh",
    "**/*.sh",
    "**/Kernel.lean",
    "**/Spec.lean",
    "**/Spec/**",
    "Spec/**",
)

DOC_PATH_GLOBS: tuple[str, ...] = (
    "*.md",
    "**/*.md",
    "docs/**",
    "SPEC_CARDS/**",
    "roadmap/**",
    "LICENSE*",
    "**/LICENSE*",
)

SPEC_JUSTIFICATION_TAGS: tuple[str, ...] = (
    "spec:bug-gap",
    "spec:simplify",
    "spec:relax-constraint",
)

MANAGED_LABELS: tuple[tuple[str, str, str], ...] = (
    ("tier:docs-only", "0e8a16", "Non-protected documentation changes only"),
    (
        "tier:mechanical-only",
        "1d76db",
        "Proof-body or mechanical implementation changes with 0 spec/TCB delta",
    ),
    (
        "tier:spec-or-tcb-delta",
        "b60205",
        "Touches protected paths, TCB/build config, or Lean declaration signatures",
    ),
    ("size:XS", "c2e0c6", "Extra-small diff (<= 25 changed lines)"),
    ("size:S", "bfdadc", "Small diff (26-100 changed lines)"),
    ("size:M", "fef2c0", "Medium diff (101-400 changed lines)"),
    ("size:L", "f9d0c4", "Large diff (401-1000 changed lines)"),
    ("size:XL", "e99695", "Extra-large diff (> 1000 changed lines)"),
    ("win:net-deletion", "2cbe4e", "Net LOC reduction across non-doc files"),
    (
        "ready:fast-track",
        "0075ca",
        "Clean non-draft fork PR eligible for fast-track review and merge",
    ),
    (
        "warn:anti-slop",
        "d93f0b",
        "Mechanical PR exceeds LOC/file budget or adds Lean option/attribute escalations",
    ),
    (
        "warn:active-overlap",
        "fbca04",
        "Overlaps active ROADMAP.md globs or another open sibling PR",
    ),
    (
        "needs:spec-brief",
        "d73a4a",
        "Spec/TCB delta PR requires spec:bug-gap|spec:simplify|spec:relax-constraint + Spec Brief",
    ),
)

MANAGED_LABEL_NAMES: frozenset[str] = frozenset(name for name, _, _ in MANAGED_LABELS)


def normalize_rel_path(raw: str) -> str:
    s = raw.strip().replace("\\", "/")
    while s.startswith("./"):
        s = s[2:]
    return s.lstrip("/")


def _segment_glob_match(pat: str, seg: str) -> bool:
    m, n = len(pat), len(seg)
    dp = [[False] * (n + 1) for _ in range(m + 1)]
    dp[0][0] = True
    for i in range(1, m + 1):
        if pat[i - 1] == "*":
            dp[i][0] = dp[i - 1][0]
    for i in range(1, m + 1):
        p_ch = pat[i - 1]
        for j in range(1, n + 1):
            if p_ch == "*":
                dp[i][j] = dp[i - 1][j] or dp[i][j - 1]
            elif p_ch == "?":
                dp[i][j] = dp[i - 1][j - 1]
            else:
                dp[i][j] = (p_ch == seg[j - 1]) and dp[i - 1][j - 1]
    return dp[m][n]


def path_glob_match(pattern: str, path: str) -> bool:
    norm_pat = normalize_rel_path(pattern)
    norm_path = normalize_rel_path(path)
    if not norm_pat or not norm_path:
        return False
    pat_segs = [s for s in norm_pat.split("/") if s]
    path_segs = [s for s in norm_path.split("/") if s]
    m, n = len(pat_segs), len(path_segs)
    dp = [[False] * (n + 1) for _ in range(m + 1)]
    dp[0][0] = True
    for i in range(1, m + 1):
        if pat_segs[i - 1] == "**":
            dp[i][0] = dp[i - 1][0]
    for i in range(1, m + 1):
        p_seg = pat_segs[i - 1]
        for j in range(1, n + 1):
            if p_seg == "**":
                dp[i][j] = dp[i - 1][j] or dp[i][j - 1]
            elif _segment_glob_match(p_seg, path_segs[j - 1]):
                dp[i][j] = dp[i - 1][j - 1]
    return dp[m][n]


DOC_SUBDIR_ALLOWED_EXTS: tuple[str, ...] = (
    ".md",
    ".txt",
    ".rst",
    ".adoc",
    ".svg",
    ".png",
    ".jpg",
    ".jpeg",
    ".gif",
    ".webp",
    ".pdf",
    ".bib",
    ".tex",
)


def _is_plain_license_filename(norm_path: str) -> bool:
    fname = norm_path.rsplit("/", 1)[-1]
    if not _segment_glob_match("LICENSE*", fname):
        return False
    if "." not in fname:
        return True
    ext = fname.rsplit(".", 1)[-1].lower()
    return ext in ("md", "txt", "rst", "adoc", "mit", "apache", "bsd")


def is_doc_path(rel_path: str) -> bool:
    norm = normalize_rel_path(rel_path)
    if not norm:
        return False
    if path_glob_match("*.md", norm) or path_glob_match("**/*.md", norm):
        return True
    if (
        path_glob_match("LICENSE*", norm) or path_glob_match("**/LICENSE*", norm)
    ) and _is_plain_license_filename(norm):
        return True
    if (
        path_glob_match("docs/**", norm)
        or path_glob_match("SPEC_CARDS/**", norm)
        or path_glob_match("roadmap/**", norm)
    ) and norm.lower().endswith(DOC_SUBDIR_ALLOWED_EXTS):
        return True
    return False


@dataclasses.dataclass(frozen=True)
class VerifyPolicyConfig:
    protected_paths: tuple[str, ...] = ()
    max_mechanical_net_loc: int | None = None
    max_mechanical_files: int | None = None
    parse_error: str | None = None

    def effective_protected_paths(self) -> list[str]:
        seen: set[str] = set()
        out: list[str] = []
        for pat in (*IMPLICIT_PROTECTED_PATHS, *self.protected_paths):
            norm = normalize_rel_path(pat)
            if norm and norm not in seen:
                seen.add(norm)
                out.append(norm)
        return out


def parse_verify_policy_toml(toml_text: str | None) -> VerifyPolicyConfig:
    if toml_text is None or not toml_text.strip():
        return VerifyPolicyConfig()
    try:
        parsed = tomllib.loads(toml_text)
    except Exception as exc:
        return VerifyPolicyConfig(parse_error=f"Invalid base turbo-lean.toml: {exc}")
    verify = parsed.get("verify")
    if verify is None:
        return VerifyPolicyConfig()
    if not isinstance(verify, dict):
        return VerifyPolicyConfig(parse_error="`[verify]` in base turbo-lean.toml must be a table")
    raw_paths = verify.get("protected_paths", [])
    if not isinstance(raw_paths, list) or not all(isinstance(x, str) for x in raw_paths):
        return VerifyPolicyConfig(
            parse_error="`[verify] protected_paths` must be an array of strings"
        )
    prot = tuple(normalize_rel_path(x) for x in raw_paths if normalize_rel_path(x))

    def _opt_nonneg_int(key: str) -> tuple[int | None, str | None]:
        if key not in verify:
            return None, None
        val = verify[key]
        if isinstance(val, bool) or not isinstance(val, int) or val < 0:
            return None, f"`[verify] {key}` must be a non-negative integer"
        return val, None

    max_loc, err1 = _opt_nonneg_int("max_mechanical_net_loc")
    if err1:
        return VerifyPolicyConfig(protected_paths=prot, parse_error=err1)
    max_files, err2 = _opt_nonneg_int("max_mechanical_files")
    if err2:
        return VerifyPolicyConfig(protected_paths=prot, parse_error=err2)
    return VerifyPolicyConfig(
        protected_paths=prot,
        max_mechanical_net_loc=max_loc,
        max_mechanical_files=max_files,
    )


ACTIVE_GLOBS_RE = re.compile(r"<!--\s*active-globs\s*:(.*?)-->", re.DOTALL | re.IGNORECASE)


def parse_roadmap_active_globs(roadmap_text: str | None) -> list[str]:
    if not roadmap_text:
        return []
    seen: set[str] = set()
    globs: list[str] = []
    for match in ACTIVE_GLOBS_RE.finditer(roadmap_text):
        body = match.group(1)
        for token in re.split(r"[,\n\r]+", body):
            cleaned = normalize_rel_path(token.strip().strip("`"))
            if cleaned and cleaned not in seen:
                seen.add(cleaned)
                globs.append(cleaned)
    return globs


def strip_lean_line_comment(line: str) -> str:
    in_str = False
    escaped = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            i += 1
        else:
            if ch == '"':
                in_str = True
                i += 1
            elif ch == "-" and i + 1 < n and line[i + 1] == "-":
                return line[:i]
            else:
                i += 1
    return line


def _has_lean_attr_token(code: str, attr_name: str) -> bool:
    pos = 0
    while True:
        idx = code.find("[", pos)
        if idx < 0:
            return False
        before = code[:idx]
        before_stripped = before.rstrip()
        is_attr_open = before.endswith("@") or bool(
            re.search(r"(?:^|[^A-Za-z0-9_])attribute$", before_stripped)
        )
        after = code[idx + 1 :]
        if is_attr_open:
            end = after.find("]")
            body = after[:end] if end >= 0 else after
            for entry in body.split(","):
                toks = entry.split()
                if not toks:
                    continue
                target = toks[1] if toks[0] in ("local", "scoped") and len(toks) > 1 else toks[0]
                if target == attr_name:
                    return True
        pos = idx + 1


def scan_lean_added_line_escalations(added_line: str) -> list[str]:
    code = strip_lean_line_comment(added_line).strip()
    if not code:
        return []
    flags: list[str] = []
    if "maxHeartbeats" in code:
        flags.append("maxHeartbeats")
    if "maxRecDepth" in code:
        flags.append("maxRecDepth")
    if "skipKernelTC" in code:
        flags.append("skipKernelTC")
    if "trustCompiler" in code:
        flags.append("trustCompiler")
    linter_idx = code.find("linter.")
    if linter_idx >= 0 and "false" in code[linter_idx + len("linter.") :]:
        flags.append("linter.false")
    if "@[implemented_by" in code or _has_lean_attr_token(code, "implemented_by"):
        flags.append("@[implemented_by")
    if "@[extern" in code or _has_lean_attr_token(code, "extern"):
        flags.append("@[extern")
    if "@[csimp" in code or _has_lean_attr_token(code, "csimp"):
        flags.append("@[csimp")
    return flags


def strip_lean_comments_and_strings_keep_structure(src: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments outside strings."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    escaped = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_str:
            out.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            i += 1
        else:
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


_LEAN_MODIFIERS = (
    r"(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+"
    r"|@\[[^\]\n]*\]\s*)*"
)
_LEAN_DECL_HEAD_RE = re.compile(
    rf"^(?P<indent>[ \t]*)(?P<mods>{_LEAN_MODIFIERS})"
    r"(?P<kind>theorem|lemma|def|abbrev|axiom|opaque|constant|structure|class|inductive|instance"
    r"|syntax|macro|macro_rules|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix)\b"
    r"\s*(?P<rest>.*)$"
)
_PROOF_DECL_KINDS = frozenset({"theorem", "lemma"})


def _find_top_level_assign(text: str) -> int:
    """Find top-level `:=` or `where` boundary outside nested brackets/strings."""
    paren = 0
    bracket = 0
    brace = 0
    in_str = False
    escaped = False
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in ("(", "⟨"):
            paren += 1
        elif ch in (")", "⟩"):
            paren = max(0, paren - 1)
        elif ch == "[":
            bracket += 1
        elif ch == "]":
            bracket = max(0, bracket - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        elif paren == 0 and bracket == 0 and brace == 0:
            if ch == ":" and i + 1 < n and text[i + 1] == "=":
                return i
            if (
                text.startswith("where", i)
                and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_"))
                and (i + 5 == n or not (text[i + 5].isalnum() or text[i + 5] == "_"))
            ):
                return i
            if ch == "|" and i > 0 and text[i - 1] in (" ", "\t", "\n"):
                return i
        i += 1
    return -1


def _normalize_ws(text: str) -> str:
    return " ".join(text.split())


def _extract_decl_name(rest: str, kind: str) -> str:
    s = rest.lstrip()
    if not s:
        return f"<{kind}>"
    if s.startswith("«"):
        end = s.find("»", 1)
        if end > 1:
            return s[: end + 1]
    m = re.match(r"^[A-Za-z_][A-Za-z0-9_'.?!]*", s)
    if m:
        return m.group(0)
    return s.split()[0][:32]


def extract_lean_declarations(source: str) -> dict[tuple[str, str, int], str]:
    """Extract normalized signatures (for theorem/lemma) or full declarations (for def/axiom/etc.)."""
    clean = strip_lean_comments_and_strings_keep_structure(source)
    lines = clean.splitlines()
    starts: list[tuple[int, int, str, str, str]] = []
    for idx, line in enumerate(lines):
        m = _LEAN_DECL_HEAD_RE.match(line)
        if m:
            indent_len = len(m.group("indent").expandtabs(2))
            mods = _normalize_ws(m.group("mods"))
            kind = m.group("kind")
            rest = m.group("rest")
            starts.append((idx, indent_len, mods, kind, rest))

    decls: dict[tuple[str, str, int], str] = {}
    counts: dict[tuple[str, str], int] = {}
    for pos, (start_line, indent_len, mods, kind, _) in enumerate(starts):
        end_line = starts[pos + 1][0] if pos + 1 < len(starts) else len(lines)
        block_lines: list[str] = [lines[start_line]]
        for ln in lines[start_line + 1 : end_line]:
            stripped = ln.strip()
            if not stripped:
                continue
            if re.match(r"^(?:end|namespace|section|open|variable|universe|#check|#eval|#print)\b", stripped):
                break
            block_lines.append(ln)
        block = "\n".join(block_lines)
        m_head = _LEAN_DECL_HEAD_RE.match(block_lines[0])
        rest_first = m_head.group("rest") if m_head else ""
        name = _extract_decl_name(rest_first, kind)
        key_base = (kind, name)
        occ = counts.get(key_base, 0)
        counts[key_base] = occ + 1

        if kind in _PROOF_DECL_KINDS:
            assign_idx = _find_top_level_assign(block)
            header = block[:assign_idx] if assign_idx >= 0 else block
            decls[(kind, name, occ)] = f"{mods} { _normalize_ws(header) }".strip()
        else:
            decls[(kind, name, occ)] = f"{mods} { _normalize_ws(block) }".strip()
    return decls


def detect_lean_signature_edits_from_full_sources(
    rel_path: str, base_src: str | None, head_src: str | None
) -> list[str]:
    base_decls = extract_lean_declarations(base_src or "")
    head_decls = extract_lean_declarations(head_src or "")
    edits: list[str] = []
    all_keys = sorted(set(base_decls) | set(head_decls))
    for kind, name, occ in all_keys:
        b_val = base_decls.get((kind, name, occ))
        h_val = head_decls.get((kind, name, occ))
        if b_val != h_val:
            suffix = " (added)" if b_val is None else (" (deleted)" if h_val is None else "")
            edits.append(f"{rel_path}::{kind} {name}{suffix}")
    return edits


_HUNK_HEADER_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+\d+(?:,\d+)? @@(?: (?P<ctx>.*))?$")
_TACTIC_LOCAL_BIND_RE = re.compile(r"^\s*(?:have|let|suffices|show|obtain|rcases|cases|match)\b")


def detect_lean_signature_edits_from_patch(rel_path: str, patch: str | None, status: str) -> list[str]:
    """Zero-checkout patch fallback for detecting `.lean` theorem/def/axiom signature edits."""
    if status in ("added", "removed") and not patch:
        return [f"{rel_path}::<file {status}>"]
    if patch is None:
        return [f"{rel_path}::<patch_unavailable>"]

    hunks: list[tuple[str, list[str], list[str]]] = []
    cur_ctx = ""
    old_lines: list[str] = []
    new_lines: list[str] = []
    in_hunk = False

    for raw in patch.splitlines():
        m_hunk = _HUNK_HEADER_RE.match(raw)
        if m_hunk:
            if in_hunk:
                hunks.append((cur_ctx, old_lines, new_lines))
            cur_ctx = (m_hunk.group("ctx") or "").strip()
            old_lines = []
            new_lines = []
            in_hunk = True
            continue
        if not in_hunk or raw.startswith("\\ No newline"):
            continue
        if raw.startswith("-") and not raw.startswith("---"):
            old_lines.append(raw[1:])
        elif raw.startswith("+") and not raw.startswith("+++"):
            new_lines.append(raw[1:])
        elif raw.startswith(" "):
            old_lines.append(raw[1:])
            new_lines.append(raw[1:])
    if in_hunk:
        hunks.append((cur_ctx, old_lines, new_lines))

    edits: list[str] = []
    for ctx, old_h, new_h in hunks:
        prefix = ""
        if ctx and _LEAN_DECL_HEAD_RE.match(ctx):
            first_old = next((ln for ln in old_h if ln.strip()), "")
            first_new = next((ln for ln in new_h if ln.strip()), "")
            if not _LEAN_DECL_HEAD_RE.match(first_old) and not _LEAN_DECL_HEAD_RE.match(first_new):
                if ":=" not in ctx and "where" not in ctx:
                    prefix = ctx + "\n"
        old_src = prefix + "\n".join(old_h)
        new_src = prefix + "\n".join(new_h)
        hunk_edits = detect_lean_signature_edits_from_full_sources(rel_path, old_src, new_src)
        for item in hunk_edits:
            if item not in edits:
                edits.append(item)

        # Guard against deep multi-line theorem headers where `theorem` was >3 lines above the hunk
        # and a line containing top-level `:=` had its pre-`:=` type/binder edited.
        if not hunk_edits:
            old_pre_assign = [
                _normalize_ws(strip_lean_line_comment(ln).split(":=", 1)[0])
                for ln in old_h
                if ":=" in strip_lean_line_comment(ln)
                and not _TACTIC_LOCAL_BIND_RE.match(strip_lean_line_comment(ln))
            ]
            new_pre_assign = [
                _normalize_ws(strip_lean_line_comment(ln).split(":=", 1)[0])
                for ln in new_h
                if ":=" in strip_lean_line_comment(ln)
                and not _TACTIC_LOCAL_BIND_RE.match(strip_lean_line_comment(ln))
            ]
            if old_pre_assign != new_pre_assign:
                marker = f"{rel_path}::<multiline_header_edit>"
                if marker not in edits:
                    edits.append(marker)
    return edits


def compute_size_label(total_changed_lines: int) -> str:
    if total_changed_lines <= 25:
        return "size:XS"
    if total_changed_lines <= 100:
        return "size:S"
    if total_changed_lines <= 400:
        return "size:M"
    if total_changed_lines <= 1000:
        return "size:L"
    return "size:XL"


_UNCHECKED_BOX_RE = re.compile(r"^\s*[-*+]\s*\[\s\]\s*")
_SPEC_BRIEF_HEADING_RE = re.compile(
    r"(?:^|\n)\s*(?:#{1,6}\s*|\*\*)?spec\s+brief(?:\*\*)?\s*:?(?P<after>.*)",
    re.IGNORECASE | re.DOTALL,
)


def evaluate_spec_brief(pr_body: str | None) -> tuple[bool, list[str], bool]:
    """Return `(is_valid, matched_justification_tags, has_spec_brief_section)`."""
    body = pr_body or ""
    active_lines = [
        ln for ln in body.splitlines() if not _UNCHECKED_BOX_RE.match(ln)
    ]
    active_text = "\n".join(active_lines)
    matched_tags = [tag for tag in SPEC_JUSTIFICATION_TAGS if tag in active_text]

    has_section = False
    m = _SPEC_BRIEF_HEADING_RE.search(active_text)
    if m:
        after_lines = [
            ln.strip()
            for ln in m.group("after").splitlines()
            if ln.strip() and not ln.strip().startswith("<!--")
        ]
        has_section = len(after_lines) > 0
    return (bool(matched_tags) and has_section), matched_tags, has_section


@dataclasses.dataclass
class PrFileDelta:
    filename: str
    status: str = "modified"
    additions: int = 0
    deletions: int = 0
    patch: str | None = None
    previous_filename: str | None = None
    base_content: str | None = None
    head_content: str | None = None


@dataclasses.dataclass
class SiblingPrInfo:
    number: int
    title: str
    author: str
    files: tuple[str, ...]


@dataclasses.dataclass
class TriageDecision:
    trust_tier: str
    tier_label: str
    size_label: str
    desired_managed_labels: list[str]
    touched_files: list[str]
    touched_protected_paths: list[str]
    signature_edits: list[str]
    lean_escalations: list[str]
    slop_flags: list[str]
    non_doc_files_changed: int
    non_doc_insertions: int
    non_doc_deletions: int
    non_doc_net_loc: int
    total_insertions: int
    total_deletions: int
    roadmap_overlaps: list[tuple[str, str]]
    sibling_overlaps: list[tuple[int, str, list[str]]]
    spec_brief_ok: bool
    spec_justification_tags: list[str]
    has_spec_brief_section: bool
    is_same_repo: bool
    is_fork: bool
    is_draft: bool
    clean_fast_track: bool
    should_arm_auto_merge: bool
    policy_parse_error: str | None = None


def evaluate_pr_triage(
    *,
    pr_number: int,
    pr_title: str,
    pr_body: str | None,
    is_draft: bool,
    is_same_repo: bool,
    files: list[PrFileDelta],
    base_toml_text: str | None,
    base_roadmap_text: str | None,
    sibling_prs: list[SiblingPrInfo],
    enable_auto_merge: bool = True,
    input_max_mechanical_net_loc: int = DEFAULT_MAX_MECHANICAL_NET_LOC,
    input_max_mechanical_files: int = DEFAULT_MAX_MECHANICAL_FILES,
) -> TriageDecision:
    del pr_title  # Title is rendered in summary only, never trusted for policy.
    policy = parse_verify_policy_toml(base_toml_text)
    effective_protected = policy.effective_protected_paths()

    max_net_loc = (
        policy.max_mechanical_net_loc
        if (
            policy.max_mechanical_net_loc is not None
            and input_max_mechanical_net_loc == DEFAULT_MAX_MECHANICAL_NET_LOC
        )
        else input_max_mechanical_net_loc
    )
    max_files = (
        policy.max_mechanical_files
        if (
            policy.max_mechanical_files is not None
            and input_max_mechanical_files == DEFAULT_MAX_MECHANICAL_FILES
        )
        else input_max_mechanical_files
    )

    touched_set: set[str] = set()
    for f in files:
        norm = normalize_rel_path(f.filename)
        if norm:
            touched_set.add(norm)
        if f.previous_filename:
            prev_norm = normalize_rel_path(f.previous_filename)
            if prev_norm:
                touched_set.add(prev_norm)
    touched_files = sorted(touched_set)

    def _matches_protected(rel: str) -> bool:
        lean_sub = rel[len("lean/") :] if rel.startswith("lean/") else None
        return any(
            path_glob_match(pat, rel) or (lean_sub is not None and path_glob_match(pat, lean_sub))
            for pat in effective_protected
        )

    touched_protected_paths = sorted(rel for rel in touched_files if _matches_protected(rel))
    protected_set = set(touched_protected_paths)

    def _is_non_protected_doc(rel: str) -> bool:
        if rel in protected_set:
            return False
        lean_sub = rel[len("lean/") :] if rel.startswith("lean/") else None
        return is_doc_path(rel) or (lean_sub is not None and is_doc_path(lean_sub))

    signature_edits: list[str] = []
    lean_escalation_pairs: set[tuple[str, str]] = set()
    non_doc_insertions = 0
    non_doc_deletions = 0
    total_insertions = 0
    total_deletions = 0

    for f in files:
        rel = normalize_rel_path(f.filename)
        if not rel:
            continue
        total_insertions += max(0, int(f.additions))
        total_deletions += max(0, int(f.deletions))
        prev_rel = normalize_rel_path(f.previous_filename) if f.previous_filename else None
        is_doc_entry = _is_non_protected_doc(rel) and (
            prev_rel is None or _is_non_protected_doc(prev_rel)
        )
        if not is_doc_entry:
            non_doc_insertions += max(0, int(f.additions))
            non_doc_deletions += max(0, int(f.deletions))

        is_lean = rel.endswith(".lean") or (prev_rel is not None and prev_rel.endswith(".lean"))
        if is_lean:
            if f.base_content is not None or f.head_content is not None:
                sig_changes = detect_lean_signature_edits_from_full_sources(
                    rel, f.base_content, f.head_content
                )
            else:
                sig_changes = detect_lean_signature_edits_from_patch(rel, f.patch, f.status)
            for item in sig_changes:
                if item not in signature_edits:
                    signature_edits.append(item)

            if f.patch:
                for raw_line in f.patch.splitlines():
                    if raw_line.startswith("+") and not raw_line.startswith("+++"):
                        for kind in scan_lean_added_line_escalations(raw_line[1:]):
                            lean_escalation_pairs.add((rel, kind))
            elif f.status != "removed" and (f.additions > 0 or f.head_content):
                if f.head_content and f.status == "added":
                    for ln in f.head_content.splitlines():
                        for kind in scan_lean_added_line_escalations(ln):
                            lean_escalation_pairs.add((rel, kind))
                else:
                    lean_escalation_pairs.add((rel, "patch_unavailable"))

    non_doc_files_changed = sum(1 for rel in touched_files if not _is_non_protected_doc(rel))
    non_doc_net_loc = non_doc_insertions - non_doc_deletions
    lean_escalations = [f"lean_escalation:{kind}:{rel}" for rel, kind in sorted(lean_escalation_pairs)]

    if policy.parse_error or touched_protected_paths or signature_edits:
        trust_tier = TRUST_TIER_SPEC_OR_TCB_DELTA
    elif touched_files and all(_is_non_protected_doc(rel) for rel in touched_files):
        trust_tier = TRUST_TIER_DOCS_ONLY
    else:
        trust_tier = TRUST_TIER_MECHANICAL_ONLY

    slop_flags: list[str] = []
    if trust_tier == TRUST_TIER_MECHANICAL_ONLY:
        if non_doc_net_loc > max_net_loc:
            slop_flags.append(
                f"max_mechanical_net_loc_exceeded: net_loc={non_doc_net_loc} > max={max_net_loc}"
            )
        if non_doc_files_changed > max_files:
            slop_flags.append(
                f"max_mechanical_files_exceeded: files_changed={non_doc_files_changed} > max={max_files}"
            )
        slop_flags.extend(lean_escalations)

    active_globs = parse_roadmap_active_globs(base_roadmap_text)
    roadmap_overlaps: list[tuple[str, str]] = []
    for rel in touched_files:
        for glob in active_globs:
            if path_glob_match(glob, rel):
                roadmap_overlaps.append((rel, glob))

    sibling_overlaps: list[tuple[int, str, list[str]]] = []
    for sib in sorted(sibling_prs, key=lambda s: s.number):
        if sib.number == pr_number:
            continue
        sib_files = {normalize_rel_path(p) for p in sib.files if normalize_rel_path(p)}
        shared = sorted(touched_set & sib_files)
        if shared:
            sibling_overlaps.append((sib.number, sib.title, shared))

    spec_brief_ok, spec_tags, has_spec_section = evaluate_spec_brief(pr_body)

    tier_label = {
        TRUST_TIER_DOCS_ONLY: "tier:docs-only",
        TRUST_TIER_MECHANICAL_ONLY: "tier:mechanical-only",
        TRUST_TIER_SPEC_OR_TCB_DELTA: "tier:spec-or-tcb-delta",
    }[trust_tier]
    size_label = compute_size_label(total_insertions + total_deletions)

    desired: list[str] = [tier_label, size_label]
    total_net_loc = total_insertions - total_deletions
    if non_doc_net_loc < 0 or (trust_tier == TRUST_TIER_DOCS_ONLY and total_net_loc < 0):
        desired.append("win:net-deletion")
    if slop_flags:
        desired.append("warn:anti-slop")
    if roadmap_overlaps or sibling_overlaps:
        desired.append("warn:active-overlap")
    if trust_tier == TRUST_TIER_SPEC_OR_TCB_DELTA and not spec_brief_ok:
        desired.append("needs:spec-brief")

    is_fork = not is_same_repo
    has_overlaps = bool(roadmap_overlaps or sibling_overlaps)
    clean_fast_track = (
        not is_draft
        and trust_tier in (TRUST_TIER_DOCS_ONLY, TRUST_TIER_MECHANICAL_ONLY)
        and not slop_flags
        and not has_overlaps
        and not signature_edits
        and not touched_protected_paths
        and policy.parse_error is None
    )
    if clean_fast_track and is_fork:
        desired.append("ready:fast-track")

    should_arm_auto_merge = bool(enable_auto_merge and clean_fast_track and is_same_repo)

    return TriageDecision(
        trust_tier=trust_tier,
        tier_label=tier_label,
        size_label=size_label,
        desired_managed_labels=desired,
        touched_files=touched_files,
        touched_protected_paths=touched_protected_paths,
        signature_edits=signature_edits,
        lean_escalations=lean_escalations,
        slop_flags=slop_flags,
        non_doc_files_changed=non_doc_files_changed,
        non_doc_insertions=non_doc_insertions,
        non_doc_deletions=non_doc_deletions,
        non_doc_net_loc=non_doc_net_loc,
        total_insertions=total_insertions,
        total_deletions=total_deletions,
        roadmap_overlaps=roadmap_overlaps,
        sibling_overlaps=sibling_overlaps,
        spec_brief_ok=spec_brief_ok,
        spec_justification_tags=spec_tags,
        has_spec_brief_section=has_spec_section,
        is_same_repo=is_same_repo,
        is_fork=is_fork,
        is_draft=is_draft,
        clean_fast_track=clean_fast_track,
        should_arm_auto_merge=should_arm_auto_merge,
        policy_parse_error=policy.parse_error,
    )


def render_triage_comment(
    decision: TriageDecision,
    *,
    auto_merge_status: str,
) -> str:
    lines: list[str] = [
        STICKY_COMMENT_MARKER,
        "### Automated PR triage",
        "",
        f"**Merge status** — {auto_merge_status}",
        "",
        "<details><summary>Classification and diff statistics</summary>",
        "",
        "| Signal | Verdict |",
        "| --- | --- |",
        f"| **Trust Tier** | `{decision.trust_tier}` (`{decision.tier_label}`) |",
        f"| **Diff Size (Non-Doc)** | `{decision.size_label}` — `{decision.non_doc_files_changed}` files (`+{decision.non_doc_insertions}` / `-{decision.non_doc_deletions}`, net `{decision.non_doc_net_loc:+d}` LOC) |",
        f"| **Protected Paths Touched** | `{len(decision.touched_protected_paths)}` |",
        f"| **`.lean` Signature Edits** | `{len(decision.signature_edits)}` |",
        f"| **Anti-Slop Flags** | `{len(decision.slop_flags)}` |",
        f"| **Active / Sibling Overlaps** | `{len(decision.roadmap_overlaps) + len(decision.sibling_overlaps)}` |",
        "",
        "</details>",
    ]

    if decision.policy_parse_error:
        lines.extend(
            [
                "",
                f"> [!WARNING]\n> Base `turbo-lean.toml` policy parse error (failed closed to `spec_or_tcb_delta`): `{decision.policy_parse_error}`",
            ]
        )

    if decision.touched_protected_paths:
        joined = ", ".join(f"`{p}`" for p in decision.touched_protected_paths[:15])
        extra = (
            f" (+{len(decision.touched_protected_paths) - 15} more)"
            if len(decision.touched_protected_paths) > 15
            else ""
        )
        lines.extend(["", f"- **Protected paths (`base`-pinned + implicit):** {joined}{extra}"])

    if decision.signature_edits:
        joined = ", ".join(f"`{d}`" for d in decision.signature_edits[:12])
        extra = (
            f" (+{len(decision.signature_edits) - 12} more)"
            if len(decision.signature_edits) > 12
            else ""
        )
        lines.extend(["", f"- **`.lean` declaration / signature deltas:** {joined}{extra}"])

    if decision.slop_flags:
        lines.extend(["", "#### Anti-Slop Guards (`warn:anti-slop`)"])
        for flag in decision.slop_flags:
            lines.append(f"- `{flag}`")

    if decision.roadmap_overlaps or decision.sibling_overlaps:
        lines.extend(["", "#### Overlap Warnings (`warn:active-overlap`)"])
        for rel, glob in decision.roadmap_overlaps[:10]:
            lines.append(f"- Active `ROADMAP.md` track `{glob}` matched `{rel}`")
        for num, title, shared in decision.sibling_overlaps[:10]:
            shared_str = ", ".join(f"`{p}`" for p in shared[:5])
            safe_title = title.replace("`", "'").replace("\n", " ").strip()[:80]
            lines.append(f"- Open sibling PR #{num} (*{safe_title}*): {shared_str}")

    if decision.trust_tier == TRUST_TIER_SPEC_OR_TCB_DELTA:
        if decision.spec_brief_ok:
            tags = ", ".join(f"`{t}`" for t in decision.spec_justification_tags)
            lines.extend(["", f"- **Spec Brief:** present ({tags})"])
        else:
            missing_parts: list[str] = []
            if not decision.spec_justification_tags:
                missing_parts.append(
                    "justification tag (`spec:bug-gap`, `spec:simplify`, or `spec:relax-constraint`)"
                )
            if not decision.has_spec_brief_section:
                missing_parts.append("`## Spec Brief` section")
            lines.extend(
                [
                    "",
                    "#### Action Needed: `needs:spec-brief`",
                    f"This PR is classified as `{TRUST_TIER_SPEC_OR_TCB_DELTA}` and is missing: **{', '.join(missing_parts)}**.",
                    "Add the following block to the PR description to clear `needs:spec-brief`:",
                    "```markdown",
                    "## Spec Brief",
                    "- Justification: `spec:bug-gap` <!-- or `spec:simplify` | `spec:relax-constraint` -->",
                    "- Observable contract / TCB delta: <1-3 concise bullets + mutant/preservation evidence>",
                    "```",
                ]
            )

    return "\n".join(lines) + "\n"


class GhRunner:
    """Thin wrapper around `gh` CLI calls so tests can inject deterministic mocks."""

    def run(self, args: list[str], *, input_text: str | None = None) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["gh", *args],
            input=input_text,
            text=True,
            capture_output=True,
            check=False,
        )

    def api_json(
        self,
        endpoint: str,
        *,
        method: str = "GET",
        paginate: bool = False,
        payload: dict[str, Any] | None = None,
        allow_404: bool = False,
        allow_403: bool = False,
    ) -> Any:
        cmd = ["api", "--method", method]
        if paginate:
            cmd.append("--paginate")
            cmd.append("--slurp")
        cmd.append(endpoint)
        input_text: str | None = None
        if payload is not None:
            cmd.extend(["--input", "-"])
            input_text = json.dumps(payload)
        res = self.run(cmd, input_text=input_text)
        if res.returncode != 0:
            stderr = (res.stderr or "") + (res.stdout or "")
            if allow_404 and ("404" in stderr or "Not Found" in stderr):
                return None
            if allow_403 and ("403" in stderr or "Resource not accessible by integration" in stderr):
                return None
            raise RuntimeError(f"`gh {' '.join(cmd)}` failed ({res.returncode}): {res.stderr.strip()}")
        out = res.stdout.strip()
        if not out:
            return None
        parsed = json.loads(out)
        if paginate and isinstance(parsed, list):
            flat: list[Any] = []
            for page in parsed:
                if isinstance(page, list):
                    flat.extend(page)
                else:
                    flat.append(page)
            return flat
        return parsed


def fetch_repo_file_at_ref(gh: GhRunner, repo: str, path: str, ref: str) -> str | None:
    encoded_path = "/".join(urllib.parse.quote(seg, safe="") for seg in path.split("/"))
    endpoint = f"repos/{repo}/contents/{encoded_path}?ref={urllib.parse.quote(ref, safe='')}"
    data = gh.api_json(endpoint, allow_404=True)
    if not isinstance(data, dict) or data.get("type") != "file":
        return None
    if data.get("encoding") == "base64" and isinstance(data.get("content"), str):
        raw = base64.b64decode(data["content"])
        return raw.decode("utf-8", errors="replace")
    return None


def sync_repo_label_definitions(gh: GhRunner, repo: str) -> dict[str, str]:
    existing_raw = gh.api_json(f"repos/{repo}/labels?per_page=100", paginate=True) or []
    existing: dict[str, dict[str, Any]] = {}
    for item in existing_raw:
        if isinstance(item, dict) and isinstance(item.get("name"), str):
            existing[item["name"]] = item

    actions: dict[str, str] = {}
    for name, color, description in MANAGED_LABELS:
        cur = existing.get(name)
        if cur is None:
            gh.api_json(
                f"repos/{repo}/labels",
                method="POST",
                payload={"name": name, "color": color, "description": description},
            )
            actions[name] = "created"
        else:
            cur_color = str(cur.get("color") or "").lower().lstrip("#")
            cur_desc = str(cur.get("description") or "")
            if cur_color != color.lower() or cur_desc != description:
                enc = urllib.parse.quote(name, safe="")
                gh.api_json(
                    f"repos/{repo}/labels/{enc}",
                    method="PATCH",
                    payload={"new_name": name, "color": color, "description": description},
                )
                actions[name] = "updated"
            else:
                actions[name] = "unchanged"
    return actions


def apply_pr_managed_labels(
    gh: GhRunner,
    repo: str,
    pr_number: int,
    current_labels: list[str],
    desired_managed_labels: list[str],
) -> tuple[list[str], list[str]]:
    current_set = set(current_labels)
    desired_set = set(desired_managed_labels)
    current_managed = current_set & MANAGED_LABEL_NAMES

    to_add = sorted(desired_set - current_managed)
    to_remove = sorted(current_managed - desired_set)

    if to_add:
        gh.api_json(
            f"repos/{repo}/issues/{pr_number}/labels",
            method="POST",
            payload={"labels": to_add},
        )
    for name in to_remove:
        enc = urllib.parse.quote(name, safe="")
        gh.api_json(
            f"repos/{repo}/issues/{pr_number}/labels/{enc}",
            method="DELETE",
            allow_404=True,
        )
    return to_add, to_remove


def upsert_sticky_comment(
    gh: GhRunner,
    repo: str,
    pr_number: int,
    body: str,
    *,
    trusted_bot_logins: frozenset[str] = frozenset({"github-actions[bot]"}),
) -> str:
    comments = gh.api_json(
        f"repos/{repo}/issues/{pr_number}/comments?per_page=100", paginate=True
    ) or []
    existing_comment: dict[str, Any] | None = None
    for c in comments:
        if not isinstance(c, dict):
            continue
        c_body = str(c.get("body") or "")
        if STICKY_COMMENT_MARKER not in c_body:
            continue
        user = c.get("user") if isinstance(c.get("user"), dict) else {}
        login = str(user.get("login") or "")
        u_type = str(user.get("type") or "")
        if login in trusted_bot_logins or u_type == "Bot":
            existing_comment = c
            break

    if existing_comment is not None:
        if str(existing_comment.get("body") or "") == body:
            return "unchanged"
        cid = existing_comment["id"]
        gh.api_json(
            f"repos/{repo}/issues/comments/{cid}",
            method="PATCH",
            payload={"body": body},
        )
        return "updated"

    gh.api_json(
        f"repos/{repo}/issues/{pr_number}/comments",
        method="POST",
        payload={"body": body},
    )
    return "created"


def try_arm_auto_merge(
    gh: GhRunner,
    repo: str,
    pr_number: int,
    head_sha: str,
    *,
    warn_fn: Callable[[str], None] | None = None,
) -> tuple[bool, str]:
    cmd = ["pr", "merge", str(pr_number), "--repo", repo, "--auto", "--squash"]
    if head_sha:
        cmd.extend(["--match-head-commit", head_sha])
    res = gh.run(cmd)
    if res.returncode == 0:
        return True, "auto-merge armed (`--auto --squash`)"
    msg = (res.stderr or res.stdout or "unknown gh pr merge error").strip().splitlines()[0]
    if warn_fn is not None:
        warn_fn(
            f"Could not arm auto-merge on PR #{pr_number} (repository auto-merge setting or branch protection may be off): {msg}"
        )
    return False, f"eligible, but auto-merge not armed (`{msg[:90]}`)"


def execute_live_pr_triage(
    gh: GhRunner,
    *,
    repo: str,
    pr_number: int,
    enable_auto_merge: bool,
    max_mechanical_net_loc: int,
    max_mechanical_files: int,
    warn_fn: Callable[[str], None] | None = None,
) -> dict[str, Any]:
    pr = gh.api_json(f"repos/{repo}/pulls/{pr_number}")
    if not isinstance(pr, dict):
        raise RuntimeError(f"Failed to load PR #{pr_number} metadata from {repo}")

    base_info = pr.get("base") if isinstance(pr.get("base"), dict) else {}
    head_info = pr.get("head") if isinstance(pr.get("head"), dict) else {}
    base_sha = str(base_info.get("sha") or "")
    head_sha = str(head_info.get("sha") or "")
    if not base_sha:
        raise RuntimeError(f"PR #{pr_number} missing base.sha")

    base_repo_full = str((base_info.get("repo") or {}).get("full_name") or repo)
    head_repo_obj = head_info.get("repo") if isinstance(head_info.get("repo"), dict) else {}
    head_repo_full = str(head_repo_obj.get("full_name") or "")
    head_is_fork = bool(head_repo_obj.get("fork", False))
    is_same_repo = bool(head_repo_full) and head_repo_full == base_repo_full and not head_is_fork
    is_draft = bool(pr.get("draft", False))

    raw_files = (
        gh.api_json(f"repos/{repo}/pulls/{pr_number}/files?per_page=100", paginate=True) or []
    )
    pr_files: list[PrFileDelta] = []
    for rf in raw_files:
        if not isinstance(rf, dict) or not isinstance(rf.get("filename"), str):
            continue
        fname = rf["filename"]
        status = str(rf.get("status") or "modified")
        prev = rf.get("previous_filename") if isinstance(rf.get("previous_filename"), str) else None
        patch = rf.get("patch") if isinstance(rf.get("patch"), str) else None
        base_content: str | None = None
        head_content: str | None = None
        if fname.endswith(".lean") and len(raw_files) <= 40:
            if status != "added":
                base_content = fetch_repo_file_at_ref(gh, repo, prev or fname, base_sha)
            if status != "removed" and head_sha:
                head_content = fetch_repo_file_at_ref(gh, repo, fname, head_sha)
        pr_files.append(
            PrFileDelta(
                filename=fname,
                status=status,
                additions=int(rf.get("additions") or 0),
                deletions=int(rf.get("deletions") or 0),
                patch=patch,
                previous_filename=prev,
                base_content=base_content,
                head_content=head_content,
            )
        )

    base_toml = fetch_repo_file_at_ref(gh, repo, "turbo-lean.toml", base_sha)
    if base_toml is None:
        base_toml = fetch_repo_file_at_ref(gh, repo, "lean/turbo-lean.toml", base_sha)
    base_roadmap = fetch_repo_file_at_ref(gh, repo, "ROADMAP.md", base_sha)

    open_pulls = gh.api_json(f"repos/{repo}/pulls?state=open&per_page=100", paginate=True) or []
    siblings: list[SiblingPrInfo] = []
    for sp in open_pulls[:50]:
        if not isinstance(sp, dict):
            continue
        s_num = int(sp.get("number") or 0)
        if s_num <= 0 or s_num == pr_number:
            continue
        s_files_raw = (
            gh.api_json(f"repos/{repo}/pulls/{s_num}/files?per_page=100", paginate=True) or []
        )
        s_paths: list[str] = []
        for sf in s_files_raw:
            if isinstance(sf, dict) and isinstance(sf.get("filename"), str):
                s_paths.append(sf["filename"])
                if isinstance(sf.get("previous_filename"), str):
                    s_paths.append(sf["previous_filename"])
        s_user = sp.get("user") if isinstance(sp.get("user"), dict) else {}
        siblings.append(
            SiblingPrInfo(
                number=s_num,
                title=str(sp.get("title") or ""),
                author=str(s_user.get("login") or ""),
                files=tuple(s_paths),
            )
        )

    decision = evaluate_pr_triage(
        pr_number=pr_number,
        pr_title=str(pr.get("title") or ""),
        pr_body=pr.get("body") if isinstance(pr.get("body"), str) else "",
        is_draft=is_draft,
        is_same_repo=is_same_repo,
        files=pr_files,
        base_toml_text=base_toml,
        base_roadmap_text=base_roadmap,
        sibling_prs=siblings,
        enable_auto_merge=enable_auto_merge,
        input_max_mechanical_net_loc=max_mechanical_net_loc,
        input_max_mechanical_files=max_mechanical_files,
    )

    sync_repo_label_definitions(gh, repo)
    cur_labels = [
        str(lbl.get("name"))
        for lbl in (pr.get("labels") or [])
        if isinstance(lbl, dict) and isinstance(lbl.get("name"), str)
    ]
    added_labels, removed_labels = apply_pr_managed_labels(
        gh, repo, pr_number, cur_labels, decision.desired_managed_labels
    )

    auto_merge_armed = False
    if decision.is_draft:
        merge_status = "draft PR (auto-merge deferred until ready for review)"
    elif decision.should_arm_auto_merge:
        if bool(pr.get("auto_merge")):
            auto_merge_armed = True
            merge_status = "auto-merge already armed (`--auto --squash`)"
        else:
            auto_merge_armed, merge_status = try_arm_auto_merge(
                gh, repo, pr_number, head_sha, warn_fn=warn_fn
            )
    elif decision.clean_fast_track and decision.is_fork:
        merge_status = "clean fork PR — labeled `ready:fast-track` for maintainer approval"
    elif decision.clean_fast_track and not enable_auto_merge:
        merge_status = "eligible (`enable-auto-merge` input is `false`)"
    elif decision.trust_tier == TRUST_TIER_SPEC_OR_TCB_DELTA:
        merge_status = "human / architect review required (`tier:spec-or-tcb-delta`)"
    else:
        merge_status = "manual review required (see flags/overlaps below)"

    trusted_logins = {"github-actions[bot]"}
    if os.environ.get("GITHUB_ACTIONS", "").strip().lower() != "true":
        viewer = gh.api_json("user", allow_404=True, allow_403=True)
        if isinstance(viewer, dict) and isinstance(viewer.get("login"), str):
            trusted_logins.add(viewer["login"])

    comment_body = render_triage_comment(decision, auto_merge_status=merge_status)
    comment_action = upsert_sticky_comment(
        gh,
        repo,
        pr_number,
        comment_body,
        trusted_bot_logins=frozenset(trusted_logins),
    )

    return {
        "pr_number": pr_number,
        "repo": repo,
        "trust_tier": decision.trust_tier,
        "labels_applied": decision.desired_managed_labels,
        "labels_added": added_labels,
        "labels_removed": removed_labels,
        "clean_fast_track": decision.clean_fast_track,
        "auto_merge_armed": auto_merge_armed,
        "merge_status": merge_status,
        "comment_action": comment_action,
        "slop_flags": decision.slop_flags,
        "touched_protected_paths": decision.touched_protected_paths,
        "signature_edits": decision.signature_edits,
    }


def _parse_bool_env(raw: str | None, default: bool = True) -> bool:
    if raw is None or not raw.strip():
        return default
    val = raw.strip().lower()
    if val in ("1", "true", "yes", "on"):
        return True
    if val in ("0", "false", "no", "off"):
        return False
    raise ValueError(f"Invalid boolean input: {raw!r}")


def _parse_nonneg_int_env(raw: str | None, default: int, name: str) -> int:
    if raw is None or not raw.strip():
        return default
    val = int(raw.strip())
    if val < 0:
        raise ValueError(f"{name} must be non-negative, got {val}")
    return val


def run_from_github_env(gh: GhRunner | None = None) -> int:
    repo = os.environ.get("GITHUB_REPOSITORY", "").strip()
    event_path = os.environ.get("GITHUB_EVENT_PATH", "").strip()
    pr_num_raw = os.environ.get("INPUT_PR_NUMBER", "").strip()

    if not pr_num_raw and event_path and Path(event_path).is_file():
        ev = json.loads(Path(event_path).read_text(encoding="utf-8"))
        pr_obj = ev.get("pull_request")
        if isinstance(pr_obj, dict) and pr_obj.get("number"):
            pr_num_raw = str(pr_obj["number"])
        if not repo:
            repo = str((ev.get("repository") or {}).get("full_name") or "")

    if not repo or not pr_num_raw:
        print(
            "Missing GITHUB_REPOSITORY or pull_request.number in GITHUB_EVENT_PATH",
            file=sys.stderr,
        )
        return 1

    enable_auto_merge = _parse_bool_env(os.environ.get("INPUT_ENABLE_AUTO_MERGE"), default=True)
    max_loc = _parse_nonneg_int_env(
        os.environ.get("INPUT_MAX_MECHANICAL_NET_LOC"),
        DEFAULT_MAX_MECHANICAL_NET_LOC,
        "max-mechanical-net-loc",
    )
    max_files = _parse_nonneg_int_env(
        os.environ.get("INPUT_MAX_MECHANICAL_FILES"),
        DEFAULT_MAX_MECHANICAL_FILES,
        "max-mechanical-files",
    )

    def _warn(msg: str) -> None:
        print(f"::warning::{msg}", file=sys.stderr)

    report = execute_live_pr_triage(
        gh or GhRunner(),
        repo=repo,
        pr_number=int(pr_num_raw),
        enable_auto_merge=enable_auto_merge,
        max_mechanical_net_loc=max_loc,
        max_mechanical_files=max_files,
        warn_fn=_warn,
    )
    print(json.dumps(report, indent=2, sort_keys=True))

    gh_out = os.environ.get("GITHUB_OUTPUT", "").strip()
    if gh_out:
        with open(gh_out, "a", encoding="utf-8") as out:
            out.write(f"trust_tier={report['trust_tier']}\n")
            out.write(f"clean_fast_track={'true' if report['clean_fast_track'] else 'false'}\n")
            out.write(f"auto_merge_armed={'true' if report['auto_merge_armed'] else 'false'}\n")
            out.write(f"labels={json.dumps(report['labels_applied'])}\n")
    return 0
# === END EMBEDDED PR TRIAGE ENGINE ===


ENGINE_BEGIN_MARKER = "# === BEGIN EMBEDDED PR TRIAGE ENGINE ==="
ENGINE_END_MARKER = "# === END EMBEDDED PR TRIAGE ENGINE ==="
REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_REUSABLE_WORKFLOW = REPO_ROOT / ".github" / "workflows" / "pr-triage.yml"
DEFAULT_CALLER_WORKFLOW = REPO_ROOT / ".github" / "workflows" / "triage.yml"


def extract_engine_from_script(script_text: str) -> str:
    start = script_text.find(ENGINE_BEGIN_MARKER)
    end = script_text.find(ENGINE_END_MARKER)
    if start < 0 or end < 0 or end <= start:
        raise RuntimeError("Missing embedded engine markers in scripts/pr_triage.py")
    end += len(ENGINE_END_MARKER)
    return script_text[start:end]


def render_pr_triage_workflow(engine_source: str) -> str:
    indented_engine = "\n".join(
        ("          " + ln) if ln else "" for ln in engine_source.splitlines()
    )
    return f"""name: Reusable Zero-Checkout PR Triage

on:
  workflow_call:
    inputs:
      use-leanci:
        description: "Use the caller's ephemeral lean.ci runner for zero-checkout triage"
        type: boolean
        default: false
      enable-auto-merge:
        description: "Arm `gh pr merge --auto --squash` on clean same-repo docs-only / mechanical-only PRs"
        required: false
        type: boolean
        default: true
      max-mechanical-net-loc:
        description: "Maximum non-doc net LOC before `warn:anti-slop` flags a mechanical PR"
        required: false
        type: string
        default: "400"
      max-mechanical-files:
        description: "Maximum non-doc touched files before `warn:anti-slop` flags a mechanical PR"
        required: false
        type: string
        default: "12"
    outputs:
      trust-tier:
        description: "Classified PR trust tier ('docs_only', 'mechanical_only', or 'spec_or_tcb_delta')"
        value: ${{{{ jobs.triage.outputs.trust_tier }}}}
      clean-fast-track:
        description: "Whether the PR passed all fast-track gates ('true' or 'false')"
        value: ${{{{ jobs.triage.outputs.clean_fast_track }}}}
      auto-merge-armed:
        description: "Whether `gh pr merge --auto --squash` was armed ('true' or 'false')"
        value: ${{{{ jobs.triage.outputs.auto_merge_armed }}}}

# Zero `actions/checkout` invariant: `pull_request_target` runs in the base repository
# context and NEVER checks out or executes untrusted fork code. All PR files, patches,
# and base-pinned `turbo-lean.toml` / `ROADMAP.md` policies are read via `gh api`.
jobs:
  triage:
    name: Zero-Checkout PR Triage & Anti-Slop Gate
    runs-on: ${{{{ inputs.use-leanci && 'lean-auto-max4c-max8g-ubuntu-2604' || 'ubuntu-latest' }}}}
    timeout-minutes: 10
    outputs:
      trust_tier: ${{{{ steps.engine.outputs.trust_tier }}}}
      clean_fast_track: ${{{{ steps.engine.outputs.clean_fast_track }}}}
      auto_merge_armed: ${{{{ steps.engine.outputs.auto_merge_armed }}}}
    steps:
      - name: Run zero-checkout PR triage engine
        id: engine
        env:
          GH_TOKEN: ${{{{ github.token }}}}
          INPUT_ENABLE_AUTO_MERGE: ${{{{ inputs.enable-auto-merge }}}}
          INPUT_MAX_MECHANICAL_NET_LOC: ${{{{ inputs.max-mechanical-net-loc }}}}
          INPUT_MAX_MECHANICAL_FILES: ${{{{ inputs.max-mechanical-files }}}}
        run: |
          python3 - <<'__TURBO_LEAN_PR_TRIAGE_PY__'
{indented_engine}

          if __name__ == "__main__":
              raise SystemExit(run_from_github_env())
          __TURBO_LEAN_PR_TRIAGE_PY__
"""


def check_workflow_sync(
    workflow_path: Path = DEFAULT_REUSABLE_WORKFLOW,
    caller_path: Path = DEFAULT_CALLER_WORKFLOW,
) -> tuple[bool, list[str]]:
    errors: list[str] = []
    script_text = Path(__file__).resolve().read_text(encoding="utf-8")
    engine = extract_engine_from_script(script_text)
    expected_yml = render_pr_triage_workflow(engine)

    if not workflow_path.is_file():
        errors.append(f"Missing reusable workflow: {workflow_path}")
        return False, errors

    actual_yml = workflow_path.read_text(encoding="utf-8")
    if actual_yml != expected_yml:
        errors.append(
            f"{workflow_path} is out of sync with scripts/pr_triage.py (run `python3 scripts/pr_triage.py --sync-workflow`)"
        )

    # Hard security audits on `pr-triage.yml` and `triage.yml`:
    for idx, ln in enumerate(actual_yml.splitlines(), start=1):
        stripped = ln.strip()
        if stripped.startswith("#"):
            continue
        if "actions/checkout" in stripped:
            errors.append(f"{workflow_path}:{idx}: forbidden `actions/checkout` in zero-checkout workflow")
        if "gh pr checkout" in stripped or "git checkout" in stripped:
            errors.append(f"{workflow_path}:{idx}: forbidden git/gh checkout command")
        if re.search(r"\$\{\{\s*github\.event\.pull_request\.(?:title|body|head\.ref)", stripped):
            errors.append(
                f"{workflow_path}:{idx}: forbidden untrusted `${{{{ github.event.pull_request.* }}}}` interpolation"
            )

    if caller_path.is_file():
        caller_yml = caller_path.read_text(encoding="utf-8")
        if "pull_request_target:" not in caller_yml:
            errors.append(f"{caller_path}: must trigger on `pull_request_target:`")
        for req_type in ("opened", "synchronize", "reopened", "edited", "ready_for_review"):
            if req_type not in caller_yml:
                errors.append(f"{caller_path}: missing pull_request_target event type `{req_type}`")
        if "./.github/workflows/pr-triage.yml" not in caller_yml:
            errors.append(f"{caller_path}: must call `./.github/workflows/pr-triage.yml`")
        for idx, ln in enumerate(caller_yml.splitlines(), start=1):
            if not ln.strip().startswith("#") and "actions/checkout" in ln:
                errors.append(f"{caller_path}:{idx}: forbidden `actions/checkout` in caller workflow")
    else:
        errors.append(f"Missing caller workflow: {caller_path}")

    return len(errors) == 0, errors


# --------------------------------------------------------------------------- Self-Tests
import tempfile
import unittest


class FakeGhRunner(GhRunner):
    def __init__(
        self,
        *,
        pr: dict[str, Any],
        pr_files: list[dict[str, Any]],
        repo_files_at_ref: dict[tuple[str, str], str] | None = None,
        open_prs: list[dict[str, Any]] | None = None,
        sibling_files: dict[int, list[dict[str, Any]]] | None = None,
        existing_labels: list[dict[str, Any]] | None = None,
        existing_comments: list[dict[str, Any]] | None = None,
        merge_succeeds: bool = True,
        merge_error: str = "GraphQL: Pull request Auto merge is not allowed for this repository",
        user_403: bool = False,
    ) -> None:
        self.pr = pr
        self.pr_files = pr_files
        self.repo_files_at_ref = dict(repo_files_at_ref or {})
        self.open_prs = list(open_prs or [])
        self.sibling_files = dict(sibling_files or {})
        self.labels: dict[str, dict[str, Any]] = {
            item["name"]: dict(item) for item in (existing_labels or [])
        }
        self.pr_labels: list[str] = [
            lbl["name"] for lbl in (pr.get("labels") or []) if isinstance(lbl, dict)
        ]
        self.comments: list[dict[str, Any]] = [dict(c) for c in (existing_comments or [])]
        self.merge_succeeds = merge_succeeds
        self.merge_error = merge_error
        self.user_403 = user_403
        self.merge_calls: list[list[str]] = []
        self.api_calls: list[tuple[str, str]] = []

    def run(self, args: list[str], *, input_text: str | None = None) -> subprocess.CompletedProcess[str]:
        del input_text
        if args[:2] == ["pr", "merge"]:
            self.merge_calls.append(args)
            if self.merge_succeeds:
                return subprocess.CompletedProcess(args, 0, stdout="armed\n", stderr="")
            return subprocess.CompletedProcess(args, 1, stdout="", stderr=self.merge_error + "\n")
        raise AssertionError(f"Unexpected gh command: {args}")

    def api_json(
        self,
        endpoint: str,
        *,
        method: str = "GET",
        paginate: bool = False,
        payload: dict[str, Any] | None = None,
        allow_404: bool = False,
        allow_403: bool = False,
    ) -> Any:
        del paginate
        self.api_calls.append((method, endpoint))
        repo = "Th0rgal/turbo-lean"
        pr_num = int(self.pr["number"])

        if method == "GET" and endpoint == "user":
            if self.user_403:
                if allow_403:
                    return None
                raise RuntimeError("`gh api --method GET user` failed (1): gh: Resource not accessible by integration (HTTP 403)")
            return {"login": "github-actions[bot]", "type": "Bot"}
        if method == "GET" and endpoint == f"repos/{repo}/pulls/{pr_num}":
            out = dict(self.pr)
            out["labels"] = [{"name": n} for n in self.pr_labels]
            return out
        if method == "GET" and endpoint.startswith(f"repos/{repo}/pulls/{pr_num}/files"):
            return list(self.pr_files)
        if method == "GET" and endpoint.startswith(f"repos/{repo}/contents/"):
            rest = endpoint[len(f"repos/{repo}/contents/") :]
            path_enc, _, query = rest.partition("?")
            path = urllib.parse.unquote(path_enc)
            q = urllib.parse.parse_qs(query)
            ref = q.get("ref", [""])[0]
            content = self.repo_files_at_ref.get((path, ref))
            if content is None:
                if allow_404:
                    return None
                raise RuntimeError(f"404 {path}@{ref}")
            return {
                "type": "file",
                "encoding": "base64",
                "content": base64.b64encode(content.encode("utf-8")).decode("ascii"),
            }
        if method == "GET" and endpoint.startswith(f"repos/{repo}/pulls?state=open"):
            return list(self.open_prs)
        m_sib = re.match(rf"^repos/{re.escape(repo)}/pulls/(\d+)/files", endpoint)
        if method == "GET" and m_sib:
            return list(self.sibling_files.get(int(m_sib.group(1)), []))
        if method == "GET" and endpoint.startswith(f"repos/{repo}/labels"):
            return list(self.labels.values())
        if method == "POST" and endpoint == f"repos/{repo}/labels":
            assert payload is not None
            self.labels[payload["name"]] = dict(payload)
            return payload
        if method == "PATCH" and endpoint.startswith(f"repos/{repo}/labels/"):
            assert payload is not None
            name = urllib.parse.unquote(endpoint[len(f"repos/{repo}/labels/") :])
            self.labels[name] = {
                "name": payload.get("new_name", name),
                "color": payload["color"],
                "description": payload["description"],
            }
            return self.labels[name]
        if method == "POST" and endpoint == f"repos/{repo}/issues/{pr_num}/labels":
            assert payload is not None
            for n in payload["labels"]:
                if n not in self.pr_labels:
                    self.pr_labels.append(n)
            return [{"name": n} for n in self.pr_labels]
        if method == "DELETE" and endpoint.startswith(f"repos/{repo}/issues/{pr_num}/labels/"):
            name = urllib.parse.unquote(endpoint[len(f"repos/{repo}/issues/{pr_num}/labels/") :])
            self.pr_labels = [n for n in self.pr_labels if n != name]
            return None
        if method == "GET" and endpoint.startswith(f"repos/{repo}/issues/{pr_num}/comments"):
            return list(self.comments)
        if method == "POST" and endpoint == f"repos/{repo}/issues/{pr_num}/comments":
            assert payload is not None
            new_c = {
                "id": 1000 + len(self.comments),
                "body": payload["body"],
                "user": {"login": "github-actions[bot]", "type": "Bot"},
            }
            self.comments.append(new_c)
            return new_c
        if method == "PATCH" and endpoint.startswith(f"repos/{repo}/issues/comments/"):
            assert payload is not None
            cid = int(endpoint[len(f"repos/{repo}/issues/comments/") :])
            for c in self.comments:
                if c["id"] == cid:
                    c["body"] = payload["body"]
                    return c
            raise RuntimeError(f"comment {cid} not found")
        raise AssertionError(f"Unhandled FakeGhRunner API call: {method} {endpoint}")


class PrTriageSelfTests(unittest.TestCase):
    def test_rust_implicit_protected_paths_parity(self) -> None:
        rust_path = REPO_ROOT / "crates" / "turbo-lean" / "src" / "cache_sync.rs"
        if rust_path.is_file():
            src = rust_path.read_text(encoding="utf-8")
            m = re.search(
                r"pub const IMPLICIT_PROTECTED_PATHS:\s*&\[&str\]\s*=\s*&\[(.*?)\];",
                src,
                flags=re.DOTALL,
            )
            self.assertIsNotNone(m, "IMPLICIT_PROTECTED_PATHS not found in cache_sync.rs")
            assert m is not None
            rust_items = tuple(re.findall(r'"([^"]+)"', m.group(1)))
            self.assertEqual(rust_items, IMPLICIT_PROTECTED_PATHS)

    def test_docs_only_vs_trusted_md_and_implicit_paths(self) -> None:
        dec_docs = evaluate_pr_triage(
            pr_number=10,
            pr_title="docs: clarify quickstart",
            pr_body="",
            is_draft=False,
            is_same_repo=True,
            files=[
                PrFileDelta("README.md", additions=12, deletions=4),
                PrFileDelta("docs/guide.md", additions=8, deletions=0),
                PrFileDelta("SPEC_CARDS/card1.md", additions=15, deletions=0),
            ],
            base_toml_text=None,
            base_roadmap_text=None,
            sibling_prs=[],
        )
        self.assertEqual(dec_docs.trust_tier, TRUST_TIER_DOCS_ONLY)
        self.assertIn("tier:docs-only", dec_docs.desired_managed_labels)
        self.assertTrue(dec_docs.clean_fast_track)
        self.assertTrue(dec_docs.should_arm_auto_merge)

        dec_trusted = evaluate_pr_triage(
            pr_number=11,
            pr_title="docs: edit TRUSTED.md",
            pr_body="",
            is_draft=False,
            is_same_repo=True,
            files=[PrFileDelta("TRUSTED.md", additions=2, deletions=0)],
            base_toml_text="[verify]\nprotected_paths = []\n",
            base_roadmap_text=None,
            sibling_prs=[],
        )
        self.assertEqual(dec_trusted.trust_tier, TRUST_TIER_SPEC_OR_TCB_DELTA)
        self.assertEqual(dec_trusted.touched_protected_paths, ["TRUSTED.md"])
        self.assertIn("needs:spec-brief", dec_trusted.desired_managed_labels)
        self.assertFalse(dec_trusted.should_arm_auto_merge)

        self.assertFalse(is_doc_path("docs/Sneaky.lean"))
        self.assertFalse(is_doc_path("docs/tool.py"))
        self.assertTrue(is_doc_path("docs/architecture.svg"))
        self.assertTrue(is_doc_path("LICENSE-MIT"))

    def test_mechanical_proof_edit_vs_signature_edit_and_net_deletion(self) -> None:
        base_lean = (
            "namespace Demo\n"
            "theorem add_zero_ok (n : Nat) :\n"
            "    n + 0 = n := by\n"
            "  have h : n + 0 = n := Nat.add_zero n\n"
            "  exact h\n"
            "end Demo\n"
        )
        head_proof_only = (
            "namespace Demo\n"
            "theorem add_zero_ok (n : Nat) :\n"
            "    n + 0 = n := by\n"
            "  exact Nat.add_zero n\n"
            "end Demo\n"
        )
        patch_proof = (
            "@@ -1,6 +1,5 @@\n"
            " namespace Demo\n"
            " theorem add_zero_ok (n : Nat) :\n"
            "     n + 0 = n := by\n"
            "-  have h : n + 0 = n := Nat.add_zero n\n"
            "-  exact h\n"
            "+  exact Nat.add_zero n\n"
            " end Demo\n"
        )
        dec_mech = evaluate_pr_triage(
            pr_number=12,
            pr_title="refactor(proof): golf add_zero_ok",
            pr_body="",
            is_draft=False,
            is_same_repo=False,  # clean fork PR -> ready:fast-track, no auto-merge!
            files=[
                PrFileDelta(
                    "lean/TurboLean/Proofs/Golf.lean",
                    additions=1,
                    deletions=2,
                    patch=patch_proof,
                    base_content=base_lean,
                    head_content=head_proof_only,
                )
            ],
            base_toml_text=None,
            base_roadmap_text=None,
            sibling_prs=[],
        )
        self.assertEqual(dec_mech.trust_tier, TRUST_TIER_MECHANICAL_ONLY)
        self.assertEqual(dec_mech.signature_edits, [])
        self.assertIn("win:net-deletion", dec_mech.desired_managed_labels)
        self.assertIn("ready:fast-track", dec_mech.desired_managed_labels)
        self.assertFalse(dec_mech.should_arm_auto_merge)

        # Statement edit -> spec_or_tcb_delta
        head_stmt_edit = (
            "namespace Demo\n"
            "theorem add_zero_ok (n : Nat) :\n"
            "    n + 0 = n ∧ True := by\n"
            "  exact ⟨Nat.add_zero n, trivial⟩\n"
            "end Demo\n"
        )
        dec_stmt = evaluate_pr_triage(
            pr_number=13,
            pr_title="weaken theorem",
            pr_body="## Spec Brief\n- Justification: `spec:relax-constraint`\n- Preserves external promise via theorem bridge.\n",
            is_draft=False,
            is_same_repo=True,
            files=[
                PrFileDelta(
                    "lean/TurboLean/Proofs/Golf.lean",
                    additions=2,
                    deletions=3,
                    base_content=base_lean,
                    head_content=head_stmt_edit,
                )
            ],
            base_toml_text=None,
            base_roadmap_text=None,
            sibling_prs=[],
        )
        self.assertEqual(dec_stmt.trust_tier, TRUST_TIER_SPEC_OR_TCB_DELTA)
        self.assertTrue(dec_stmt.signature_edits)
        self.assertTrue(dec_stmt.spec_brief_ok)
        self.assertNotIn("needs:spec-brief", dec_stmt.desired_managed_labels)
        self.assertFalse(dec_stmt.should_arm_auto_merge)

    def test_anti_slop_and_overlaps_and_unchecked_spec_brief(self) -> None:
        patch_slop = (
            "@@ -1,3 +1,4 @@\n"
            " namespace Demo\n"
            "+set_option maxHeartbeats 900000 in\n"
            " theorem t : True := by\n"
            "   trivial\n"
        )
        dec = evaluate_pr_triage(
            pr_number=20,
            pr_title="slop pr",
            pr_body="",
            is_draft=False,
            is_same_repo=True,
            files=[
                PrFileDelta(
                    "crates/turbo-lean/src/mcp.rs",
                    additions=450,
                    deletions=10,
                    patch="@@ -1 +1 @@\n-old\n+new\n",
                ),
                PrFileDelta(
                    "lean/TurboLean/Proofs/Helper.lean",
                    additions=1,
                    deletions=0,
                    patch=patch_slop,
                    base_content="namespace Demo\ntheorem t : True := by\n  trivial\n",
                    head_content="namespace Demo\nset_option maxHeartbeats 900000 in\ntheorem t : True := by\n  trivial\n",
                ),
            ],
            base_toml_text=None,
            base_roadmap_text="<!-- active-globs: crates/turbo-lean/src/audit_spec.rs, crates/turbo-lean/src/mcp.rs -->\n",
            sibling_prs=[
                SiblingPrInfo(
                    number=19,
                    title="Active MCP work",
                    author="alice",
                    files=("crates/turbo-lean/src/mcp.rs",),
                )
            ],
        )
        self.assertEqual(dec.trust_tier, TRUST_TIER_MECHANICAL_ONLY)
        self.assertIn("warn:anti-slop", dec.desired_managed_labels)
        self.assertIn("warn:active-overlap", dec.desired_managed_labels)
        self.assertFalse(dec.clean_fast_track)
        self.assertFalse(dec.should_arm_auto_merge)
        self.assertTrue(any("maxHeartbeats" in f for f in dec.slop_flags))
        self.assertTrue(any("max_mechanical_net_loc_exceeded" in f for f in dec.slop_flags))

        # Unchecked markdown template checkboxes must NOT satisfy Spec Brief justification!
        ok_unchecked, tags_unchecked, _ = evaluate_spec_brief(
            "## Spec Brief\n- [ ] `spec:bug-gap`\n- [ ] `spec:simplify`\n- Details here.\n"
        )
        self.assertFalse(ok_unchecked)
        self.assertEqual(tags_unchecked, [])

        ok_checked, tags_checked, has_sec = evaluate_spec_brief(
            "## Spec Brief\n- [x] `spec:bug-gap`\n- Closes soundness hole in parser.\n"
        )
        self.assertTrue(ok_checked)
        self.assertEqual(tags_checked, ["spec:bug-gap"])
        self.assertTrue(has_sec)

    def test_end_to_end_live_orchestration_graceful_automerge_and_bot_sticky_comment(self) -> None:
        pr_payload = {
            "number": 42,
            "title": "docs: add contributor guide note",
            "body": "Simple doc improvement.",
            "draft": False,
            "base": {"sha": "aaaa1111", "repo": {"full_name": "Th0rgal/turbo-lean"}},
            "head": {
                "sha": "bbbb2222",
                "repo": {"full_name": "Th0rgal/turbo-lean", "fork": False},
            },
            "labels": [
                {"name": "tier:spec-or-tcb-delta"},
                {"name": "needs:spec-brief"},
                {"name": "custom:keep-me"},
            ],
        }
        fake_gh = FakeGhRunner(
            pr=pr_payload,
            pr_files=[
                {
                    "filename": "README.md",
                    "status": "modified",
                    "additions": 6,
                    "deletions": 2,
                    "patch": "@@ -1,2 +1,6 @@\n # turbo-lean\n+Contribute in 60s\n",
                }
            ],
            repo_files_at_ref={
                ("turbo-lean.toml", "aaaa1111"): '[verify]\nprotected_paths = ["docs/TRUSTED_BASE.md"]\n',
                ("ROADMAP.md", "aaaa1111"): "<!-- active-globs: crates/turbo-lean/src/mcp.rs -->\n",
            },
            existing_comments=[
                {
                    "id": 77,
                    "body": f"{STICKY_COMMENT_MARKER}\nspoofed comment by untrusted user",
                    "user": {"login": "mallory", "type": "User"},
                }
            ],
            merge_succeeds=False,  # Exercise graceful warning when repo auto-merge setting is off!
            user_403=True,  # Simulate GitHub Actions GITHUB_TOKEN 403 on `GET /user`!
        )
        warnings: list[str] = []
        rep = execute_live_pr_triage(
            fake_gh,
            repo="Th0rgal/turbo-lean",
            pr_number=42,
            enable_auto_merge=True,
            max_mechanical_net_loc=400,
            max_mechanical_files=12,
            warn_fn=warnings.append,
        )
        self.assertEqual(rep["trust_tier"], TRUST_TIER_DOCS_ONLY)
        self.assertFalse(rep["auto_merge_armed"])
        self.assertEqual(len(fake_gh.merge_calls), 1)
        self.assertEqual(len(warnings), 1)
        self.assertIn("tier:docs-only", fake_gh.pr_labels)
        self.assertIn("size:XS", fake_gh.pr_labels)
        self.assertIn("custom:keep-me", fake_gh.pr_labels)
        self.assertNotIn("tier:spec-or-tcb-delta", fake_gh.pr_labels)
        self.assertNotIn("needs:spec-brief", fake_gh.pr_labels)
        # Mallory's spoofed comment (#77) must NOT be touched; a fresh bot comment is created,
        # and a second run updates the bot comment idempotently!
        self.assertEqual(rep["comment_action"], "created")
        self.assertEqual(len(fake_gh.comments), 2)
        posted = fake_gh.comments[-1]["body"]
        self.assertTrue(posted.startswith(STICKY_COMMENT_MARKER))
        self.assertIn(rep["merge_status"], posted.split("<details>", 1)[0])
        self.assertIn("tier:docs-only", posted.split("<details>", 1)[1])
        rep2 = execute_live_pr_triage(
            fake_gh,
            repo="Th0rgal/turbo-lean",
            pr_number=42,
            enable_auto_merge=True,
            max_mechanical_net_loc=400,
            max_mechanical_files=12,
            warn_fn=warnings.append,
        )
        self.assertEqual(rep2["comment_action"], "unchanged")

    def test_workflow_sync_and_zero_checkout_audit(self) -> None:
        if DEFAULT_REUSABLE_WORKFLOW.is_file() and DEFAULT_CALLER_WORKFLOW.is_file():
            ok, errs = check_workflow_sync()
            self.assertTrue(ok, f"Workflow sync errors: {errs}")

        # Negative test: injecting `actions/checkout` into a temp copy MUST be rejected!
        engine = extract_engine_from_script(Path(__file__).resolve().read_text(encoding="utf-8"))
        good_reusable = render_pr_triage_workflow(engine)
        bad_reusable = good_reusable + "\n      - uses: actions/checkout@v4\n"
        good_caller = (
            "name: Triage\non:\n  pull_request_target:\n"
            "    types: [opened, synchronize, reopened, edited, ready_for_review]\n"
            "jobs:\n  triage:\n    uses: ./.github/workflows/pr-triage.yml\n"
        )
        with tempfile.TemporaryDirectory(prefix="pr-triage-sync-") as td:
            rw = Path(td) / "pr-triage.yml"
            cw = Path(td) / "triage.yml"
            rw.write_text(bad_reusable, encoding="utf-8")
            cw.write_text(good_caller, encoding="utf-8")
            ok_bad, errs_bad = check_workflow_sync(rw, cw)
            self.assertFalse(ok_bad)
            self.assertTrue(any("actions/checkout" in e for e in errs_bad), errs_bad)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true", help="Run embedded unit & security self-tests")
    ap.add_argument(
        "--check-workflow-sync",
        action="store_true",
        help="Verify .github/workflows/pr-triage.yml & triage.yml match scripts/pr_triage.py with 0 checkouts",
    )
    ap.add_argument(
        "--sync-workflow",
        action="store_true",
        help="Write synced .github/workflows/pr-triage.yml from scripts/pr_triage.py",
    )
    ap.add_argument(
        "--run-from-env",
        action="store_true",
        help="Execute live GitHub PR triage from GITHUB_EVENT_PATH / env vars",
    )
    args = ap.parse_args()

    if args.sync_workflow:
        script_text = Path(__file__).resolve().read_text(encoding="utf-8")
        engine = extract_engine_from_script(script_text)
        DEFAULT_REUSABLE_WORKFLOW.parent.mkdir(parents=True, exist_ok=True)
        DEFAULT_REUSABLE_WORKFLOW.write_text(render_pr_triage_workflow(engine), encoding="utf-8")
        print(f"[pr_triage] synced {DEFAULT_REUSABLE_WORKFLOW}")
        return 0

    if args.check_workflow_sync:
        ok, errs = check_workflow_sync()
        if not ok:
            for e in errs:
                print(f"[pr_triage] SYNC/SECURITY FAIL: {e}", file=sys.stderr)
            return 1
        print("[pr_triage] OK: pr-triage.yml & triage.yml synced (0 actions/checkout)")
        return 0

    if args.self_test:
        res = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(PrTriageSelfTests)
        )
        return 0 if res.wasSuccessful() else 1

    if args.run_from_env:
        return run_from_github_env()

    ap.error("Specify one of --self-test, --check-workflow-sync, --sync-workflow, or --run-from-env")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
