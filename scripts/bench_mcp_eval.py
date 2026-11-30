#!/usr/bin/env python3
"""H2-MCP-2 empirical MCP evaluation harness.

Measures an MCP proof-agent session against the pinned 60-obligation corpus in
``benchmarks/mcp_eval/obligations.json``:

- ``pass@1`` and unbiased ``pass@k``
- session LLM tokens (prompt + completion + tool-response bytes)
- wall time per solve (ms)
- tool-call count per solve
- sound verification (``sorry_ax == 0`` and ``native_decide == 0``)

Statistics follow the M1b check-loop bench (median, MAD, IQR, paired bootstrap
CI for rate metrics, noise-band verdict for magnitude metrics).
``--compare-json baseline.json candidate.json`` is the paired gate for
H2-MCP-3, H2-MCP-4, and H2-MCP-5.

Offline modes (no API key, no Lean toolchain, stdlib only):

    python3 scripts/bench_mcp_eval.py --validate-only
    python3 scripts/bench_mcp_eval.py --self-test
    python3 scripts/bench_mcp_eval.py --dry-run --mock-runner

Exit codes:
    0  validation / self-test / mock run ok, or comparison with no regression
    1  comparison regression, unsound pass, or self-test failure
    2  usage, schema, or non-finite value error
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import platform
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

SCHEMA_VERSION = 1
CORPUS_ID = "h2-mcp-2-obligations"
OBLIGATION_COUNT = 60
CATEGORIES = ("scalar", "adt", "leannative", "minif2f")
DIFFICULTIES = ("easy", "medium", "hard")
ERROR_PATTERNS = (
    "omega", "arith", "simp", "rw", "adt", "cases",
    "unknown_ident", "type_mismatch", "multi_hole",
)
REQUIRED_FIELDS = (
    "id", "category", "difficulty", "error_pattern", "source",
    "name", "statement", "expected_sound",
)
ALLOWED_CORPUS_KEYS = frozenset({
    "schema_version", "id", "pinned_commit", "obligation_count", "notes", "obligations",
})
ALLOWED_OBLIGATION_KEYS = frozenset({
    "id", "category", "difficulty", "error_pattern", "source",
    "name", "statement", "namespace", "hole", "expected_sound", "tags",
})
ALLOWED_SOURCE_KEYS = frozenset({
    "kind", "repo", "path", "line", "commit", "note",
})
ID_PREFIX = "mcp-eval-"
HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)$")
SEC_RE = re.compile(r"^section(?:\s+([A-Za-z0-9_.']+))?$")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.']+))?$")

# M1b-style noise band for magnitude metrics (wall, tokens, tool calls).
# Rate metrics (pass_at_1, sound_pass_rate) use a paired per-obligation
# deterministic bootstrap 95% CI so corpus diversity never masks a real drop.
MIN_REL_TOLERANCE = 0.10
SPREAD_SAFETY = 2.0
ABS_FLOOR = {
    "pass_at_1": 0.0,
    "sound_pass_rate": 0.0,
    "median_wall_ms": 5.0,
    "median_total_tokens": 1.0,
    "median_tool_calls": 0.0,
}
LOWER_IS_BETTER = ("median_wall_ms", "median_total_tokens", "median_tool_calls")
HIGHER_IS_BETTER = ("pass_at_1", "sound_pass_rate")
GATED_METRICS = LOWER_IS_BETTER + HIGHER_IS_BETTER

BOOTSTRAP_SAMPLES = 2000
BOOTSTRAP_SEED = 20260401

BYTES_PER_TOKEN = 4  # deterministic stand-in when the runner omits a tokenizer
DEFAULT_K = (1, 5)


class CorpusError(Exception):
    """Schema / determinism / soundness input failure. Exit 2."""


class CompareError(Exception):
    """Comparison refused (digest, runner, host, shape, or non-finite). Exit 2."""


# ----------------------------------------------------------- strict JSON/types


def _is_strict_int(v) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _is_finite_number(v) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v)


def _require_finite(v, label: str, exc_cls=CompareError) -> float:
    if not _is_finite_number(v):
        raise exc_cls(f"{label} must be a finite number, got {v!r}")
    return float(v)


def _reject_json_constant(token: str) -> None:
    raise ValueError(f"non-finite JSON constant not allowed: {token}")


def _json_loads_strict(text: str):
    return json.loads(text, parse_constant=_reject_json_constant)


def _json_dumps_strict(obj, **kwargs) -> str:
    return json.dumps(obj, allow_nan=False, **kwargs)


def _check_no_nonfinite(obj, path: str = "root", exc_cls=CompareError) -> None:
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise exc_cls(f"non-finite float at {path}: {obj!r}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_nonfinite(v, f"{path}.{k}", exc_cls)
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _check_no_nonfinite(v, f"{path}[{idx}]", exc_cls)


def utc_now_iso() -> str:
    epoch = os.environ.get("SOURCE_DATE_EPOCH")
    if epoch is not None:
        try:
            dt = datetime.fromtimestamp(int(epoch), tz=timezone.utc)
            return dt.strftime("%Y-%m-%dT%H:%M:%SZ")
        except (ValueError, OverflowError, OSError):
            pass
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def corpus_path(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit)
    return repo_root() / "benchmarks" / "mcp_eval" / "obligations.json"


# ---------------------------------------------------------------- statistics


def _validate_numeric_seq(xs, label: str = "values") -> list[float]:
    vals: list[float] = []
    for idx, x in enumerate(xs):
        vals.append(_require_finite(x, f"{label}[{idx}]", CorpusError))
    return vals


def median(xs) -> float:
    vals = _validate_numeric_seq(xs, "median")
    if not vals:
        raise CorpusError("median requires at least one finite value")
    return float(statistics.median(vals))


def mad(xs) -> float:
    """Median absolute deviation from the median. 0.0 for a single point."""
    vals = _validate_numeric_seq(xs, "mad")
    if not vals:
        raise CorpusError("mad requires at least one finite value")
    med = float(statistics.median(vals))
    return float(statistics.median([abs(x - med) for x in vals]))


def iqr(xs) -> float:
    """Inclusive Tukey IQR (Q3 - Q1). 0.0 below two points."""
    vals = _validate_numeric_seq(xs, "iqr")
    if len(vals) < 2:
        return 0.0
    # Same quartile method as scripts/bench_rust_parity.py.
    q1, _, q3 = statistics.quantiles(vals, n=4, method="inclusive")
    return float(q3 - q1)


def percentile(xs, q: float) -> float:
    """Deterministic linear-interpolated percentile ``q`` in ``[0, 100]``."""
    vals = sorted(_validate_numeric_seq(xs, "percentile"))
    if not vals:
        raise CorpusError("percentile requires at least one finite value")
    if not _is_finite_number(q) or q < 0.0 or q > 100.0:
        raise CorpusError(f"percentile q must be in 0..100, got {q!r}")
    if len(vals) == 1:
        return float(vals[0])
    pos = (q / 100.0) * (len(vals) - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(vals[lo])
    frac = pos - lo
    return float(vals[lo] + frac * (vals[hi] - vals[lo]))


def rel_spread(xs) -> float | None:
    """Relative range ``(max - min) / |median|``, or ``None`` when undefined.

    When ``median == 0`` and values vary, returns ``None`` rather than ``inf``
    so callers never propagate non-finite spreads or bands.
    """
    vals = _validate_numeric_seq(xs, "rel_spread")
    if len(vals) < 2:
        return 0.0
    med = float(statistics.median(vals))
    if med == 0.0:
        return 0.0 if max(vals) == min(vals) else None
    return (max(vals) - min(vals)) / abs(med)


def summarize(xs) -> dict:
    vals = _validate_numeric_seq(xs, "summarize")
    rs = None if not vals else rel_spread(vals)
    return {
        "n": len(vals),
        "median": None if not vals else round(median(vals), 6),
        "mad": None if not vals else round(mad(vals), 6),
        "iqr": None if not vals else round(iqr(vals), 6),
        "min": None if not vals else round(min(vals), 6),
        "max": None if not vals else round(max(vals), 6),
        "rel_spread": None if rs is None else round(rs, 6),
        "values": [round(v, 6) for v in vals],
    }


def noise_band(baseline_median: float, baseline_rel_spread: float | None, metric: str,
               *, absolute_dispersion: float | None = None) -> float:
    """Half-width of the accept band around the baseline median for magnitude metrics.

    Uses within-obligation MAD (``absolute_dispersion``) when available, and
    otherwise ``SPREAD_SAFETY`` times the relative spread, floored at 10% of
    the baseline, plus an absolute floor. Rejects non-finite inputs and handles
    ``baseline_median == 0`` cleanly without producing ``inf`` or ``nan``.
    """
    b_med = _require_finite(baseline_median, f"{metric}.baseline_median", CompareError)
    floor = _require_finite(ABS_FLOOR.get(metric, 0.0), f"{metric}.abs_floor", CompareError)
    if absolute_dispersion is not None:
        disp = _require_finite(absolute_dispersion, f"{metric}.absolute_dispersion", CompareError)
        if disp < 0.0:
            raise CompareError(f"{metric}.absolute_dispersion must be >= 0, got {disp}")
        band = max(MIN_REL_TOLERANCE * abs(b_med), SPREAD_SAFETY * disp) + floor
    else:
        if baseline_rel_spread is None:
            rel = 0.0
        else:
            rel = _require_finite(baseline_rel_spread, f"{metric}.baseline_rel_spread", CompareError)
            if rel < 0.0:
                raise CompareError(f"{metric}.baseline_rel_spread must be >= 0, got {rel}")
        factor = max(MIN_REL_TOLERANCE, SPREAD_SAFETY * rel)
        band = abs(b_med) * factor + floor
    return _require_finite(band, f"{metric}.noise_band", CompareError)


def paired_bootstrap_ci(
    deltas: list[float],
    *,
    n_boot: int = BOOTSTRAP_SAMPLES,
    seed: int = BOOTSTRAP_SEED,
) -> tuple[float, float, float]:
    """Deterministic two-sided 95% paired bootstrap CI for mean per-obligation delta.

    Returns ``(mean_delta, ci_low, ci_high)``. Independent of ``PYTHONHASHSEED``
    and wall clock.
    """
    if not deltas:
        raise CompareError("paired_bootstrap_ci requires at least one paired delta")
    clean = [_require_finite(d, f"paired_delta[{i}]", CompareError) for i, d in enumerate(deltas)]
    n = len(clean)
    mean_d = sum(clean) / n
    if all(d == clean[0] for d in clean):
        return (
            _require_finite(mean_d, "paired_delta.mean", CompareError),
            _require_finite(mean_d, "paired_delta.ci_low", CompareError),
            _require_finite(mean_d, "paired_delta.ci_high", CompareError),
        )
    rng = random.Random(seed)
    means = [sum(rng.choices(clean, k=n)) / n for _ in range(n_boot)]
    means.sort()
    lo_idx = int(0.025 * (n_boot - 1))
    hi_idx = int(0.975 * (n_boot - 1))
    return (
        _require_finite(mean_d, "paired_delta.mean", CompareError),
        _require_finite(means[lo_idx], "paired_delta.ci_low", CompareError),
        _require_finite(means[hi_idx], "paired_delta.ci_high", CompareError),
    )


def pass_at_k(n: int, c: int, k: int) -> float:
    """Unbiased pass@k (Chen et al. 2021): 1 - C(n-c, k) / C(n, k)."""
    if not (_is_strict_int(n) and _is_strict_int(c) and _is_strict_int(k)):
        raise CorpusError(f"pass@k arguments must be strict integers (n={n!r}, c={c!r}, k={k!r})")
    if k <= 0 or n <= 0 or k > n:
        return float("nan")
    if c < 0 or c > n:
        raise CorpusError(f"pass@k got c={c} outside 0..{n}")
    if n - c < k:
        return 1.0
    # multiplicative form avoids big integers in the ratio
    log_ratio = 0.0
    for i in range(k):
        log_ratio += math.log(n - c - i) - math.log(n - i)
    return 1.0 - math.exp(log_ratio)


def estimate_tokens(text: str) -> int:
    """Deterministic byte estimator: ceil(utf8_bytes / 4), minimum 1 if non-empty."""
    if not text:
        return 0
    nbytes = len(text.encode("utf-8"))
    return max(1, (nbytes + BYTES_PER_TOKEN - 1) // BYTES_PER_TOKEN)


# ----------------------------------------------------------- git source check


def _in_git_repo(root: Path) -> bool:
    try:
        proc = subprocess.run(
            ["git", "-C", str(root), "rev-parse", "--git-dir"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        return proc.returncode == 0
    except OSError:
        return False


def _git_show_batch(root: Path, specs: list[tuple[str, str]]) -> dict[tuple[str, str], str | None]:
    """Fetch ``commit:path`` blobs in one ``git cat-file --batch`` call."""
    unique = list(dict.fromkeys(specs))
    if not unique:
        return {}
    req = "".join(f"{commit}:{fpath}\n" for commit, fpath in unique).encode("utf-8")
    proc = subprocess.run(
        ["git", "-C", str(root), "cat-file", "--batch"],
        input=req,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != 0:
        return {spec: None for spec in unique}
    data = proc.stdout
    pos = 0
    out: dict[tuple[str, str], str | None] = {}
    for spec in unique:
        nl = data.find(b"\n", pos)
        if nl == -1:
            out[spec] = None
            continue
        header = data[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        parts = header.split(" ")
        if len(parts) == 3 and parts[1] == "blob":
            size = int(parts[2])
            blob = data[pos : pos + size]
            pos += size + 1  # trailing newline after object payload
            out[spec] = blob.decode("utf-8", errors="replace")
        else:
            out[spec] = None
    return out


def _normalize_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text.strip())


def _extract_lean_theorem_header(lines: list[str], start_line: int) -> str | None:
    """Extract a Lean 4 theorem header starting at 1-indexed ``start_line``.

    Reads up to the proof delimiter (top-level ``:=`` not belonging to a
    ``let`` binder, or a line-leading equation-compiler ``|`` outside
    ``match``), stripping Lean comments while preserving structure.
    """
    if start_line < 1 or start_line > len(lines):
        return None
    text = "\n".join(lines[start_line - 1 : start_line + 60])
    i = 0
    n = len(text)
    depth = 0
    in_block = 0
    in_str = False
    pending_let = 0
    match_depth = 0
    out: list[str] = []
    found = False
    while i < n:
        ch = text[i]
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if text[i : i + 2] == "/-":
            in_block += 1
            i += 2
            continue
        if in_block > 0:
            if text[i : i + 2] == "-/":
                in_block -= 1
                i += 2
            else:
                i += 1
            continue
        if text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch in "({[⟨":
            depth += 1
            out.append(ch)
            i += 1
            continue
        if ch in ")}]⟩":
            if depth > 0:
                depth -= 1
            out.append(ch)
            i += 1
            continue
        if depth == 0:
            prev_ok = i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")
            if prev_ok and text[i : i + 3] == "let" and (i + 3 == n or text[i + 3].isspace()):
                pending_let += 1
                out.append("let")
                i += 3
                continue
            if prev_ok and text[i : i + 5] == "match" and (i + 5 == n or text[i + 5].isspace()):
                match_depth += 1
                out.append("match")
                i += 5
                continue
            if text[i : i + 2] == ":=":
                if pending_let > 0:
                    pending_let -= 1
                    out.append(":=")
                    i += 2
                    continue
                found = True
                break
            if ch == "|" and match_depth == 0:
                joined = "".join(out)
                last_nl = joined.rfind("\n")
                prefix = joined[last_nl + 1 :] if last_nl != -1 else joined
                if prefix.strip() == "":
                    found = True
                    break
        out.append(ch)
        i += 1
    if not found:
        return None
    return "".join(out).rstrip()


def _active_lean_namespace(lines: list[str], target_line: int) -> str:
    """Compute the enclosing Lean 4 namespace active at 1-indexed ``target_line``."""
    stack: list[tuple[str, list[str]]] = []
    in_block = 0
    limit = min(max(0, target_line - 1), len(lines))
    for idx in range(limit):
        line = lines[idx]
        if in_block == 0 and "/-" not in line:
            dash = line.find("--")
            s = (line if dash == -1 else line[:dash]).strip()
        else:
            i = 0
            cleaned: list[str] = []
            n = len(line)
            while i < n:
                if in_block == 0 and line[i : i + 2] == "--":
                    break
                if line[i : i + 2] == "/-":
                    in_block += 1
                    i += 2
                    continue
                if in_block > 0:
                    if line[i : i + 2] == "-/":
                        in_block -= 1
                        i += 2
                    else:
                        i += 1
                    continue
                cleaned.append(line[i])
                i += 1
            s = "".join(cleaned).strip()
        if not s:
            continue
        if s == "mutual":
            stack.append(("mutual", []))
            continue
        first = s[0]
        if first == "n" and s.startswith("namespace"):
            m_ns = NS_RE.match(s)
            if m_ns:
                stack.append(("namespace", m_ns.group(1).split(".")))
            continue
        if first == "s" and s.startswith("section"):
            m_sec = SEC_RE.match(s)
            if m_sec:
                stack.append(("section", m_sec.group(1).split(".") if m_sec.group(1) else []))
            continue
        if first == "e" and s.startswith("end"):
            m_end = END_RE.match(s)
            if m_end:
                end_name = m_end.group(1)
                if not end_name:
                    if stack:
                        stack.pop()
                else:
                    rem = end_name.split(".")
                    while rem and stack:
                        kind, parts = stack[-1]
                        if parts == rem:
                            stack.pop()
                            rem = []
                        elif len(parts) > len(rem) and parts[-len(rem) :] == rem:
                            stack[-1] = (kind, parts[: -len(rem)])
                            rem = []
                        elif len(rem) > len(parts) and rem[-len(parts) :] == parts:
                            stack.pop()
                            rem = rem[: -len(parts)]
                        else:
                            break
    ns_parts: list[str] = []
    for kind, parts in stack:
        if kind == "namespace":
            ns_parts.extend(parts)
    return ".".join(ns_parts)


# ------------------------------------------------------------------ corpus


def load_corpus(path: Path) -> dict:
    try:
        doc = _json_loads_strict(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise CorpusError(f"corpus not found: {path}") from exc
    except (json.JSONDecodeError, ValueError) as exc:
        raise CorpusError(f"corpus is not valid finite JSON: {path}: {exc}") from exc
    return doc


def corpus_digest(doc: dict) -> str:
    """Canonical digest. Key order and whitespace do not change it."""
    _check_no_nonfinite(doc, "corpus", CorpusError)
    payload = _json_dumps_strict(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _source_ok(src, oid: str, errors: list[str], *, check_disk: bool = True) -> None:
    if not isinstance(src, dict):
        errors.append(f"{oid}: source must be an object")
        return
    extra = sorted(set(src) - ALLOWED_SOURCE_KEYS)
    if extra:
        errors.append(f"{oid}: source has unknown fields: {extra}")
    kind = src.get("kind")
    if kind not in ("repo_theorem", "minif2f_style"):
        errors.append(f"{oid}: source.kind {kind!r} is not repo_theorem|minif2f_style")
    if src.get("repo") != "Th0rgal/turbo-lean":
        errors.append(f"{oid}: source.repo must be Th0rgal/turbo-lean")
    if "note" in src and not isinstance(src["note"], str):
        errors.append(f"{oid}: source.note must be a string")
    if kind == "repo_theorem":
        path = src.get("path")
        line = src.get("line")
        commit = src.get("commit")
        if not isinstance(path, str) or not path.startswith("lean/LeanNative/") or not path.endswith(".lean"):
            errors.append(f"{oid}: repo_theorem path must be a .lean file under lean/LeanNative/")
        elif check_disk:
            full = repo_root() / path
            if not full.is_file():
                errors.append(f"{oid}: pinned file missing: {path}")
        if not _is_strict_int(line) or line < 1:
            errors.append(f"{oid}: source.line must be a positive integer")
        if not isinstance(commit, str) or not HEX40_RE.match(commit):
            errors.append(f"{oid}: source.commit must be 40 lowercase hex chars")
    elif kind == "minif2f_style":
        if not isinstance(src.get("note"), str) or not src["note"].strip():
            errors.append(f"{oid}: minif2f_style source needs a non-empty note")


def validate_corpus(doc: dict, *, check_files: bool = True, check_git: bool = True) -> list[str]:
    """Return a list of schema / fidelity errors. Empty means the corpus is acceptable."""
    errors: list[str] = []
    if not isinstance(doc, dict):
        return ["corpus root must be an object"]
    try:
        _check_no_nonfinite(doc, "corpus", CorpusError)
    except CorpusError as exc:
        errors.append(str(exc))
    extra_root = sorted(set(doc) - ALLOWED_CORPUS_KEYS)
    if extra_root:
        errors.append(f"corpus root has unknown fields: {extra_root}")
    sv = doc.get("schema_version")
    if not _is_strict_int(sv) or sv != SCHEMA_VERSION:
        errors.append(f"schema_version must be integer {SCHEMA_VERSION}")
    if doc.get("id") != CORPUS_ID:
        errors.append(f"id must be {CORPUS_ID!r}")
    pinned = doc.get("pinned_commit")
    if not isinstance(pinned, str) or not HEX40_RE.match(pinned):
        errors.append("pinned_commit must be 40 lowercase hex chars")
    if "notes" in doc and not isinstance(doc["notes"], str):
        errors.append("notes must be a string")
    obs = doc.get("obligations")
    if not isinstance(obs, list):
        errors.append("obligations must be an array")
        return errors
    declared_count = doc.get("obligation_count")
    if not _is_strict_int(declared_count) or declared_count != OBLIGATION_COUNT or len(obs) != OBLIGATION_COUNT:
        errors.append(
            f"obligation_count must be integer {OBLIGATION_COUNT} and match the array "
            f"(declared {declared_count!r}, got {len(obs)})")
    seen_ids: set[str] = set()
    seen_names: set[str] = set()
    seen_stmt: set[str] = set()
    patterns: set[str] = set()
    categories: set[str] = set()
    git_specs: list[tuple[str, str]] = []
    git_targets: list[tuple[str, dict]] = []
    for index, ob in enumerate(obs):
        oid = ob.get("id") if isinstance(ob, dict) else None
        label = oid if isinstance(oid, str) and oid else f"index {index}"
        if not isinstance(ob, dict):
            errors.append(f"{label}: obligation must be an object")
            continue
        extra_ob = sorted(set(ob) - ALLOWED_OBLIGATION_KEYS)
        if extra_ob:
            errors.append(f"{label}: unknown obligation fields: {extra_ob}")
        for field in REQUIRED_FIELDS:
            if field not in ob:
                errors.append(f"{label}: missing {field}")
        if not isinstance(oid, str) or not oid.startswith(ID_PREFIX):
            errors.append(f"{label}: id must look like {ID_PREFIX}NNN")
        else:
            if oid in seen_ids:
                errors.append(f"{oid}: duplicate id")
            seen_ids.add(oid)
            expected = f"{ID_PREFIX}{index + 1:03d}"
            if oid != expected:
                errors.append(f"{oid}: ids must be dense and ordered, expected {expected}")
        name = ob.get("name")
        if not isinstance(name, str) or not name.strip():
            errors.append(f"{label}: name must be a non-empty string")
        elif name in seen_names:
            errors.append(f"{label}: duplicate name {name!r}")
        else:
            seen_names.add(name)
        cat = ob.get("category")
        if cat not in CATEGORIES:
            errors.append(f"{label}: category {cat!r} not in {CATEGORIES}")
        else:
            categories.add(cat)
        if ob.get("difficulty") not in DIFFICULTIES:
            errors.append(f"{label}: difficulty {ob.get('difficulty')!r} not in {DIFFICULTIES}")
        err = ob.get("error_pattern")
        if err not in ERROR_PATTERNS:
            errors.append(f"{label}: error_pattern {err!r} not in {ERROR_PATTERNS}")
        else:
            patterns.add(err)
        stmt = ob.get("statement")
        if not isinstance(stmt, str) or not stmt.strip():
            errors.append(f"{label}: statement must be a non-empty string")
        elif not stmt.lstrip().startswith("theorem "):
            errors.append(f"{label}: statement must start with 'theorem '")
        else:
            if stmt in seen_stmt:
                errors.append(f"{label}: duplicate statement")
            seen_stmt.add(stmt)
            if isinstance(name, str) and name.split(".")[-1] not in stmt:
                errors.append(f"{label}: statement does not mention {name!r}")
        if "namespace" in ob and not isinstance(ob["namespace"], str):
            errors.append(f"{label}: namespace must be a string")
        if "tags" in ob:
            tags = ob["tags"]
            if not isinstance(tags, list) or not all(isinstance(t, str) and bool(t.strip()) for t in tags):
                errors.append(f"{label}: tags must be an array of non-empty strings")
        if ob.get("expected_sound") is not True:
            errors.append(f"{label}: expected_sound must be true (kernel accept forbids sorryAx and native_decide)")
        hole = ob.get("hole", "sorry")
        if not isinstance(hole, str) or hole != "sorry":
            errors.append(f"{label}: hole must be 'sorry' in this pinned corpus")
        _source_ok(ob.get("source"), str(label), errors, check_disk=check_files)
        src = ob.get("source")
        if (
            isinstance(src, dict)
            and src.get("kind") == "repo_theorem"
            and isinstance(src.get("path"), str)
            and isinstance(src.get("commit"), str)
            and HEX40_RE.match(src["commit"])
            and _is_strict_int(src.get("line"))
            and src["line"] >= 1
        ):
            git_specs.append((src["commit"], src["path"]))
            git_targets.append((str(label), ob))

    if check_files and check_git and git_targets:
        root = repo_root()
        if _in_git_repo(root):
            blobs = _git_show_batch(root, git_specs)
            lines_cache: dict[tuple[str, str], list[str]] = {}
            for label, ob in git_targets:
                src = ob["source"]
                key = (src["commit"], src["path"])
                content = blobs.get(key)
                if content is None:
                    errors.append(f"{label}: git show {src['commit']}:{src['path']} failed")
                    continue
                if key not in lines_cache:
                    lines_cache[key] = content.splitlines()
                lines = lines_cache[key]
                line_no = src["line"]
                extracted = _extract_lean_theorem_header(lines, line_no)
                if extracted is None:
                    errors.append(
                        f"{label}: could not extract theorem header at {src['path']}:{line_no} "
                        f"(commit {src['commit'][:12]})"
                    )
                    continue
                stmt = ob.get("statement")
                if isinstance(stmt, str) and _normalize_ws(stmt) != _normalize_ws(extracted):
                    errors.append(
                        f"{label}: statement does not match git show {src['commit'][:12]}:{src['path']}:{line_no}"
                    )
                expected_ns = _active_lean_namespace(lines, line_no)
                actual_ns = ob.get("namespace", "")
                if isinstance(actual_ns, str) and actual_ns != expected_ns:
                    errors.append(
                        f"{label}: namespace {actual_ns!r} does not match enclosing namespace "
                        f"{expected_ns!r} at {src['path']}:{line_no}"
                    )

    missing_patterns = [p for p in ERROR_PATTERNS if p not in patterns]
    if missing_patterns:
        errors.append(f"corpus misses error patterns: {missing_patterns}")
    missing_cats = [c for c in CATEGORIES if c not in categories]
    if missing_cats:
        errors.append(f"corpus misses categories: {missing_cats}")
    return errors


def obligation_task(ob: dict) -> str:
    """The exact text a runner is asked to close. Deterministic."""
    ns = ob.get("namespace")
    header = f"-- {ob['id']} {ob['category']}/{ob['difficulty']} pattern={ob['error_pattern']}\n"
    if ns:
        header += f"-- namespace {ns}\n"
    return header + ob["statement"].rstrip() + " := by\n  sorry\n"


# -------------------------------------------------------------------- runner


def _sound_ok(sample: dict) -> bool:
    """Strict soundness check: both counters must be non-bool integers equal to 0."""
    if not isinstance(sample, dict):
        return False
    sa = sample.get("sorry_ax")
    nd = sample.get("native_decide")
    return _is_strict_int(sa) and sa == 0 and _is_strict_int(nd) and nd == 0


def _require_nonneg_int(val, label: str, exc_cls=CorpusError) -> int:
    if not _is_strict_int(val) or val < 0:
        raise exc_cls(f"{label} must be a non-negative integer, got {val!r}")
    return val


def normalize_sample(ob: dict, raw: dict, wall_ms: float) -> dict:
    """One runner attempt -> the metrics row the aggregator trusts.

    Enforces strict ``bool`` for ``passed``, strict non-``bool`` non-negative
    ``int`` for ``sorry_ax`` / ``native_decide`` / token / tool-call counters,
    and finite non-negative ``wall_ms``. A pass counts only when ``passed`` is
    ``True`` *and* both soundness counters are zero.
    """
    oid = ob.get("id", "unknown") if isinstance(ob, dict) else "unknown"
    if not isinstance(raw, dict):
        raise CorpusError(f"{oid}: runner sample must be a dict")
    passed_raw = raw.get("passed")
    if not isinstance(passed_raw, bool):
        raise CorpusError(f"{oid}: sample.passed must be a strict bool, got {passed_raw!r}")
    sorry_ax = _require_nonneg_int(raw.get("sorry_ax"), f"{oid}: sample.sorry_ax", CorpusError)
    native_decide = _require_nonneg_int(raw.get("native_decide"), f"{oid}: sample.native_decide", CorpusError)

    prompt = raw.get("prompt_text")
    completion = raw.get("completion_text") or ""
    tool_text = raw.get("tool_response_text") or ""
    if raw.get("prompt_tokens") is None:
        prompt_tokens = estimate_tokens(prompt if isinstance(prompt, str) else obligation_task(ob))
    else:
        prompt_tokens = _require_nonneg_int(raw["prompt_tokens"], f"{oid}: sample.prompt_tokens", CorpusError)
    if raw.get("completion_tokens") is None:
        completion_tokens = estimate_tokens(completion)
    else:
        completion_tokens = _require_nonneg_int(raw["completion_tokens"], f"{oid}: sample.completion_tokens", CorpusError)
    if raw.get("tool_response_tokens") is None:
        tool_tokens = estimate_tokens(tool_text)
    else:
        tool_tokens = _require_nonneg_int(raw["tool_response_tokens"], f"{oid}: sample.tool_response_tokens", CorpusError)

    raw_wall = wall_ms if raw.get("wall_ms") is None else raw["wall_ms"]
    wall_val = _require_finite(raw_wall, f"{oid}: sample.wall_ms", CorpusError)
    if wall_val < 0.0:
        raise CorpusError(f"{oid}: sample.wall_ms must be >= 0, got {wall_val}")

    tool_calls_raw = 0 if raw.get("tool_calls") is None else raw["tool_calls"]
    tool_calls = _require_nonneg_int(tool_calls_raw, f"{oid}: sample.tool_calls", CorpusError)

    claimed = passed_raw
    sound = _sound_ok(raw)
    return {
        "passed": claimed and sound,
        "claimed_passed": claimed,
        "sound": sound,
        "sorry_ax": sorry_ax,
        "native_decide": native_decide,
        "prompt_tokens": prompt_tokens,
        "completion_tokens": completion_tokens,
        "tool_response_tokens": tool_tokens,
        "total_tokens": prompt_tokens + completion_tokens + tool_tokens,
        "wall_ms": round(wall_val, 3),
        "tool_calls": tool_calls,
        "error": raw.get("error"),
    }


def mock_attempt(ob: dict, sample_index: int, seed: int) -> dict:
    """Deterministic offline runner. No network, no key, no clock or hash-seed dependence.

    Failures follow the pinned error pattern so a mock campaign still has a
    spread of passes and soundness rejects. The same ``(id, sample, seed)``
    always yields the same row across any ``PYTHONHASHSEED``.
    """
    digest = hashlib.sha256(f"{seed}:{ob['id']}:{sample_index}".encode("utf-8")).digest()
    diff_offset = hashlib.sha256(ob["difficulty"].encode("utf-8")).digest()[0] % 7
    roll = digest[0] / 255.0
    # Pass rates by pattern. Hard unknown-ident / multi-hole fail more often.
    base = {
        "omega": 0.85, "arith": 0.80, "simp": 0.75, "rw": 0.70,
        "adt": 0.65, "cases": 0.60, "unknown_ident": 0.40,
        "type_mismatch": 0.35, "multi_hole": 0.30,
    }[ob["error_pattern"]]
    if ob["difficulty"] == "hard":
        base -= 0.15
    elif ob["difficulty"] == "easy":
        base += 0.10
    passed = roll < max(0.05, min(0.95, base))
    # A slice of "passes" are unsound (sorryAx or native_decide leaked).
    unsound = passed and digest[1] < 8
    tool_calls = 1 + (digest[2] % 4)
    prompt = obligation_task(ob)
    # Sample index changes the completion length so a multi-sample run has a
    # non-zero within-obligation token MAD. Still pure function of the seed.
    completion = ("sorry" if not passed else ("native_decide" if unsound and digest[1] % 2 else "omega"))
    completion += " " + ("." * (digest[4] % 24))
    tool_text = f"kernel:{'ok' if passed and not unsound else 'reject'}:" + ("t" * tool_calls)
    wall = 20.0 + (digest[3] / 255.0) * 30.0 + diff_offset
    return {
        "passed": passed,
        "sorry_ax": 1 if unsound and digest[1] % 2 == 0 else 0,
        "native_decide": 1 if unsound and digest[1] % 2 == 1 else 0,
        "prompt_text": prompt,
        "completion_text": completion,
        "tool_response_text": tool_text,
        "tool_calls": tool_calls,
        "wall_ms": wall,
    }


# ------------------------------------------------ H2-MCP-4 turbo_auto_close runner

AUTO_CLOSE_PORTFOLIOS = ("default", "fast", "arithmetic", "deep", "mathlib")
_TOPLEVEL_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|example|"
    r"namespace|section|end|open|variable|universe|attribute|set_option|mutual|#check|#eval|#print)\b"
)


def _stub_decl_proof_with_sorry(source_text: str, start_line: int, body: tuple[str, ...] = ("sorry",)) -> str:
    """Replace the proof body of the declaration starting at 1-indexed ``start_line`` with
    ``:= by`` followed by ``body`` (default ``sorry``), one tactic per line.

    Operates strictly in memory on a copy of the source text so tracked repo files are never modified.
    """
    lines = source_text.splitlines()
    if start_line < 1 or start_line > len(lines):
        raise CorpusError(f"start_line {start_line} out of range (file has {len(lines)} lines)")
    header = _extract_lean_theorem_header(lines, start_line)
    if header is None:
        raise CorpusError(f"could not extract theorem header at line {start_line}")

    # Find the exclusive end line (0-indexed) of the target declaration.
    first_line = lines[start_line - 1]
    base_indent = len(first_line) - len(first_line.lstrip(" "))
    end_idx = start_line  # 0-indexed line after start_line
    in_block = 0
    while end_idx < len(lines):
        raw_line = lines[end_idx]
        stripped = raw_line.strip()
        if in_block > 0:
            in_block += raw_line.count("/-") - raw_line.count("-/")
            if in_block < 0:
                in_block = 0
            end_idx += 1
            continue
        if not stripped or stripped.startswith("--"):
            end_idx += 1
            continue
        if stripped.startswith("/-"):
            in_block = raw_line.count("/-") - raw_line.count("-/")
            if in_block < 0:
                in_block = 0
            end_idx += 1
            continue
        indent = len(raw_line) - len(raw_line.lstrip(" "))
        if indent <= base_indent and _TOPLEVEL_DECL_START_RE.match(stripped):
            break
        end_idx += 1

    # Preserve any blank/comment lines that immediately precede the next declaration.
    while end_idx > start_line and (not lines[end_idx - 1].strip() or lines[end_idx - 1].lstrip().startswith("--")):
        end_idx -= 1

    indent_prefix = " " * base_indent
    stubbed_decl = f"{header.rstrip()} := by\n" + "\n".join(f"{indent_prefix}  {t}" for t in body)
    rebuilt = lines[: start_line - 1] + stubbed_decl.splitlines() + lines[end_idx:]
    out = "\n".join(rebuilt)
    if source_text.endswith("\n"):
        out += "\n"
    return out


def _resolve_full_decl_name(ns: str, name: str) -> str:
    """Combine enclosing ``namespace`` and declaration ``name`` without doubling shared suffix/prefix."""
    ns = ns.strip()
    name = name.strip()
    if not ns or name.startswith(f"{ns}."):
        return name
    ns_parts = ns.split(".")
    name_parts = name.split(".")
    max_overlap = min(len(ns_parts), len(name_parts) - 1)
    for k in range(max_overlap, 0, -1):
        if ns_parts[-k:] == name_parts[:k]:
            return ".".join(ns_parts + name_parts[k:])
    return f"{ns}.{name}"


def _materialize_obligation_for_auto_close(
    ob: dict,
    scratch_dir: Path,
    root: Path,
) -> tuple[Path, str, Path]:
    """Write a temporary Lean file containing the target obligation stubbed with ``sorry``."""
    lean_proj_dir = root / "lean"
    src = ob["source"]
    full_decl = _resolve_full_decl_name(ob.get("namespace") or "", ob["name"])
    if src["kind"] == "minif2f_style":
        tmp_path = scratch_dir / f"{ob['id']}.lean"
        content = f"import Init\n\n{ob['statement'].rstrip()} := by\n  sorry\n"
        tmp_path.write_text(content, encoding="utf-8")
        return tmp_path, full_decl, lean_proj_dir

    rel_path = src["path"]
    disk_path = root / rel_path
    if disk_path.is_file():
        orig_text = disk_path.read_text(encoding="utf-8")
    else:
        blobs = _git_show_batch(root, [(src["commit"], rel_path)])
        orig_text = blobs.get((src["commit"], rel_path))
        if orig_text is None:
            raise CorpusError(f"{ob['id']}: missing source {rel_path}")
    stubbed = _stub_decl_proof_with_sorry(orig_text, src["line"])
    safe_stem = Path(rel_path).stem
    tmp_path = scratch_dir / f"{ob['id']}_{safe_stem}.lean"
    tmp_path.write_text(stubbed, encoding="utf-8")
    return tmp_path, full_decl, lean_proj_dir


def _parse_auto_close_response(ob: dict, payload: dict, raw_text: str, wall_ms: float) -> dict:
    """Convert a ``turbo_auto_close`` MCP tool payload into a strict ``normalize_sample`` input dict."""
    ok_flag = payload.get("ok") is True and payload.get("closed") is True
    sorry_ax = payload.get("sorry_ax", 0)
    if not _is_strict_int(sorry_ax) or sorry_ax < 0:
        sorry_ax = 1 if ok_flag else 0
    escape_sum = 0
    for key in ("native_decide", "of_reduce_nat", "trust_compiler", "custom_axioms"):
        v = payload.get(key, 0)
        if not _is_strict_int(v) or v < 0:
            escape_sum += 1 if ok_flag else 0
        else:
            escape_sum += v
    winner = payload.get("winning_closer") if isinstance(payload.get("winning_closer"), str) else ""
    err_msg = None if ok_flag else (payload.get("error") or payload.get("kind") or "not_closed")
    return {
        "passed": ok_flag,
        "sorry_ax": sorry_ax,
        "native_decide": escape_sum,
        "prompt_text": obligation_task(ob),
        "completion_text": winner,
        "tool_response_text": raw_text,
        "tool_calls": 1,
        "wall_ms": wall_ms,
        "error": err_msg,
    }


# H2-MCP-5 paired baseline: the `default` auto_close portfolio, raced verbatim via turbo_try_candidates.
DEFAULT_TRY_CANDIDATES = (
    "by rfl", "by simp", "by omega", "by grind", "by decide", "by simp_all", "by constructor",
    "by trivial", "by ac_rfl", "by bv_omega", "by simp; omega", "by simp_all; omega", "by simp_all; grind",
)


def _load_try_candidates(path: str | None) -> dict | list:
    """``--candidates-json``: a 1..16 string list for every obligation, or ``{id: list}``."""
    if path is None:
        return list(DEFAULT_TRY_CANDIDATES)
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    lists = data.values() if isinstance(data, dict) else [data]
    for lst in lists:
        if not (isinstance(lst, list) and 1 <= len(lst) <= 16 and all(isinstance(c, str) and c.strip() for c in lst)):
            raise CorpusError("--candidates-json must hold 1..16 non-empty candidate strings per obligation")
    return data


def _parse_try_candidates_response(ob: dict, payload: dict, raw_text: str, wall_ms: float) -> dict:
    """A try_candidates pass counts only when the winner was *applied*: with ``apply_winner`` the
    server re-verifies the unstubbed splice (strict progress, preserved ``stmt_hash``, transitive
    ``collectAxioms`` with 0 disallowed axioms) before writing, so an un-applied ``ok`` is not trusted."""
    ok_flag = payload.get("ok") is True and payload.get("applied") is True
    winner = payload.get("winning_candidate") if isinstance(payload.get("winning_candidate"), str) else ""
    return {
        "passed": ok_flag,
        "sorry_ax": 0,
        "native_decide": 0,
        "prompt_text": obligation_task(ob),
        "completion_text": winner,
        "tool_response_text": raw_text,
        "tool_calls": 1,
        "wall_ms": wall_ms,
        "error": None if ok_flag else (payload.get("error") or payload.get("kind") or "not_closed"),
    }


def _run_provenance(bin_path: str, root: Path) -> dict:
    """Binary hash + source pin recorded in every live result so numbers are reproducible."""
    def git(*a: str) -> str:
        r = subprocess.run(["git", *a], cwd=root, capture_output=True, text=True)
        return r.stdout.strip()
    def sha(p: Path) -> str | None:
        return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None
    dirty = sorted(l[3:] for l in git("status", "--porcelain", "--untracked-files=no").splitlines() if l.strip())
    return {
        "source_sha": git("rev-parse", "HEAD"),
        "source_dirty_paths": len(dirty),
        "source_dirty_files": dirty,
        # The bytes of *this* harness as loaded, so an edited working copy can never pass as HEAD's.
        "harness_sha256": sha(Path(__file__).resolve()),
        "corpus_sha256": sha(root / "benchmarks" / "mcp_eval" / "obligations.json"),
        "turbo_lean_bin_sha256": sha(Path(bin_path)),
        "turbo_zygote_sha256": sha(root / "lean" / ".lake" / "build" / "bin" / "turbo-zygote"),
        "hostname": platform.node(),
        "nproc": os.cpu_count(),
    }


def _resolve_turbo_lean_bin(explicit: str | None) -> str:
    if explicit:
        return explicit
    root = repo_root()
    for cand in (
        root / "target" / "release" / "turbo-lean",
        root / "target" / "debug" / "turbo-lean",
    ):
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    found = shutil.which("turbo-lean")
    if found:
        return found
    raise CorpusError("could not find turbo-lean binary; pass --turbo-lean-bin /path/to/turbo-lean")


class _McpStdioClient:
    """Minimal Content-Length framed JSON-RPC 2.0 client over ``turbo-lean mcp`` stdio."""

    def __init__(self, bin_path: str, project_dir: Path) -> None:
        env = os.environ.copy()
        # Run directly against the requested binary rather than forwarding to a host daemon.
        env["TURBO_LEAN_NO_DAEMON"] = "1"
        # Route stderr to an unlinked temp file rather than a 64 KiB OS pipe so long
        # multi-obligation runs can never deadlock on unread stderr output.
        self._stderr_file = tempfile.TemporaryFile(mode="w+b")
        try:
            self._proc = subprocess.Popen(
                [bin_path, "mcp", "--project-dir", str(project_dir)],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=self._stderr_file,
                env=env,
            )
            self._next_id = 1
            init_resp = self.request("initialize", {})
            if "error" in init_resp:
                raise CorpusError(f"MCP initialize failed: {init_resp['error']}")
            self._send({"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}})
        except Exception:
            self.close()
            raise

    def _read_stderr_tail(self, max_chars: int = 400) -> str:
        if getattr(self, "_stderr_file", None) is None:
            return ""
        try:
            self._stderr_file.flush()
            self._stderr_file.seek(0, os.SEEK_END)
            size = self._stderr_file.tell()
            self._stderr_file.seek(max(0, size - max(4096, max_chars * 4)))
            return self._stderr_file.read().decode("utf-8", errors="replace")[-max_chars:]
        except Exception:
            return ""

    def _send(self, obj: dict) -> None:
        assert self._proc.stdin is not None
        body = _json_dumps_strict(obj).encode("utf-8")
        frame = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body
        self._proc.stdin.write(frame)
        self._proc.stdin.flush()

    def _recv(self) -> dict:
        assert self._proc.stdout is not None
        content_len: int | None = None
        while True:
            line = self._proc.stdout.readline()
            if not line:
                stderr_tail = self._read_stderr_tail(400)
                raise CorpusError(f"MCP server closed stdout unexpectedly: {stderr_tail}")
            stripped = line.decode("ascii", errors="replace").strip()
            if not stripped:
                if content_len is not None:
                    break
                continue
            if stripped.lower().startswith("content-length:"):
                content_len = int(stripped.split(":", 1)[1].strip())
        payload = self._proc.stdout.read(content_len)
        return _json_loads_strict(payload.decode("utf-8"))

    def request(self, method: str, params: dict) -> dict:
        req_id = self._next_id
        self._next_id += 1
        self._send({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
        return self._recv()

    def call_tool(self, name: str, arguments: dict) -> tuple[dict, str]:
        resp = self.request("tools/call", {"name": name, "arguments": arguments})
        if "error" in resp:
            raw = _json_dumps_strict(resp["error"])
            return {"ok": False, "closed": False, "kind": "error", "error": raw}, raw
        content = (resp.get("result") or {}).get("content") or []
        raw_text = content[0].get("text", "{}") if content and isinstance(content[0], dict) else "{}"
        try:
            parsed = _json_loads_strict(raw_text)
            if not isinstance(parsed, dict):
                parsed = {"ok": False, "closed": False, "kind": "error", "error": raw_text}
        except (json.JSONDecodeError, ValueError):
            parsed = {"ok": False, "closed": False, "kind": "error", "error": raw_text}
        return parsed, raw_text

    def close(self) -> None:
        proc = getattr(self, "_proc", None)
        if proc is not None:
            try:
                if proc.stdin:
                    proc.stdin.close()
            except OSError:
                pass
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
        stderr_file = getattr(self, "_stderr_file", None)
        if stderr_file is not None:
            try:
                stderr_file.close()
            except OSError:
                pass
            self._stderr_file = None


def run_obligation(ob: dict, samples: int, seed: int, runner) -> dict:
    rows = []
    for i in range(samples):
        t0 = time.perf_counter()
        raw = runner(ob, i, seed)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        rows.append(normalize_sample(ob, raw, elapsed_ms if raw.get("wall_ms") is None else raw["wall_ms"]))
    correct = sum(1 for r in rows if r["passed"])
    pass_ks = {}
    for k in DEFAULT_K:
        if k <= samples:
            pass_ks[f"pass_at_{k}"] = round(pass_at_k(samples, correct, k), 6)
    return {
        "id": ob["id"],
        "name": ob["name"],
        "category": ob["category"],
        "difficulty": ob["difficulty"],
        "error_pattern": ob["error_pattern"],
        "samples": samples,
        "correct": correct,
        **pass_ks,
        "wall_ms": summarize([r["wall_ms"] for r in rows]),
        "total_tokens": summarize([r["total_tokens"] for r in rows]),
        "tool_calls": summarize([r["tool_calls"] for r in rows]),
        "sound_failures": sum(1 for r in rows if r["claimed_passed"] and not r["sound"]),
        "attempts": rows,
    }


def _mean_within_mad(per_ob: list[dict], field: str) -> float | None:
    mads = []
    for row in per_ob:
        summary = row.get(field) or {}
        val = summary.get("mad")
        if _is_finite_number(val):
            mads.append(float(val))
    if not mads:
        return None
    return round(sum(mads) / len(mads), 6)


def _round_opt(val: float | None, ndigits: int) -> float | None:
    if val is None:
        return None
    return round(_require_finite(val, "spread", CorpusError), ndigits)


def aggregate(per_ob: list[dict], doc: dict, meta: dict) -> dict:
    n = len(per_ob)
    first_pass = []
    for row in per_ob:
        first = row["attempts"][0]["passed"] if row["attempts"] else False
        first_pass.append(1.0 if first else 0.0)
    k_means = {}
    for key in ("pass_at_1", "pass_at_5"):
        vals = [row[key] for row in per_ob if key in row]
        if vals:
            k_means[key] = round(sum(vals) / len(vals), 6)
    walls = [row["wall_ms"]["median"] for row in per_ob]
    tokens = [row["total_tokens"]["median"] for row in per_ob]
    tools = [row["tool_calls"]["median"] for row in per_ob]
    sound_rates = []
    for row in per_ob:
        attempts = row["attempts"]
        sound_rates.append(sum(1 for a in attempts if a["sound"]) / len(attempts) if attempts else 0.0)
    by_pattern: dict[str, dict] = {}
    for pattern in ERROR_PATTERNS:
        group = [r for r in per_ob if r["error_pattern"] == pattern]
        if not group:
            continue
        by_pattern[pattern] = {
            "n": len(group),
            "pass_at_1": round(sum(r.get("pass_at_1", 0.0) for r in group) / len(group), 6),
            "median_wall_ms": round(median([r["wall_ms"]["median"] for r in group]), 3),
            "median_total_tokens": round(median([r["total_tokens"]["median"] for r in group]), 3),
        }
    result = {
        "schema_version": SCHEMA_VERSION,
        "kind": "mcp_eval_results",
        "created_utc": utc_now_iso(),
        "corpus_id": doc.get("id"),
        "corpus_digest": corpus_digest(doc),
        "obligation_count": n,
        "metrics": {
            "pass_at_1": k_means.get("pass_at_1", round(sum(first_pass) / n, 6) if n else None),
            "pass_at_1_first_sample": round(sum(first_pass) / n, 6) if n else None,
            **({"pass_at_5": k_means["pass_at_5"]} if "pass_at_5" in k_means else {}),
            "sound_pass_rate": round(sum(sound_rates) / n, 6) if n else None,
            "median_wall_ms": round(median(walls), 3) if walls else None,
            "p50_wall_ms": round(percentile(walls, 50.0), 3) if walls else None,
            "p95_wall_ms": round(percentile(walls, 95.0), 3) if walls else None,
            "mad_wall_ms": round(mad(walls), 3) if walls else None,
            "iqr_wall_ms": round(iqr(walls), 3) if walls else None,
            "median_total_tokens": round(median(tokens), 3) if tokens else None,
            "mad_total_tokens": round(mad(tokens), 3) if tokens else None,
            "iqr_total_tokens": round(iqr(tokens), 3) if tokens else None,
            "median_tool_calls": round(median(tools), 3) if tools else None,
            "mad_tool_calls": round(mad(tools), 3) if tools else None,
            "iqr_tool_calls": round(iqr(tools), 3) if tools else None,
            "unsound_accepts": sum(r["sound_failures"] for r in per_ob),
        },
        "by_error_pattern": by_pattern,
        "spread": {
            "wall_ms_rel_spread": _round_opt(rel_spread(walls), 6) if walls else None,
            "total_tokens_rel_spread": _round_opt(rel_spread(tokens), 6) if tokens else None,
            "tool_calls_rel_spread": _round_opt(rel_spread(tools), 6) if tools else None,
            # Within-obligation MAD, averaged. This is the noise a paired gate
            # tolerates for magnitude metrics; cross-obligation spread is corpus mix.
            "wall_ms_within_mad": _mean_within_mad(per_ob, "wall_ms"),
            "total_tokens_within_mad": _mean_within_mad(per_ob, "total_tokens"),
            "tool_calls_within_mad": _mean_within_mad(per_ob, "tool_calls"),
        },
        "host": {"system": platform.system(), "machine": platform.machine()},
        "meta": meta,
        "obligations": per_ob,
    }
    _check_no_nonfinite(result, "result", CorpusError)
    return result


# --------------------------------------------------------------- comparison


def _recompute_from_attempts(result: dict, side: str) -> dict:
    """Recompute all per-obligation and aggregate metrics strictly from ``obligations[].attempts``.

    Prevents spoofing via edited top-level ``metrics``, ``spread``, or
    per-obligation summary fields.
    """
    obs = result.get("obligations")
    if not isinstance(obs, list) or not obs:
        raise CompareError(f"{side}: obligations must be a non-empty list")
    per_ob: dict[str, dict] = {}
    walls: list[float] = []
    tokens: list[float] = []
    tools: list[float] = []
    wall_mads: list[float] = []
    token_mads: list[float] = []
    tool_mads: list[float] = []
    pass_rates: list[float] = []
    sound_rates: list[float] = []
    unsound_accepts = 0

    for idx, row in enumerate(obs):
        if not isinstance(row, dict):
            raise CompareError(f"{side}: obligations[{idx}] must be an object")
        oid = row.get("id")
        if not isinstance(oid, str) or not oid.strip():
            raise CompareError(f"{side}: obligations[{idx}].id must be a non-empty string")
        if oid in per_ob:
            raise CompareError(f"{side}: duplicate obligation id {oid!r}")
        attempts = row.get("attempts")
        if not isinstance(attempts, list) or not attempts:
            raise CompareError(f"{side}: {oid}: attempts must be a non-empty list")

        ob_walls: list[float] = []
        ob_tokens: list[float] = []
        ob_tools: list[float] = []
        ob_correct = 0
        ob_sound = 0
        ob_sound_failures = 0

        for a_idx, att in enumerate(attempts):
            apref = f"{side}.{oid}.attempts[{a_idx}]"
            if not isinstance(att, dict):
                raise CompareError(f"{apref} must be an object")
            passed_raw = att.get("passed")
            if not isinstance(passed_raw, bool):
                raise CompareError(f"{apref}.passed must be a strict bool, got {passed_raw!r}")
            if "claimed_passed" in att:
                claimed_raw = att["claimed_passed"]
                if not isinstance(claimed_raw, bool):
                    raise CompareError(f"{apref}.claimed_passed must be a strict bool, got {claimed_raw!r}")
            else:
                claimed_raw = passed_raw
            sa = _require_nonneg_int(att.get("sorry_ax"), f"{apref}.sorry_ax", CompareError)
            nd = _require_nonneg_int(att.get("native_decide"), f"{apref}.native_decide", CompareError)
            sound = (sa == 0 and nd == 0)
            # An attempt counts as passed iff passed==True AND both soundness counters are 0.
            effective_passed = passed_raw and sound
            # Any claimed or recorded pass with nonzero sorry_ax / native_decide is an unsound accept.
            is_unsound_accept = (claimed_raw or passed_raw) and not sound

            w = _require_finite(att.get("wall_ms"), f"{apref}.wall_ms", CompareError)
            if w < 0.0:
                raise CompareError(f"{apref}.wall_ms must be >= 0, got {w}")
            tc = _require_nonneg_int(att.get("tool_calls"), f"{apref}.tool_calls", CompareError)
            tt = _require_nonneg_int(att.get("total_tokens"), f"{apref}.total_tokens", CompareError)
            comp_keys = ("prompt_tokens", "completion_tokens", "tool_response_tokens")
            if any(k in att for k in comp_keys):
                if not all(k in att for k in comp_keys):
                    raise CompareError(f"{apref}: partial token breakdown is not allowed")
                pt = _require_nonneg_int(att["prompt_tokens"], f"{apref}.prompt_tokens", CompareError)
                ct = _require_nonneg_int(att["completion_tokens"], f"{apref}.completion_tokens", CompareError)
                rt = _require_nonneg_int(att["tool_response_tokens"], f"{apref}.tool_response_tokens", CompareError)
                if tt != pt + ct + rt:
                    raise CompareError(
                        f"{apref}: total_tokens ({tt}) != prompt+completion+tool_response ({pt + ct + rt})"
                    )

            ob_walls.append(w)
            ob_tokens.append(float(tt))
            ob_tools.append(float(tc))
            if effective_passed:
                ob_correct += 1
            if sound:
                ob_sound += 1
            if is_unsound_accept:
                ob_sound_failures += 1

        n_att = len(attempts)
        ob_pass_at_1 = pass_at_k(n_att, ob_correct, 1)
        ob_sound_rate = ob_sound / n_att
        ob_wall_med = median(ob_walls)
        ob_tok_med = median(ob_tokens)
        ob_tool_med = median(ob_tools)
        ob_wall_mad = mad(ob_walls)
        ob_tok_mad = mad(ob_tokens)
        ob_tool_mad = mad(ob_tools)

        per_ob[oid] = {
            "id": oid,
            "samples": n_att,
            "correct": ob_correct,
            "pass_at_1": ob_pass_at_1,
            "sound_rate": ob_sound_rate,
            "sound_failures": ob_sound_failures,
            "wall_ms_median": ob_wall_med,
            "total_tokens_median": ob_tok_med,
            "tool_calls_median": ob_tool_med,
        }
        pass_rates.append(ob_pass_at_1)
        sound_rates.append(ob_sound_rate)
        walls.append(ob_wall_med)
        tokens.append(ob_tok_med)
        tools.append(ob_tool_med)
        wall_mads.append(ob_wall_mad)
        token_mads.append(ob_tok_mad)
        tool_mads.append(ob_tool_mad)
        unsound_accepts += ob_sound_failures

    n_obs = len(per_ob)
    return {
        "per_ob": per_ob,
        "metrics": {
            "pass_at_1": sum(pass_rates) / n_obs,
            "sound_pass_rate": sum(sound_rates) / n_obs,
            "median_wall_ms": median(walls),
            "median_total_tokens": median(tokens),
            "median_tool_calls": median(tools),
            "unsound_accepts": unsound_accepts,
        },
        "spread": {
            "wall_ms_rel_spread": rel_spread(walls),
            "total_tokens_rel_spread": rel_spread(tokens),
            "tool_calls_rel_spread": rel_spread(tools),
            "wall_ms_within_mad": sum(wall_mads) / n_obs,
            "total_tokens_within_mad": sum(token_mads) / n_obs,
            "tool_calls_within_mad": sum(tool_mads) / n_obs,
        },
    }


def _metric_spread(recomputed: dict, metric: str) -> float | None:
    spread = recomputed["spread"]
    if metric == "median_wall_ms":
        return spread["wall_ms_rel_spread"]
    if metric == "median_total_tokens":
        return spread["total_tokens_rel_spread"]
    if metric == "median_tool_calls":
        return spread["tool_calls_rel_spread"]
    return None


def _within_mad(recomputed: dict, metric: str) -> float | None:
    spread = recomputed["spread"]
    key = {
        "median_wall_ms": "wall_ms_within_mad",
        "median_total_tokens": "total_tokens_within_mad",
        "median_tool_calls": "tool_calls_within_mad",
    }.get(metric)
    return None if key is None else spread[key]


def _validate_result_header(result, side: str) -> tuple[str, str, dict]:
    if not isinstance(result, dict):
        raise CompareError(f"{side} must be a JSON object")
    _check_no_nonfinite(result, side, CompareError)
    sv = result.get("schema_version")
    if not _is_strict_int(sv) or sv != SCHEMA_VERSION:
        raise CompareError(f"{side}: schema_version must be integer {SCHEMA_VERSION}")
    if result.get("kind") != "mcp_eval_results":
        raise CompareError(f"{side}: kind must be 'mcp_eval_results'")
    digest = result.get("corpus_digest")
    if not isinstance(digest, str) or not HEX64_RE.match(digest):
        raise CompareError(f"{side}: corpus_digest must be 64 lowercase hex chars")
    meta = result.get("meta")
    if not isinstance(meta, dict):
        raise CompareError(f"{side}: meta must be an object")
    runner = meta.get("runner")
    if not isinstance(runner, str) or not runner.strip():
        raise CompareError(f"{side}: meta.runner must be a non-empty string")
    host = result.get("host")
    if not isinstance(host, dict) or not host:
        raise CompareError(f"{side}: host must be a non-empty object")
    return digest, runner, host


def compare_results(baseline: dict, candidate: dict, *, allow_host_mismatch: bool = False,
                    allow_runner_mismatch: bool = False) -> dict:
    b_digest, b_runner, b_host = _validate_result_header(baseline, "baseline")
    c_digest, c_runner, c_host = _validate_result_header(candidate, "candidate")
    if b_digest != c_digest:
        raise CompareError(
            "corpus_digest differs; refusing to gate across two corpora "
            f"({b_digest[:12]} vs {c_digest[:12]})"
        )
    if b_runner != c_runner and not allow_runner_mismatch:
        raise CompareError(
            f"meta.runner differs; refusing to compare across runners ({b_runner!r} vs {c_runner!r})"
        )
    if not allow_host_mismatch and b_host != c_host:
        raise CompareError(
            f"host differs ({b_host!r} vs {c_host!r}); pass --allow-host-mismatch to override"
        )

    b_rec = _recompute_from_attempts(baseline, "baseline")
    c_rec = _recompute_from_attempts(candidate, "candidate")
    b_ids = set(b_rec["per_ob"])
    c_ids = set(c_rec["per_ob"])
    if b_ids != c_ids:
        raise CompareError(
            "paired comparison needs the same obligation ids on both sides "
            f"(only baseline {sorted(b_ids - c_ids)[:3]}, "
            f"only candidate {sorted(c_ids - b_ids)[:3]})"
        )
    ordered_ids = sorted(b_ids)
    pairs = [(b_rec["per_ob"][oid], c_rec["per_ob"][oid]) for oid in ordered_ids]

    b_metrics = b_rec["metrics"]
    c_metrics = c_rec["metrics"]
    gates: dict[str, dict] = {}
    regressions: list[str] = []
    improvements: list[str] = []

    for metric in LOWER_IS_BETTER:
        b = _require_finite(b_metrics[metric], f"baseline.{metric}", CompareError)
        c = _require_finite(c_metrics[metric], f"candidate.{metric}", CompareError)
        band = noise_band(
            b,
            _metric_spread(b_rec, metric),
            metric,
            absolute_dispersion=_within_mad(b_rec, metric),
        )
        delta = _require_finite(c - b, f"delta.{metric}", CompareError)
        if delta > band:
            cls = "regressed"
        elif delta < -band:
            cls = "improved"
        else:
            cls = "unchanged"
        gates[metric] = {
            "baseline": round(b, 6),
            "candidate": round(c, 6),
            "delta": round(delta, 6),
            "noise_band": round(band, 6),
            "band_method": "within_mad_noise_band",
            "direction": "lower_is_better",
            "verdict": cls,
        }
        if cls == "regressed":
            regressions.append(metric)
        elif cls == "improved":
            improvements.append(metric)

    for metric in HIGHER_IS_BETTER:
        b = _require_finite(b_metrics[metric], f"baseline.{metric}", CompareError)
        c = _require_finite(c_metrics[metric], f"candidate.{metric}", CompareError)
        field = "pass_at_1" if metric == "pass_at_1" else "sound_rate"
        paired_deltas = [c_row[field] - b_row[field] for b_row, c_row in pairs]
        mean_delta, ci_low, ci_high = paired_bootstrap_ci(paired_deltas)
        band = _require_finite(max(0.0, (ci_high - ci_low) / 2.0), f"{metric}.noise_band", CompareError)
        if ci_high < 0.0:
            cls = "regressed"
        elif ci_low > 0.0:
            cls = "improved"
        else:
            cls = "unchanged"
        n_pos = sum(1 for d in paired_deltas if d > 0.0)
        n_neg = sum(1 for d in paired_deltas if d < 0.0)
        n_tie = len(paired_deltas) - n_pos - n_neg
        gates[metric] = {
            "baseline": round(b, 6),
            "candidate": round(c, 6),
            "delta": round(mean_delta, 6),
            "noise_band": round(band, 6),
            "ci_low": round(ci_low, 6),
            "ci_high": round(ci_high, 6),
            "band_method": "paired_bootstrap_95ci",
            "paired_improved": n_pos,
            "paired_regressed": n_neg,
            "paired_tied": n_tie,
            "direction": "higher_is_better",
            "verdict": cls,
        }
        if cls == "regressed":
            regressions.append(metric)
        elif cls == "improved":
            improvements.append(metric)

    # Hard soundness gate: candidate must have zero unsound accepts.
    b_unsound = b_metrics["unsound_accepts"]
    c_unsound = c_metrics["unsound_accepts"]
    if c_unsound > 0:
        unsound_cls = "regressed"
        regressions.append("unsound_accepts")
    elif b_unsound > 0:
        unsound_cls = "improved"
        improvements.append("unsound_accepts")
    else:
        unsound_cls = "unchanged"
    gates["unsound_accepts"] = {
        "baseline": b_unsound,
        "candidate": c_unsound,
        "delta": c_unsound - b_unsound,
        "noise_band": 0.0,
        "band_method": "zero_tolerance",
        "direction": "zero_required",
        "verdict": unsound_cls,
    }

    paired_pass = [c_row["pass_at_1"] - b_row["pass_at_1"] for b_row, c_row in pairs]
    verdict = "regression" if regressions else "pass"
    report = {
        "schema_version": SCHEMA_VERSION,
        "kind": "mcp_eval_comparison",
        "verdict": verdict,
        "corpus_digest": b_digest,
        "runner": b_runner if b_runner == c_runner else f"{b_runner} -> {c_runner}",
        "cross_runner": b_runner != c_runner,
        "obligations_paired": len(pairs),
        "regressions": regressions,
        "improvements": improvements,
        "gates": gates,
        "paired_pass_at_1_mean_delta": round(sum(paired_pass) / len(paired_pass), 6),
        "paired_pass_at_1_median_delta": round(median(paired_pass), 6),
        "summary": (
            f"bench_mcp_eval: {verdict} | {len(gates)} metrics: "
            f"{len(regressions)} regressed, {len(improvements)} improved, "
            f"{len(gates) - len(regressions) - len(improvements)} unchanged"
        ),
    }
    _check_no_nonfinite(report, "comparison_report", CompareError)
    return report


# -------------------------------------------------------------------- commands


def cmd_validate(path: Path) -> int:
    doc = load_corpus(path)
    errors = validate_corpus(doc, check_files=True, check_git=True)
    if errors:
        for err in errors:
            print(f"validate: {err}", file=sys.stderr)
        return 2
    digest = corpus_digest(doc)
    # Determinism: a second canonical dump must hash the same, and re-reading
    # the file must not change the digest.
    again = corpus_digest(_json_loads_strict(path.read_text(encoding="utf-8")))
    if again != digest:
        print("validate: digest is not stable across a re-read", file=sys.stderr)
        return 2
    print(_json_dumps_strict({
        "ok": True,
        "obligations": len(doc["obligations"]),
        "corpus_digest": digest,
        "pinned_commit": doc["pinned_commit"],
        "patterns": sorted({o["error_pattern"] for o in doc["obligations"]}),
    }, sort_keys=True))
    return 0


def _write_result(result: dict, out: str | None) -> None:
    text = _json_dumps_strict(result, indent=2, sort_keys=True) + "\n"
    if out:
        Path(out).write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


def cmd_run(args) -> int:
    if args.limit is not None and args.limit < 1:
        print("--limit must be >= 1", file=sys.stderr)
        return 2
    path = corpus_path(args.corpus)
    doc = load_corpus(path)
    errors = validate_corpus(doc, check_files=not args.skip_file_check, check_git=not args.skip_file_check)
    if errors:
        for err in errors:
            print(f"corpus: {err}", file=sys.stderr)
        return 2
    obs = doc["obligations"]
    if args.limit is not None:
        obs = obs[: args.limit]
    if args.ids:
        wanted = set(args.ids.split(","))
        obs = [o for o in obs if o["id"] in wanted]
        missing = wanted - {o["id"] for o in obs}
        if missing:
            print(f"unknown obligation ids: {sorted(missing)}", file=sys.stderr)
            return 2
    if args.auto_close_runner or args.try_candidates_runner:
        if args.max_candidates is not None and not (1 <= args.max_candidates <= 16):
            print("--max-candidates must be in 1..16", file=sys.stderr)
            return 2
        if args.timeout_ms is not None and args.timeout_ms < 1:
            print("--timeout-ms must be >= 1", file=sys.stderr)
            return 2
        if args.warmup < 0:
            print("--warmup must be >= 0", file=sys.stderr)
            return 2
        tc_mode = bool(args.try_candidates_runner)
        tc_cands = _load_try_candidates(args.candidates_json) if tc_mode else None
        bin_path = _resolve_turbo_lean_bin(args.turbo_lean_bin)
        root = repo_root()
        lean_dir = root / "lean"
        winners_by_tactic: dict[str, int] = {}
        fork_concurrencies: list[int] = []
        warmup_ms: list[float] = []
        # try_candidates only re-verifies on apply_winner, which is path-confined to project_dir.
        scratch_parent = (lean_dir / ".lake") if tc_mode else None
        if scratch_parent is not None:
            scratch_parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="mcp_eval_scratch_", dir=scratch_parent) as tmp_root:
            scratch_dir = Path(tmp_root)
            client = _McpStdioClient(bin_path, lean_dir)
            try:
                def attempt(ob: dict, _sample_idx: int, _seed: int) -> dict:
                    tmp_file, full_decl, proj_dir = _materialize_obligation_for_auto_close(
                        ob, scratch_dir, root
                    )
                    tool_args: dict = {"file": str(tmp_file), "decl": full_decl, "project_dir": str(proj_dir)}
                    if tc_mode:
                        cands = tc_cands.get(ob["id"]) if isinstance(tc_cands, dict) else tc_cands
                        if cands is None:
                            raise CorpusError(f"{ob['id']}: no candidates in --candidates-json")
                        if args.max_candidates is not None:
                            cands = cands[: args.max_candidates]
                        tool_args.update(candidates=list(cands), apply_winner=True)
                    else:
                        tool_args.update(portfolio=args.portfolio, apply_winner=False)
                        if args.max_candidates is not None:
                            tool_args["max_candidates"] = args.max_candidates
                    if args.timeout_ms is not None:
                        tool_args["timeout_ms"] = args.timeout_ms
                    tool = "turbo_try_candidates" if tc_mode else "turbo_auto_close"
                    t0 = time.perf_counter()
                    payload, raw_text = client.call_tool(tool, tool_args)
                    elapsed_ms = (time.perf_counter() - t0) * 1000.0
                    fc = payload.get("fork_concurrency")
                    if _is_strict_int(fc) and fc > 0:
                        fork_concurrencies.append(fc)
                    parse = _parse_try_candidates_response if tc_mode else _parse_auto_close_response
                    row = parse(ob, payload, raw_text, elapsed_ms)
                    if row["passed"] and row["sorry_ax"] == 0 and row["native_decide"] == 0:
                        tactic = row["completion_text"] or "unknown"
                        winners_by_tactic[tactic] = winners_by_tactic.get(tactic, 0) + 1
                    return row

                # Explicit cold/warm split: unrecorded warm-up calls absorb MCP/Zygote cold start.
                for i in range(args.warmup):
                    t0 = time.perf_counter()
                    attempt(obs[i % len(obs)], 0, args.seed)
                    warmup_ms.append(round((time.perf_counter() - t0) * 1000.0, 3))
                winners_by_tactic.clear()
                fork_concurrencies.clear()
                per = [run_obligation(ob, args.samples, args.seed, attempt) for ob in obs]
            finally:
                client.close()
        solved = sum(1 for r in per if r["correct"] > 0)
        meta = {
            "runner": "turbo_try_candidates:default" if tc_mode else f"turbo_auto_close:{args.portfolio}",
            "seed": args.seed,
            "samples": args.samples,
            "dry_run": False,
            "portfolio": None if tc_mode else args.portfolio,
            "candidates_json": args.candidates_json if tc_mode else None,
            "timeout_ms": args.timeout_ms,
            "max_candidates": args.max_candidates,
            "turbo_lean_bin": bin_path,
            "provenance": _run_provenance(bin_path, root),
            "cache_state": "warm" if args.warmup else "cold_first_call",
            "warmup_calls_ms": warmup_ms,
            "auto_close_summary": {
                "solved": solved,
                "total": len(per),
                "solve_rate": round(solved / len(per), 6) if per else 0.0,
                "max_fork_concurrency": max(fork_concurrencies) if fork_concurrencies else None,
                "winners_by_tactic": dict(sorted(winners_by_tactic.items())),
            },
        }
        result = aggregate(per, doc, meta)
        _write_result(result, args.out)
        unsound = result["metrics"]["unsound_accepts"]
        if args.fail_on_unsound and unsound:
            print(f"unsound accepts: {unsound}", file=sys.stderr)
            return 1
        return 0

    runner = mock_attempt
    meta = {
        "runner": "mock" if args.mock_runner or args.dry_run else "mock",
        "seed": args.seed,
        "samples": args.samples,
        "dry_run": bool(args.dry_run),
    }
    if args.dry_run and not args.mock_runner:
        # Dry-run still executes the deterministic mock so the output shape is
        # real, but it refuses to be labelled as a live MCP session.
        meta["runner"] = "dry-run-mock"
    per = [run_obligation(ob, args.samples, args.seed, runner) for ob in obs]
    result = aggregate(per, doc, meta)
    _write_result(result, args.out)
    unsound = result["metrics"]["unsound_accepts"]
    if args.fail_on_unsound and unsound:
        print(f"unsound accepts: {unsound}", file=sys.stderr)
        return 1
    return 0


def cmd_compare(args) -> int:
    try:
        baseline = _json_loads_strict(Path(args.compare_json[0]).read_text(encoding="utf-8"))
        candidate = _json_loads_strict(Path(args.compare_json[1]).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError, ValueError) as exc:
        print(f"compare: {exc}", file=sys.stderr)
        return 2
    try:
        report = compare_results(baseline, candidate, allow_host_mismatch=args.allow_host_mismatch,
                                 allow_runner_mismatch=args.allow_runner_mismatch)
    except CompareError as exc:
        print(f"compare: {exc}", file=sys.stderr)
        return 2
    _write_result(report, args.out)
    return 0 if report["verdict"] == "pass" else 1


# ------------------------------------------- H2-MCP-5 matched session runner
#
# Frozen spec: benchmarks/mcp_eval/h2_mcp_5_session_policy.json (+ amendment 1, external verifier).
# The policy is implemented ONCE (``_session_policy_solve``) and drives either backend; it sees only
# (step_ok, goal_count, goal_fingerprint).

H2M5_SPEC = "benchmarks/mcp_eval/h2_mcp_5_session_policy.json"
H2M5_SPEC_SHA256 = "b421cfa9482692cc37498cb2d325badf38449c82c4a842e1af4375108cbdc2bd"
H2M5_AMENDMENT = "benchmarks/mcp_eval/h2_mcp_5_amendment_1_external_verifier.json"
H2M5_BASELINE = "benchmarks/h2_mcp_5_certified_baseline.json"
H2M5_TURBO_LEAN_SHA256 = "9d2c7ab9c0c7c0486114a49c8cdd0bd8d829f051cef115094a8ea1ff8a4b1cde"
H2M5_VERIFIER_TIMEOUT_MS = "600000"
H2M5_AMENDMENT_2 = "benchmarks/mcp_eval/h2_mcp_5_amendment_2_shm_attribution.json"
H2M5_GIT = "/nix/store/xgw813vgzl2q0696sq45adpj0xd690jq-git-2.56.0/bin/git"
H2M5_GIT_SHA256 = "af952b5135fe3ddf83c49163524c22f83496aea67d9f8bad416d807a0cc799e7"
H2M5_LEAN_SYS_URL = "https://github.com/Th0rgal/lean-sys.git"
H2M5_LEAN_SYS_REV = "077775ba387f1eeb2976cb8763b4633b8d5ce313"
H2M5_CLOSERS = ("rfl", "simp", "omega", "grind", "decide", "simp_all", "trivial", "ac_rfl", "bv_omega",
                "(simp; omega)", "(simp_all; omega)", "(simp_all; grind)")
H2M5_OPENERS = ("intros", "constructor", "split")
H2M5_MAX_DEPTH = 2
H2M5_MAX_STEPS = 120
H2M5_SEARCH_WALL_MS = 30000
H2M5_STEP_TIMEOUT_MS = 5000
H2M5_REPEATS = 3
H2M5_PARALLEL = 4
H2M5_STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
H2M5_EVIDENCE_KEYS = (
    "certified", "certify_ms", "timed_out", "strict_standard_axioms", "errors", "sorry_warnings", "new_thm",
    "statement_hash", "stub_statement_hash", "statement_pin_ok", "kernel_replay_errors", "audit_flag",
    "audit_errors", "audit_sorry_decls", "axioms", "nonstandard_axiom_count", "forbidden_script_token",
)


def _sha256_file(p: Path) -> str | None:
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None


def goal_fingerprint(goals_pp: list[str]) -> str:
    """The policy's only view of the goal state: sha256 over the ppGoal text of all goals."""
    return hashlib.sha256(_json_dumps_strict(list(goals_pp)).encode("utf-8")).hexdigest()


def h2m5_arm_order(index: int, repeat: int) -> tuple[str, str]:
    """Frozen schedule: A then B when (index_in_sorted_order + repeat) is even, else B then A."""
    return ("A_replay", "B_sticky") if (index + repeat) % 2 == 0 else ("B_sticky", "A_replay")


class SessionBudget:
    """Per (obligation, arm) search budget: steps and wall clock; step limit = min(per-step, remaining)."""

    def __init__(self, max_steps: int = H2M5_MAX_STEPS, wall_ms: int = H2M5_SEARCH_WALL_MS,
                 step_ms: int = H2M5_STEP_TIMEOUT_MS, clock=time.monotonic) -> None:
        self.max_steps, self.wall_ms, self.step_ms, self.clock = max_steps, wall_ms, step_ms, clock
        self.steps = 0
        self.t0 = clock()

    def elapsed_ms(self) -> float:
        return (self.clock() - self.t0) * 1000.0

    def next_timeout(self) -> int | str:
        """Timeout for the next step in ms, or the name of the exhausted budget."""
        if self.steps >= self.max_steps:
            return "max_steps"
        remaining = self.wall_ms - self.elapsed_ms()
        if remaining < 1:
            return "search_wall_ms"
        return int(min(self.step_ms, remaining))


class _PolicyStop(Exception):
    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.reason = reason


def _session_policy_solve(backend, budget: SessionBudget, trace: list) -> dict:
    """dfs-closers-then-openers-v1. ``backend.root()`` / ``backend.step(handle, tactic, timeout_ms)``
    return ``(step_ok, goal_count, fingerprint, handle)``; the handle is opaque to the policy.
    Returns ``{"outcome": SOLVED|FAIL|STOP, "script": [...], "stop_reason": ...}``."""

    def step(node, path, tactic, depth):
        lim = budget.next_timeout()
        if isinstance(lim, str):
            raise _PolicyStop(lim)
        budget.steps += 1
        ok, gc, fp, handle, info = backend.step(node["handle"], path, tactic, lim)
        trace.append({"tactic": tactic, "depth": depth, "path_len": len(path), "timeout_ms": lim, "step_ok": ok,
                      "goal_count": gc, "fingerprint": fp, **info})
        if info.get("stop"):
            raise _PolicyStop(info["stop"])
        return ok, {"goal_count": gc, "fingerprint": fp, "handle": handle}

    def solve(node, path, depth):
        if node["goal_count"] == 0:
            return list(path)
        for c in H2M5_CLOSERS:
            ok, child = step(node, path, c, depth)
            if ok and child["goal_count"] == node["goal_count"] - 1:
                return solve(child, path + [c], depth)
        if depth < H2M5_MAX_DEPTH:
            for o in H2M5_OPENERS:
                ok, child = step(node, path, o, depth)
                if ok and child["fingerprint"] != node["fingerprint"]:
                    r = solve(child, path + [o], depth + 1)
                    if r is not None:
                        return r
        return None

    gc, fp, handle = backend.root()
    try:
        script = solve({"goal_count": gc, "fingerprint": fp, "handle": handle}, [], 0)
    except _PolicyStop as stop:
        return {"outcome": "STOP", "script": None, "stop_reason": stop.reason}
    return {"outcome": "SOLVED" if script is not None else "FAIL", "script": script, "stop_reason": None}


class SessionWorkerDead(Exception):
    pass


class _SessionWorkerClient:
    """JSON-lines client for ``turbo-session`` with a hard reply deadline (kill on hang)."""

    def __init__(self, bin_path: str, env: dict, cwd: Path, stderr_path: Path) -> None:
        import queue
        import threading
        self._stderr = open(stderr_path, "w", encoding="utf-8")
        self.proc = subprocess.Popen([bin_path], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=self._stderr, text=True, env=env, cwd=str(cwd))
        self._q: "queue.Queue[str | None]" = queue.Queue()
        self._queue_mod = queue

        def pump() -> None:
            for line in self.proc.stdout:
                self._q.put(line)
            self._q.put(None)
        threading.Thread(target=pump, daemon=True).start()
        self.peak_rss_kb = 0
        self.hard_kills = 0

    def request(self, deadline_s: float, **req) -> dict:
        if self.proc.poll() is not None:
            raise SessionWorkerDead(f"worker exited rc={self.proc.returncode}")
        self.proc.stdin.write(_json_dumps_strict(req) + "\n")
        self.proc.stdin.flush()
        try:
            line = self._q.get(timeout=deadline_s)
        except self._queue_mod.Empty:
            self.hard_kills += 1
            self.proc.kill()
            raise SessionWorkerDead(f"no reply within {deadline_s:.0f}s to {req.get('op')}; killed")
        if line is None:
            raise SessionWorkerDead(f"worker exited rc={self.proc.wait()}")
        resp = _json_loads_strict(line)
        if _is_strict_int(resp.get("peak_rss_kb")):
            self.peak_rss_kb = max(self.peak_rss_kb, resp["peak_rss_kb"])
        return resp

    def close(self) -> int | None:
        try:
            if self.proc.poll() is None:
                self.request(30, op="shutdown")
            rc = self.proc.wait(timeout=30)
        except Exception:
            self.proc.kill()
            rc = self.proc.wait()
        self._stderr.close()
        return rc


def _session_worker_env(root: Path) -> dict:
    env = os.environ.copy()
    for k in ("TURBO_LEAN_SESSION_IDLE_TTL_S", "TURBO_LEAN_REPLAY_WORKER_RSS_MB"):
        env.pop(k, None)
    lean_bin = shutil.which("lean", path=env.get("PATH"))
    prefix = subprocess.run([lean_bin or "lean", "--print-prefix"], cwd=root / "lean",
                            capture_output=True, text=True, check=True).stdout.strip()
    env["LEAN"] = str(Path(prefix) / "bin" / "lean")
    env["TURBO_LEAN_STRICT_STANDARD_AXIOMS"] = "1"
    env["LEAN_PATH"] = ":".join([
        str(root / "lean" / ".lake" / "packages" / "lean-sys" / ".lake" / "build" / "lib" / "lean"),
        str(root / "lean" / ".lake" / "build" / "lib" / "lean"),
    ])
    return env


class _ArmBackend:
    """A_replay: re-elaborate ``<decl> := by <path> all_goals sorry``; B_sticky: evalTactic from a node."""

    def __init__(self, arm: str, client: _SessionWorkerClient, session: int, open_resp: dict,
                 step_ms_log: list) -> None:
        self.arm, self.client, self.session, self.open_resp = arm, client, session, open_resp
        self.step_ms_log = step_ms_log

    def root(self):
        pp = self.open_resp["goals_pp"]
        return len(pp), goal_fingerprint(pp), 0

    def step(self, handle, path, tactic, timeout_ms):
        t0 = time.perf_counter()
        if self.arm == "A_replay":
            r = self.client.request(timeout_ms / 1000 + 60, op="replay", session=self.session,
                                    tactics=list(path) + [tactic], timeout_ms=timeout_ms)
        else:
            r = self.client.request(timeout_ms / 1000 + 60, op="step", session=self.session, node=handle,
                                    tactic=tactic, timeout_ms=timeout_ms)
        wall = (time.perf_counter() - t0) * 1000.0
        info = {"worker_ms": r.get("ms"), "wall_ms": round(wall, 3), "timed_out": r.get("timed_out", False)}
        self.step_ms_log.append(wall)
        if "error" in r:
            info["stop"] = "node_limit" if r["error"] == "node_limit" else f"worker_error: {r['error'][:200]}"
            return False, None, None, None, info
        if not r.get("step_ok"):
            info["error"] = str(r.get("step_error", ""))[:300]
            return False, None, None, None, info
        pp = r["goals_pp"]
        return True, len(pp), goal_fingerprint(pp), r.get("node"), info


def h2m5_split_obligation(ob: dict, root: Path) -> dict:
    """File prefix, declaration (attributes + docstring + header), full name, original text."""
    src = ob["source"]
    full = _resolve_full_decl_name(ob.get("namespace") or "", ob["name"])
    if src["kind"] == "minif2f_style":
        return {"prefix": "import Init\n\n", "decl": ob["statement"].rstrip(), "name": full,
                "orig_text": None, "rel_path": None, "line": None}
    rel = src["path"]
    disk = root / rel
    if disk.is_file():
        text = disk.read_text(encoding="utf-8")
    else:
        text = _git_show_batch(root, [(src["commit"], rel)]).get((src["commit"], rel))
        if text is None:
            raise CorpusError(f"{ob['id']}: missing source {rel}")
    lines = text.splitlines()
    line = src["line"]
    header = _extract_lean_theorem_header(lines, line)
    if header is None:
        raise CorpusError(f"{ob['id']}: no theorem header at line {line}")
    k = line - 1
    j = k - 1
    while j >= 0:
        s = lines[j].strip()
        if re.fullmatch(r"@\[[^\]]*\]", s):
            k = j
            j -= 1
            continue
        if s.endswith("-/"):
            m = j
            while m >= 0 and "/-" not in lines[m]:
                m -= 1
            if m >= 0 and lines[m].lstrip().startswith("/--"):
                k = m
                j = m - 1
                continue
        break
    decl = "\n".join(lines[k:line - 1] + [header])
    return {"prefix": "\n".join(lines[:k]) + "\n", "decl": decl, "name": full, "orig_text": text,
            "rel_path": rel, "line": line}


def _h2m5_run_obligation(ob: dict, index: int, split: dict, root: Path, worker_bin: str, run_dir: Path) -> dict:
    """All repeats and both arms of one obligation in ONE worker process (frozen schedule)."""
    wdir = run_dir / "workers" / ob["id"]
    wdir.mkdir(parents=True, exist_ok=True)
    out = {"id": ob["id"], "index": index, "name": split["name"], "repeats": [], "worker_restarts": 0}
    client = _SessionWorkerClient(worker_bin, _session_worker_env(root), wdir, wdir / "stderr.txt")

    def fresh_open():
        r = client.request(900, op="open", prefix=split["prefix"], decl=split["decl"], name=split["name"])
        if "error" in r:
            raise SessionWorkerDead(f"open failed: {r['error'][:500]}")
        return r

    try:
        for rep in range(H2M5_REPEATS):
            order = h2m5_arm_order(index, rep)
            rec = {"repeat": rep, "order": list(order), "arms": {}}
            for arm in order:
                arm_rec: dict = {"arm": arm}
                try:
                    if client.proc.poll() is not None:
                        out["worker_restarts"] += 1
                        client = _SessionWorkerClient(worker_bin, _session_worker_env(root), wdir,
                                                      wdir / f"stderr_restart{out['worker_restarts']}.txt")
                    t0 = time.perf_counter()
                    o = fresh_open()
                    arm_rec.update(open_wall_ms=round((time.perf_counter() - t0) * 1000, 3),
                                   prefix_ms=o.get("prefix_ms"), open_ms=o.get("open_ms"),
                                   root_goal_count=o.get("goal_count"),
                                   root_fingerprint=goal_fingerprint(o.get("goals_pp", [])),
                                   stub_statement_hash=o.get("stub_statement_hash"))
                    trace: list = []
                    steps_ms: list = []
                    budget = SessionBudget()
                    res = _session_policy_solve(_ArmBackend(arm, client, o["session"], o, steps_ms), budget, trace)
                    arm_rec.update(res, search_ms=round(budget.elapsed_ms(), 3), steps=budget.steps, trace=trace)
                    if res["outcome"] == "SOLVED":
                        c = client.request(400, op="certify", session=o["session"], script=res["script"])
                        arm_rec["evidence"] = c.get("evidence")
                        arm_rec["certify_error"] = c.get("error")
                    client.request(60, op="close", session=o["session"])
                except SessionWorkerDead as exc:
                    arm_rec.setdefault("outcome", "STOP")
                    arm_rec["stop_reason"] = arm_rec.get("stop_reason") or f"worker_dead: {exc}"
                    arm_rec["worker_dead"] = str(exc)
                arm_rec["peak_rss_kb"] = client.peak_rss_kb
                rec["arms"][arm] = arm_rec
            out["repeats"].append(rec)
    finally:
        out["worker_rc"] = client.close()
        out["peak_rss_kb"] = client.peak_rss_kb
        out["hard_kills"] = client.hard_kills
    return out


def h2m5_evidence_ok(ev) -> tuple[bool, list[str]]:
    """Every field of the frozen in-worker certification, re-checked by the harness."""
    why: list[str] = []
    if not isinstance(ev, dict):
        return False, ["no evidence"]
    missing = [k for k in H2M5_EVIDENCE_KEYS if k not in ev]
    if missing:
        return False, [f"missing evidence keys {missing}"]
    checks = {
        "certified": ev["certified"] is True, "strict_standard_axioms": ev["strict_standard_axioms"] is True,
        "not_timed_out": ev["timed_out"] is False, "no_errors": ev["errors"] == [],
        "no_sorry_warning": ev["sorry_warnings"] == 0, "new_thm": isinstance(ev["new_thm"], str),
        "statement_pin": ev["statement_pin_ok"] is True and ev["statement_hash"] == ev["stub_statement_hash"]
                         and isinstance(ev["statement_hash"], str),
        "kernel_replay": ev["kernel_replay_errors"] == [], "audit": ev["audit_errors"] == []
                         and ev["audit_sorry_decls"] == [],
        "standard_axioms_only": isinstance(ev["axioms"], list) and set(ev["axioms"]) <= H2M5_STANDARD_AXIOMS
                                and ev["nonstandard_axiom_count"] == 0,
        "script_tokens": ev["forbidden_script_token"] is None,
    }
    why = [k for k, v in checks.items() if not v]
    return not why, why


def h2m5_axiom_counts(axioms: list) -> dict:
    return {"sorryAx": axioms.count("sorryAx"), "Lean.ofReduceBool": axioms.count("Lean.ofReduceBool"),
            "Lean.ofReduceNat": axioms.count("Lean.ofReduceNat"),
            "Lean.trustCompiler": axioms.count("Lean.trustCompiler"),
            "custom": len([a for a in axioms if a not in H2M5_STANDARD_AXIOMS and a not in (
                "sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler")])}


def _h2m5_rmtree(p: Path) -> bool:
    """Delete a disposable tree; turbo-lean writes closure snapshots read-only, so restore u+w first."""
    if p.exists():
        subprocess.run(["chmod", "-R", "u+w", str(p)], capture_output=True)
        shutil.rmtree(p, ignore_errors=True)
    return not p.exists()


class H2M5ExternalVerifier:
    """Amendment 1: disposable workspace, fresh cache per check, ``theorem_verified`` only."""

    def __init__(self, root: Path, base: Path, turbo_lean_bin: str, log_dir: Path) -> None:
        self.root, self.turbo_lean_bin, self.log_dir = root, turbo_lean_bin, log_dir
        self.ws = Path(tempfile.mkdtemp(prefix="extver_ws_", dir=str(base)))
        self.n = 0

    def build_workspace(self) -> dict:
        lean = self.root / "lean"
        for name in ("LeanNative", "LeanNative.lean", "ShadowFixtures", "ShadowFixtures.lean", "TurboLean",
                     "TurboLean.lean", "lakefile.lean", "lake-manifest.json", "lean-toolchain"):
            subprocess.run(["cp", "-a", str(lean / name), str(self.ws / name)], check=True)
        (self.ws / ".lake" / "packages").mkdir(parents=True)
        subprocess.run(["cp", "-a", str(lean / ".lake" / "build"), str(self.ws / ".lake" / "build")], check=True)
        pkg = self.ws / ".lake" / "packages" / "lean-sys"
        subprocess.run([H2M5_GIT, "clone", "-q", "--no-checkout", H2M5_LEAN_SYS_URL, str(pkg)], check=True,
                       env=dict(os.environ, GIT_TERMINAL_PROMPT="0"))
        subprocess.run([H2M5_GIT, "-C", str(pkg), "checkout", "-q", "--detach", H2M5_LEAN_SYS_REV], check=True)
        (pkg / ".lake").mkdir()
        subprocess.run(["cp", "-a", str(lean / ".lake" / "packages" / "lean-sys" / ".lake" / "build"),
                        str(pkg / ".lake" / "build")], check=True)
        rev = subprocess.run([H2M5_GIT, "-C", str(pkg), "rev-parse", "HEAD"], capture_output=True, text=True,
                             check=True).stdout.strip()
        if rev != H2M5_LEAN_SYS_REV:
            raise CorpusError(f"lean-sys clone at {rev}, expected {H2M5_LEAN_SYS_REV}")
        return {"workspace": str(self.ws), "lean_sys_rev": rev, "lean_sys_url": H2M5_LEAN_SYS_URL}

    def _env(self, d: Path) -> dict:
        env = os.environ.copy()
        for k in ("TURBO_LEAN_REMOTE_CACHE", "TURBO_LEAN_DAEMON", "TURBO_LEAN_NO_WORKTREE_LINK"):
            env.pop(k, None)
        for k, sub in (("HOME", "home"), ("TMPDIR", "tmp"), ("TURBO_LEAN_HOME", "cache"),
                       ("TURBO_LEAN_CACHE_DIR", "cache"), ("TURBO_LEAN_STAGING_DIR", "stage"),
                       ("TURBO_LEAN_FAST_STAGING_DIR", "fstage"), ("TURBO_LEAN_TELEMETRY_DIR", "tel")):
            (d / sub).mkdir(parents=True, exist_ok=True)
            env[k] = str(d / sub)
        env["TURBO_LEAN_NO_DAEMON"] = "1"
        env["TURBO_LEAN_GIT"] = H2M5_GIT
        env["TURBO_LEAN_TIMEOUT_MS"] = H2M5_VERIFIER_TIMEOUT_MS  # amendment 2
        return env

    @staticmethod
    def splice(split: dict, script: list[str]) -> str:
        if split["orig_text"] is None:
            return split["decl"] + " := by\n" + "".join(f"  {t}\n" for t in script)
        return _stub_decl_proof_with_sorry(split["orig_text"], split["line"], tuple(script))

    def check(self, key: str, split: dict, script: list[str]) -> dict:
        attempts = []
        for attempt in range(2):
            self.n += 1
            uid = f"c{self.n:04d}"
            d = self.ws / "chk_env" / uid
            fdir = self.ws / ".lake" / "h2m5chk" / uid
            fdir.mkdir(parents=True)
            stem = Path(split["rel_path"]).stem if split["rel_path"] else "Minif2f"
            f = fdir / f"{stem}.lean"
            f.write_text(self.splice(split, script), encoding="utf-8")
            env = self._env(d)
            cmd = [self.turbo_lean_bin, "--json", "check", str(f.relative_to(self.ws)), "--decl", split["name"],
                   "--project-dir", str(self.ws), "--no-daemon", "--max-memory-mb", "6144",
                   "--cache-dir", env["TURBO_LEAN_CACHE_DIR"]]
            t0 = time.perf_counter()
            try:
                p = subprocess.run(cmd, cwd=str(self.ws), env=env, capture_output=True, text=True, timeout=900)
                rc, so, se = p.returncode, p.stdout, p.stderr
            except subprocess.TimeoutExpired as exc:
                rc, so, se = None, exc.stdout or "", f"timeout after 900s"
                so = so.decode() if isinstance(so, bytes) else so
            wall = (time.perf_counter() - t0) * 1000
            (self.log_dir / f"{uid}.stdout.json").write_text(so or "", encoding="utf-8")
            (self.log_dir / f"{uid}.stderr.txt").write_text((se or "")[-20000:], encoding="utf-8")
            try:
                verdict = _json_loads_strict(so)
            except (ValueError, TypeError):
                verdict = None
            status = verdict.get("status") if isinstance(verdict, dict) else None
            rec = {"uid": uid, "key": key, "rc": rc, "status": status, "wall_ms": round(wall, 1),
                   "decl": verdict.get("decl") if isinstance(verdict, dict) else None,
                   "peak_rss_mb": verdict.get("peak_rss_mb") if isinstance(verdict, dict) else None,
                   "stdout_sha256": hashlib.sha256((so or "").encode()).hexdigest(),
                   "stderr_tail": (se or "")[-600:], "spliced_sha256": _sha256_file(f),
                   "argv": [Path(cmd[0]).name] + cmd[1:]}
            rec["fresh_cache_deleted"] = _h2m5_rmtree(d)  # the fresh cache never outlives its check
            # Infrastructure failure: no JSON verdict and no proof-level rejection (e.g. cold-start
            # "Zygote evaluation timed out after 0 ms", a killed process). Retried once, fresh cache.
            # Amendment 1 names the cold-start zygote timeout as infrastructure even though the CLI wraps it
            # in "lean check failed"; any other wrapped error is a proof-level rejection.
            infra_marker = "Zygote evaluation timed out after 0 ms" in (se or "") or rc is None
            rejection = any(m in (se or "") for m in ("lean check failed", "Soundness hygiene violation"))
            rec["infra_failure"] = verdict is None and (infra_marker or not rejection)
            attempts.append(rec)
            if not rec["infra_failure"]:
                break
        last = attempts[-1]
        passed = last["rc"] == 0 and last["status"] == "theorem_verified" and last["decl"] == split["name"]
        return {"passed": passed, "attempts": attempts}

    def cleanup(self) -> None:
        _h2m5_rmtree(self.ws)


def h2m5_binary_epoch_tokens(binary: str) -> list[str]:
    """16-hex build-epoch prefixes compiled into turbo-lean (TURBO_LEAN_BUILD_EPOCH); the binary names
    its /dev/shm staging and template-state entries with them. Over-inclusive on purpose (amendment 2)."""
    data = Path(binary).read_bytes()
    return sorted({m.group(0)[:16].decode() for m in re.finditer(rb"(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])", data)
                   if len(set(m.group(0))) > 8})


def _h2m5_isolation_snapshot(root: Path) -> dict:
    def entries(p: Path) -> dict[str, float]:
        out = {}
        try:
            for n in os.listdir(p):
                try:
                    out[n] = (p / n).lstat().st_mtime
                except OSError:
                    pass
        except OSError:
            pass
        return out
    status = subprocess.run(["git", "status", "--porcelain"], cwd=root, capture_output=True, text=True).stdout
    return {"git_status_porcelain": status.splitlines(), "dev_shm": entries(Path("/dev/shm")),
            "home_cache": entries(Path.home() / ".cache")}


def h2m5_shm_attribution(before: dict, after: dict, tokens: list[str]) -> dict:
    """Amendment 2: /dev/shm is shared with other tenants. Every new entry is recorded; a violation is a
    new or modified entry carrying one of this run's turbo-lean build-epoch tokens."""
    new = sorted(set(after) - set(before))
    modified = sorted(n for n in set(after) & set(before) if after[n] != before[n])
    ours = lambda n: any(t in n for t in tokens)
    return {"new_entries_all_tenants": new, "modified_entries_all_tenants": modified,
            "run_epoch_tokens": tokens, "attributed_to_run": sorted(n for n in new + modified if ours(n))}


def _h2m5_newer_than(root: Path, marker: Path) -> list[str]:
    m = marker.stat().st_mtime
    hits = []
    for dp, dns, fns in os.walk(root / "lean"):
        for n in fns + dns:
            p = Path(dp) / n
            try:
                if p.lstat().st_mtime > m:
                    hits.append(str(p.relative_to(root)))
            except OSError:
                pass
    return sorted(hits)


def _h2m5_provenance(root: Path, worker_bin: str, turbo_lean_bin: str) -> dict:
    git = lambda *a: subprocess.run(["git", *a], cwd=root, capture_output=True, text=True).stdout.strip()
    lean_v = subprocess.run(["lean", "--version"], cwd=root / "lean", capture_output=True, text=True).stdout.strip()
    git_v = subprocess.run([H2M5_GIT, "--version"], capture_output=True, text=True).stdout.strip()
    return {
        "source_sha": git("rev-parse", "HEAD"),
        "source_dirty_paths": len([l for l in git("status", "--porcelain").splitlines() if l.strip()]),
        "harness_sha256": _sha256_file(Path(__file__).resolve()),
        "corpus_sha256": _sha256_file(root / "benchmarks" / "mcp_eval" / "obligations.json"),
        "spec_sha256": _sha256_file(root / H2M5_SPEC),
        "amendment_1_sha256": _sha256_file(root / H2M5_AMENDMENT),
        "session_worker_sha256": _sha256_file(Path(worker_bin)),
        "session_worker_source_sha256": _sha256_file(root / "lean" / "TurboLean" / "SessionWorker.lean"),
        "turbo_lean_bin_sha256": _sha256_file(Path(turbo_lean_bin)),
        "verifier_git": {"path": H2M5_GIT, "version": git_v, "sha256": _sha256_file(Path(H2M5_GIT))},
        "lean_version": lean_v,
        "lean_sys_rev": H2M5_LEAN_SYS_REV,
        "hostname": platform.node(), "nproc": os.cpu_count(), "python": platform.python_version(),
    }


def h2m5_analyze(obligations: list[dict], ext: dict) -> dict:
    """Per-obligation p_arm over repeats, paired bootstrap, frozen gate and diagnostics."""
    deltas, per_ob, losses, unsupported, rejected = [], [], [], [], []
    step_ms = {"A_replay": [], "B_sticky": []}
    search_ms = {"A_replay": [], "B_sticky": []}
    open_ms = {"A_replay": [], "B_sticky": []}
    divergences = []
    infra = []
    for ob in obligations:
        solved = {"A_replay": 0, "B_sticky": 0}
        for rep in ob["repeats"]:
            for arm, a in rep["arms"].items():
                if a.get("worker_dead"):
                    infra.append({"id": ob["id"], "repeat": rep["repeat"], "arm": arm, "why": a["worker_dead"]})
                for t in a.get("trace", []):
                    step_ms[arm].append(t["wall_ms"])
                if "search_ms" in a:
                    search_ms[arm].append(a["search_ms"])
                if a.get("open_wall_ms") is not None:
                    open_ms[arm].append(a["open_wall_ms"])
                a["counted_pass"] = False
                if a.get("outcome") != "SOLVED":
                    continue
                ok, why = h2m5_evidence_ok(a.get("evidence"))
                key = f"{arm}|{ob['id']}|{_json_dumps_strict(a['script'])}"
                xv = ext.get(key)
                a["external_check"] = key
                if not ok:
                    rejected.append({"id": ob["id"], "repeat": rep["repeat"], "arm": arm, "why": why})
                    continue
                if not (xv and xv["passed"]):
                    rejected.append({"id": ob["id"], "repeat": rep["repeat"], "arm": arm,
                                     "why": ["external_verifier"], "attempts": (xv or {}).get("attempts")})
                    continue
                a["counted_pass"] = True
                a["axiom_counts"] = h2m5_axiom_counts(a["evidence"]["axioms"])
                solved[arm] += 1
            ta = [(t["tactic"], t["step_ok"], t["goal_count"], t["fingerprint"])
                  for t in rep["arms"].get("A_replay", {}).get("trace", [])]
            tb = [(t["tactic"], t["step_ok"], t["goal_count"], t["fingerprint"])
                  for t in rep["arms"].get("B_sticky", {}).get("trace", [])]
            first = next((i for i, (x, y) in enumerate(zip(ta, tb)) if x != y), None)
            if first is None and len(ta) != len(tb):
                first = min(len(ta), len(tb))
            if first is not None:
                divergences.append({"id": ob["id"], "repeat": rep["repeat"], "first_step": first,
                                    "A": list(ta[first]) if first < len(ta) else None,
                                    "B": list(tb[first]) if first < len(tb) else None})
        pa, pb = solved["A_replay"] / H2M5_REPEATS, solved["B_sticky"] / H2M5_REPEATS
        deltas.append(pb - pa)
        if pa > pb:
            losses.append(ob["id"])
        per_ob.append({"id": ob["id"], "p_A": pa, "p_B": pb, "delta": pb - pa})
    mean, lo, hi = paired_bootstrap_ci(deltas)

    def lat(xs):
        return {"n": len(xs), "p50": percentile(xs, 50) if xs else None, "p95": percentile(xs, 95) if xs else None}
    return {
        "per_obligation": per_ob,
        "solved_any_repeat": {arm: sorted({ob["id"] for ob in obligations for r in ob["repeats"]
                                           if r["arms"].get(arm, {}).get("counted_pass")})
                              for arm in ("A_replay", "B_sticky")},
        "pass_at_1": {"A_replay": sum(p["p_A"] for p in per_ob) / len(per_ob),
                      "B_sticky": sum(p["p_B"] for p in per_ob) / len(per_ob)},
        "paired_delta": {"mean": mean, "ci_low": lo, "ci_high": hi, "n": len(deltas),
                         "bootstrap_samples": BOOTSTRAP_SAMPLES, "seed": BOOTSTRAP_SEED},
        "losses": losses, "rejected_claims": rejected, "infra_events": infra,
        "latency_ms": {"step_wall": {a: lat(v) for a, v in step_ms.items()},
                       "search": {a: lat(v) for a, v in search_ms.items()},
                       "open_wall": {a: lat(v) for a, v in open_ms.items()}},
        "peak_rss_kb": max((ob.get("peak_rss_kb") or 0) for ob in obligations),
        "trace_divergences": divergences,
    }


def cmd_session_run(args) -> int:
    root = repo_root()
    spec = _json_loads_strict((root / H2M5_SPEC).read_text(encoding="utf-8"))
    if _sha256_file(root / H2M5_SPEC) != H2M5_SPEC_SHA256:
        print("frozen spec sha256 mismatch", file=sys.stderr)
        return 2
    pol, bud = spec["policy"], spec["budgets_per_obligation_per_arm"]
    frozen_ok = (tuple(pol["closers_in_order"]) == H2M5_CLOSERS and tuple(pol["openers_in_order"]) == H2M5_OPENERS
                 and pol["max_depth"] == H2M5_MAX_DEPTH and bud["max_steps"] == H2M5_MAX_STEPS
                 and bud["search_wall_ms"] == H2M5_SEARCH_WALL_MS and bud["per_step_timeout_ms"] == H2M5_STEP_TIMEOUT_MS
                 and bud["parallel_workers"] == H2M5_PARALLEL and spec["schedule"]["repeats"] == H2M5_REPEATS)
    if not frozen_ok:
        print("harness constants differ from the frozen spec", file=sys.stderr)
        return 2
    doc = load_corpus(corpus_path(args.corpus))
    baseline = _json_loads_strict((root / H2M5_BASELINE).read_text(encoding="utf-8"))
    worker_bin = str(root / "lean" / ".lake" / "build" / "bin" / "turbo-session")
    tl_bin = str(Path(_resolve_turbo_lean_bin(args.turbo_lean_bin)).resolve())
    prov = _h2m5_provenance(root, worker_bin, tl_bin)
    problems = []
    if prov["corpus_sha256"] != baseline["provenance"]["corpus_sha256"]:
        problems.append("corpus sha256 differs from the baseline corpus")
    if prov["turbo_lean_bin_sha256"] != H2M5_TURBO_LEAN_SHA256:
        problems.append("turbo-lean binary sha256 differs from amendment 1")
    if prov["verifier_git"]["sha256"] != H2M5_GIT_SHA256:
        problems.append("pinned git sha256 mismatch")
    if prov["source_dirty_paths"] != 0 and not args.allow_dirty_smoke:
        problems.append("worktree dirty")
    if problems:
        print("refusing to run: " + "; ".join(problems), file=sys.stderr)
        return 2
    obs = sorted(doc["obligations"], key=lambda o: o["id"])
    if args.ids:
        want = set(args.ids.split(","))
        sel = [(i, o) for i, o in enumerate(obs) if o["id"] in want]
    else:
        sel = list(enumerate(obs))
    smoke = bool(args.ids) or args.allow_dirty_smoke
    base = Path(args.session_base_dir)
    base.mkdir(parents=True, exist_ok=True)
    run_dir = Path(tempfile.mkdtemp(prefix="run_", dir=str(base)))
    marker = run_dir / "start_marker"
    marker.write_text(utc_now_iso(), encoding="utf-8")
    time.sleep(1.1)
    iso_before = _h2m5_isolation_snapshot(root)
    splits = {o["id"]: h2m5_split_obligation(o, root) for _, o in sel}
    from concurrent.futures import ThreadPoolExecutor
    t0 = time.perf_counter()
    with ThreadPoolExecutor(max_workers=H2M5_PARALLEL) as pool:
        futs = [pool.submit(_h2m5_run_obligation, o, i, splits[o["id"]], root, worker_bin, run_dir) for i, o in sel]
        results = [f.result() for f in futs]
    search_wall_s = time.perf_counter() - t0
    # External verification (amendment 1) of every distinct (arm, obligation, script) accepted in-worker.
    keys = {}
    for ob in results:
        for rep in ob["repeats"]:
            for arm, a in rep["arms"].items():
                if a.get("outcome") == "SOLVED" and h2m5_evidence_ok(a.get("evidence"))[0]:
                    keys.setdefault(f"{arm}|{ob['id']}|{_json_dumps_strict(a['script'])}", (ob["id"], a["script"]))
    ext: dict = {}
    ws_info = None
    if keys:
        log_dir = run_dir / "extver"
        log_dir.mkdir()
        xv = H2M5ExternalVerifier(root, base, tl_bin, log_dir)
        try:
            ws_info = xv.build_workspace()
            for key in sorted(keys):
                oid, script = keys[key]
                ext[key] = xv.check(key, splits[oid], script)
                print(f"extver {key}: {ext[key]['passed']}", file=sys.stderr, flush=True)
        finally:
            xv.cleanup()
            ws_info = dict(ws_info or {}, deleted=not xv.ws.exists())
    iso_after = _h2m5_isolation_snapshot(root)
    newer = _h2m5_newer_than(root, marker)
    prov_after = _h2m5_provenance(root, worker_bin, tl_bin)
    isolation = {
        "git_status_before": iso_before["git_status_porcelain"], "git_status_after": iso_after["git_status_porcelain"],
        "lean_files_newer_than_marker": newer,
        "dev_shm": h2m5_shm_attribution(iso_before["dev_shm"], iso_after["dev_shm"], h2m5_binary_epoch_tokens(tl_bin)),
        "new_home_cache": sorted(set(iso_after["home_cache"]) - set(iso_before["home_cache"])),
    }
    isolation["ok"] = not (isolation["git_status_before"] or isolation["git_status_after"] or newer
                           or isolation["dev_shm"]["attributed_to_run"] or isolation["new_home_cache"])
    analysis = h2m5_analyze(results, ext)
    one_tuple = prov == prov_after
    unsound = [r for r in analysis["rejected_claims"]]
    gate = {
        "ci_low_gt_0": analysis["paired_delta"]["ci_low"] > 0,
        "no_loss": not analysis["losses"],
        "full_evidence_for_every_counted_pass": True,  # counted passes require it by construction
        "dirty_0": prov["source_dirty_paths"] == 0 and prov_after["source_dirty_paths"] == 0,
        "one_provenance_tuple": one_tuple,
        "isolation_ok": isolation["ok"],
        "full_corpus": len(sel) == len(obs) == OBLIGATION_COUNT,
    }
    gate["pass"] = all(gate.values())
    result = {
        "schema_version": 1, "kind": "h2_mcp_5_session_eval_result", "smoke": smoke, "recorded_at": utc_now_iso(),
        "spec": H2M5_SPEC, "spec_sha256": H2M5_SPEC_SHA256, "amendment": H2M5_AMENDMENT,
        "amendment_2": H2M5_AMENDMENT_2, "amendment_2_sha256": _sha256_file(root / H2M5_AMENDMENT_2),
        "provenance": prov, "provenance_after": prov_after, "isolation": isolation,
        "external_workspace": ws_info, "external_checks": ext, "search_phase_wall_s": round(search_wall_s, 1),
        "baseline_context": {"certified_pass_at_1": "11/60", "solved_ids": baseline.get("solved_ids"),
                             "note": "single-call context, never credited to state retention"},
        "analysis": analysis, "gate": gate, "rejected_claim_count": len(unsound),
        "obligations": results, "run_dir": str(run_dir),
    }
    _write_result(result, args.out or str(run_dir / "result.json"))
    print(_json_dumps_strict({"gate": gate, "pass_at_1": analysis["pass_at_1"], "paired_delta": analysis["paired_delta"],
                              "losses": analysis["losses"], "rejected": len(unsound), "run_dir": str(run_dir)}),
          file=sys.stderr)
    return 0 if gate["pass"] else 1


def run_session_self_test() -> int:
    """Real-worker tests: timeout cancellation (both arms), stale/rollback isolation, certification
    rejection, node limit, TTL and RSS caps; plus offline policy/schedule/budget tests."""
    failures: list[str] = []
    root = repo_root()
    worker_bin = str(root / "lean" / ".lake" / "build" / "bin" / "turbo-session")
    report: dict = {}

    # ---- offline: schedule, budget, policy semantics on a scripted backend
    _assert(h2m5_arm_order(0, 0) == ("A_replay", "B_sticky") and h2m5_arm_order(0, 1) == ("B_sticky", "A_replay")
            and h2m5_arm_order(3, 1) == ("A_replay", "B_sticky"), "frozen arm order", failures)
    clock = [0.0]
    b = SessionBudget(max_steps=2, wall_ms=100, step_ms=60, clock=lambda: clock[0])
    _assert(b.next_timeout() == 60, "step limit = per-step when time remains", failures)
    clock[0] = 0.07
    _assert(b.next_timeout() == 30, "step limit = remaining wall", failures)
    clock[0] = 0.2
    _assert(b.next_timeout() == "search_wall_ms", "wall budget stop", failures)
    b.steps = 2
    _assert(b.next_timeout() == "max_steps", "step budget stop", failures)

    class Fake:
        """Goals: ('g',k). closer 'omega' closes one goal only after 'constructor'."""
        def __init__(self):
            self.calls = []
        def root(self):
            return 1, "fp0", ("root",)
        def step(self, h, path, t, lim):
            self.calls.append((tuple(path), t))
            if h == ("root",) and t == "intros":
                return True, 1, "fp0", ("intros",), {}          # no fingerprint change -> skipped
            if h == ("root",) and t == "constructor":
                return True, 2, "fp2", ("c",), {}
            if h == ("root",) and t == "split":
                raise AssertionError("split must not be tried after a solved constructor branch")
            if h in (("c",), ("c1",)) and t == "omega":
                return True, (1 if h == ("c",) else 0), "x", ("c1",) if h == ("c",) else ("done",), {}
            return False, None, None, None, {}
    fk = Fake()
    tr: list = []
    r = _session_policy_solve(fk, SessionBudget(), tr)
    _assert(r == {"outcome": "SOLVED", "script": ["constructor", "omega", "omega"], "stop_reason": None},
            f"policy DFS result {r}", failures)
    _assert(fk.calls[:12] == [((), c) for c in H2M5_CLOSERS], "closers tried in frozen order first", failures)
    _assert(((), "intros") in fk.calls and ((), "split") not in fk.calls, "opener order / no-change skip", failures)
    r2 = _session_policy_solve(Fake(), SessionBudget(max_steps=5), [])
    _assert(r2["outcome"] == "STOP" and r2["stop_reason"] == "max_steps", f"budget stop {r2}", failures)

    # ---- real worker
    if not Path(worker_bin).is_file():
        failures.append(f"missing worker {worker_bin}")
    else:
        tmp = Path(tempfile.mkdtemp(prefix="h2m5_selftest_"))
        env = _session_worker_env(root)
        c = _SessionWorkerClient(worker_bin, env, tmp, tmp / "stderr.txt")
        LOOP = "repeat' (first | (have : True := trivial; clear this) | skip)"
        try:
            o = c.request(120, op="open", prefix="import Init\n\n",
                          decl="theorem h2m5_t (a b : Nat) (h : a = b) : a + 0 = b ∧ b = a", name="h2m5_t")
            s = o["session"]
            n0 = goal_fingerprint(o["goals_pp"])
            # timeout cancellation: a tactic that really runs past its limit, in both arms
            for op, kw in (("step", {"node": 0, "tactic": LOOP}), ("replay", {"tactics": [LOOP]})):
                t0 = time.perf_counter()
                r = c.request(60, op=op, session=s, timeout_ms=300, **kw)
                wall = (time.perf_counter() - t0) * 1000
                report[f"timeout_{op}"] = {"timed_out": r.get("timed_out"), "worker_ms": r.get("ms"), "wall_ms": round(wall)}
                _assert(r.get("timed_out") is True and r.get("step_ok") is False, f"{op}: timed_out {r}", failures)
                _assert(300 <= r.get("ms", 0) < 1500 and wall < 2000, f"{op}: cancelled promptly ({r.get('ms')} ms)", failures)
            ok = c.request(60, op="step", session=s, node=0, tactic="skip", timeout_ms=5000)
            _assert(ok.get("step_ok") and goal_fingerprint(ok["goals_pp"]) == n0, "worker usable after timeout", failures)
            # arm parity: identical goals text for identical states
            ra = c.request(60, op="replay", session=s, tactics=["constructor"], timeout_ms=5000)
            n1 = c.request(60, op="step", session=s, node=0, tactic="constructor", timeout_ms=5000)
            _assert(ra.get("goals_pp") == n1.get("goals_pp") and n1.get("goal_count") == 2,
                    "A and B observe identical goals", failures)
            # stale / rollback isolation
            n2 = c.request(60, op="step", session=s, node=n1["node"], tactic="subst h", timeout_ms=5000)
            n3 = c.request(60, op="step", session=s, node=n2["node"], tactic="have hx : (7:Nat) = 7 := rfl", timeout_ms=5000)
            _assert(n3.get("step_ok") and "hx" in n3["goals_pp"][0], "newer node built", failures)
            z = c.request(60, op="step", session=s, node=0, tactic="skip", timeout_ms=5000)
            _assert(goal_fingerprint(z["goals_pp"]) == n0, "rollback to node 0 identical", failures)
            y = c.request(60, op="step", session=s, node=n1["node"], tactic="skip", timeout_ms=5000)
            _assert(y["goals_pp"] == n1["goals_pp"], "rollback to node 1 identical", failures)
            q = c.request(60, op="step", session=s, node=0, tactic="exact hx", timeout_ms=5000)
            _assert(q.get("step_ok") is False, "later hypothesis not visible from stale node", failures)
            w = c.request(60, op="step", session=s, node=n1["node"], tactic="all_goals (subst h; simp)",
                          timeout_ms=5000)
            _assert(w.get("step_ok") and w.get("goal_count") == 0, "node 1 still holds h (no subst leak)", failures)
            t = c.request(60, op="step", session=s, node=n1["node"], tactic=LOOP, timeout_ms=300)
            u = c.request(60, op="step", session=s, node=n1["node"], tactic="skip", timeout_ms=5000)
            _assert(t.get("timed_out") and u["goals_pp"] == n1["goals_pp"], "timed-out step leaves node intact", failures)
            report["rollback"] = {"node0_fp": n0[:16], "nodes": u.get("node")}
            # self-reference: the stub is not visible to its own proof
            o2 = c.request(120, op="open", prefix="import Init\n\n", decl="theorem h2m5_self (n : Nat) : n = n",
                           name="h2m5_self")
            sr = c.request(60, op="step", session=o2["session"], node=0, tactic="exact h2m5_self n", timeout_ms=5000)
            _assert(sr.get("step_ok") is False, f"stub not usable in its own proof {sr}", failures)
            # certification
            good = c.request(200, op="certify", session=s, script=["constructor", "simp [h]", "exact h.symm"])
            _assert(h2m5_evidence_ok(good.get("evidence"))[0], f"valid script certifies {good}", failures)
            for bad in (["sorry"], ["constructor"], ["exact h2m5_t a b h"]):
                ev = c.request(200, op="certify", session=s, script=bad).get("evidence")
                _assert(not h2m5_evidence_ok(ev)[0], f"certify rejects {bad}", failures)
            # node limit
            hit = None
            for i in range(600):
                r = c.request(60, op="step", session=s, node=0, tactic="skip", timeout_ms=5000)
                if r.get("error") == "node_limit":
                    hit = i
                    break
            _assert(hit is not None, "node_limit reached", failures)
            report["node_limit_after_extra_steps"] = hit
        finally:
            c.close()
        # RSS cap and idle TTL exits
        e2 = dict(env, TURBO_LEAN_REPLAY_WORKER_RSS_MB="50")
        c2 = _SessionWorkerClient(worker_bin, e2, tmp, tmp / "stderr_rss.txt")
        c2.request(60, op="stats")
        _assert(c2.proc.wait(timeout=30) == 3, "RSS cap exits 3", failures)
        e3 = dict(env, TURBO_LEAN_SESSION_IDLE_TTL_S="1")
        c3 = _SessionWorkerClient(worker_bin, e3, tmp, tmp / "stderr_ttl.txt")
        c3.request(60, op="stats")
        try:
            rc = c3.proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            rc = None
            c3.proc.kill()
        _assert(rc in (4, -15), f"idle TTL terminates the worker (rc={rc})", failures)
        shutil.rmtree(tmp, ignore_errors=True)
    # obligation splitting over the whole corpus
    doc = load_corpus(corpus_path(None))
    for ob in doc["obligations"]:
        sp = h2m5_split_obligation(ob, root)
        _assert(_normalize_ws(sp["decl"]).endswith(_normalize_ws(ob["statement"])),
                f"{ob['id']}: decl ends with the pinned statement (no proof body)", failures)
        tail = sp["prefix"].rstrip()
        _assert(not (tail.endswith("@[simp]") or (tail.endswith("-/") and tail.rfind("/--") > tail.rfind("/-!"))),
                f"{ob['id']}: attributes/docstring travel with the decl", failures)
    if failures:
        for msg in failures:
            print(f"session self-test FAIL: {msg}", file=sys.stderr)
        return 1
    print(_json_dumps_strict({"ok": True, **report}, sort_keys=True))
    return 0


# ------------------------------------------------------------------ self-test


def _assert(cond: bool, msg: str, failures: list[str]) -> None:
    if not cond:
        failures.append(msg)


def _assert_raises(exc_type, fn, msg: str, failures: list[str]) -> None:
    try:
        fn()
    except exc_type:
        return
    except Exception as exc:
        failures.append(f"{msg} (raised {type(exc).__name__} instead of {exc_type.__name__}: {exc})")
        return
    failures.append(f"{msg} (did not raise {exc_type.__name__})")


def _deep_copy(obj):
    return _json_loads_strict(_json_dumps_strict(obj))


def _make_synthetic_result(doc: dict, pass_flags: list[bool], *, runner: str = "self-test",
                           wall_ms: float = 30.0, tokens: int = 80, tool_calls: int = 2,
                           unsound_indices: set[int] | None = None) -> dict:
    unsound_indices = unsound_indices or set()
    per = []
    for idx, (ob, ok) in enumerate(zip(doc["obligations"], pass_flags)):
        is_unsound = idx in unsound_indices
        raw = {
            "passed": ok or is_unsound,
            "sorry_ax": 1 if is_unsound else 0,
            "native_decide": 0,
            "prompt_tokens": tokens // 2,
            "completion_tokens": tokens - (tokens // 2),
            "tool_response_tokens": 0,
            "tool_calls": tool_calls,
            "wall_ms": wall_ms,
        }
        row = normalize_sample(ob, raw, wall_ms)
        per.append({
            "id": ob["id"],
            "name": ob["name"],
            "category": ob["category"],
            "difficulty": ob["difficulty"],
            "error_pattern": ob["error_pattern"],
            "samples": 1,
            "correct": 1 if row["passed"] else 0,
            "pass_at_1": 1.0 if row["passed"] else 0.0,
            "wall_ms": summarize([row["wall_ms"]]),
            "total_tokens": summarize([row["total_tokens"]]),
            "tool_calls": summarize([row["tool_calls"]]),
            "sound_failures": 1 if (row["claimed_passed"] and not row["sound"]) else 0,
            "attempts": [row],
        })
    return aggregate(per, doc, {"runner": runner, "seed": 1, "samples": 1})


def run_self_test() -> int:
    t0 = time.perf_counter()
    failures: list[str] = []
    path = corpus_path(None)
    doc = load_corpus(path)
    errors = validate_corpus(doc, check_files=True, check_git=True)
    _assert(errors == [], f"corpus failed validation: {errors[:3]}", failures)
    _assert(len(doc["obligations"]) == 60, "expected 60 obligations", failures)
    digest = corpus_digest(doc)
    _assert(corpus_digest(_json_loads_strict(path.read_text(encoding="utf-8"))) == digest, "digest unstable", failures)

    # --- Adversarial test 1: Corpus fidelity, git source-check & schema strictness ---
    if _in_git_repo(repo_root()):
        bad_stmt_doc = _deep_copy(doc)
        bad_stmt_doc["obligations"][9]["statement"] = "theorem sar_bv_eq_u64 (x y : UInt64) : x = x"
        errs = validate_corpus(bad_stmt_doc, check_files=True, check_git=True)
        _assert(any("statement does not match git show" in e for e in errs),
                f"git source-check must reject tampered statement, got {errs}", failures)

        bad_ns_doc = _deep_copy(doc)
        bad_ns_doc["obligations"][0]["namespace"] = "LeanNative"
        errs = validate_corpus(bad_ns_doc, check_files=True, check_git=True)
        _assert(any("namespace" in e and "does not match enclosing namespace" in e for e in errs),
                f"git source-check must reject wrong namespace, got {errs}", failures)

    extra_root_doc = _deep_copy(doc)
    extra_root_doc["unexpected_key"] = 1
    _assert(bool(validate_corpus(extra_root_doc, check_files=False, check_git=False)),
            "additionalProperties: false on corpus root", failures)

    extra_ob_doc = _deep_copy(doc)
    extra_ob_doc["obligations"][0]["rogue"] = "x"
    _assert(bool(validate_corpus(extra_ob_doc, check_files=False, check_git=False)),
            "additionalProperties: false on obligation", failures)

    extra_src_doc = _deep_copy(doc)
    extra_src_doc["obligations"][0]["source"]["rogue"] = "x"
    _assert(bool(validate_corpus(extra_src_doc, check_files=False, check_git=False)),
            "additionalProperties: false on source", failures)

    bad_tags_doc = _deep_copy(doc)
    bad_tags_doc["obligations"][0]["tags"] = ["ok", 123]
    _assert(any("tags" in e for e in validate_corpus(bad_tags_doc, check_files=False, check_git=False)),
            "tags validation rejects non-string elements", failures)

    bool_int_doc = _deep_copy(doc)
    bool_int_doc["schema_version"] = True
    bool_int_doc["obligations"][0]["source"]["line"] = True
    errs = validate_corpus(bool_int_doc, check_files=False, check_git=False)
    _assert(any("schema_version" in e for e in errs) and any("source.line" in e for e in errs),
            f"strict non-bool int check must reject True for schema_version and source.line, got {errs}", failures)

    # --- Basic pass@k & statistics ---
    _assert(pass_at_k(5, 5, 1) == 1.0, "pass@1 of all-correct", failures)
    _assert(pass_at_k(5, 0, 1) == 0.0, "pass@1 of none-correct", failures)
    _assert(abs(pass_at_k(5, 3, 1) - 0.6) < 1e-12, "pass@1 = c/n", failures)
    _assert(abs(pass_at_k(5, 3, 2) - 0.9) < 1e-12, "pass@2 unbiased", failures)
    _assert(math.isnan(pass_at_k(3, 1, 5)), "pass@k with k>n is nan", failures)

    _assert(median([1, 3, 2]) == 2, "median odd", failures)
    _assert(median([1, 2, 3, 4]) == 2.5, "median even", failures)
    _assert(mad([1, 1, 1, 1]) == 0.0, "mad identical", failures)
    _assert(abs(iqr([1, 2, 3, 4]) - 1.5) < 1e-9, f"iqr of 1..4 is 1.5, got {iqr([1, 2, 3, 4])}", failures)
    _assert(mad([1, 2, 3, 4, 5]) == 1.0, f"mad of 1..5 is 1, got {mad([1, 2, 3, 4, 5])}", failures)

    # --- Adversarial test 5: Strict soundness & determinism ---
    ob = doc["obligations"][0]
    _assert(_sound_ok({"sorry_ax": 0, "native_decide": 0}) is True, "strict sound_ok valid", failures)
    _assert(_sound_ok({"sorry_ax": False, "native_decide": 0}) is False, "sound_ok rejects bool sorry_ax", failures)
    _assert(_sound_ok({"sorry_ax": 0, "native_decide": False}) is False, "sound_ok rejects bool native_decide", failures)
    _assert(_sound_ok({"sorry_ax": "0", "native_decide": 0}) is False, "sound_ok rejects str sorry_ax", failures)
    _assert(_sound_ok({"sorry_ax": 0.0, "native_decide": 0}) is False, "sound_ok rejects float sorry_ax", failures)
    _assert(_sound_ok({}) is False, "sound_ok rejects missing keys", failures)

    _assert_raises(CorpusError, lambda: normalize_sample(ob, {
        "passed": "false", "sorry_ax": 0, "native_decide": 0, "wall_ms": 10,
    }, 10), "normalize_sample rejects string passed", failures)
    _assert_raises(CorpusError, lambda: normalize_sample(ob, {
        "passed": 1, "sorry_ax": 0, "native_decide": 0, "wall_ms": 10,
    }, 10), "normalize_sample rejects int passed", failures)
    _assert_raises(CorpusError, lambda: normalize_sample(ob, {
        "passed": True, "sorry_ax": False, "native_decide": 0, "wall_ms": 10,
    }, 10), "normalize_sample rejects bool sorry_ax", failures)
    _assert_raises(CorpusError, lambda: normalize_sample(ob, {
        "passed": True, "sorry_ax": 0, "native_decide": False, "wall_ms": 10,
    }, 10), "normalize_sample rejects bool native_decide", failures)
    _assert_raises(CorpusError, lambda: normalize_sample(ob, {
        "passed": True, "sorry_ax": -1, "native_decide": 0, "wall_ms": 10,
    }, 10), "normalize_sample rejects negative sorry_ax", failures)

    sample = normalize_sample(ob, {
        "passed": True, "sorry_ax": 1, "native_decide": 0,
        "tool_calls": 2, "wall_ms": 10, "completion_text": "sorry",
        "tool_response_text": "no",
    }, 10)
    _assert(sample["passed"] is False and sample["sound"] is False, "sorryAx blocks pass", failures)
    sample2 = normalize_sample(ob, {
        "passed": True, "sorry_ax": 0, "native_decide": 1,
        "tool_calls": 1, "wall_ms": 10, "completion_text": "native_decide",
        "tool_response_text": "no",
    }, 10)
    _assert(sample2["passed"] is False, "native_decide blocks pass", failures)
    sample3 = normalize_sample(ob, {
        "passed": True, "sorry_ax": 0, "native_decide": 0,
        "prompt_tokens": 10, "completion_tokens": 4, "tool_response_tokens": 6,
        "tool_calls": 3, "wall_ms": 12.5,
    }, 1)
    _assert(sample3["passed"] and sample3["total_tokens"] == 20, "token sum", failures)
    _assert(estimate_tokens("") == 0, "empty tokens", failures)
    _assert(estimate_tokens("abcd") == 1, "4 bytes -> 1 token", failures)
    _assert(estimate_tokens("abcde") == 2, "5 bytes -> 2 tokens", failures)

    # Mock runner is deterministic and independent of str.__hash__().
    a = mock_attempt(ob, 0, 7)
    b = mock_attempt(ob, 0, 7)
    c = mock_attempt(ob, 1, 7)
    _assert(a == b, "mock deterministic", failures)
    _assert(a != c, "mock depends on sample index", failures)
    _assert("OPENAI_API_KEY" not in _json_dumps_strict(a), "mock leaks no key field", failures)
    expected_diff_offset = hashlib.sha256(ob["difficulty"].encode("utf-8")).digest()[0] % 7
    expected_digest = hashlib.sha256(f"7:{ob['id']}:0".encode("utf-8")).digest()
    expected_wall = 20.0 + (expected_digest[3] / 255.0) * 30.0 + expected_diff_offset
    _assert(abs(a["wall_ms"] - expected_wall) < 1e-12, "mock wall_ms uses sha256 not str.__hash__", failures)

    per = [run_obligation(o, 5, 1, mock_attempt) for o in doc["obligations"][:6]]
    result = aggregate(per, doc, {"runner": "self-test", "seed": 1, "samples": 5})
    _assert(0.0 <= result["metrics"]["pass_at_1"] <= 1.0, "pass_at_1 in range", failures)
    _assert(result["metrics"]["median_wall_ms"] > 0, "wall recorded", failures)
    _assert(result["metrics"]["median_tool_calls"] >= 1, "tool calls recorded", failures)
    _assert("pass_at_5" in result["metrics"], "pass@5 present for 5 samples", failures)

    # Identical compare passes (first 6 mock obligations have 0 unsound accepts).
    same = compare_results(result, _deep_copy(result))
    _assert(same["verdict"] == "pass", f"identical compare should pass ({same['summary']})", failures)
    other_runner = _deep_copy(result)
    other_runner["meta"]["runner"] = "other-runner"
    _assert_raises(CompareError, lambda: compare_results(result, other_runner),
                   "cross-runner compare refused by default", failures)
    cross = compare_results(result, other_runner, allow_runner_mismatch=True)
    _assert(cross["cross_runner"] is True and "->" in cross["runner"], "opt-in cross-runner report is labelled", failures)

    # --- Adversarial test 2: Paired pass-rate noise band catches 0.62 -> 0.40 regression ---
    base_62 = _make_synthetic_result(doc, [i < 37 for i in range(60)])
    cand_40_clean = _make_synthetic_result(doc, [i < 24 for i in range(60)])
    rep_40_clean = compare_results(base_62, cand_40_clean)
    _assert(rep_40_clean["verdict"] == "regression" and "pass_at_1" in rep_40_clean["regressions"],
            f"0.62 -> 0.40 clean drop must regress, got {rep_40_clean['gates']['pass_at_1']}", failures)

    # Even with mixed flips (-20/+7, net 37/60 -> 24/60 = 0.6167 -> 0.40), must regress!
    cand_40_noisy = _make_synthetic_result(
        doc, [(i < 17) or (37 <= i < 44) for i in range(60)]
    )
    rep_40_noisy = compare_results(base_62, cand_40_noisy)
    _assert(rep_40_noisy["verdict"] == "regression" and "pass_at_1" in rep_40_noisy["regressions"],
            f"0.62 -> 0.40 noisy drop must regress, got {rep_40_noisy['gates']['pass_at_1']}", failures)

    # Single-obligation noise (-1/60) stays unchanged; real improvement (0.40 -> 0.62) improves.
    cand_1flip = _make_synthetic_result(doc, [i < 36 for i in range(60)])
    rep_1flip = compare_results(base_62, cand_1flip)
    _assert(rep_1flip["gates"]["pass_at_1"]["verdict"] == "unchanged",
            f"1-flip noise should be unchanged, got {rep_1flip['gates']['pass_at_1']}", failures)
    rep_improve = compare_results(cand_40_clean, base_62)
    _assert(rep_improve["verdict"] == "pass" and "pass_at_1" in rep_improve["improvements"],
            f"0.40 -> 0.62 should improve, got {rep_improve['gates']['pass_at_1']}", failures)

    # --- Adversarial test 3: Anti-spoofing in compare_results ---
    # 3a: Spoofing top-level metrics and spread cannot hide a token blowup in attempts.
    worse_tokens = _make_synthetic_result(doc, [i < 37 for i in range(60)], tokens=500)
    worse_tokens["metrics"]["median_total_tokens"] = 80.0  # spoofed!
    base_spoofed_spread = _deep_copy(base_62)
    base_spoofed_spread["spread"]["total_tokens_within_mad"] = 999999.0  # spoofed noise band!
    rep_spoof = compare_results(base_spoofed_spread, worse_tokens)
    _assert(rep_spoof["verdict"] == "regression" and "median_total_tokens" in rep_spoof["regressions"],
            "spoofed top-level metrics/spread must not hide attempt token blowup", failures)

    # 3b: Spoofing top-level pass_at_1 cannot hide a real pass_at_1 drop in attempts.
    cand_spoof_pass = _deep_copy(cand_40_clean)
    cand_spoof_pass["metrics"]["pass_at_1"] = 0.99
    for row in cand_spoof_pass["obligations"]:
        row["pass_at_1"] = 1.0
    rep_spoof_pass = compare_results(base_62, cand_spoof_pass)
    _assert(rep_spoof_pass["verdict"] == "regression" and "pass_at_1" in rep_spoof_pass["regressions"],
            "spoofed summary pass_at_1 must be recomputed from attempts", failures)

    # 3c: Unsound accept MUST FAIL comparison even if spoofed in summary or matched in baseline.
    cand_unsound = _make_synthetic_result(doc, [i < 37 for i in range(60)], unsound_indices={0})
    cand_unsound["metrics"]["unsound_accepts"] = 0  # spoofed!
    cand_unsound["obligations"][0]["sound_failures"] = 0  # spoofed!
    cand_unsound["obligations"][0]["attempts"][0]["sound"] = True  # spoofed!
    rep_unsound = compare_results(base_62, cand_unsound)
    _assert(rep_unsound["verdict"] == "regression" and "unsound_accepts" in rep_unsound["regressions"],
            "nonzero unsound_accepts must fail comparison even when summary is spoofed", failures)

    base_unsound = _make_synthetic_result(doc, [i < 37 for i in range(60)], unsound_indices={0})
    rep_both_unsound = compare_results(base_unsound, _deep_copy(base_unsound))
    _assert(rep_both_unsound["verdict"] == "regression" and "unsound_accepts" in rep_both_unsound["regressions"],
            "nonzero candidate unsound_accepts must fail even when baseline also had unsound accepts", failures)

    # 3d: Digest, runner, and host mismatches refused by default; host has explicit opt-out.
    other_digest = _deep_copy(result)
    other_digest["corpus_digest"] = "0" * 64
    _assert_raises(CompareError, lambda: compare_results(result, other_digest),
                   "digest mismatch must be refused", failures)

    other_runner = _deep_copy(result)
    other_runner["meta"]["runner"] = "dry-run-mock"
    _assert_raises(CompareError, lambda: compare_results(result, other_runner),
                   "meta.runner mismatch must be refused", failures)

    other_host = _deep_copy(result)
    other_host["host"] = {"system": "OtherOS", "machine": "riscv64"}
    _assert_raises(CompareError, lambda: compare_results(result, other_host),
                   "host mismatch must be refused by default", failures)
    allowed_host = compare_results(result, other_host, allow_host_mismatch=True)
    _assert(allowed_host["verdict"] == "pass", "allow_host_mismatch opt-out allows host diff", failures)

    # --- Adversarial test 4: Reject NaN / Inf everywhere and handle median == 0 safely ---
    _assert_raises(ValueError, lambda: _json_loads_strict('{"x": NaN}'),
                   "strict json loader rejects NaN", failures)
    _assert_raises(ValueError, lambda: _json_loads_strict('{"x": Infinity}'),
                   "strict json loader rejects Infinity", failures)
    _assert_raises(CompareError, lambda: noise_band(float("nan"), 0.0, "median_wall_ms"),
                   "noise_band rejects NaN median", failures)
    _assert_raises(CompareError, lambda: noise_band(10.0, float("inf"), "median_wall_ms"),
                   "noise_band rejects Inf rel_spread", failures)
    _assert_raises(CorpusError, lambda: normalize_sample(ob, {
        "passed": True, "sorry_ax": 0, "native_decide": 0, "wall_ms": float("nan"),
    }, 10), "normalize_sample rejects NaN wall_ms", failures)

    nan_cand = _deep_copy(result)
    nan_cand["obligations"][0]["attempts"][0]["wall_ms"] = float("inf")
    _assert_raises(CompareError, lambda: compare_results(result, nan_cand),
                   "compare_results rejects Inf wall_ms", failures)

    # median == 0 with nonzero outlier must NOT produce inf spread or inf/nan band.
    _assert(rel_spread([0.0, 0.0, 5.0]) is None, "rel_spread returns None (not inf) when median == 0", failures)
    zero_med_base = _make_synthetic_result(doc, [i < 37 for i in range(60)], tool_calls=0)
    zero_med_base["obligations"][0]["attempts"][0]["tool_calls"] = 3
    zero_med_cand = _deep_copy(zero_med_base)
    rep_zero = compare_results(zero_med_base, zero_med_cand)
    _assert(rep_zero["verdict"] == "pass", "median == 0 comparison passes cleanly", failures)
    _assert(math.isfinite(rep_zero["gates"]["median_tool_calls"]["noise_band"]),
            "median == 0 yields finite noise_band", failures)
    _assert(bool(_json_dumps_strict(rep_zero)), "comparison report serializes with allow_nan=False", failures)

    # Magnitude noise band behavior.
    wide = noise_band(100.0, 0.4, "median_wall_ms")
    _assert(abs(wide - 85.0) < 1e-9, f"spread safety dominates the 10% floor, got {wide}", failures)
    zero_band = noise_band(0.0, None, "median_tool_calls")
    _assert(zero_band == 0.0, f"zero median with None rel_spread gives finite 0.0 band, got {zero_band}", failures)

    # Task text is stable and contains the statement plus the sorry hole.
    task = obligation_task(ob)
    _assert(task.endswith(":= by\n  sorry\n"), "hole is sorry", failures)
    _assert(ob["statement"] in task, "statement embedded", failures)

    # --- H2-MCP-4 auto-close runner helpers (offline) ---
    _assert(abs(percentile([10.0, 20.0, 30.0, 40.0, 50.0], 50.0) - 30.0) < 1e-9, "p50 percentile", failures)
    _assert(abs(percentile([10.0, 20.0, 30.0, 40.0, 50.0], 95.0) - 48.0) < 1e-9, "p95 percentile", failures)
    _assert("p50_wall_ms" in result["metrics"] and "p95_wall_ms" in result["metrics"],
            "aggregate reports p50/p95 wall_ms", failures)

    sample_lean = (
        "import Init\n\n"
        "theorem before_thm : 1 = 1 := rfl\n\n"
        "theorem target_thm (n : Nat) : n + 0 = n := by\n"
        "  simp\n"
        "  -- trailing proof line\n\n"
        "theorem after_thm : 2 = 2 := rfl\n"
    )
    stubbed_lean = _stub_decl_proof_with_sorry(sample_lean, 5)
    _assert("theorem target_thm (n : Nat) : n + 0 = n := by\n  sorry" in stubbed_lean,
            f"stubbing must replace target proof with sorry: {stubbed_lean!r}", failures)
    _assert("theorem before_thm : 1 = 1 := rfl" in stubbed_lean and "theorem after_thm : 2 = 2 := rfl" in stubbed_lean,
            "stubbing must preserve surrounding declarations", failures)

    ac_ok = normalize_sample(ob, _parse_auto_close_response(
        ob,
        {"ok": True, "closed": True, "winning_closer": "by grind", "sorry_ax": 0,
         "native_decide": 0, "of_reduce_nat": 0, "trust_compiler": 0, "custom_axioms": 0},
        '{"ok":true,"closed":true}',
        18.5,
    ), 18.5)
    _assert(ac_ok["passed"] is True and ac_ok["sound"] is True, "sound auto-close pass accepted", failures)
    tc_unapplied = _parse_try_candidates_response(ob, {"ok": True, "applied": False}, "{}", 1.0)
    _assert(tc_unapplied["passed"] is False, "try_candidates ok without re-verified apply is not a pass", failures)
    tc_applied = _parse_try_candidates_response(ob, {"ok": True, "applied": True, "winning_candidate": "by simp"}, "{}", 1.0)
    _assert(tc_applied["passed"] is True and tc_applied["completion_text"] == "by simp",
            "try_candidates applied winner is a pass", failures)
    _assert(len(DEFAULT_TRY_CANDIDATES) == 13 and len(set(DEFAULT_TRY_CANDIDATES)) == 13,
            "try_candidates default mirrors the 13-closer auto_close default portfolio", failures)
    ac_escape = normalize_sample(ob, _parse_auto_close_response(
        ob,
        {"ok": True, "closed": True, "winning_closer": "by native_decide", "sorry_ax": 0,
         "native_decide": 0, "of_reduce_nat": 1, "trust_compiler": 0, "custom_axioms": 0},
        '{"ok":true,"closed":true,"of_reduce_nat":1}',
        12.0,
    ), 12.0)
    _assert(ac_escape["passed"] is False and ac_escape["sound"] is False,
            "of_reduce_nat escape must fail soundness in auto-close parser", failures)
    _assert(
        _resolve_full_decl_name("LeanNative.Semantics.ScalarExprEquiv", "ScalarExprEquiv.refl")
        == "LeanNative.Semantics.ScalarExprEquiv.refl",
        "namespace/name overlap must not double segment",
        failures,
    )
    _assert(
        _resolve_full_decl_name("LeanNative.Proofs", "uint64_mul_two")
        == "LeanNative.Proofs.uint64_mul_two",
        "ordinary namespace/name join",
        failures,
    )

    # Verify _McpStdioClient handles >128 KiB stderr without pipe-buffer deadlock.
    with tempfile.TemporaryDirectory(prefix="mcp_stderr_test_") as tmpdir:
        fake_bin = Path(tmpdir) / "fake_mcp_server.py"
        fake_bin.write_text(
            "#!/usr/bin/env python3\n"
            "import json, sys\n"
            "def read_msg():\n"
            "    cl = None\n"
            "    while True:\n"
            "        line = sys.stdin.buffer.readline()\n"
            "        if not line:\n"
            "            return None\n"
            "        s = line.decode('ascii').strip()\n"
            "        if not s:\n"
            "            if cl is not None:\n"
            "                break\n"
            "            continue\n"
            "        if s.lower().startswith('content-length:'):\n"
            "            cl = int(s.split(':', 1)[1].strip())\n"
            "    return json.loads(sys.stdin.buffer.read(cl).decode('utf-8'))\n"
            "def send_msg(obj):\n"
            "    b = json.dumps(obj).encode('utf-8')\n"
            "    sys.stdout.buffer.write(f'Content-Length: {len(b)}\\r\\n\\r\\n'.encode('ascii') + b)\n"
            "    sys.stdout.buffer.flush()\n"
            "while True:\n"
            "    msg = read_msg()\n"
            "    if msg is None:\n"
            "        break\n"
            "    if 'id' in msg:\n"
            "        sys.stderr.write('E' * 131072 + '\\n')\n"
            "        sys.stderr.flush()\n"
            "        send_msg({'jsonrpc': '2.0', 'id': msg['id'], 'result': {'content': [{'text': '{\"ok\":true}'}]}})\n",
            encoding="utf-8",
        )
        fake_bin.chmod(0o755)
        client = _McpStdioClient(str(fake_bin), Path(tmpdir))
        try:
            parsed_resp, _ = client.call_tool("turbo_auto_close", {})
            _assert(parsed_resp.get("ok") is True, f"large stderr MCP roundtrip failed: {parsed_resp}", failures)
        finally:
            client.close()

    elapsed = time.perf_counter() - t0
    _assert(elapsed < 2.0, f"self-test exceeded 2s ({elapsed:.3f}s)", failures)
    if failures:
        for msg in failures:
            print(f"self-test FAIL: {msg}", file=sys.stderr)
        return 1
    print(_json_dumps_strict({
        "ok": True,
        "elapsed_s": round(elapsed, 4),
        "corpus_digest": digest,
        "obligations": 60,
        "checks": "validate,git_source,schema_strict,pass_at_k,mad_iqr,percentile,soundness,determinism,paired_ci,anti_spoof,finite,auto_close_helpers",
    }, sort_keys=True))
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--corpus", help="path to obligations.json (default: benchmarks/mcp_eval/obligations.json)")
    p.add_argument("--validate-only", action="store_true", help="check schema, git source pins, uniqueness, and digest stability")
    p.add_argument("--self-test", action="store_true", help="offline unit and adversarial suite; must finish in <2s")
    p.add_argument("--dry-run", action="store_true", help="run the mock runner and label the result dry-run")
    p.add_argument("--mock-runner", action="store_true", help="deterministic offline runner (no API key)")
    p.add_argument("--auto-close-runner", action="store_true",
                   help="H2-MCP-4 live runner: evaluate turbo_auto_close MCP tool over the pinned obligations")
    p.add_argument("--try-candidates-runner", action="store_true",
                   help="H2-MCP-5 live runner: race --candidates-json (default: the auto_close default "
                        "portfolio) via turbo_try_candidates; a pass needs the apply_winner re-verification")
    p.add_argument("--session-runner", action="store_true",
                   help="H2-MCP-5 matched A_replay vs B_sticky session eval under the frozen spec + amendment 1")
    p.add_argument("--session-self-test", action="store_true",
                   help="H2-MCP-5 real-worker tests: timeout cancellation, rollback/stale isolation, certification")
    p.add_argument("--session-base-dir", default="/tmp/opencode/h2m5",
                   help="disposable run/workspace root for --session-runner (outside every source tree)")
    p.add_argument("--allow-dirty-smoke", action="store_true",
                   help="--session-runner smoke on a dirty tree; labelled smoke and never gate-eligible")
    p.add_argument("--candidates-json",
                   help="JSON list of 1..16 candidates, or {obligation_id: list}, for --try-candidates-runner")
    p.add_argument("--warmup", type=int, default=0,
                   help="unrecorded warm-up tool calls before measuring (0 = cold first call is recorded)")
    p.add_argument("--turbo-lean-bin", help="path to turbo-lean binary for the live runners")
    p.add_argument("--portfolio", choices=AUTO_CLOSE_PORTFOLIOS, default="default",
                   help="closer portfolio profile for --auto-close-runner (default: default)")
    p.add_argument("--timeout-ms", type=int, default=30000,
                   help="per-obligation timeout in ms for --auto-close-runner (default: 30000)")
    p.add_argument("--max-candidates", type=int,
                   help="optional 1..16 closer cap passed to turbo_auto_close")
    p.add_argument("--samples", type=int, default=1, help="attempts per obligation (pass@k needs k<=samples)")
    p.add_argument("--seed", type=int, default=1, help="mock-runner seed")
    p.add_argument("--limit", type=int, help="only the first N obligations (smoke runs)")
    p.add_argument("--ids", help="comma-separated obligation ids")
    p.add_argument("--out", help="write JSON here instead of stdout")
    p.add_argument("--fail-on-unsound", action="store_true", help="exit 1 when any attempt claims pass with sorryAx or native_decide")
    p.add_argument("--skip-file-check", action="store_true", help=argparse.SUPPRESS)
    p.add_argument("--compare-json", nargs=2, metavar=("BASELINE", "CANDIDATE"),
                   help="paired comparison of two result JSON files")
    p.add_argument("--allow-runner-mismatch", action="store_true",
                   help="with --compare-json, pair two different runners (cross-tool report, labelled cross_runner)")
    p.add_argument("--allow-host-mismatch", action="store_true",
                   help="with --compare-json, allow comparing results recorded on different hosts")
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.session_self_test:
        return run_session_self_test()
    if args.session_runner:
        try:
            return cmd_session_run(args)
        except CorpusError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
    offline_checks = bool(args.validate_only or args.self_test)
    mock_mode = bool(args.dry_run or args.mock_runner)
    modes = sum(bool(x) for x in (offline_checks, args.compare_json, mock_mode, args.auto_close_runner,
                                  args.try_candidates_runner))
    if modes == 0:
        print("choose --validate-only, --self-test, --dry-run/--mock-runner, --auto-close-runner, --try-candidates-runner, or --compare-json", file=sys.stderr)
        return 2
    if modes != 1:
        print("choose exactly one mode: --validate-only/--self-test, --dry-run/--mock-runner, --auto-close-runner, --try-candidates-runner, or --compare-json", file=sys.stderr)
        return 2
    if args.samples < 1 or args.samples > 50:
        print("--samples must be in 1..50", file=sys.stderr)
        return 2
    try:
        if offline_checks:
            if args.validate_only:
                rc = cmd_validate(corpus_path(args.corpus))
                if rc != 0:
                    return rc
            if args.self_test:
                return run_self_test()
            return 0
        if args.compare_json:
            return cmd_compare(args)
        return cmd_run(args)
    except CorpusError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
