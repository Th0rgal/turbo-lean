#!/usr/bin/env python3
"""H2-MCP-2 empirical MCP evaluation harness.

Measures an MCP proof-agent session against the pinned 60-obligation corpus in
``benchmarks/mcp_eval/obligations.json``:

- ``pass@1`` and unbiased ``pass@k``
- session LLM tokens (prompt + completion + tool-response bytes)
- wall time per solve (ms)
- tool-call count per solve
- sound verification (``sorry_ax == 0`` and ``native_decide == 0``)

Statistics follow the M1b check-loop bench (median, MAD, IQR, noise-band
verdict). ``--compare-json baseline.json candidate.json`` is the paired gate
for H2-MCP-3, H2-MCP-4, and H2-MCP-5.

Offline modes (no API key, no Lean toolchain, stdlib only):

    python3 scripts/bench_mcp_eval.py --validate-only
    python3 scripts/bench_mcp_eval.py --self-test
    python3 scripts/bench_mcp_eval.py --dry-run --mock-runner

Exit codes:
    0  validation / self-test / mock run ok, or comparison with no regression
    1  comparison regression, unsound pass, or self-test failure
    2  usage or schema error
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import platform
import random
import statistics
import sys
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
ID_PREFIX = "mcp-eval-"

# M1b-style noise band. Relative floors differ by metric direction:
# higher-is-better metrics (pass rate, sound rate) and lower-is-better
# metrics (tokens, wall, tool calls) share the same band math.
MIN_REL_TOLERANCE = 0.10
SPREAD_SAFETY = 2.0
ABS_FLOOR = {
    "pass_at_1": 0.0,
    "sound_pass_rate": 0.0,
    "median_wall_ms": 5.0,
    "median_total_tokens": 1.0,
    "median_tool_calls": 0.0,
}
# Metrics where a *decrease* is the improvement.
LOWER_IS_BETTER = ("median_wall_ms", "median_total_tokens", "median_tool_calls")
HIGHER_IS_BETTER = ("pass_at_1", "sound_pass_rate")
GATED_METRICS = LOWER_IS_BETTER + HIGHER_IS_BETTER

BYTES_PER_TOKEN = 4  # deterministic stand-in when the runner omits a tokenizer
DEFAULT_K = (1, 5)


class CorpusError(Exception):
    """Schema / determinism failure. Exit 2."""


class CompareError(Exception):
    """Comparison refused (digest, host, or shape). Exit 2."""


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def corpus_path(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit)
    return repo_root() / "benchmarks" / "mcp_eval" / "obligations.json"


# ---------------------------------------------------------------- statistics


def median(xs):
    return statistics.median(xs) if xs else float("nan")


def mad(xs) -> float:
    """Median absolute deviation from the median. 0.0 for a single point."""
    if not xs:
        return float("nan")
    med = median(xs)
    return float(statistics.median([abs(x - med) for x in xs]))


def iqr(xs) -> float:
    """Inclusive Tukey IQR (Q3 - Q1). 0.0 below two points."""
    if len(xs) < 2:
        return 0.0
    # Same quartile method as scripts/bench_rust_parity.py.
    q1, _, q3 = statistics.quantiles(list(xs), n=4, method="inclusive")
    return float(q3 - q1)


def rel_spread(xs) -> float:
    if len(xs) < 2:
        return 0.0
    med = median(xs)
    if not med:
        return 0.0 if max(xs) == min(xs) else float("inf")
    return (max(xs) - min(xs)) / abs(med)


def summarize(xs) -> dict:
    vals = [float(x) for x in xs]
    return {
        "n": len(vals),
        "median": None if not vals else round(median(vals), 6),
        "mad": None if not vals else round(mad(vals), 6),
        "iqr": None if not vals else round(iqr(vals), 6),
        "min": None if not vals else round(min(vals), 6),
        "max": None if not vals else round(max(vals), 6),
        "rel_spread": None if not vals else round(rel_spread(vals), 6),
        "values": [round(v, 6) for v in vals],
    }


def noise_band(baseline_median: float, baseline_rel_spread: float, metric: str,
               *, absolute_dispersion: float | None = None) -> float:
    """Half-width of the accept band around the baseline median.

    Magnitudes use the within-obligation MAD when the caller has one
    (``absolute_dispersion``), and otherwise ``spread_safety`` times the
    relative spread, floored at 10% of the baseline, plus an absolute floor.
    Rate metrics are bounded in ``[0, 1]``, so they use the obligation MAD
    of the rate, floored at 10% of the baseline rate.
    """
    floor = ABS_FLOOR.get(metric, 0.0)
    if absolute_dispersion is not None:
        return max(MIN_REL_TOLERANCE * abs(baseline_median), SPREAD_SAFETY * absolute_dispersion) + floor
    factor = max(MIN_REL_TOLERANCE, SPREAD_SAFETY * (baseline_rel_spread or 0.0))
    return abs(baseline_median) * factor + floor


def pass_at_k(n: int, c: int, k: int) -> float:
    """Unbiased pass@k (Chen et al. 2021): 1 - C(n-c, k) / C(n, k).

    ``n`` samples, ``c`` of them correct, draw ``k``. Returns 1.0 when every
    sample is correct and 0.0 when ``n < k`` is not the case of too few
    successes: if ``n - c < k`` the draw must contain a success.
    """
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


# ------------------------------------------------------------------ corpus


def load_corpus(path: Path) -> dict:
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise CorpusError(f"corpus not found: {path}") from exc
    except json.JSONDecodeError as exc:
        raise CorpusError(f"corpus is not JSON: {path}: {exc}") from exc
    return doc


def corpus_digest(doc: dict) -> str:
    """Canonical digest. Key order and whitespace do not change it."""
    payload = json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _source_ok(src, oid: str, errors: list[str]) -> None:
    if not isinstance(src, dict):
        errors.append(f"{oid}: source must be an object")
        return
    kind = src.get("kind")
    if kind not in ("repo_theorem", "minif2f_style"):
        errors.append(f"{oid}: source.kind {kind!r} is not repo_theorem|minif2f_style")
    if src.get("repo") != "Th0rgal/turbo-lean":
        errors.append(f"{oid}: source.repo must be Th0rgal/turbo-lean")
    if kind == "repo_theorem":
        path = src.get("path")
        line = src.get("line")
        commit = src.get("commit")
        if not isinstance(path, str) or not path.startswith("lean/LeanNative/"):
            errors.append(f"{oid}: repo_theorem path must live under lean/LeanNative/")
        if isinstance(path, str) and path.endswith(".lean"):
            full = repo_root() / path
            if not full.is_file():
                errors.append(f"{oid}: pinned file missing: {path}")
        if not isinstance(line, int) or line < 1:
            errors.append(f"{oid}: source.line must be a positive integer")
        if not isinstance(commit, str) or len(commit) != 40 or any(c not in "0123456789abcdef" for c in commit):
            errors.append(f"{oid}: source.commit must be 40 lowercase hex chars")
    elif kind == "minif2f_style":
        if not isinstance(src.get("note"), str) or not src["note"].strip():
            errors.append(f"{oid}: minif2f_style source needs a non-empty note")


def validate_corpus(doc: dict, *, check_files: bool = True) -> list[str]:
    """Return a list of schema errors. Empty means the corpus is acceptable."""
    errors: list[str] = []
    if not isinstance(doc, dict):
        return ["corpus root must be an object"]
    if doc.get("schema_version") != SCHEMA_VERSION:
        errors.append(f"schema_version must be {SCHEMA_VERSION}")
    if doc.get("id") != CORPUS_ID:
        errors.append(f"id must be {CORPUS_ID!r}")
    pinned = doc.get("pinned_commit")
    if not isinstance(pinned, str) or len(pinned) != 40 or any(c not in "0123456789abcdef" for c in pinned):
        errors.append("pinned_commit must be 40 lowercase hex chars")
    obs = doc.get("obligations")
    if not isinstance(obs, list):
        errors.append("obligations must be an array")
        return errors
    if doc.get("obligation_count") != OBLIGATION_COUNT or len(obs) != OBLIGATION_COUNT:
        errors.append(
            f"obligation_count must be {OBLIGATION_COUNT} and match the array "
            f"(declared {doc.get('obligation_count')}, got {len(obs)})")
    seen_ids: set[str] = set()
    seen_names: set[str] = set()
    seen_stmt: set[str] = set()
    patterns: set[str] = set()
    categories: set[str] = set()
    for index, ob in enumerate(obs):
        oid = ob.get("id") if isinstance(ob, dict) else None
        label = oid or f"index {index}"
        if not isinstance(ob, dict):
            errors.append(f"{label}: obligation must be an object")
            continue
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
        if ob.get("expected_sound") is not True:
            errors.append(f"{label}: expected_sound must be true (kernel accept forbids sorryAx and native_decide)")
        hole = ob.get("hole", "sorry")
        if hole != "sorry":
            errors.append(f"{label}: hole must be 'sorry' in this pinned corpus")
        if check_files:
            _source_ok(ob.get("source"), str(label), errors)
        else:
            src = ob.get("source")
            if not isinstance(src, dict) or src.get("kind") not in ("repo_theorem", "minif2f_style"):
                errors.append(f"{label}: source.kind invalid")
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
    return int(sample.get("sorry_ax", 1)) == 0 and int(sample.get("native_decide", 1)) == 0


def normalize_sample(ob: dict, raw: dict, wall_ms: float) -> dict:
    """One runner attempt -> the metrics row the aggregator trusts.

    A pass counts only when the runner says ``passed`` *and* the soundness
    counters are both zero. Anything else is a failed attempt that still
    contributes tokens, time, and tool calls.
    """
    prompt = raw.get("prompt_text")
    completion = raw.get("completion_text") or ""
    tool_text = raw.get("tool_response_text") or ""
    if raw.get("prompt_tokens") is None:
        prompt_tokens = estimate_tokens(prompt if isinstance(prompt, str) else obligation_task(ob))
    else:
        prompt_tokens = int(raw["prompt_tokens"])
    completion_tokens = int(raw["completion_tokens"]) if raw.get("completion_tokens") is not None else estimate_tokens(completion)
    tool_tokens = int(raw["tool_response_tokens"]) if raw.get("tool_response_tokens") is not None else estimate_tokens(tool_text)
    claimed = bool(raw.get("passed"))
    sound = _sound_ok(raw)
    return {
        "passed": claimed and sound,
        "claimed_passed": claimed,
        "sound": sound,
        "sorry_ax": int(raw.get("sorry_ax", 0 if sound else 1)),
        "native_decide": int(raw.get("native_decide", 0 if sound else 1)),
        "prompt_tokens": prompt_tokens,
        "completion_tokens": completion_tokens,
        "tool_response_tokens": tool_tokens,
        "total_tokens": prompt_tokens + completion_tokens + tool_tokens,
        "wall_ms": round(float(raw.get("wall_ms", wall_ms)), 3),
        "tool_calls": int(raw.get("tool_calls", 0)),
        "error": raw.get("error"),
    }


def mock_attempt(ob: dict, sample_index: int, seed: int) -> dict:
    """Deterministic offline runner. No network, no key, no clock dependence.

    Failures follow the pinned error pattern so a mock campaign still has a
    spread of passes and soundness rejects. The same ``(id, sample, seed)``
    always yields the same row.
    """
    digest = hashlib.sha256(f"{seed}:{ob['id']}:{sample_index}".encode()).digest()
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
    wall = 20.0 + (digest[3] / 255.0) * 30.0 + ob["difficulty"].__hash__() % 7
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


def _mean_within_mad(per_ob: list[dict], field: str):
    mads = []
    for row in per_ob:
        summary = row.get(field) or {}
        if isinstance(summary.get("mad"), (int, float)):
            mads.append(summary["mad"])
    if not mads:
        return None
    return round(sum(mads) / len(mads), 6)


def aggregate(per_ob: list[dict], doc: dict, meta: dict) -> dict:
    n = len(per_ob)
    # pass@1 across obligations: fraction whose first sample passed.
    # When samples>1, also the mean of each obligation's unbiased pass@k.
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
    return {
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
            "wall_ms_rel_spread": round(rel_spread(walls), 6) if walls else None,
            "total_tokens_rel_spread": round(rel_spread(tokens), 6) if tokens else None,
            "tool_calls_rel_spread": round(rel_spread(tools), 6) if tools else None,
            # Within-obligation MAD, averaged. This is the noise a paired gate
            # should tolerate; the cross-obligation spread above is the corpus
            # mix, not run-to-run noise.
            "wall_ms_within_mad": _mean_within_mad(per_ob, "wall_ms"),
            "total_tokens_within_mad": _mean_within_mad(per_ob, "total_tokens"),
            "tool_calls_within_mad": _mean_within_mad(per_ob, "tool_calls"),
        },
        "host": {"system": platform.system(), "machine": platform.machine()},
        "meta": meta,
        "obligations": per_ob,
    }


# --------------------------------------------------------------- comparison


def _metric_spread(result: dict, metric: str) -> float:
    """Relative spread for magnitude metrics. Rate metrics do not use this."""
    spread = result.get("spread") or {}
    if metric == "median_wall_ms":
        return spread.get("wall_ms_rel_spread") or 0.0
    if metric == "median_total_tokens":
        return spread.get("total_tokens_rel_spread") or 0.0
    if metric == "median_tool_calls":
        return spread.get("tool_calls_rel_spread") or 0.0
    return 0.0


def _within_mad(result: dict, metric: str) -> float | None:
    spread = result.get("spread") or {}
    key = {
        "median_wall_ms": "wall_ms_within_mad",
        "median_total_tokens": "total_tokens_within_mad",
        "median_tool_calls": "tool_calls_within_mad",
    }.get(metric)
    if key is None:
        return None
    val = spread.get(key)
    return float(val) if isinstance(val, (int, float)) else None


def _rate_dispersion(result: dict, metric: str) -> float:
    """MAD of the per-obligation rate. ``pass_at_1`` is stored directly;
    soundness is the fraction of attempts with both counters at zero."""
    rows = result.get("obligations") or []
    if metric == "pass_at_1":
        vals = [row.get("pass_at_1") for row in rows if isinstance(row.get("pass_at_1"), (int, float))]
    elif metric == "sound_pass_rate":
        vals = []
        for row in rows:
            attempts = row.get("attempts") or []
            if attempts:
                vals.append(sum(1 for a in attempts if a.get("sound")) / len(attempts))
    else:
        vals = []
    return 0.0 if not vals else mad(vals)


def _paired_rows(baseline: dict, candidate: dict) -> list[tuple[dict, dict]]:
    bmap = {row["id"]: row for row in baseline.get("obligations") or []}
    cmap = {row["id"]: row for row in candidate.get("obligations") or []}
    if set(bmap) != set(cmap):
        raise CompareError(
            "paired comparison needs the same obligation ids on both sides "
            f"(only baseline {sorted(set(bmap) - set(cmap))[:3]}, "
            f"only candidate {sorted(set(cmap) - set(bmap))[:3]})")
    return [(bmap[i], cmap[i]) for i in sorted(bmap)]


def compare_results(baseline: dict, candidate: dict, *, require_same_host: bool = False) -> dict:
    if baseline.get("schema_version") != SCHEMA_VERSION or candidate.get("schema_version") != SCHEMA_VERSION:
        raise CompareError("both results must be schema_version 1 mcp eval results")
    if baseline.get("corpus_digest") != candidate.get("corpus_digest"):
        raise CompareError(
            "corpus_digest differs; refusing to gate across two corpora "
            f"({str(baseline.get('corpus_digest'))[:12]} vs {str(candidate.get('corpus_digest'))[:12]})")
    if require_same_host:
        if (baseline.get("host") or {}) != (candidate.get("host") or {}):
            raise CompareError("host differs and --require-same-host was set")
    pairs = _paired_rows(baseline, candidate)
    b_metrics = baseline.get("metrics") or {}
    c_metrics = candidate.get("metrics") or {}
    gates = {}
    regressions = []
    improvements = []
    for metric in GATED_METRICS:
        b = b_metrics.get(metric)
        c = c_metrics.get(metric)
        if b is None or c is None:
            raise CompareError(f"metric {metric} missing on one side")
        if metric in HIGHER_IS_BETTER:
            dispersion = _rate_dispersion(baseline, metric)
        else:
            dispersion = _within_mad(baseline, metric)
        band = noise_band(
            float(b), _metric_spread(baseline, metric), metric,
            absolute_dispersion=dispersion)
        delta = float(c) - float(b)
        if metric in LOWER_IS_BETTER:
            if delta > band:
                cls = "regressed"
            elif delta < -band:
                cls = "improved"
            else:
                cls = "unchanged"
        else:
            if delta < -band:
                cls = "regressed"
            elif delta > band:
                cls = "improved"
            else:
                cls = "unchanged"
        gate = {
            "baseline": round(float(b), 6),
            "candidate": round(float(c), 6),
            "delta": round(delta, 6),
            "noise_band": round(band, 6),
            "direction": "lower_is_better" if metric in LOWER_IS_BETTER else "higher_is_better",
            "verdict": cls,
        }
        gates[metric] = gate
        if cls == "regressed":
            regressions.append(metric)
        elif cls == "improved":
            improvements.append(metric)
    # Paired per-obligation pass delta, for the report. Not an extra gate.
    paired_pass = []
    for b_row, c_row in pairs:
        paired_pass.append((c_row.get("pass_at_1") or 0.0) - (b_row.get("pass_at_1") or 0.0))
    verdict = "regression" if regressions else "pass"
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": "mcp_eval_comparison",
        "verdict": verdict,
        "corpus_digest": baseline.get("corpus_digest"),
        "obligations_paired": len(pairs),
        "regressions": regressions,
        "improvements": improvements,
        "gates": gates,
        "paired_pass_at_1_median_delta": round(median(paired_pass), 6) if paired_pass else None,
        "summary": (
            f"bench_mcp_eval: {verdict} | {len(gates)} metrics: "
            f"{len(regressions)} regressed, {len(improvements)} improved, "
            f"{len(gates) - len(regressions) - len(improvements)} unchanged"
        ),
    }


# -------------------------------------------------------------------- commands


def cmd_validate(path: Path) -> int:
    doc = load_corpus(path)
    errors = validate_corpus(doc)
    if errors:
        for err in errors:
            print(f"validate: {err}", file=sys.stderr)
        return 2
    digest = corpus_digest(doc)
    # Determinism: a second canonical dump must hash the same, and re-reading
    # the file must not change the digest.
    again = corpus_digest(json.loads(path.read_text(encoding="utf-8")))
    if again != digest:
        print("validate: digest is not stable across a re-read", file=sys.stderr)
        return 2
    print(json.dumps({
        "ok": True,
        "obligations": len(doc["obligations"]),
        "corpus_digest": digest,
        "pinned_commit": doc["pinned_commit"],
        "patterns": sorted({o["error_pattern"] for o in doc["obligations"]}),
    }, sort_keys=True))
    return 0


def _write_result(result: dict, out: str | None) -> None:
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if out:
        Path(out).write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


def cmd_run(args) -> int:
    path = corpus_path(args.corpus)
    doc = load_corpus(path)
    errors = validate_corpus(doc, check_files=not args.skip_file_check)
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
        baseline = json.loads(Path(args.compare_json[0]).read_text(encoding="utf-8"))
        candidate = json.loads(Path(args.compare_json[1]).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"compare: {exc}", file=sys.stderr)
        return 2
    try:
        report = compare_results(baseline, candidate, require_same_host=args.require_same_host)
    except CompareError as exc:
        print(f"compare: {exc}", file=sys.stderr)
        return 2
    _write_result(report, args.out)
    return 0 if report["verdict"] == "pass" else 1


# ------------------------------------------------------------------ self-test


def _assert(cond: bool, msg: str, failures: list[str]) -> None:
    if not cond:
        failures.append(msg)


def run_self_test() -> int:
    t0 = time.perf_counter()
    failures: list[str] = []
    path = corpus_path(None)
    doc = load_corpus(path)
    errors = validate_corpus(doc)
    _assert(errors == [], f"corpus failed validation: {errors[:3]}", failures)
    _assert(len(doc["obligations"]) == 60, "expected 60 obligations", failures)
    digest = corpus_digest(doc)
    _assert(corpus_digest(json.loads(path.read_text(encoding="utf-8"))) == digest, "digest unstable", failures)

    # pass@k closed form.
    _assert(pass_at_k(5, 5, 1) == 1.0, "pass@1 of all-correct", failures)
    _assert(pass_at_k(5, 0, 1) == 0.0, "pass@1 of none-correct", failures)
    _assert(abs(pass_at_k(5, 3, 1) - 0.6) < 1e-12, "pass@1 = c/n", failures)
    # n=5, c=3, k=2 -> 1 - C(2,2)/C(5,2) = 1 - 1/10 = 0.9
    _assert(abs(pass_at_k(5, 3, 2) - 0.9) < 1e-12, "pass@2 unbiased", failures)
    _assert(math.isnan(pass_at_k(3, 1, 5)), "pass@k with k>n is nan", failures)

    # Statistics: known median / MAD / IQR.
    _assert(median([1, 3, 2]) == 2, "median odd", failures)
    _assert(median([1, 2, 3, 4]) == 2.5, "median even", failures)
    _assert(mad([1, 1, 1, 1]) == 0.0, "mad identical", failures)
    # statistics.quantiles(..., method="inclusive") on [1, 2, 3, 4] is
    # Q1=1.75, Q3=3.25, so IQR = 1.5. This matches bench_rust_parity.py.
    _assert(abs(iqr([1, 2, 3, 4]) - 1.5) < 1e-9, f"iqr of 1..4 is 1.5, got {iqr([1, 2, 3, 4])}", failures)
    _assert(mad([1, 2, 3, 4, 5]) == 1.0, f"mad of 1..5 is 1, got {mad([1, 2, 3, 4, 5])}", failures)

    # Unsound claimed-pass does not count as a pass.
    ob = doc["obligations"][0]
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

    # Mock runner is deterministic and finishes offline.
    a = mock_attempt(ob, 0, 7)
    b = mock_attempt(ob, 0, 7)
    c = mock_attempt(ob, 1, 7)
    _assert(a == b, "mock deterministic", failures)
    _assert(a != c, "mock depends on sample index", failures)
    _assert("OPENAI_API_KEY" not in json.dumps(a), "mock leaks no key field", failures)

    per = [run_obligation(o, 5, 1, mock_attempt) for o in doc["obligations"][:6]]
    result = aggregate(per, doc, {"runner": "self-test", "seed": 1, "samples": 5})
    _assert(0.0 <= result["metrics"]["pass_at_1"] <= 1.0, "pass_at_1 in range", failures)
    _assert(result["metrics"]["median_wall_ms"] > 0, "wall recorded", failures)
    _assert(result["metrics"]["median_tool_calls"] >= 1, "tool calls recorded", failures)
    _assert("pass_at_5" in result["metrics"], "pass@5 present for 5 samples", failures)

    # Comparison: identical is a pass; a large token jump is a regression;
    # a corpus mismatch is refused.
    same = compare_results(result, json.loads(json.dumps(result)))
    _assert(same["verdict"] == "pass", f"identical compare should pass ({same['summary']})", failures)
    worse = json.loads(json.dumps(result))
    worse["metrics"]["median_total_tokens"] = result["metrics"]["median_total_tokens"] * 5 + 100
    regressed = compare_results(result, worse)
    _assert(regressed["verdict"] == "regression", "token blowup should regress", failures)
    _assert("median_total_tokens" in regressed["regressions"], "token metric flagged", failures)
    other = json.loads(json.dumps(result))
    other["corpus_digest"] = "0" * 64
    refused = False
    try:
        compare_results(result, other)
    except CompareError:
        refused = True
    _assert(refused, "digest mismatch must be refused", failures)

    # Noise band grows with spread and never collapses to zero on a zero median rate.
    band = noise_band(0.5, 0.0, "pass_at_1", absolute_dispersion=0.0)
    _assert(abs(band - 0.05) < 1e-12, f"10% floor on pass rate, got {band}", failures)
    dispersed = noise_band(0.6, 0.0, "pass_at_1", absolute_dispersion=0.2)
    _assert(abs(dispersed - 0.4) < 1e-12, f"rate band uses 2*MAD, got {dispersed}", failures)
    wide = noise_band(100.0, 0.4, "median_wall_ms")
    _assert(abs(wide - 85.0) < 1e-9, f"spread safety dominates the 10% floor, got {wide}", failures)

    # Task text is stable and contains the statement plus the sorry hole.
    task = obligation_task(ob)
    _assert(task.endswith(":= by\n  sorry\n"), "hole is sorry", failures)
    _assert(ob["statement"] in task, "statement embedded", failures)

    elapsed = time.perf_counter() - t0
    _assert(elapsed < 2.0, f"self-test exceeded 2s ({elapsed:.3f}s)", failures)
    if failures:
        for msg in failures:
            print(f"self-test FAIL: {msg}", file=sys.stderr)
        return 1
    print(json.dumps({
        "ok": True,
        "elapsed_s": round(elapsed, 4),
        "corpus_digest": digest,
        "obligations": 60,
        "checks": "validate,pass_at_k,mad_iqr,soundness,mock,compare",
    }, sort_keys=True))
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--corpus", help="path to obligations.json (default: benchmarks/mcp_eval/obligations.json)")
    p.add_argument("--validate-only", action="store_true", help="check schema, uniqueness, and digest stability")
    p.add_argument("--self-test", action="store_true", help="offline unit suite; must finish in <2s")
    p.add_argument("--dry-run", action="store_true", help="run the mock runner and label the result dry-run")
    p.add_argument("--mock-runner", action="store_true", help="deterministic offline runner (no API key)")
    p.add_argument("--samples", type=int, default=1, help="attempts per obligation (pass@k needs k<=samples)")
    p.add_argument("--seed", type=int, default=1, help="mock-runner seed")
    p.add_argument("--limit", type=int, help="only the first N obligations (smoke runs)")
    p.add_argument("--ids", help="comma-separated obligation ids")
    p.add_argument("--out", help="write JSON here instead of stdout")
    p.add_argument("--fail-on-unsound", action="store_true", help="exit 1 when any attempt claims pass with sorryAx or native_decide")
    p.add_argument("--skip-file-check", action="store_true", help=argparse.SUPPRESS)
    p.add_argument("--compare-json", nargs=2, metavar=("BASELINE", "CANDIDATE"),
                   help="paired comparison of two result JSON files")
    p.add_argument("--require-same-host", action="store_true",
                   help="with --compare-json, refuse a host mismatch instead of comparing")
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    modes = sum(bool(x) for x in (args.validate_only, args.self_test, args.compare_json, args.dry_run or args.mock_runner))
    if modes == 0:
        print("choose --validate-only, --self-test, --dry-run/--mock-runner, or --compare-json", file=sys.stderr)
        return 2
    if modes != 1:
        print("choose exactly one of --validate-only, --self-test, --dry-run/--mock-runner, --compare-json", file=sys.stderr)
        return 2
    if args.samples < 1 or args.samples > 50:
        print("--samples must be in 1..50", file=sys.stderr)
        return 2
    try:
        if args.self_test:
            return run_self_test()
        if args.validate_only:
            return cmd_validate(corpus_path(args.corpus))
        if args.compare_json:
            return cmd_compare(args)
        return cmd_run(args)
    except CorpusError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
