#!/usr/bin/env python3
"""M1 pinned benchmark of the `turbo-lean check` loop (roadmap/HORIZONS.md line 142).

Measures the five pinned `Batteries` declarations and the pinned `PFR`
declaration (expected `blocked` today) across three loop regimes, writes a
results JSON, and — when a baseline is available on the same host — gates the
medians against it. Every performance change in this project must show before
and after numbers from this script; a change that does not move them is
reverted.

Typical before/after on one machine (the only comparison this script trusts),
with the environment it requires (TURBO_LEAN_GIT must be git >= 2.46) and the
checkout arguments it needs:

    export TURBO_LEAN_GIT=/path/to/git-2.46+ TURBO_LEAN_ALLOWED_CSIMP='*' \
        TURBO_LEAN_ALLOWED_UNSAFE='*' TURBO_LEAN_ALLOWED_IMPLEMENTED_BY='*'
    git checkout main && python3 scripts/bench_check_loop.py \
        --turbo-lean-bin target/release/turbo-lean \
        --batteries-dir /path/to/batteries --pfr-dir /path/to/pfr \
        --out /tmp/m1_main.json
    git checkout <branch> && python3 scripts/bench_check_loop.py \
        --turbo-lean-bin target/release/turbo-lean \
        --batteries-dir /path/to/batteries --pfr-dir /path/to/pfr \
        --baseline /tmp/m1_main.json --strict-comparison --out /tmp/m1_branch.json

`--strict-comparison` means "a comparison really happened": without it a
skipped comparison exits 0 while saying so; with it the after-run fails unless
the two runs were actually compared.

M1b noise narrowing works offline on recorded JSONs (no toolchain needed):

    python3 scripts/bench_check_loop.py --noise-report /tmp/m1_main.json
    python3 scripts/bench_check_loop.py --compare-json /tmp/m1_main.json \\
        /tmp/m1_branch.json [--noise-floor-pct 1.0] [--noise-mad-k 2.0] [--out cmp.json]

Each cell reports median, MAD, IQR and `noise_band_pct`; `--compare-json`
calls a delta significant only when |delta| / baseline median exceeds
max(1.0%, 2 * MAD/median of either side), with >= 3 runs on both sides.
Exit codes follow the table below (`insufficient_samples` exits 1).

Exit codes:
    0  measurements healthy; comparison passed, or was explicitly skipped and
       flagged (`comparison_skipped_*`), or was not requested (`not_compared`).
       The script never reports a pass for a comparison it skipped.
    1  regression, unhealthy measurement, or (with --strict-comparison) a
       skipped or absent comparison.
    2  usage error.
    3  stale expectation: a workload expected `blocked` (PFR) passed.
    4  environment/setup failure (missing env, wrong revs, wrong git, missing
       or malformed baseline, ...).

Required environment (validated, fail-closed; all recorded in the output):
    TURBO_LEAN_GIT                     git >= 2.46 binary (system git is refused)
    TURBO_LEAN_ALLOWED_CSIMP=*         imported @[csimp] allowed until P9 lands
    TURBO_LEAN_ALLOWED_UNSAFE=*        imported unsafe defs allowed until P9
    TURBO_LEAN_ALLOWED_IMPLEMENTED_BY=*  imported implemented_by allowed until P9

Python standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import platform
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

SCHEMA_VERSION = 1
NOISE_FLOOR_MS = 25.0
# Between-run floor for the gate: two runs of one binary on one node drift by
# up to ~13% on cold workloads (import_refresh is page-cache sensitive), while
# warm daemon medians stayed within ~2% across runs. The cold floor is 20%.
MIN_REL_TOLERANCE = {"cold_no_daemon": 0.20, "warm_cache_hit_daemon": 0.10,
                     "warm_edited_proof_daemon": 0.10}
SPREAD_SAFETY = 2.0
COVERAGE_GATE = 0.90
BUSY_LOAD_THRESHOLD = 1.0  # one 100%-CPU tenant already poisons warm medians
DEFAULT_TRIALS = 5
DEFAULT_WARMUP = 1
CHECK_TIMEOUT_S = 900

PINNED_REVS = {
    "batteries": "66e469188fe07963e5cf666c7d4433f45b8131c5",  # tag v4.35.0
    "pfr": "ebe2d96230b1abb190f74592aace441a0f10fe09",        # tag v4.35.0
}

MODES = ("cold_no_daemon", "warm_cache_hit_daemon", "warm_edited_proof_daemon")

# `expected_status` mirrors what `main` does today. When P1 lands and PFR
# passes, this table must be flipped to `active` (the script then exits 3 on
# the old expectation, so the flip is impossible to miss).
WORKLOADS = [
    {"id": "batteries_list_lemmas_top", "repo": "batteries", "expected_status": "active",
     "file": "Batteries/Data/List/Lemmas.lean", "decl": "List.dropLast_eq_eraseIdx", "line": 46},
    {"id": "batteries_string_lemmas_top", "repo": "batteries", "expected_status": "active",
     "file": "Batteries/Data/String/Lemmas.lean", "decl": "String.lt_antisymm", "line": 33},
    {"id": "batteries_rbtree_lemmas_top", "repo": "batteries", "expected_status": "active",
     "file": "Batteries/Recycling/RBTree/Lemmas.lean", "decl": "RBTree.RBNode.min?_reverse",
     "line": 27},
    {"id": "batteries_rbtree_lemmas_mid", "repo": "batteries", "expected_status": "active",
     "file": "Batteries/Recycling/RBTree/Lemmas.lean", "decl": "RBTree.RBNode.Path.ordered_iff",
     "line": 626},
    {"id": "batteries_unionfind_top", "repo": "batteries", "expected_status": "active",
     "file": "Batteries/Data/UnionFind/Basic.lean", "decl": "Batteries.UnionFind.parentD_eq",
     "line": 33},
    {"id": "pfr_more_ruzsa_dist", "repo": "pfr", "expected_status": "blocked",
     "file": "PFR/MoreRuzsaDist.lean", "decl": "rdist_of_neg_le", "line": 55,
     "extra_args": ["--no-auto-worktree-link"],
     "expected_error_classes": ["stale_import_refresh_fail_closed",
                                "declaration_identity_unknown_module_prefix"],
     "note": "Never run without --no-auto-worktree-link: the default purges "
             "prebuilt Mathlib .olean files from the checkout."},
]

REQUIRED_ENV = {
    "TURBO_LEAN_ALLOWED_CSIMP": "*",
    "TURBO_LEAN_ALLOWED_UNSAFE": "*",
    "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY": "*",
}
RECORDED_ENV_VARS = [
    "TURBO_LEAN_GIT", "TURBO_LEAN_ALLOWED_CSIMP", "TURBO_LEAN_ALLOWED_UNSAFE",
    "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY", "TURBO_LEAN_HOME", "TURBO_LEAN_STAGING_DIR",
    "TURBO_LEAN_NO_DAEMON", "TURBO_LEAN_NO_REMOTE_TELEMETRY", "TURBO_LEAN_TELEMETRY",
    "TURBO_LEAN_DAEMON_IDLE_SECS",
]

VERDICT_EXIT = {
    "pass": 0, "not_compared": 0,
    "comparison_skipped_host_mismatch": 0, "comparison_skipped_settings_mismatch": 0,
    "comparison_refused_workload_rev_mismatch": 4,
    "comparison_refused_toolchain_mismatch": 4,
    "blocked_workload_unexpected_failure": 4,
    "regression": 1, "measurement_failed": 1, "stale_expectation": 3,
    "insufficient_samples": 1,  # M1b --compare-json: a cell had < 3 runs
}


class BenchEnvError(Exception):
    """Environment or setup failure -> exit 4."""


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


# ---------------------------------------------------------------- statistics

def median(xs):
    return statistics.median(xs) if xs else float("nan")


def rel_spread(xs) -> float:
    """(max - min) / median over measured runs; 0.0 for a single run."""
    if len(xs) < 2:
        return 0.0
    med = median(xs)
    if not med:
        return float("inf")
    return (max(xs) - min(xs)) / med


def tolerance_ms(baseline_median: float, baseline_rel_spread: float, mode: str) -> float:
    """Per-workload gate taken from the baseline's measured spread.

    A fixed 1.15x gate flags noise on workloads whose observed run-to-run
    spread reaches 20-40%, so the tolerance grows with the measured spread
    (SPREAD_SAFETY times) around a per-mode floor, plus NOISE_FLOOR_MS.
    """
    factor = 1.0 + max(MIN_REL_TOLERANCE.get(mode, 0.20),
                       SPREAD_SAFETY * baseline_rel_spread)
    return baseline_median * factor + NOISE_FLOOR_MS


# M1b robust noise statistics. Median/MAD/IQR resist the single outlier that
# inflates (max - min); the paired verdict calls a delta significant only when
# |delta| / baseline median exceeds max(NOISE_MIN_FLOOR_REL, NOISE_MAD_K *
# max(rel MAD of either side)). Fewer than NOISE_MIN_SAMPLES runs on a side is
# no measurement of noise at all, so such a cell is never called significant.
# MAD is *within-run* noise: between runs a cold cell has drifted ~13% (see
# MIN_REL_TOLERANCE), so this verdict is reported next to, never instead of,
# the M1 gate in compare_run, which stays authoritative for exit codes.
NOISE_MIN_FLOOR_REL = 0.01
NOISE_MAD_K = 2.0
NOISE_MIN_SAMPLES = 3
# Per-cell verdict -> the list it is collected in on a `noise_comparison`.
NOISE_CELL_LISTS = {"significant_regression": "significant_regressions",
                    "significant_improvement": "significant_improvements",
                    "within_noise": "within_noise",
                    "insufficient_samples": "insufficient_samples"}


def sample_errors(xs):
    """Why `xs` is not a list of positive finite timings ([] when it is)."""
    if not isinstance(xs, list):
        return [f"runs_ms must be a list, got {type(xs).__name__}"]
    return [f"runs_ms[{i}]={x!r} is not a positive finite number"
            for i, x in enumerate(xs)
            if not isinstance(x, (int, float)) or isinstance(x, bool)
            or not math.isfinite(x) or x <= 0]


def mad(xs) -> float:
    """Median absolute deviation (unscaled); nan for no samples."""
    if not xs:
        return float("nan")
    med = median(xs)
    return median([abs(x - med) for x in xs])


def quartiles(xs):
    """(Q1, Q3) by linear interpolation between order statistics (the
    `inclusive` method: exact data points for n = 5, 9, ...)."""
    if not xs:
        return float("nan"), float("nan")
    if len(xs) == 1:
        return float(xs[0]), float(xs[0])
    q1, _q2, q3 = statistics.quantiles(xs, n=4, method="inclusive")
    return q1, q3


def iqr(xs) -> float:
    q1, q3 = quartiles(xs)
    return q3 - q1


def noise_floor_rel(rel_mads, min_floor=NOISE_MIN_FLOOR_REL, k=NOISE_MAD_K) -> float:
    return max([min_floor] + [k * r for r in rel_mads])


def noise_stats(xs, min_floor=NOISE_MIN_FLOOR_REL, k=NOISE_MAD_K):
    """Robust summary of one cell's runs; `noise_band_pct` is the floor a
    delta against this cell must exceed to be called significant."""
    xs = list(xs)
    if not xs:
        return {"n": 0, "median_ms": None, "mad_ms": None, "q1_ms": None, "q3_ms": None,
                "iqr_ms": None, "rel_mad": None, "rel_iqr": None, "noise_band_pct": None}
    med, m = median(xs), mad(xs)
    q1, q3 = quartiles(xs)
    out = {"n": len(xs), "median_ms": round(med, 2), "mad_ms": round(m, 2),
           "q1_ms": round(q1, 2), "q3_ms": round(q3, 2), "iqr_ms": round(q3 - q1, 2),
           "rel_mad": None, "rel_iqr": None, "noise_band_pct": None}
    if med > 0:  # relative stats are undefined for a non-positive median
        rel_m, rel_i = m / med, (q3 - q1) / med
        out.update(rel_mad=round(rel_m, 5), rel_iqr=round(rel_i, 5),
                   noise_band_pct=round(100.0 * noise_floor_rel([rel_m], min_floor, k), 3))
    return out


def noise_cell(base_runs, new_runs, min_floor=NOISE_MIN_FLOOR_REL, k=NOISE_MAD_K):
    """Paired before/after verdict for one cell from both sides' raw runs."""
    base_runs, new_runs = list(base_runs), list(new_runs)  # generators: consume once
    b, r = noise_stats(base_runs, min_floor, k), noise_stats(new_runs, min_floor, k)
    cell = {"baseline": b, "candidate": r}
    reason = ("too_few_samples" if min(b["n"], r["n"]) < NOISE_MIN_SAMPLES else
              "non_positive_median" if b["noise_band_pct"] is None
              or r["noise_band_pct"] is None else None)
    if reason:
        # No relative noise floor can be measured: never certifiable.
        cell.update(verdict="insufficient_samples", insufficient_reason=reason,
                    delta_pct=None, noise_floor_pct=None,
                    exceeds_noise_floor=None, iqr_overlap=None)
        return cell
    b_med, r_med = median(base_runs), median(new_runs)
    delta_rel = (r_med - b_med) / b_med
    floor = noise_floor_rel([mad(base_runs) / b_med, mad(new_runs) / r_med], min_floor, k)
    exceeds = abs(delta_rel) > floor
    cell.update(
        verdict=("within_noise" if not exceeds else
                 "significant_regression" if delta_rel > 0 else "significant_improvement"),
        delta_ms=round(r_med - b_med, 2), delta_pct=round(100.0 * delta_rel, 3),
        noise_floor_pct=round(100.0 * floor, 3), exceeds_noise_floor=exceeds,
        iqr_overlap=not (r["q1_ms"] > b["q3_ms"] or r["q3_ms"] < b["q1_ms"]))
    return cell


# ------------------------------------------------------------ result shapes

def make_baseline(turbo_lean_commit, host, trials, settings, workloads, **extra):
    base = {
        "schema_version": SCHEMA_VERSION,
        "kind": "baseline",
        "created_utc": utc_now_iso(),
        "turbo_lean_commit": turbo_lean_commit,
        "host": host,
        "trials": trials,
        "settings": settings,
        "workloads": workloads,
    }
    base.update(extra)
    return base


def empty_workload_result(w):
    return {
        "repo": w["repo"], "file": w["file"], "decl": w["decl"],
        "expected_status": w["expected_status"], "status": "pending", "modes": {},
    }


def empty_run_result(workloads, trials):
    return {
        "schema_version": SCHEMA_VERSION, "kind": "results", "created_utc": utc_now_iso(),
        "turbo_lean_commit": None, "toolchain": None, "host": {}, "trials": trials,
        "settings": {},
        "workloads": {w["id"]: empty_workload_result(w) for w in workloads},
    }


def mode_result(runs_ms, coverage_ratios, statuses, extra=None, phase_dicts=None,
                psi_lists=None, failed_trials=0, tool_coverage=None):
    xs = list(runs_ms)
    out = {
        "runs_ms": [round(x, 1) for x in xs],
        "trials": len(xs),
        "failed_trials": failed_trials,
        "median_ms": round(median(xs), 1) if xs else None,
        "spread_ms": round(max(xs) - min(xs), 1) if len(xs) > 1 else 0.0,
        "rel_spread": round(rel_spread(xs), 4) if len(xs) > 1 else 0.0,
        "coverage_ratio_min": round(min(tool_coverage), 4) if tool_coverage else None,
        "coverage_ratio_external_min": round(min(coverage_ratios), 4) if coverage_ratios else None,
        "statuses_observed": sorted(set(statuses)),
    }
    ns = noise_stats(xs)  # M1b: additive robust fields, never gate inputs
    for key in ("mad_ms", "iqr_ms", "rel_mad", "noise_band_pct"):
        out[key] = ns[key]
    if phase_dicts:
        names = sorted({k for pd in phase_dicts for k in pd})
        out["phases_ms_median"] = {
            name: round(median([pd[name] for pd in phase_dicts if name in pd]), 1)
            for name in names
            if any(name in pd for pd in phase_dicts)
        }
    if psi_lists:
        flat_keys = ("cpu.some", "cpu.full", "memory.some", "memory.full",
                     "io.some", "io.full", "load1")

        def flatten(p):
            out = {}
            for k in flat_keys:
                if k == "load1":
                    v = p.get("load1")
                else:
                    res_name, field = k.split(".")
                    v = (p.get(res_name) or {}).get(field)
                out[k] = round(v, 2) if isinstance(v, (int, float)) else None
            return out
        trials = [flatten(p) for trial in psi_lists for p in trial]
        out["psi_trials"] = trials  # per-trial load samples, kept honestly
        maxima = {}
        for k in flat_keys:
            vals = [t[k] for t in trials if isinstance(t[k], (int, float))]
            maxima[k] = round(max(vals), 2) if vals else None
        out["psi_max"] = maxima
        out["psi_contended"] = bool(any(
            isinstance(maxima.get(k), (int, float)) and maxima[k] > 10.0
            for k in ("memory.some", "memory.full", "io.some", "io.full")))
    if extra:
        out.update(extra)
    return out


def active_workload_result(wid, modes):
    return {"id": wid, "status": "ok", "modes": modes}


def blocked_workload_result(exit_code, error_class, median_ms):
    return {
        "status": "blocked_as_expected" if exit_code != 0 else "unexpectedly_passing",
        "expected_status": "blocked",
        "exit_code": exit_code,
        "error_class": error_class,
        "modes": {"cold_no_daemon": {"trials": 1, "median_ms": median_ms,
                                     "runs_ms": [median_ms], "rel_spread": 0.0}},
    }


def validate_baseline(base):
    errs = []
    if not isinstance(base, dict):
        return ["baseline is not a JSON object"]
    for key in ("schema_version", "kind", "created_utc", "turbo_lean_commit",
                "turbo_lean_binary", "workload_revs", "toolchain",
                "host", "trials", "settings", "workloads"):
        if key not in base:
            errs.append(f"missing required key: {key}")
    if "kind" in base and base["kind"] not in ("baseline", "results"):
        errs.append(f"unexpected kind: {base['kind']}")
    if "turbo_lean_dirty" not in base:
        errs.append("baseline_missing_turbo_lean_dirty: turbo_lean_dirty missing "
                    "(provenance requires the marker, exactly boolean false)")
    else:
        dirty_val = base["turbo_lean_dirty"]
        if not isinstance(dirty_val, bool):
            errs.append(f"baseline_invalid_turbo_lean_dirty: turbo_lean_dirty must be exactly "
                        f"boolean false, got {dirty_val!r}")
        elif dirty_val is not False:
            errs.append("baseline_dirty_tree: turbo_lean_dirty is true")
    commit = base.get("turbo_lean_commit")
    if not isinstance(commit, str) or not commit or commit == "not_a_git_checkout":
        errs.append("baseline_missing_turbo_lean_commit: turbo_lean_commit missing, null, or not a git commit")
    binary = base.get("turbo_lean_binary")
    sha = binary.get("sha256") if isinstance(binary, dict) else None
    if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{64}", sha):
        errs.append("baseline_missing_binary_hash: turbo_lean_binary.sha256 missing or invalid")
    revs = base.get("workload_revs")
    if not isinstance(revs, dict) or any(
            not isinstance(revs.get(repo), str) or not revs.get(repo) for repo in PINNED_REVS):
        errs.append("baseline_missing_workload_revs: workload_revs missing or incomplete")
    tc = base.get("toolchain")
    if (not isinstance(tc, dict)
            or not isinstance(tc.get("lean_toolchain"), str) or not tc.get("lean_toolchain").strip()
            or not isinstance(tc.get("lean_version"), str) or not tc.get("lean_version").strip()):
        errs.append("baseline_missing_toolchain: toolchain (lean_toolchain + lean_version) missing or null")
    host = base.get("host") or {}
    for key in ("hostname", "cpu_model", "nproc"):
        if key not in host:
            errs.append(f"host missing {key}")
    settings = base.get("settings") or {}
    for var in ("TURBO_LEAN_GIT", "TURBO_LEAN_ALLOWED_CSIMP",
                "TURBO_LEAN_ALLOWED_UNSAFE", "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY"):
        if not settings.get(var):
            errs.append(f"settings missing {var}: the numbers are only valid with it recorded")
    wl = base.get("workloads") or {}
    for w in WORKLOADS:
        wid = w["id"]
        if wid not in wl:
            errs.append(f"workload missing: {wid}")
            continue
        entry = wl[wid]
        modes = entry.get("modes") or {}
        if entry.get("expected_status") == "blocked":
            continue
        for mode in MODES:
            m = modes.get(mode)
            trials = m.get("trials") if isinstance(m, dict) else None
            if not isinstance(m, dict) or not trials or int(trials) <= 0 \
                    or m.get("median_ms") is None:
                errs.append(f"{wid}/{mode} has no measured trials")
                continue
            med = m["median_ms"]
            if not isinstance(med, (int, float)) or isinstance(med, bool) \
                    or math.isnan(med) or math.isinf(med) or med <= 0:
                errs.append(f"{wid}/{mode} median_ms must be a positive finite "
                            f"number, got {med!r}")
    return errs


# --------------------------------------------------------------- comparison

def host_matches(base, res) -> bool:
    bh, rh = base.get("host") or {}, res.get("host") or {}
    if bh.get("hostname") != rh.get("hostname"):
        return False
    lb, lr = bh.get("machine_label"), rh.get("machine_label")
    if lb and lr and lb != lr:
        return False
    return True


def settings_match(base, res) -> bool:
    """Every recorded TURBO_LEAN_* setting must agree, not just four keys."""
    key = lambda s: {v: s.get(v) for v in RECORDED_ENV_VARS}
    return key(base.get("settings") or {}) == key(res.get("settings") or {})


def workload_revs_match(base, res) -> bool:
    br, rr = base.get("workload_revs") or {}, res.get("workload_revs") or {}
    return bool(br) and bool(rr) and all(
        br.get(repo) and br.get(repo) == rr.get(repo) for repo in PINNED_REVS)


def toolchain_key(entry):
    tc = entry.get("toolchain") if isinstance(entry, dict) else None
    if not isinstance(tc, dict):
        return None
    return {"lean_toolchain": tc.get("lean_toolchain"),
            "lean_version": tc.get("lean_version")}


def toolchain_matches(base, res) -> bool:
    bt, rt = toolchain_key(base), toolchain_key(res)
    return (bt is not None and rt is not None
            and bool(bt["lean_toolchain"]) and bool(bt["lean_version"])
            and bt == rt)


def trial_failed(r) -> bool:
    """A trial whose command exited non-zero, reported no status or a failed
    one is a failed measurement, even if a time was parsed."""
    if r.get("exit_code") != 0:
        return True
    j = r.get("json")
    if not isinstance(j, dict):
        return True
    status = j.get("status")
    if not status or status in ("failed", "error"):
        return True
    return False


def phase_deltas(base_phases, new_phases):
    """Per-phase baseline -> new medians of one cell, for the phases both sides measured.

    `phases_ms_median` holds the median of each phase of the check's
    `phase_timings.phases_ms`. Only that median is recorded per phase, so a phase
    has no measured band and no verdict word: like the M1b noise verdict this is
    reported next to the mode gate, which decides. A phase on one side only, or
    without a finite non-negative median on both, has nothing to compare.
    """
    if not isinstance(base_phases, dict) or not isinstance(new_phases, dict):
        return {}

    def usable(x):
        return (isinstance(x, (int, float)) and not isinstance(x, bool)
                and math.isfinite(x) and x >= 0)

    out = {}
    for name in sorted(base_phases, key=str):
        b, n = base_phases[name], new_phases.get(name)
        if usable(b) and usable(n):
            out[name] = {"baseline_median_ms": b, "new_median_ms": n,
                         "delta_ms": round(n - b, 1),
                         "delta_pct": round(100.0 * (n - b) / b, 2) if b else None}
    return out


def compare_run(baseline, res):
    """Gate `res` against `baseline`. Never passes a comparison it skipped."""
    verdict = {
        "verdict": None, "regressions": [], "improvements": [], "measured_nothing": [],
        "comparison_errors": [], "unexpected_successes": [],
        "unexpected_blocked_failures": [], "pfr_status": None,
        "skipped_reason": None, "same_binary": None,
        "baseline_commit": baseline.get("turbo_lean_commit") if baseline else None,
        "run_commit": res.get("turbo_lean_commit"),
        "baseline_binary_sha256": ((baseline.get("turbo_lean_binary") or {}).get("sha256")
                                   if baseline else None),
        "run_binary_sha256": (res.get("turbo_lean_binary") or {}).get("sha256"),
        "gates": {},
    }
    for wid in baseline["workloads"] if baseline else {}:
        if wid not in res["workloads"]:
            verdict["comparison_errors"].append(
                f"workload {wid} is in the baseline but not in this run's results")
    for wid in res["workloads"]:
        if baseline and wid not in baseline["workloads"]:
            verdict["comparison_errors"].append(
                f"workload {wid} is in this run's results but not in the baseline")
    bad_blocked = sorted(
        wid for wid, w in res["workloads"].items()
        if w.get("expected_status") == "blocked"
        and w.get("status") == "blocked_unexpected_failure")
    if bad_blocked and not verdict["comparison_errors"]:
        verdict["unexpected_blocked_failures"] = [
            {"workload": wid,
             "probe_error_classes": res["workloads"][wid].get("probe_error_classes"),
             "expected_error_classes": res["workloads"][wid].get("expected_error_classes")}
            for wid in bad_blocked
        ]
        verdict["pfr_status"] = res["workloads"].get("pfr_more_ruzsa_dist", {}).get("status")
        verdict["verdict"] = "blocked_workload_unexpected_failure"
        verdict["skipped_reason"] = (
            f"blocked workload failed with unexpected error class: "
            f"{verdict['unexpected_blocked_failures']}")
        return verdict
    healthy = all(
        (w.get("status") == "ok" if w.get("expected_status") != "blocked"
         else w.get("status") in ("blocked_as_expected", "unexpectedly_passing"))
        for w in res["workloads"].values()
    ) and not verdict["comparison_errors"]
    if not healthy:
        verdict["verdict"] = "measurement_failed"
        return verdict
    verdict["pfr_status"] = res["workloads"]["pfr_more_ruzsa_dist"]["status"]
    # An unexpected success of a blocked workload is a stale expectation no
    # matter whether a comparison happens: it must exit 3 even without a
    # baseline, and even when the comparison would be skipped.
    unexpected = sorted(
        wid for wid, w in res["workloads"].items()
        if w.get("expected_status") == "blocked" and w.get("status") == "unexpectedly_passing")
    if unexpected:
        verdict["unexpected_successes"] = unexpected
        verdict["verdict"] = "stale_expectation"
        return verdict
    if baseline is None:
        verdict["verdict"] = "not_compared"
        verdict["skipped_reason"] = "no baseline given or found"
        return verdict
    b_sha = verdict["baseline_binary_sha256"]
    r_sha = verdict["run_binary_sha256"]
    verdict["same_binary"] = bool(b_sha and r_sha and b_sha == r_sha)
    if not workload_revs_match(baseline, res):
        verdict["verdict"] = "comparison_refused_workload_rev_mismatch"
        verdict["skipped_reason"] = (
            f"baseline workload_revs={baseline.get('workload_revs')} != "
            f"run workload_revs={res.get('workload_revs')}; "
            "refusing comparison across different workload revisions")
        return verdict
    if not toolchain_matches(baseline, res):
        verdict["verdict"] = "comparison_refused_toolchain_mismatch"
        verdict["skipped_reason"] = (
            f"baseline toolchain={toolchain_key(baseline)} != "
            f"run toolchain={toolchain_key(res)}; "
            "refusing comparison across different Lean toolchains")
        return verdict
    if not host_matches(baseline, res):
        verdict["verdict"] = "comparison_skipped_host_mismatch"
        verdict["skipped_reason"] = (
            f"baseline host {baseline.get('host', {}).get('hostname')}/"
            f"{baseline.get('host', {}).get('machine_label')} != this host "
            f"{res.get('host', {}).get('hostname')}/{res.get('host', {}).get('machine_label')}; "
            "a baseline from another machine proves nothing here")
        return verdict
    if not settings_match(baseline, res):
        verdict["verdict"] = "comparison_skipped_settings_mismatch"
        verdict["skipped_reason"] = "TURBO_LEAN_* settings differ from the baseline run"
        return verdict
    for w in WORKLOADS:
        wid = w["id"]
        base_w, res_w = (baseline.get("workloads") or {}).get(wid), res["workloads"].get(wid)
        if res_w is None or base_w is None:
            verdict["comparison_errors"].append(
                f"workload {wid} present on one side only")
            verdict["verdict"] = "measurement_failed"
            continue
        if res_w.get("status") == "unexpectedly_passing":
            verdict["unexpected_successes"].append(wid)
            verdict["verdict"] = "stale_expectation"
            continue
        if res_w.get("expected_status") == "blocked" or base_w.get("expected_status") == "blocked":
            continue  # blocked probes record one fail-fast mode; nothing to gate
        for mode in MODES:
            b, r = (base_w.get("modes") or {}).get(mode), (res_w.get("modes") or {}).get(mode)
            if b is None or b.get("median_ms") is None:
                verdict["comparison_errors"].append(
                    f"baseline has no measured median for {wid}/{mode}")
                verdict["verdict"] = "measurement_failed"
                continue
            if r is None or not r.get("trials") or r.get("median_ms") is None:
                verdict["regressions"].append(f"{wid}/{mode}")
                verdict["measured_nothing"].append(f"{wid}/{mode}")
                verdict["gates"][f"{wid}/{mode}"] = {"verdict": "measured_nothing"}
                continue
            tol = tolerance_ms(b["median_ms"], b.get("rel_spread", 0.0), mode)
            band = tol - b["median_ms"]  # noise band, applied in BOTH directions
            new = r["median_ms"]
            delta = new - b["median_ms"]
            if new > tol:
                cls = "regressed"
            elif new < b["median_ms"] - band:
                cls = "improved"
            else:
                cls = "unchanged"
            gate = {"baseline_median_ms": b["median_ms"], "baseline_rel_spread": b.get("rel_spread"),
                    "new_median_ms": new, "delta_ms": round(delta, 1),
                    "delta_pct": round(100.0 * delta / b["median_ms"], 2),
                    "noise_band_ms": round(band, 1), "verdict": cls}
            b_runs, r_runs = b.get("runs_ms"), r.get("runs_ms")
            if not sample_errors(b_runs) and not sample_errors(r_runs):
                # M1b: informational robust verdict; the gate above decides.
                nc = noise_cell(b_runs, r_runs)
                gate["noise"] = {k: nc[k] for k in ("verdict", "noise_floor_pct",
                                                    "exceeds_noise_floor")}
            phases = phase_deltas(b.get("phases_ms_median"), r.get("phases_ms_median"))
            if phases:  # informational: a phase regression the mode median hides
                gate["phases"] = phases
            if cls == "regressed":
                gate["over_by_ms"] = round(new - tol, 1)
                verdict["regressions"].append(f"{wid}/{mode}")
            elif cls == "improved":
                gate["under_by_ms"] = round((b["median_ms"] - band) - new, 1)
                verdict["improvements"].append(f"{wid}/{mode}")
            verdict["gates"][f"{wid}/{mode}"] = gate
    if verdict["verdict"] is None:
        verdict["verdict"] = "pass" if not verdict["regressions"] else "regression"
    if verdict["verdict"] in ("pass", "regression"):
        cells = sorted((k, g) for k, g in verdict["gates"].items()
                       if g.get("baseline_median_ms") is not None)
        n_reg, n_imp = len(verdict["regressions"]), len(verdict["improvements"])
        line = (f"bench_check_loop: {verdict['verdict']} | {len(cells)} cells: "
                f"{n_reg} regressed, {n_imp} improved, {len(cells) - n_reg - n_imp} unchanged")
        if cells:
            worst_name, worst = max(cells, key=lambda kv: kv[1]["delta_pct"])
            line += (f" | worst: {worst_name} {worst['delta_ms']:+.1f} ms "
                     f"({worst['delta_pct']:+.2f}%)")
        verdict["summary"] = line
    return verdict


# --------------------------------------------------- M1b offline noise tools

def provenance(entry):
    return {**{k: entry.get(k) for k in ("kind", "created_utc", "turbo_lean_commit")},
        "turbo_lean_binary_sha256": (entry.get("turbo_lean_binary") or {}).get("sha256"),
        "hostname": (entry.get("host") or {}).get("hostname"),
        "machine_label": (entry.get("host") or {}).get("machine_label"),
        "trials": entry.get("trials")}


def active_cells(entry):
    """Yield (cell, mode dict) for every measured active workload mode."""
    for w in WORKLOADS:
        if w["expected_status"] == "blocked":
            continue
        modes = ((entry.get("workloads") or {}).get(w["id"]) or {}).get("modes") or {}
        for mode in MODES:
            yield f"{w['id']}/{mode}", modes.get(mode) or {}


def noise_input_errors(entry, label):
    """Schema errors for an M1b input: the M1 schema plus raw runs per cell."""
    errs = [f"{label}: {e}" for e in validate_baseline(entry)]
    if errs:
        return errs
    for cell, m in active_cells(entry):
        runs = m.get("runs_ms")
        if runs is None:
            continue  # legacy file: the cell is reported insufficient_samples
        errs += [f"{label}: {cell} {e}" for e in sample_errors(runs)]
        if not sample_errors(runs) and runs and abs(median(runs) - m["median_ms"]) > 0.1:
            errs.append(f"{label}: {cell} median_ms={m['median_ms']} disagrees with "
                        f"median(runs_ms)={median(runs)}")
    return errs


def noise_policy(min_floor, k):
    return {"rule": "significant iff |delta| / baseline_median > "
                    "max(min_floor_pct, mad_k * max(rel_mad_baseline, rel_mad_candidate))",
            "min_floor_pct": round(100.0 * min_floor, 3), "mad_k": k,
            "min_samples": NOISE_MIN_SAMPLES}


def noise_report(entry, min_floor=NOISE_MIN_FLOOR_REL, k=NOISE_MAD_K):
    """Per-cell robust noise bands of one baseline/results file."""
    cells = {cell: noise_stats(m.get("runs_ms") or [], min_floor, k)
             for cell, m in active_cells(entry)}
    by_mode = {}
    for mode in MODES:
        bands = [c["noise_band_pct"] for name, c in cells.items()
                 if name.endswith("/" + mode) and c["n"] >= NOISE_MIN_SAMPLES
                 and c["noise_band_pct"] is not None]
        by_mode[mode] = ({"cells": len(bands), "noise_band_pct_max": max(bands),
                          "noise_band_pct_median": round(median(bands), 3)}
                         if bands else {"cells": 0})
    return {"schema_version": SCHEMA_VERSION, "kind": "noise_band_report",
            "created_utc": utc_now_iso(), "source": provenance(entry),
            "noise_policy": noise_policy(min_floor, k), "by_mode": by_mode, "cells": cells}


def paired_compare(base, new, min_floor=NOISE_MIN_FLOOR_REL, k=NOISE_MAD_K):
    """M1b before/after verdict from two recorded JSONs, without re-measuring.

    The same comparability refusals as `compare_run` apply; a cell is
    significant only when its delta clears the measured noise floor.
    """
    out = {"schema_version": SCHEMA_VERSION, "kind": "noise_comparison",
           "created_utc": utc_now_iso(), "baseline": provenance(base),
           "candidate": provenance(new), "noise_policy": noise_policy(min_floor, k),
           "verdict": None, "skipped_reason": None, "cells": {},
           **{lst: [] for lst in NOISE_CELL_LISTS.values()}, "unexpected_successes": []}
    # Same precedence as `compare_run`: workload health and stale expectations
    # are reported even when the comparison itself would be refused/skipped.
    new_workloads = new.get("workloads") or {}
    bad_blocked = sorted(
        wid for wid, w in new_workloads.items()
        if w.get("expected_status") == "blocked"
        and w.get("status") == "blocked_unexpected_failure")
    if bad_blocked:
        out["verdict"] = "blocked_workload_unexpected_failure"
        out["skipped_reason"] = (f"blocked workload(s) failed with an unexpected error "
                                 f"class in the candidate: {bad_blocked}")
        return out
    out["unexpected_successes"] = sorted(
        wid for wid, w in new_workloads.items()
        if w.get("expected_status") == "blocked" and w.get("status") == "unexpectedly_passing")
    if out["unexpected_successes"]:
        out["verdict"] = "stale_expectation"
        out["skipped_reason"] = (f"blocked workload(s) unexpectedly passing: "
                                 f"{out['unexpected_successes']}")
        return out
    refusals = (
        (workload_revs_match, "comparison_refused_workload_rev_mismatch", "workload_revs"),
        (toolchain_matches, "comparison_refused_toolchain_mismatch", "Lean toolchain"),
        (host_matches, "comparison_skipped_host_mismatch", "host"),
        (settings_match, "comparison_skipped_settings_mismatch", "TURBO_LEAN_* settings"))
    for ok, name, what in refusals:
        if not ok(base, new):
            out["verdict"], out["skipped_reason"] = name, f"{what} differ between the two files"
            return out
    new_modes = dict(active_cells(new))
    for cell, bm in active_cells(base):
        nc = noise_cell(bm.get("runs_ms") or [], new_modes[cell].get("runs_ms") or [],
                        min_floor, k)
        out["cells"][cell] = nc
        out[NOISE_CELL_LISTS[nc["verdict"]]].append(cell)
    # A cell without a measured noise floor cannot be certified: never a pass.
    out["verdict"] = ("regression" if out["significant_regressions"] else
                      "insufficient_samples" if out["insufficient_samples"] else "pass")
    out["summary"] = (
        f"bench_check_loop noise: {out['verdict']} | {len(out['cells'])} cells: "
        f"{len(out['significant_regressions'])} significant regressions, "
        f"{len(out['significant_improvements'])} significant improvements, "
        f"{len(out['within_noise'])} within noise, "
        f"{len(out['insufficient_samples'])} insufficient samples")
    return out


# ------------------------------------------------------- proof-body editing

BENCH_HAVE_RE = re.compile(r"^ *have _m1_bench_trial_\d+ : True := trivial\n", re.M)


def insert_bench_have(decl_src: str, trial_index: int) -> str:
    """Insert a unique `have` into a proof body to force a CAS miss.

    `:= by` proofs gain one tactic line; term-style proofs are wrapped in a
    parenthesized term-level `have` (same statement, edited proof).
    """
    marker = ":= by"
    pos = decl_src.find(marker)
    if pos >= 0:
        end = pos + len(marker)
        if decl_src[end:end + 1] != "\n":
            raise BenchEnvError("':= by' is not at end of its line; cannot insert bench have")
        return (decl_src[:end] + f"\n  have _m1_bench_trial_{trial_index} : True := trivial"
                + decl_src[end:])
    sep = decl_src.rfind(":=")
    if sep < 0:
        raise BenchEnvError("proof has neither ':= by' nor ':='; cannot insert bench have")
    rest = decl_src[sep + 2:]
    term = rest.strip()
    trailing = rest[len(rest.rstrip()):]
    if not term:
        raise BenchEnvError("empty term-style proof; cannot insert bench have")
    return (decl_src[:sep] + f":= (have _m1_bench_trial_{trial_index} : True := trivial; "
            + term + ")" + trailing)


TERM_UNWRAP_RE = re.compile(r"\(have _m1_bench_trial_\d+ : True := trivial; (.*)\)",
                            re.S)


def remove_bench_have(decl_src: str) -> str:
    """Inverse of insert_bench_have."""
    unwrapped = TERM_UNWRAP_RE.sub(r"\1", decl_src)
    return BENCH_HAVE_RE.sub("", unwrapped)


TOP_LEVEL_START_RE = re.compile(
    r"^(theorem|lemma|def|abbrev|instance|structure|class|namespace|section|end|open|"
    r"axiom|example|unsafe|partial|noncomputable|private|protected|\[|@|/-|/-!|--)",
)


def locate_decl_block(src: str, decl: str, prefer_line=None):
    """Return (start, end) char offsets of the declaration's source block.

    Names can be attribute-prefixed (`@[simp] theorem foo`) and short names can
    be reused in sibling namespaces, so `prefer_line` disambiguates.
    """
    short = decl.split(".")[-1]
    kw_re = re.compile(
        rf"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|unsafe\s+|noncomputable\s+|"
        rf"partial\s+)*(?:theorem|lemma|def|abbrev|instance)\s+{re.escape(short)}\b")
    lines = src.splitlines(keepends=True)
    matches = [i for i, line in enumerate(lines) if kw_re.match(line)]
    if not matches:
        raise BenchEnvError(f"declaration {decl} not found in workload file")
    if prefer_line is not None and len(matches) > 1:
        start_line = min(matches, key=lambda i: abs((i + 1) - prefer_line))
    else:
        start_line = matches[0]
    end_line = len(lines)
    for j in range(start_line + 1, len(lines)):
        if TOP_LEVEL_START_RE.match(lines[j]):
            end_line = j
            break
    start = sum(len(x) for x in lines[:start_line])
    end = sum(len(x) for x in lines[:end_line])
    return start, end, start_line + 1


# ------------------------------------------------------------ host identity

def host_id(machine_label):
    cpu_model = "unknown"
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass
    mem_gb = None
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemTotal"):
                mem_gb = round(int(line.split()[1]) / 1e6, 1)
                break
    except OSError:
        pass
    return {
        "hostname": platform.node(),
        "machine_label": machine_label,
        "kernel": f"{platform.system()} {platform.release()}",
        "cpu_model": cpu_model,
        "nproc": os.cpu_count(),
        "mem_gb": mem_gb,
    }


def parse_psi_lines(text: str):
    """Parse one /proc/pressure file: lines are `some avg10=… …` and
    `full avg10=… …`. Unreadable or missing fields are null, never 0.0 —
    a failed read must not masquerade as a quiet system."""
    out = {"some": None, "full": None}
    for line in (text or "").splitlines():
        m = re.match(r"^(some|full)\s+avg10=([0-9.]+)", line.strip())
        if m:
            try:
                out[m.group(1)] = float(m.group(2))
            except ValueError:
                pass
    return out


def sample_psi():
    psi = {}
    for name in ("cpu", "memory", "io"):
        try:
            psi[name] = parse_psi_lines(Path(f"/proc/pressure/{name}").read_text())
        except OSError:
            psi[name] = {"some": None, "full": None}
    try:
        psi["load1"] = round(os.getloadavg()[0], 2)
    except (OSError, AttributeError):
        psi["load1"] = None
    return psi


def psi_contended(psi) -> bool:
    return psi.get("memory", 0.0) > 10.0 or psi.get("io", 0.0) > 10.0


# ------------------------------------------------------------ git utilities

def git_version(git_bin: str):
    try:
        out = subprocess.check_output([git_bin, "--version"], text=True, timeout=10)
    except (OSError, subprocess.SubprocessError) as e:
        raise BenchEnvError(f"TURBO_LEAN_GIT={git_bin} is not runnable: {e}") from e
    m = re.search(r"git version (\d+)\.(\d+)", out)
    if not m:
        raise BenchEnvError(f"cannot parse git version from: {out.strip()}")
    return (int(m.group(1)), int(m.group(2))), out.strip()


def repo_commit(git_bin: str, repo: Path):
    try:
        rev = subprocess.check_output([git_bin, "-C", str(repo), "rev-parse", "HEAD"],
                                      text=True, stderr=subprocess.DEVNULL, timeout=10).strip()
        # Tracked changes only: untracked scratch (e.g. __pycache__) must not
        # make a clean tree look dirty, but a leftover edit always does.
        dirty = subprocess.run([git_bin, "-C", str(repo), "status", "--porcelain",
                                "--untracked-files=no"],
                               capture_output=True, text=True, timeout=10).stdout.strip() != ""
        return rev, dirty
    except (OSError, subprocess.SubprocessError):
        return None, None


def turbo_lean_commit_for(binary: Path, git_bin: str):
    repo = binary.resolve().parent
    while repo != repo.parent:
        if (repo / ".git").exists():
            rev, dirty = repo_commit(git_bin, repo)
            if rev:
                return rev, dirty, str(repo)
        repo = repo.parent
    return "not_a_git_checkout", None, None


def detect_toolchain(dirs):
    tc_by_repo = {}
    for repo in sorted(dirs):
        p = dirs[repo] / "lean-toolchain"
        if not p.is_file():
            raise BenchEnvError(f"{repo} lean-toolchain file missing: {p}")
        val = p.read_text().strip()
        if not val:
            raise BenchEnvError(f"{repo} lean-toolchain file is empty: {p}")
        tc_by_repo[repo] = val
    unique = sorted(set(tc_by_repo.values()))
    if len(unique) != 1:
        raise BenchEnvError(
            f"workload lean-toolchain files disagree ({tc_by_repo}); "
            "all pinned workloads must share one Lean toolchain")
    lean_tc = unique[0]
    lean_bin = shutil.which("lean")
    if not lean_bin:
        elan_lean = Path.home() / ".elan" / "bin" / "lean"
        if elan_lean.is_file():
            lean_bin = str(elan_lean)
    if not lean_bin:
        raise BenchEnvError("lean binary not found on PATH (needed to record lean --version)")
    try:
        lean_ver = subprocess.check_output(
            [lean_bin, "--version"], cwd=str(dirs["batteries"]),
            text=True, stderr=subprocess.STDOUT, timeout=30).strip().splitlines()[0].strip()
    except (OSError, subprocess.SubprocessError, IndexError) as e:
        raise BenchEnvError(f"failed to run `{lean_bin} --version`: {e}") from e
    if not lean_ver:
        raise BenchEnvError(f"`{lean_bin} --version` produced empty output")
    return {"lean_toolchain": lean_tc, "lean_version": lean_ver, "by_repo": tc_by_repo}


# ----------------------------------------------------------- daemon control

def stop_daemons(bin_path: Path, env):
    """Stop daemons scoped to this workload's staging/cache, best effort."""
    try:
        subprocess.run([str(bin_path), "daemon", "stop"], env=env, timeout=60,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
    except (OSError, subprocess.SubprocessError) as e:
        print(f"warning: daemon stop failed ({e}); killing via pidfiles", file=sys.stderr)


# --------------------------------------------------------------- check call

def parse_check_json(stdout: str):
    """Return the JSON object printed by `check --json` (pretty-printed)."""
    text = (stdout or "").strip()
    if not text:
        return None
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        pass
    start, end = text.find("{"), text.rfind("}")
    if 0 <= start < end:
        try:
            return json.loads(text[start:end + 1])
        except json.JSONDecodeError:
            return None
    return None


def _decode_partial(v) -> str:
    """Text of the partial output a TimeoutExpired carries (bytes, str or None)."""
    if v is None:
        return ""
    if isinstance(v, bytes):
        return v.decode("utf-8", "replace")
    return v


def diff_olean_inventory(before, after):
    """Return (deleted, created) path sets between two .olean inventories.

    A count comparison would miss a deletion offset by a creation; the
    path-level diff does not.
    """
    before, after = set(before or ()), set(after or ())
    return before - after, after - before


def classify_error(returncode, parsed, stderr):
    text = ""
    if parsed:
        text = str(parsed.get("error", ""))
    text = text + "\n" + (stderr or "")
    low = text.lower()
    # A stale build lock is transient scheduler state, not evidence that the
    # PFR import-refresh block remains.  Match lock *words* and their genuine
    # diagnostics only: module names such as Matrix.Block and Clock are not
    # lock errors.
    if re.search(r"\b(?:stale\s+(?:build\s+)?lock|(?:build\s+)?lock\s+is\s+stale)\b", low):
        return "stale_build_lock"
    if "declaration identity unconfirmed" in low and "unknown module prefix" in low:
        return "declaration_identity_unknown_module_prefix"
    if "declaration identity unconfirmed" in low:
        return "declaration_identity_unconfirmed"
    if "declaration" in low and "not found" in low:
        return "declaration_not_found"
    if "failed to read" in low and "no such file" in low:
        return "source_file_not_found"
    # These exact fail-closed diagnostics are the only expected PFR import
    # errors.  Do not classify generic stale/cache/import text as the block.
    if ("worktree opt-out prevents refreshing stale imports" in low
            or "stale imports: import_refresh fail-closed" in low
            or "fail-closed import freshness gate" in low):
        return "stale_import_refresh_fail_closed"
    if "warn.sorry" in low or "sorry" in low:
        return "warn_sorry_refused"
    if "git" in low and "2.46" in low:
        return "git_too_old"
    if "csimp" in low:
        return "csimp_refused"
    if "unsafe" in low or "implemented_by" in low:
        return "unsafe_or_implemented_by_refused"
    if returncode != 0:
        return f"exit_{returncode}"
    return "unknown"


class Runner:
    def __init__(self, args):
        self.args = args
        self.bin = Path(args.turbo_lean_bin).resolve()
        self.dirs = {"batteries": Path(args.batteries_dir).resolve(),
                     "pfr": Path(args.pfr_dir).resolve()}
        self.git_bin = os.environ["TURBO_LEAN_GIT"]
        self.trials = args.trials
        self.warmups = args.warmup
        self.scratch = Path(tempfile.mkdtemp(prefix="m1-bench-")).resolve()
        self.revs = {}
        self.oleans_guard_violated = False
        self._edited_path = None      # source file currently holding a bench edit
        self._edited_original = None  # its untouched bytes

    def remember_edit(self, path: Path, original: bytes):
        self._edited_path, self._edited_original = path, original

    def clear_edit(self, path: Path, original: bytes):
        """Restore the source and forget the pending edit (idempotent)."""
        try:
            path.write_bytes(original)
        except OSError as e:
            print(f"warning: could not restore {path}: {e}", file=sys.stderr)
        if self._edited_path == path:
            self._edited_path, self._edited_original = None, None

    def restore_pending_edit(self):
        if self._edited_path is not None:
            path, original = self._edited_path, self._edited_original
            self._edited_path, self._edited_original = None, None
            try:
                path.write_bytes(original)
                print(f"\nrestored {path} after signal", file=sys.stderr, flush=True)
            except OSError as e:
                print(f"warning: could not restore {path} after signal: {e}",
                      file=sys.stderr, flush=True)

    # -- paths ------------------------------------------------------------
    def wl_scratch(self, wid):
        return self.scratch / wid

    def source_path(self, w):
        return self.dirs[w["repo"]] / w["file"]

    def proj_dir(self, w):
        return self.dirs[w["repo"]]

    # -- environment ------------------------------------------------------
    def trial_env(self, cache: Path, home: Path, staging: Path, no_daemon: bool):
        env = dict(os.environ)
        env["TURBO_LEAN_HOME"] = str(home)
        env["TURBO_LEAN_STAGING_DIR"] = str(staging)
        env["TURBO_LEAN_NO_REMOTE_TELEMETRY"] = "1"
        env["TURBO_LEAN_TELEMETRY"] = "off"
        env["TURBO_LEAN_DAEMON_IDLE_SECS"] = "7200"
        if no_daemon:
            env["TURBO_LEAN_NO_DAEMON"] = "1"
        else:
            env.pop("TURBO_LEAN_NO_DAEMON", None)
        return env

    def check_argv(self, w, cache: Path, file_path: Path):
        argv = [str(self.bin), "--cache-dir", str(cache), "--json", "--no-telemetry",
                "check", "--project-dir", str(self.proj_dir(w)),
                "--decl", w["decl"], "--timeout", str(CHECK_TIMEOUT_S), str(file_path)]
        return argv + list(w.get("extra_args", []))

    def run_check(self, w, cache: Path, home: Path, staging: Path, no_daemon: bool,
                  timeout_s=CHECK_TIMEOUT_S):
        env = self.trial_env(cache, home, staging, no_daemon)
        argv = self.check_argv(w, cache, self.source_path(w))
        psi_before = sample_psi()
        t0 = time.perf_counter_ns()
        try:
            proc = subprocess.run(argv, env=env, capture_output=True, text=True,
                                  timeout=timeout_s)
            rc, out, err = proc.returncode, proc.stdout, proc.stderr
        except subprocess.TimeoutExpired as e:
            # TimeoutExpired carries bytes (or None) whatever `text=True` said.
            rc, out = -1, _decode_partial(e.stdout)
            err = _decode_partial(e.stderr) + f"\ntimeout after {timeout_s}s"
        wall_ms = (time.perf_counter_ns() - t0) / 1e6
        psi_after = sample_psi()
        parsed = parse_check_json(out or "")
        return {"exit_code": rc, "external_wall_ms": wall_ms, "json": parsed,
                "stderr": err or "", "argv": argv, "env": env,
                "psi_before": psi_before, "psi_after": psi_after}

    # -- guards -----------------------------------------------------------
    def remove_verified_sources(self, w):
        marker = self.proj_dir(w) / ".lake" / "build" / ".turbo_verified_sources.json"
        try:
            marker.unlink()
        except FileNotFoundError:
            pass

    def count_oleans(self, w):
        root = self.proj_dir(w) / ".lake" / "packages"
        n = 0
        if root.is_dir():
            for _p in root.rglob("*.olean"):
                n += 1
        return n

    def olean_inventory(self, w):
        """Set of dependency-artifact paths (relative to .lake/packages)."""
        root = self.proj_dir(w) / ".lake" / "packages"
        if not root.is_dir():
            return set()
        return {str(p.relative_to(root)) for p in root.rglob("*.olean")}

    def assert_source_clean(self, w):
        inside = subprocess.run([self.git_bin, "-C", str(self.proj_dir(w)),
                                 "rev-parse", "--is-inside-work-tree"],
                                capture_output=True, text=True)
        if inside.stdout.strip() != "true":
            return  # not a git checkout; nothing to protect
        status = subprocess.run([self.git_bin, "-C", str(self.proj_dir(w)), "status",
                                 "--porcelain", "--", w["file"]],
                                capture_output=True, text=True).stdout.strip()
        if status:
            raise BenchEnvError(
                f"workload source {w['file']} is dirty after restore: {status!r}")

    # -- modes ------------------------------------------------------------
    @staticmethod
    def split_trials(trial_results):
        """Partition measured trials: keep only healthy trials' timings.

        A trial whose command exited non-zero, reported no status or a failed
        one is a failed measurement even if a time was parsed; it is excluded
        from the median and counted in `failed_trials`.
        """
        runs, covs, tool_covs, statuses, phases, psis, failed = [], [], [], [], [], [], 0
        for r in trial_results:
            if trial_failed(r):
                failed += 1
                continue
            runs.append(r["external_wall_ms"])
            statuses.append(str((r.get("json") or {}).get("status") or f"exit_{r['exit_code']}"))
            pt = (r.get("json") or {}).get("phase_timings") or {}
            wall = pt.get("wall_ms")
            covs.append((wall / r["external_wall_ms"])
                        if isinstance(wall, (int, float)) and wall
                        and r["external_wall_ms"] > 0 else 0.0)
            tool_covs.append(pt.get("coverage_ratio") or 0.0)
            phases.append(pt.get("phases_ms") or {})
            psis.append([r.get("psi_before") or {}, r.get("psi_after") or {}])
        return runs, covs, tool_covs, statuses, phases, psis, failed

    def run_cold_mode(self, w):
        trial_results = []
        total = self.warmups + self.trials
        for i in range(total):
            d = self.wl_scratch(w["id"]) / f"cold_{i}"
            cache, home, staging = d / "cache", d / "home", d / "staging"
            for p in (cache, home, staging):
                p.mkdir(parents=True)
            self.remove_verified_sources(w)
            r = self.run_check(w, cache, home, staging, no_daemon=True)
            shutil.rmtree(d, ignore_errors=True)
            if i >= self.warmups:
                trial_results.append(r)
        runs, covs, tool_covs, statuses, phases, psis, failed = self.split_trials(trial_results)
        return mode_result(runs, covs, statuses, phase_dicts=phases, psi_lists=psis,
                           failed_trials=failed, tool_coverage=tool_covs)

    def run_warm_modes(self, w):
        d = self.wl_scratch(w["id"]) / "warm"
        cache, home, staging = d / "cache", d / "home", d / "staging"
        for p in (cache, home, staging):
            p.mkdir(parents=True)
        try:
            self.remove_verified_sources(w)
            setup = self.run_check(w, cache, home, staging, no_daemon=True)
            if setup["exit_code"] != 0:
                raise BenchEnvError(
                    f"warm setup run for {w['id']} failed (exit {setup['exit_code']}); "
                    f"cannot measure warm modes: {setup['stderr'][-500:]}")
            hit_trials = []
            for _ in range(self.trials):
                hit_trials.append(self.run_check(w, cache, home, staging, no_daemon=False))
            runs, covs, tool_covs, hit_status, hit_phases, hit_psis, hit_failed = \
                self.split_trials(hit_trials)
            warm_cache = mode_result(runs, covs, hit_status, phase_dicts=hit_phases,
                                     psi_lists=hit_psis, failed_trials=hit_failed,
                                     tool_coverage=tool_covs)
            if not all(s == "theorem_cache_hit" for s in hit_status):
                warm_cache["cache_hit_assert_failed"] = hit_status
            edit_runs, edit_covs, edit_status, edit_phases, edit_psis = [], [], [], [], []
            src_path = self.source_path(w)
            original = src_path.read_bytes()
            edit_trials = []
            try:
                for i in range(-1, self.trials):
                    src = original.decode()
                    s, e, _line = locate_decl_block(src, w["decl"], w.get("line"))
                    edited = src[:s] + insert_bench_have(src[s:e], i) + src[e:]
                    src_path.write_text(edited)
                    self.remember_edit(src_path, original)
                    try:
                        r = self.run_check(w, cache, home, staging, no_daemon=False)
                    finally:
                        self.clear_edit(src_path, original)
                    if i < 0:
                        continue  # settling run: first edit after the cache-hit
                                  # phase pays a one-off penalty; discard it
                    edit_trials.append(r)
            finally:
                self.clear_edit(src_path, original)
            runs, covs, tool_covs, edit_status, edit_phases, edit_psis, edit_failed = \
                self.split_trials(edit_trials)
            warm_edit = mode_result(runs, covs, edit_status, phase_dicts=edit_phases,
                                    psi_lists=edit_psis, failed_trials=edit_failed,
                                    tool_coverage=tool_covs)
            if not all(s == "theorem_verified" for s in edit_status):
                warm_edit["verified_assert_failed"] = edit_status
            return warm_cache, warm_edit
        finally:
            stop_daemons(self.bin, self.trial_env(cache, home, staging, no_daemon=False))
            shutil.rmtree(d, ignore_errors=True)
            self.assert_source_clean(w)

    def run_pfr_workload(self, w):
        """Fail-fast probe of a blocked workload.

        Every probe's exit code and failure class is checked (not just the
        last); the dependency-artifact inventory is compared path by path
        before/after each probe inside a `finally`, so a deletion offset by a
        creation is still caught.
        """
        probe_exits, probe_class_list, psis, runs, statuses = [], [], [], [], []
        stderr_excerpt = ""
        expected_classes = set(w.get("expected_error_classes") or ())
        total = self.warmups + self.trials
        for i in range(total):
            d = self.wl_scratch(w["id"]) / f"cold_{i}"
            cache, home, staging = d / "cache", d / "home", d / "staging"
            for p in (cache, home, staging):
                p.mkdir(parents=True)
            inv_before = self.olean_inventory(w)
            try:
                r = self.run_check(w, cache, home, staging, no_daemon=True)
            finally:
                missing, extra = diff_olean_inventory(inv_before, self.olean_inventory(w))
                if missing or extra:
                    self.oleans_guard_violated = True
                    raise BenchEnvError(
                        f"SAFETY: PFR probe changed the dependency .olean inventory "
                        f"({len(missing)} deleted, {len(extra)} created, e.g. "
                        f"{sorted(missing | extra)[:3]}); aborting before more damage. "
                        "This must never happen (--no-auto-worktree-link is mandatory).")
            shutil.rmtree(d, ignore_errors=True)
            probe_exits.append(r["exit_code"])
            cls = (classify_error(r["exit_code"], r.get("json"), r["stderr"])
                   if r["exit_code"] != 0 else "unexpected_exit_0")
            probe_class_list.append(cls)
            psis.append([r.get("psi_before") or {}, r.get("psi_after") or {}])
            if i >= self.warmups:
                runs.append(r["external_wall_ms"])
                statuses.append(f"exit_{r['exit_code']}")
                if not stderr_excerpt and r["stderr"]:
                    stderr_excerpt = r["stderr"][:500]
        probe_classes = set(probe_class_list)
        m = mode_result(runs, [], statuses, psi_lists=psis)
        m["error_classes"] = sorted(probe_classes)
        m["probe_error_classes"] = probe_class_list
        if stderr_excerpt:
            m["stderr_excerpt"] = stderr_excerpt
        any_passed = any(e == 0 for e in probe_exits)
        all_expected = (bool(probe_exits) and not any_passed
                        and bool(expected_classes)
                        and all(c in expected_classes for c in probe_class_list))
        if any_passed or not probe_exits:
            status = "unexpectedly_passing"
        elif all_expected:
            status = "blocked_as_expected"
        else:
            status = "blocked_unexpected_failure"
        entry = {
            "status": status,
            "expected_status": "blocked",
            "expected_error_classes": sorted(expected_classes),
            "exit_code": probe_exits[-1] if probe_exits else None,
            "probe_exit_codes": probe_exits,
            "probe_error_classes": probe_class_list,
            "error_class": sorted(probe_classes)[0] if probe_classes else None,
            "repo": w["repo"], "file": w["file"], "decl": w["decl"],
            "modes": {"cold_no_daemon": m},
        }
        print(f"  blocked: status={status} probe_exits={probe_exits} "
              f"error_classes={sorted(probe_classes)} median={m['median_ms']}ms", flush=True)
        return entry

    # -- whole workloads ---------------------------------------------------
    def run_workload(self, w):
        wid = w["id"]
        print(f"[{utc_now_iso()}] workload {wid} ...", flush=True)
        if w["expected_status"] == "blocked":
            entry = self.run_pfr_workload(w)
            return entry
        cold = self.run_cold_mode(w)
        print(f"  cold median={cold['median_ms']}ms rel_spread={cold['rel_spread']}", flush=True)
        warm_cache, warm_edit = self.run_warm_modes(w)
        print(f"  warm cache-hit median={warm_cache['median_ms']}ms, "
              f"edited median={warm_edit['median_ms']}ms", flush=True)

        def mode_healthy(m, assert_key):
            return (m["trials"] > 0 and m.get("failed_trials", 0) == 0
                    and m["coverage_ratio_external_min"] is not None
                    and m["coverage_ratio_external_min"] >= COVERAGE_GATE
                    and assert_key not in m)
        healthy = (mode_healthy(cold, "")
                   and mode_healthy(warm_cache, "cache_hit_assert_failed")
                   and mode_healthy(warm_edit, "verified_assert_failed"))
        return {"id": wid, "status": "ok" if healthy else "failed",
                "repo": w["repo"], "file": w["file"], "decl": w["decl"],
                "expected_status": "active",
                "modes": {"cold_no_daemon": cold, "warm_cache_hit_daemon": warm_cache,
                          "warm_edited_proof_daemon": warm_edit}}


# ------------------------------------------------------------------- main

def install_signal_restore(runner: Runner):
    """On SIGTERM/SIGINT, restore the edited workload source before exiting.

    The `finally` in run_warm_modes does not run when the default SIGTERM
    action kills the process, so the edit would be left behind for the next
    run to trip over (check_pinned_revs refuses dirty checkouts for exactly
    that reason). The handler restores first, then exits 128+signum.
    """
    def handler(signum, _frame):
        runner.restore_pending_edit()
        raise SystemExit(128 + signum)
    for sig_name in ("SIGTERM", "SIGINT"):
        sig = getattr(signal, sig_name, None)
        if sig is not None:
            try:
                signal.signal(sig, handler)
            except (ValueError, OSError):
                pass  # not the main thread (tests)


def validate_environment(args):
    for var, expected in REQUIRED_ENV.items():
        got = os.environ.get(var)
        if got != expected:
            raise BenchEnvError(
                f"{var} must be '{expected}' (Batteries files are refused otherwise, "
                f"until P9 lands); got {got!r}")
    git_bin = os.environ.get("TURBO_LEAN_GIT")
    if not git_bin:
        raise BenchEnvError(
            "TURBO_LEAN_GIT must point at a git >= 2.46 binary; system git 2.43 is "
            "refused by turbo-lean (edit-locality requirement).")
    (maj, minor), human = git_version(git_bin)
    if (maj, minor) < (2, 46):
        raise BenchEnvError(f"TURBO_LEAN_GIT is {human}; need >= 2.46")
    if not Path(args.turbo_lean_bin).is_file():
        raise BenchEnvError(f"turbo-lean binary not found: {args.turbo_lean_bin}")
    for repo in ("batteries", "pfr"):
        d = Path(args.batteries_dir if repo == "batteries" else args.pfr_dir)
        if not d.is_dir():
            raise BenchEnvError(f"{repo} checkout not found: {d}")
    return git_bin, human


def require_quiet_node(args):
    try:
        load1, load5, _ = os.getloadavg()
    except (OSError, AttributeError):
        return None
    load1, load5 = round(load1, 2), round(load5, 2)
    if max(load1, load5) > BUSY_LOAD_THRESHOLD and not args.allow_busy_node:
        raise BenchEnvError(
            f"node load average (1 min {load1:.2f} / 5 min {load5:.2f}) exceeds "
            f"{BUSY_LOAD_THRESHOLD}; another process is loading this machine and would "
            "poison the medians. Re-run when the node is idle, or pass --allow-busy-node "
            "to record the condition.")
    return load1


def check_pinned_revs(runner: Runner):
    for repo, expected in PINNED_REVS.items():
        rev, dirty = repo_commit(runner.git_bin, runner.dirs[repo])
        runner.revs[repo] = rev
        if rev is not None and dirty:
            raise BenchEnvError(
                f"{repo} checkout {runner.dirs[repo]} has uncommitted tracked changes; "
                "commit or restore them first. A dirty checkout can hide an edit left "
                "behind by a killed run and invalidates the recorded provenance.")
        if rev != expected and not runner.args.skip_rev_check:
            raise BenchEnvError(
                f"{repo} checkout is at {rev}, benchmark is pinned to {expected}; "
                "point --batteries-dir/--pfr-dir at the pinned revs or pass "
                "--skip-rev-check (the JSON then records revs_pinned=false).")


def load_baseline_or_none(args):
    """Load and fully validate the baseline BEFORE any measurement.

    A baseline named on the command line (or found at the default path) that is
    missing, unreadable, malformed, or lacks a workload, a mode or trials is a
    setup error, never a warning followed by a silent skip: a comparison that
    quietly did not happen is how false passes are made.
    """
    if args.no_baseline:
        return None
    bpath = args.baseline
    if bpath is None:
        default = Path(__file__).resolve().parent / "bench_check_loop_baseline.json"
        if not default.is_file():
            return None
        bpath = str(default)
    try:
        baseline = json.loads(Path(bpath).read_text())
    except (OSError, json.JSONDecodeError) as e:
        raise BenchEnvError(f"cannot load baseline {bpath}: {e}") from e
    errs = validate_baseline(baseline)
    if errs:
        raise BenchEnvError(
            f"baseline {bpath} failed validation: " + "; ".join(errs)
            + " (refusing to run: a comparison against a broken baseline would "
              "silently skip cells and could pass falsely)")
    return baseline


def load_noise_input(path, label):
    try:
        data = json.loads(Path(path).read_text())
    except (OSError, json.JSONDecodeError) as e:
        raise BenchEnvError(f"cannot load {label} {path}: {e}") from e
    errs = noise_input_errors(data, label)
    if errs:
        raise BenchEnvError(f"{label} {path} failed validation: " + "; ".join(errs))
    return data


def noise_main(args):
    """`--noise-report` / `--compare-json`: offline M1b tools, no measurement."""
    floor, k = args.noise_floor_pct / 100.0, args.noise_mad_k
    try:
        if args.noise_report:
            out = noise_report(load_noise_input(args.noise_report, "input"), floor, k)
            code = 0
            for cell, c in sorted(out["cells"].items()):
                print(f"  {cell}: n={c['n']} median={c['median_ms']} MAD={c['mad_ms']} "
                      f"IQR={c['iqr_ms']} ms band ±{c['noise_band_pct']}%")
            for mode, agg in out["by_mode"].items():
                print(f"NOISE BAND {mode}: {agg}")
        else:
            base = load_noise_input(args.compare_json[0], "baseline")
            new = load_noise_input(args.compare_json[1], "candidate")
            out = paired_compare(base, new, floor, k)
            for cell, c in sorted(out["cells"].items()):
                if c["verdict"] == "insufficient_samples":
                    why = (f"need {NOISE_MIN_SAMPLES}"
                           if c["insufficient_reason"] == "too_few_samples"
                           else "non-positive median")
                    print(f"  {cell}: insufficient_samples (n={c['baseline']['n']}/"
                          f"{c['candidate']['n']}, {why})")
                    continue
                print(f"  {cell}: {c['baseline']['median_ms']} -> "
                      f"{c['candidate']['median_ms']} ms ({c['delta_pct']:+.3f}%) "
                      f"floor ±{c['noise_floor_pct']}%: {c['verdict']}")
            if out.get("summary"):
                print(f"SUMMARY: {out['summary']}")
            print(f"VERDICT: {out['verdict']}"
                  + (f" ({out['skipped_reason']})" if out["skipped_reason"] else ""))
            code = VERDICT_EXIT[out["verdict"]]
            if code == 0 and args.strict_comparison and out["verdict"] != "pass":
                code = 1
        if args.out:
            Path(args.out).write_text(json.dumps(out, indent=2) + "\n")
            print(f"results written to {args.out}")
        return code
    except BenchEnvError as e:
        print(f"ENVIRONMENT ERROR (exit 4): {e}", file=sys.stderr)
        return 4


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--turbo-lean-bin", default="target/release/turbo-lean")
    ap.add_argument("--batteries-dir")
    ap.add_argument("--pfr-dir")
    ap.add_argument("--trials", type=int, default=DEFAULT_TRIALS)
    ap.add_argument("--warmup", type=int, default=DEFAULT_WARMUP,
                    help="discarded settling runs before measured trials (default 1)")
    ap.add_argument("--out", help="write the full results JSON here")
    ap.add_argument("--baseline", help="baseline or prior results JSON to compare against "
                                       "(default: scripts/bench_check_loop_baseline.json "
                                       "when present)")
    ap.add_argument("--no-baseline", action="store_true", help="never compare")
    ap.add_argument("--rebaseline", action="store_true",
                    help="this run becomes the new baseline JSON (written to --out)")
    ap.add_argument("--machine-label", help="label for this machine/condition; a baseline "
                                            "from a different label is never compared")
    ap.add_argument("--skip-rev-check", action="store_true",
                    help="do not enforce pinned Batteries/PFR revs (recorded honestly)")
    ap.add_argument("--allow-busy-node", action="store_true",
                    help="run even when the node's 1-min load average exceeds "
                         f"{BUSY_LOAD_THRESHOLD} (recorded as node_busy_allowed)")
    ap.add_argument("--strict-comparison", action="store_true",
                    help="exit 1 when a comparison was skipped instead of passed")
    ap.add_argument("--validate-only", metavar="JSON",
                    help="validate a baseline/results file and exit")
    ap.add_argument("--noise-report", metavar="JSON",
                    help="M1b: print per-cell median/MAD/IQR noise bands of a recorded "
                         "baseline/results file and exit (written to --out when given)")
    ap.add_argument("--compare-json", nargs=2, metavar=("BASELINE", "CANDIDATE"),
                    help="M1b: paired before/after verdict of two recorded JSONs without "
                         "re-measuring; a delta is significant only above the noise floor")
    ap.add_argument("--noise-floor-pct", type=float, default=100.0 * NOISE_MIN_FLOOR_REL,
                    help="M1b: minimum relative noise floor in percent (default 1.0)")
    ap.add_argument("--noise-mad-k", type=float, default=NOISE_MAD_K,
                    help="M1b: MAD multiplier of the noise floor (default 2.0)")
    args = ap.parse_args(argv)

    if args.trials <= 0:
        ap.error(f"--trials must be >= 1, got {args.trials}")
    if args.warmup < 0:
        ap.error(f"--warmup must be >= 0, got {args.warmup}")
    for flag, val in (("--noise-floor-pct", args.noise_floor_pct),
                      ("--noise-mad-k", args.noise_mad_k)):
        if not math.isfinite(val) or val <= 0:
            ap.error(f"{flag} must be a positive finite number, got {val}")
    if args.noise_report and args.compare_json:
        ap.error("--noise-report and --compare-json are mutually exclusive")
    if args.noise_report or args.compare_json:
        return noise_main(args)

    if args.validate_only:
        try:
            data = json.loads(Path(args.validate_only).read_text())
        except (OSError, json.JSONDecodeError) as e:
            print(f"INVALID: cannot read {args.validate_only}: {e}")
            return 4
        errs = validate_baseline(data)
        for e in errs:
            print(f"INVALID: {e}")
        if not errs:
            print(f"OK: {data.get('kind')} at {args.validate_only} is schema-valid "
                  f"({data.get('turbo_lean_commit')}, host {data.get('host', {}).get('hostname')})")
        return 0 if not errs else 4
    if not args.batteries_dir or not args.pfr_dir:
        ap.error("--batteries-dir and --pfr-dir are required (unless --validate-only); "
                 "the environment needs TURBO_LEAN_GIT (git >= 2.46) and "
                 "TURBO_LEAN_ALLOWED_{CSIMP,UNSAFE,IMPLEMENTED_BY}='*'")

    git_bin, git_human = validate_environment(args)
    runner = Runner(args)
    install_signal_restore(runner)
    t_start = time.monotonic()
    try:
        load_at_start = require_quiet_node(args)
        check_pinned_revs(runner)
        baseline = load_baseline_or_none(args)
        commit, dirty, repo_path = turbo_lean_commit_for(runner.bin, git_bin)
        if args.rebaseline and dirty:
            raise BenchEnvError(
                f"--rebaseline requires a clean turbo-lean tree at {repo_path}; "
                "commit or restore the tracked changes first: the committed baseline "
                "must record honest provenance (commit + dirty flag + binary hash).")
        binary_sha = hashlib.sha256(runner.bin.read_bytes()).hexdigest()
        toolchain = detect_toolchain(runner.dirs)
        h = host_id(args.machine_label)
        settings = {v: os.environ.get(v) for v in RECORDED_ENV_VARS}
        settings["git_version"] = git_human
        settings["scratch_root"] = str(runner.scratch)
        results = empty_run_result(WORKLOADS, args.trials)
        results.update({
            "turbo_lean_commit": commit, "turbo_lean_dirty": dirty,
            "turbo_lean_repo": repo_path,
            "turbo_lean_binary": {"path": str(runner.bin), "sha256": binary_sha},
            "toolchain": toolchain,
            "host": h, "settings": settings, "workload_revs": dict(runner.revs),
            "revs_pinned": (not args.skip_rev_check),
            "node": {"load1_at_start": None if load_at_start is None else round(load_at_start, 2),
                     "load1_at_end": None,
                     "busy_allowed": args.allow_busy_node},
            "args": {"trials": args.trials, "warmup": args.warmup,
                     "skip_rev_check": args.skip_rev_check},
        })
        for w in WORKLOADS:
            entry = runner.run_workload(w)
            results["workloads"][w["id"]] = entry
        verdict = compare_run(baseline, results)
        results["verdict"] = verdict
        if args.rebaseline:
            results["kind"] = "baseline"
        results["run_duration_s"] = round(time.monotonic() - t_start, 1)
        try:
            results["node"]["load1_at_end"] = round(os.getloadavg()[0], 2)
        except (OSError, AttributeError, KeyError):
            pass
        payload = json.dumps(results, indent=2)
        if args.out:
            Path(args.out).write_text(payload + "\n")
        print(payload if not args.out else f"results written to {args.out}")
        if baseline is not None:
            same_note = " (same binary)" if verdict.get("same_binary") else ""
            print(f"COMPARISON PROVENANCE: baseline commit={verdict.get('baseline_commit')} "
                  f"sha256={verdict.get('baseline_binary_sha256')} -> "
                  f"run commit={verdict.get('run_commit')} "
                  f"sha256={verdict.get('run_binary_sha256')}{same_note}")
        for cell in sorted(verdict["gates"]):
            g = verdict["gates"][cell]
            if g.get("baseline_median_ms") is None:
                continue
            print(f"  {cell}: {g['baseline_median_ms']} -> {g['new_median_ms']} ms "
                  f"({g['delta_ms']:+.1f} ms, {g['delta_pct']:+.2f}%) "
                  f"band ±{g['noise_band_ms']} ms: {g['verdict']}")
        if verdict.get("summary"):
            print(f"SUMMARY: {verdict['summary']}", flush=True)
        print(f"VERDICT: {verdict['verdict']}"
              + (f" ({verdict['skipped_reason']})" if verdict.get("skipped_reason") else "")
              + (f" regressions={verdict['regressions']}" if verdict["regressions"] else "")
              + (f" unexpected_successes={verdict['unexpected_successes']}"
                 if verdict["unexpected_successes"] else ""), flush=True)
        code = VERDICT_EXIT[verdict["verdict"]]
        if (code == 0 and args.strict_comparison
                and verdict["verdict"] in ("not_compared",
                                           "comparison_skipped_host_mismatch",
                                           "comparison_skipped_settings_mismatch")):
            code = 1
        return code
    except BenchEnvError as e:
        print(f"ENVIRONMENT ERROR (exit 4): {e}", file=sys.stderr)
        return 4
    finally:
        shutil.rmtree(runner.scratch, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
