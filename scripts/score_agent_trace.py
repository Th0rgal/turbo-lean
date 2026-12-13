"""Offline v1 replay diagnostics. The caller must independently validate the trace."""

import argparse
import json
import math
from pathlib import Path
import sys
import re
from collections import Counter
from fractions import Fraction
from itertools import combinations

if __package__:
    from . import bench_agent_trace as producer
else:
    import bench_agent_trace as producer

FormatError = producer.FormatError
require = producer._req
OFFLINE_PROMOTION_BLOCK = "offline_contract_no_independent_binding_noise_or_live_controls"
TOPOLOGY = {
    "stock_lake": ("lake_default", "lake_artifact_cache"),
    "turbo_isolated": ("per_worker_isolated",),
    "turbo_shared": ("shared_pool",),
}
POLICIES = ("csimp_policy", "audit_policy", "kernel_mode")
STATUS_FAILURE = {
    "omitted": "omitted_edits",
    "lock_error": "sqlite_lock_failures",
    "timeout": "timeouts",
    "infra_error": "infra_errors",
    "policy_refused": "policy_refused",
}

def numbers(record, positive, nonnegative=()):
    for key in (*positive, *nonnegative):
        value = record.get(key)
        require(type(value) in (float, int) and math.isfinite(value), f"invalid {key}")
        require(value > 0 if key in positive else value >= 0, f"out of range {key}")

def strings(record, keys):
    return all(isinstance(record.get(k), str) and record[k].strip() for k in keys)

def digest(value, size=64):
    return isinstance(value, str) and len(value) == size and bool(re.fullmatch("[0-9a-f]+", value))

def host(record):
    require(isinstance(record, dict) and strings(record, ("arch", "kernel", "cpu")), "bad host")
    require(type(record.get("vcpus")) is int, "bad vcpus")
    numbers(record, ("vcpus", "ram_gib"), ("swap_gib",))
    return {k: record[k] for k in ("arch", "kernel", "cpu", "vcpus", "ram_gib", "swap_gib")}

def provenance(prov, corpus):
    require(isinstance(prov, dict) and strings(prov, ("lean_toolchain", "execution_adapter")),
            "invalid provenance")
    for key in ("turbo_lean_rev", "turbo_lean_tree_sha", "corpus_rev"):
        require(digest(prov.get(key), 40), f"bad {key}")
    bins = [prov.get(f"{tool}_bin_sha256") for tool in ("lake", "lean", "turbo")]
    require(all(map(digest, bins)), "bad binary digest")
    pins = {"corpus_rev": corpus["rev"], "lean_toolchain": corpus["lean_toolchain"],
            "digest_mode": corpus["digest_mode"]}
    reasons = {f"{key}_mismatch" for key, value in pins.items() if prov.get(key) != value}
    if len(set(bins)) != 3:
        reasons.add("non_distinct_bin_sha256")
    return host(prov.get("host")), reasons

def classify(check, edit, limit):
    """Return overlapping causes. Only a clean, error-free expected answer passes."""
    status, error = check.get("status"), check.get("error_code")
    require(isinstance(status, str) and status in (*STATUS_FAILURE, "verified", "proof_rejected"),
            "invalid status")
    require(isinstance(error, str) and type(check.get("soundness_clean")) is bool,
            "invalid error_code or soundness_clean")
    causes = set()
    if status != edit["expected_status"]:
        causes.add(STATUS_FAILURE.get(status, "wrong_answers"))
    if not check["soundness_clean"]:
        causes.add("wrong_answers")
    if error in ("SQLITE_BUSY", "SQLITE_LOCKED", "lock_error"):
        causes.add("sqlite_lock_failures")
    elif error and status not in STATUS_FAILURE:
        causes.add(STATUS_FAILURE.get(error, "infra_errors"))
    if check["latency_s"] > limit:
        causes.add("invalid_latencies")
    if (check.get("applied_before_sha256") != edit["before_sha256"]
            or check.get("applied_after_sha256") != edit["after_sha256"]):
        causes.add("omitted_edits")
    if check.get("post_edit_reset_sha256") != edit["before_sha256"]:
        causes.add("dirty_edit_resets")
    return causes

def check_round(rnd, index, entry, trace, slots, reasons):
    workers, arm = entry["workers"], entry["arm"]
    require(isinstance(rnd, dict) and producer._strict_eq(rnd.get("round_index"), index), "bad round index")
    numbers(rnd, ("wall_s", "peak_rss_mib"), ("cpu_s", "mem_available_min_mib", "disk_free_min_gib"))
    if rnd["cpu_s"] == 0:
        reasons.add("zero_cpu_time")
    reset, iso = rnd.get("reset"), rnd.get("isolation")
    require(isinstance(reset, dict) and isinstance(iso, dict), "bad reset or isolation")
    tree = trace["corpus"]["base_tree_sha256"]
    if not (reset.get("pre_clean_tree_sha256") == reset.get("post_clean_tree_sha256") == tree
            and reset.get("cache_reset_verified") is True
            and type(reset.get("stale_artifacts_found")) is int and reset["stale_artifacts_found"] == 0):
        reasons.add("reset_failed")
    if not (type(iso.get("cross_worker_leakage")) is int and iso["cross_worker_leakage"] == 0
            and iso.get("workspace_paths_disjoint") is True and iso.get("pollution_probe_ok") is True
            and (arm == "stock_lake" or iso.get("sqlite_integrity_ok") is True)):
        reasons.add("isolation_failed")
    if not producer._strict_eq(rnd.get("dispatch_order"), trace["dispatch_order"]):
        reasons.add("dispatch_order_mismatch")
    require(isinstance(rnd.get("checks"), list), "bad checks")
    checks, service = {}, Counter()
    wall = Fraction(str(rnd["wall_s"]))  # Sum decoded decimal durations exactly, without epsilon.
    for check in rnd["checks"]:
        require(isinstance(check, dict), "bad check")
        slot, worker = check.get("slot"), check.get("worker_id")
        require(type(slot) is int and slot in slots and slot not in checks,
                "unknown or duplicate slot")
        require(type(worker) is int and 0 <= worker < workers, "invalid worker")
        numbers(check, (), ("latency_s",))
        checks[slot] = check
        if check.get("status") != "omitted":
            service[worker] += Fraction(str(check["latency_s"]))
    for worker, elapsed in service.items():
        if elapsed > wall:
            reasons.add(f"service_exceeds_wall:round_{index}:worker_{worker}")
    if len(service) != workers:
        reasons.add(f"worker_coverage:round_{index}")
    return checks, len(service)

def ratio(a, b):
    value = a / b
    require(math.isfinite(value) and (a == 0 or value != 0), "unrepresentable ratio")
    return value

def resources(rounds):
    wall = math.fsum(r["wall_s"] for r in rounds)
    return {
        "rounds": len(rounds), "wall_s": wall, "wall_s_per_round": ratio(wall, len(rounds)),
        "cpu_s": math.fsum(r["cpu_s"] for r in rounds),
        "peak_rss_mib": max(r["peak_rss_mib"] for r in rounds),
        "mem_available_min_mib": min(r["mem_available_min_mib"] for r in rounds),
        "disk_free_min_gib": min(r["disk_free_min_gib"] for r in rounds),
    }

def tail(values):
    values.sort()

    def percentile(q):
        if not values:
            return None
        index = (len(values) - 1) * q
        lo, hi = math.floor(index), math.ceil(index)
        return values[lo] + (values[hi] - values[lo]) * (index - lo)

    return {"p50_s": percentile(.5), "p95_s": percentile(.95),
            "p99_s": percentile(.99), "max_s": percentile(1)}

def score_cell(entry, trace, slots, pins, ram_gib):
    rounds = entry["rounds"]
    reasons = pins.copy()
    if len(rounds) < trace["min_rounds"]:
        reasons.add("insufficient_rounds")
    buckets = (*STATUS_FAILURE.values(), "invalid_controls", "wrong_answers",
               "dirty_edit_resets", "invalid_latencies")
    counts = Counter(dict.fromkeys(buckets, 0))
    latencies, failures, coverage = [], [], []
    verified = 0
    for index, rnd in enumerate(rounds):
        checks, active = check_round(rnd, index, entry, trace, slots, reasons)
        coverage.append(active)
        limit = min(rnd["wall_s"], entry["settings"]["timeout_s"])
        failed = set()
        for slot, edit in slots.items():
            check = checks.get(slot)
            causes = classify(check, edit, limit) if check else {"omitted_edits"}
            if check and check["status"] != "omitted":
                latencies.append(check["latency_s"])
            if not causes:
                verified += edit["role"] == "valid_edit"
                continue
            reasons.add("nonzero_failures")
            failed.add(slot)
            counts.update(causes)
            if edit["role"] != "valid_edit":
                counts["invalid_controls"] += 1
                reasons.add("invalid_controls")
            if "dirty_edit_resets" in causes:
                reasons.add("reset_failed")
            if edit["role"] == "pollution_probe":
                reasons.add("isolation_failed")
        failures.append(failed)
    expected = len(rounds) * sum(e["role"] == "valid_edit" for e in slots.values())
    if verified != expected:
        reasons.add("incomplete_valid_edits")
    totals = resources(rounds)
    if Fraction(totals["peak_rss_mib"]) > Fraction(ram_gib) * 1024:
        reasons.add("private_rss_exceeds_ram")
    return {
        "workers": entry["workers"], "arm": entry["arm"], "distinct_workers_active": coverage,
        "arm_valid": not reasons, "invalid_reasons": sorted(reasons),
        "controls_ok": not counts["invalid_controls"], "isolation_ok": "isolation_failed" not in reasons,
        "reset_ok": reasons.isdisjoint({"cold_reset_disabled", "reset_failed"}), "provenance_ok": not pins,
        "verified_valid_edits": verified, "expected_valid_edits": expected,
        "successes_per_machine_hour": ratio(verified * 3600, totals["wall_s"]),
        "successes_per_cpu_hour": None if "zero_cpu_time" in reasons else ratio(verified * 3600, totals["cpu_s"]),
        "failures": {**counts, "total_failures": sum(map(len, failures)),
                     "failed_slots_stable": sorted(set.intersection(*failures))},
        "tail": tail(latencies), "resources": totals,
    }

def cell_pins(entry, prov, expected_host, global_errors, seen, drift):
    arm, settings = entry["arm"], entry.get("settings")
    require(isinstance(settings, dict) and digest(settings.get("bin_sha256")), "bad settings")
    numbers(settings, ("timeout_s", "max_memory_mb"))
    for key in ("cold_reset_each_round", "forbid_sorry", "forbid_native_decide", "policy_bypass"):
        require(type(settings.get(key)) is bool, f"invalid {key}")
    errors = global_errors.copy()
    if not settings["cold_reset_each_round"]:
        errors.add("cold_reset_disabled")
    if settings["policy_bypass"] or not (settings["forbid_sorry"] and settings["forbid_native_decide"]):
        errors.add("unsafe_or_bypassed_policy")
    actual_host = host(entry["host"]) if "host" in entry else expected_host
    if actual_host != expected_host:
        errors.add("host_mismatch")
    binary = "lake_bin_sha256" if arm == "stock_lake" else "turbo_bin_sha256"
    if settings["bin_sha256"] != prov[binary]:
        errors.add("bin_sha256_mismatch")
    if settings.get("cache_topology") not in TOPOLOGY[arm]:
        errors.add("invalid_cache_topology")

    def match(label, value):
        if seen.setdefault(label, value) != value:
            drift.add(label)

    match("ladder_drift:host", actual_host)
    match("ladder_drift:rounds", len(entry["rounds"]))
    for key in ("timeout_s", "max_memory_mb", "cold_reset_each_round"):
        match(f"ladder_drift:{key}", settings[key])
    for key in ("cache_topology", "bin_sha256"):
        match(f"arm_drift:{arm}:{key}", settings.get(key))
    if arm != "stock_lake":
        if not strings(settings, POLICIES):
            errors.add("missing_turbo_policy_pins")
        for key in (*POLICIES, "bin_sha256"):
            match(f"turbo_drift:{key}", settings.get(key))
    return errors

def compare(candidate, baseline, drift, blocks):
    def result(verdict, reasons, **metrics):
        return {"verdict": verdict, "can_claim_win": False, "reasons": sorted(reasons),
                "promotion_blocked_reasons": blocks + sorted(reasons), **metrics}

    if not candidate or not baseline:
        return result("missing_arm", ["missing_arm"])
    invalid = [name for name, cell in (("candidate", candidate), ("baseline", baseline))
               if not cell["arm_valid"]]
    if invalid and not any(label.startswith("ladder_drift:") for label in drift):
        reasons = set(candidate["invalid_reasons"] + baseline["invalid_reasons"])
        return result("invalid_both" if len(invalid) == 2 else "invalid_" + invalid[0], reasons)
    if drift:
        return result("incomparable", drift)
    # Valid matched cells have identical successful edit counts.
    a, b = candidate["resources"]["wall_s"], baseline["resources"]["wall_s"]
    direction = "faster" if a < b else "slower" if a > b else "tie"
    delta = ratio(a - b, b) * 100
    require(math.isfinite(delta), "wall delta overflow")
    return result(f"diagnostic_{direction}", [], diagnostic_direction=direction,
                  speedup=ratio(b, a), wall_delta_pct=delta)

def score_run(trace: dict, run: dict, *, allow_synthetic: bool = False) -> dict:
    """Score a decoded run against a validated v1 trace. Never authorizes promotion.

    latency_s measures active check service excluding queue time, one serial slot per worker.
    peak_rss_mib is the largest sampled private resident size of any one worker process
    in the round (private resident bytes / 2**20, excluding shared pages and swap).
    max_memory_mb only pins per-check configuration. Replay cannot prove enforcement,
    measurement accuracy, unsampled peaks or concurrent execution.
    total_failures counts failed or missing (round, slot) pairs once. Causes overlap.
    """
    try:
        require(allow_synthetic is (not trace["corpus_bound"]), "trace binding mode mismatch")
        return _score(trace, run)
    except OverflowError as exc:
        raise FormatError("numeric overflow in replay") from exc

def _score(trace, run):
    require(isinstance(run, dict) and run.get("schema") == "turbo_lean_agent_run_v1"
            and run.get("trace_sha256") == trace["trace_sha256"], "bad run schema or trace digest")
    require(isinstance(run.get("runs"), list) and run["runs"], "missing runs")
    prov = run.get("provenance")
    expected_host, global_errors = provenance(prov, trace["corpus"])
    errors, seen, drift = global_errors.copy(), {}, set()
    slots = {edit["slot"]: edit for edit in trace["edits"]}
    arms = trace["arms"]
    cells = {str(w): {} for w in trace["worker_ladder"]}
    blocks = [OFFLINE_PROMOTION_BLOCK]
    if not trace["corpus_bound"]:
        blocks.append("synthetic_unbound")
    for entry in run["runs"]:
        require(isinstance(entry, dict), "bad cell")
        w, arm = entry.get("workers"), entry.get("arm")
        require(type(w) is int and w in trace["worker_ladder"] and arm in arms, "bad workers or arm")
        require(arm not in cells[str(w)], "duplicate cell")
        require(isinstance(entry.get("rounds"), list) and entry["rounds"], "bad rounds")
        pins = cell_pins(entry, prov, expected_host, global_errors, seen, drift)
        errors.update(pins)
        cells[str(w)][arm] = score_cell(entry, trace, slots, pins, expected_host["ram_gib"])
    errors.update(drift)
    missing = [{"workers": int(w), "arm": a} for w, row in cells.items() for a in arms if a not in row]
    comparisons = {
        w: {f"{a}_vs_{b}": compare(row.get(a), row.get(b), drift, blocks) for b, a in combinations(arms, 2)}
        for w, row in cells.items()
    }
    valid = all(cell["arm_valid"] for row in cells.values() for cell in row.values())
    return {
        "schema": "turbo_lean_agent_score_v1", "trace_sha256": trace["trace_sha256"],
        "corpus_bound": trace["corpus_bound"], "digest_mode": trace["corpus"]["digest_mode"],
        "promotion_claims_enabled": False, "promotion_blocked_reasons": blocks,
        "contract_ok": valid and not missing and not errors, "ladder_complete": not missing,
        "provenance_ok": not errors, "provenance_reasons": sorted(errors),
        "missing_cells": missing, "cells": cells, "comparisons": comparisons,
    }

def main(argv=None):
    parser = argparse.ArgumentParser(description="Offline diagnostics only", allow_abbrev=False)
    parser.add_argument("--trace", type=Path, required=True)
    parser.add_argument("--run", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--corpus-dir", type=Path)
    mode.add_argument("--allow-synthetic", action="store_true", help="unbound diagnostics only")
    args = parser.parse_args(argv)
    try:
        trace = producer.load_json_strict(args.trace)
        producer.verify_trace(trace, corpus_dir=args.corpus_dir, allow_synthetic=args.allow_synthetic)
        run = producer.load_json_strict(args.run)
        json.dumps(run, allow_nan=False)  # Reject overflowing exponents even in unused fields.
        report = score_run(trace, run, allow_synthetic=args.allow_synthetic)
        print(json.dumps(report, allow_nan=False, sort_keys=True))
        return 0 if report["contract_ok"] else 1
    except (ValueError, OSError, RecursionError) as exc:
        print(f"format error: {exc}", file=sys.stderr)
        return 2

if __name__ == "__main__":
    raise SystemExit(main())
