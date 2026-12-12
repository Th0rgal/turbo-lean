#!/usr/bin/env python3
"""Deterministic matched edit-trace producer & fail-closed offline oracle (Program B).

CLI: freeze | verify-trace | replay | run (deferred live process adapter).
Exit codes: 0 contract valid (diagnostics only; promotion disabled), 1 gate failed, 2 malformed/usage.
"""
from __future__ import annotations
import argparse, hashlib, json, math, subprocess, sys
from pathlib import Path
from typing import Any

TRACE_SCHEMA, RUN_SCHEMA, REPORT_SCHEMA = "turbo_lean_agent_trace_v1", "turbo_lean_agent_run_v1", "turbo_lean_agent_score_v1"
WORKER_LADDER, ARMS = (1, 4, 8, 16, 32, 64), ("stock_lake", "turbo_isolated", "turbo_shared")
ARM_PAIRS = (("turbo_isolated", "stock_lake"), ("turbo_shared", "stock_lake"), ("turbo_shared", "turbo_isolated"))
EXPECTED_TOPOLOGY = {"stock_lake": ("lake_default", "lake_artifact_cache"), "turbo_isolated": ("per_worker_isolated",), "turbo_shared": ("shared_pool",)}
EXPECTED_STATUS = {"valid_edit": "verified", "broken_proof": "proof_rejected", "repaired_control": "verified", "pollution_probe": "verified"}
VALID_STATUSES = frozenset({"verified", "proof_rejected", "policy_refused", "lock_error", "timeout", "infra_error", "omitted"})
PINNED_CORPUS = {"name": "batteries", "repo": "leanprover-community/batteries", "rev": "66e469188fe07963e5cf666c7d4433f45b8131c5", "lean_toolchain": "leanprover/lean4:v4.35.0"}
PROMOTION_MIN_ROUNDS, OFFLINE_PROMOTION_BLOCK = 5, "offline_contract_no_independent_binding_noise_or_live_controls"
BASE_SLOTS = (*((f"Batteries.Data.{m}.Lemmas", "independent") for m in ("Nat", "Fin", "Array", "DList", "AssocList", "Range", "String", "BitVec", "Float", "List")), *(("Batteries.Data.Vector.Lemmas", "overlap-A"),) * 3, *(("Batteries.Data.UnionFind.Lemmas", "overlap-B"),) * 2)
BROKEN_MODULE, POLLUTION_MODULE = "Batteries.Data.BinomialHeap.Lemmas", "Batteries.Data.Range.Lemmas"
PINNED_MODULES = frozenset({m for m, _ in BASE_SLOTS} | {BROKEN_MODULE, POLLUTION_MODULE})
_FAIL_BUCKETS = ("policy_refused", "omitted_edits", "wrong_answers", "invalid_controls", "sqlite_lock_failures", "timeouts", "infra_errors")
_STATUS_BUCKET = {"policy_refused": "policy_refused", "timeout": "timeouts", "infra_error": "infra_errors"}

class FormatError(ValueError): pass
def _req(cond: bool, msg: str) -> None:
    if not cond: raise FormatError(msg)
def _is_int(v: Any) -> bool: return isinstance(v, int) and not isinstance(v, bool)
def _is_num(v: Any) -> bool: return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v)
def _is_hex(v: Any, n: int) -> bool: return isinstance(v, str) and len(v) == n and all(c in "0123456789abcdef" for c in v)
def _sha256(data: bytes) -> str: return hashlib.sha256(data).hexdigest()
def _stub_bytes(rel: str) -> bytes: return f"-- pinned_stub:{PINNED_CORPUS['rev']}:{rel}\n".encode()
def _req_nums(d: dict[str, Any], pos: tuple[str, ...], nonneg: tuple[str, ...], ctx: str) -> None:
    _req(all(_is_num(d.get(k)) and d[k] > 0 for k in pos) and all(_is_num(d.get(k)) and d[k] >= 0 for k in nonneg), f"bad numbers in {ctx}")
def canonical_trace_digest(trace: dict[str, Any]) -> str:
    return _sha256(json.dumps({k: v for k, v in trace.items() if k != "trace_sha256"}, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8"))

def load_json_strict(path: Path) -> dict[str, Any]:
    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _req(k not in out, f"duplicate JSON key: {k}")
            out[k] = v
        return out
    try: data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_no_dup, parse_constant=lambda t: (_ for _ in ()).throw(FormatError(f"non-finite JSON: {t}")))
    except FormatError: raise
    except Exception as exc: raise FormatError(f"failed to parse {path}: {exc}") from exc
    _req(isinstance(data, dict), f"{path} root must be a JSON object")
    return data

def _pct(vals: list[float], q: float) -> float | None:
    if not vals: return None
    i = (len(vals) - 1) * q
    return round(vals[math.floor(i)] + (vals[math.ceil(i)] - vals[math.floor(i)]) * (i - math.floor(i)), 6)

def build_trace(waves: int = 4, min_rounds: int = PROMOTION_MIN_ROUNDS, corpus_dir: Path | None = None) -> dict[str, Any]:
    _req(_is_int(waves) and waves >= 1 and _is_int(min_rounds) and min_rounds >= 1, "waves/min_rounds must be >= 1")
    root, base_bytes, edits = (corpus_dir.resolve() if corpus_dir is not None else None), {}, []
    if root is not None:
        tc = root / "lean-toolchain"
        _req(tc.is_file() and tc.read_text(encoding="utf-8").strip() == PINNED_CORPUS["lean_toolchain"], "corpus lean-toolchain pin drift")
        if (root / ".git").exists():
            rev = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True, check=False)
            _req(rev.returncode == 0 and rev.stdout.strip() == PINNED_CORPUS["rev"], "corpus git rev pin drift")
    def _add(wave: int, mod: str, grp: str, kind: str, snip: str, pair_slot: int | None = None) -> int:
        sid, rel = len(edits) + 1, mod.replace(".", "/") + ".lean"
        if rel not in base_bytes:
            if root is not None:
                p = (root / rel).resolve()
                _req(p.is_file() and p.is_relative_to(root), f"missing corpus file: {rel}")
                base_bytes[rel] = p.read_bytes()
            else: base_bytes[rel] = _stub_bytes(rel)
        b_raw, s_raw = base_bytes[rel], snip.encode("utf-8")
        edits.append({"slot": sid, "wave": wave, "module": mod, "rel_path": rel, "group": grp, "kind": kind, "expected_status": EXPECTED_STATUS[kind], "pair_slot": pair_slot, "snippet": snip, "before_sha256": _sha256(b_raw), "after_sha256": _sha256(b_raw + s_raw), "patch_sha256": _sha256(s_raw)})
        return sid
    for w in range(waves):
        for i, (mod, grp) in enumerate(BASE_SLOTS, start=1): _add(w, mod, grp, "valid_edit", f"\ntheorem _tl_agent_w{w}_e{i} : True := trivial\n")
        b_sid = _add(w, BROKEN_MODULE, "control-broken", "broken_proof", f"\ntheorem _tl_agent_w{w}_broken : False := by trivial\n")
        _add(w, BROKEN_MODULE, "control-repaired", "repaired_control", f"\ntheorem _tl_agent_w{w}_repaired : True := trivial\n", b_sid)
    _add(waves, POLLUTION_MODULE, "control-pollution", "pollution_probe", "\n-- _tl_pollution_clean\n")
    rank = {"overlap-A": 0, "overlap-B": 1, "independent": 2, "control-broken": 3, "control-repaired": 4, "control-pollution": 5}
    manifest = "\n".join(f"{p}:{_sha256(base_bytes[p])}" for p in sorted(base_bytes))
    trace: dict[str, Any] = {"schema": TRACE_SCHEMA, "frozen_before_run": True, "identical_across_arms_and_workers": True, "cold_reset_each_round": True, "worker_ladder": list(WORKER_LADDER), "arms": list(ARMS), "min_rounds": min_rounds, "edits": edits, "corpus": {**PINNED_CORPUS, "digest_mode": "corpus_files" if root else "spec_stub", "base_tree_sha256": _sha256(manifest.encode())}, "dispatch_order": [e["slot"] for e in sorted(edits, key=lambda e: (rank[e["group"]], e["wave"], e["slot"]))]}
    trace["trace_sha256"] = canonical_trace_digest(trace)
    verify_trace(trace)
    return trace

def verify_trace(trace: dict[str, Any]) -> dict[str, Any]:
    _req(trace.get("schema") == TRACE_SCHEMA and all(trace.get(f) is True for f in ("frozen_before_run", "identical_across_arms_and_workers", "cold_reset_each_round")) and trace.get("worker_ladder") == list(WORKER_LADDER) and trace.get("arms") == list(ARMS) and _is_int(trace.get("min_rounds")) and trace["min_rounds"] >= 1, "invalid trace header")
    c, digest, edits = trace.get("corpus"), trace.get("trace_sha256"), trace.get("edits")
    _req(isinstance(c, dict) and all(c.get(k) == v for k, v in PINNED_CORPUS.items()) and c.get("digest_mode") in ("corpus_files", "spec_stub") and _is_hex(c.get("base_tree_sha256"), 64), "corpus pin drift or invalid corpus")
    _req(_is_hex(digest, 64) and digest == canonical_trace_digest(trace) and isinstance(edits, list) and len(edits) >= max(WORKER_LADDER), "bad trace digest or edit count")
    slots, counts, paired, rel_before, groups = {}, {k: 0 for k in EXPECTED_STATUS}, set(), {}, set()
    for e in edits:
        _req(isinstance(e, dict) and _is_int(e.get("slot")) and e["slot"] >= 1 and e["slot"] not in slots and _is_int(e.get("wave")) and e["wave"] >= 0, "bad/dup slot")
        kind, mod, rel, snip = e.get("kind"), e.get("module"), e.get("rel_path"), e.get("snippet")
        _req(kind in EXPECTED_STATUS and e.get("expected_status") == EXPECTED_STATUS[kind] and mod in PINNED_MODULES and rel == mod.replace(".", "/") + ".lean" and isinstance(snip, str) and all(_is_hex(e.get(k), 64) for k in ("before_sha256", "after_sha256", "patch_sha256")) and _sha256(snip.encode("utf-8")) == e["patch_sha256"] and (kind == "pollution_probe" or e["before_sha256"] != e["after_sha256"]), f"bad edit {e['slot']}")
        if c["digest_mode"] == "spec_stub":
            sb = _stub_bytes(rel)
            _req(e["before_sha256"] == _sha256(sb) and e["after_sha256"] == _sha256(sb + snip.encode("utf-8")), f"spec_stub hash drift {e['slot']}")
        _req(rel_before.setdefault(rel, e["before_sha256"]) == e["before_sha256"], f"inconsistent base hash for {rel}")
        slots[e["slot"]], counts[kind] = e, counts[kind] + 1
        groups.add(e.get("group"))
    manifest = "\n".join(f"{p}:{rel_before[p]}" for p in sorted(rel_before))
    _req(c["base_tree_sha256"] == _sha256(manifest.encode()) and all(counts[k] >= 1 for k in EXPECTED_STATUS) and {"independent", "overlap-A", "overlap-B"} <= groups, "base_tree_sha256 drift or missing kinds/groups")
    for e in (x for x in edits if x["kind"] == "repaired_control"):
        ps = e.get("pair_slot")
        tgt = slots.get(ps) if _is_int(ps) else None
        _req(bool(tgt) and tgt["kind"] == "broken_proof" and tgt["module"] == e["module"] and tgt["rel_path"] == e["rel_path"], f"bad pair {e['slot']}")
        paired.add(ps)
    order = trace.get("dispatch_order")
    _req(all(e["slot"] in paired for e in edits if e["kind"] == "broken_proof") and isinstance(order, list) and len(order) == len(slots) and all(_is_int(s) for s in order) and set(order) == set(slots), "unpaired broken_proof or bad dispatch_order")
    return {"ok": True, "trace_sha256": digest, "slots": slots, "counts": counts}

def _check_host(h: Any) -> dict[str, Any]:
    _req(isinstance(h, dict) and all(isinstance(h.get(k), str) and h[k] for k in ("arch", "kernel", "cpu")) and _is_int(h.get("vcpus")) and h["vcpus"] >= 1, "invalid host")
    _req_nums(h, ("ram_gib",), ("swap_gib",), "host")
    return {k: h[k] for k in ("arch", "kernel", "cpu", "vcpus", "ram_gib", "swap_gib")}

def _score_cell(entry: dict[str, Any], trace: dict[str, Any], slots: dict[int, dict[str, Any]], prov: dict[str, Any], prov_reasons: list[str]) -> dict[str, Any]:
    w, arm, st, rounds = entry.get("workers"), entry.get("arm"), entry.get("settings"), entry.get("rounds")
    _req(_is_int(w) and w in WORKER_LADDER and arm in ARMS and isinstance(st, dict) and isinstance(rounds, list) and bool(rounds), f"bad cell {(w, arm)}")
    _req_nums(st, ("timeout_s", "max_memory_mb"), (), f"settings {(w, arm)}")
    _req(_is_hex(st.get("bin_sha256"), 64) and all(isinstance(st.get(k), bool) for k in ("cold_reset_each_round", "forbid_sorry", "forbid_native_decide", "policy_bypass")), f"bad settings {(w, arm)}")
    host, exp_bin = (_check_host(entry["host"]) if "host" in entry else prov["host"]), (prov["lake_bin_sha256"] if arm == "stock_lake" else prov["turbo_bin_sha256"])
    reasons = list(prov_reasons) + [t for ok, t in ((st["bin_sha256"] == exp_bin, "bin_sha256_mismatch"), (st.get("cache_topology") in EXPECTED_TOPOLOGY[arm], "invalid_cache_topology"), (st["cold_reset_each_round"], "cold_reset_disabled"), (st["forbid_sorry"] and st["forbid_native_decide"] and not st["policy_bypass"], "unsafe_or_bypassed_policy"), (arm == "stock_lake" or all(isinstance(st.get(k), str) and st[k] for k in ("csimp_policy", "audit_policy", "kernel_mode")), "missing_turbo_policy_pins"), (len(rounds) >= trace["min_rounds"], "insufficient_rounds")) if not ok]
    fails, lats, round_failed = {k: 0 for k in _FAIL_BUCKETS}, [], []
    verified_valid, wall_s, cpu_s, peak_rss, mem_min, disk_min = 0, 0.0, 0.0, 0.0, math.inf, math.inf
    controls_ok, isolation_ok, reset_ok, base_tree = True, True, True, trace["corpus"]["base_tree_sha256"]
    for r_idx, rnd in enumerate(rounds):
        _req(isinstance(rnd, dict) and _is_int(rnd.get("round_index")) and rnd["round_index"] == r_idx, f"bad round_index {(w, arm)}")
        _req_nums(rnd, ("wall_s", "peak_rss_mib"), ("cpu_s", "mem_available_min_mib", "disk_free_min_gib"), f"round {(w, arm)} r{r_idx}")
        wall_s, cpu_s, peak_rss, mem_min, disk_min = wall_s + float(rnd["wall_s"]), cpu_s + float(rnd["cpu_s"]), max(peak_rss, float(rnd["peak_rss_mib"])), min(mem_min, float(rnd["mem_available_min_mib"])), min(disk_min, float(rnd["disk_free_min_gib"]))
        rst, iso, checks = rnd.get("reset"), rnd.get("isolation"), rnd.get("checks")
        _req(isinstance(rst, dict) and isinstance(iso, dict) and isinstance(checks, list), f"missing blocks {(w, arm)} r{r_idx}")
        reset_ok = reset_ok and rst.get("pre_clean_tree_sha256") == base_tree and rst.get("post_clean_tree_sha256") == base_tree and rst.get("cache_reset_verified") is True and _is_int(rst.get("stale_artifacts_found")) and rst["stale_artifacts_found"] == 0
        isolation_ok = isolation_ok and _is_int(iso.get("cross_worker_leakage")) and iso["cross_worker_leakage"] == 0 and iso.get("workspace_paths_disjoint") is True and iso.get("pollution_probe_ok") is True and (arm == "stock_lake" or iso.get("sqlite_integrity_ok") is True)
        if rnd.get("dispatch_order") != trace["dispatch_order"]: reasons.append("dispatch_order_mismatch")
        seen, failed_here = set(), set()
        for chk in checks:
            _req(isinstance(chk, dict), "check must be object")
            sid, wid, status, err = chk.get("slot"), chk.get("worker_id"), chk.get("status"), chk.get("error_code", "")
            _req(_is_int(sid) and sid in slots and sid not in seen and _is_int(wid) and 0 <= wid < w and status in VALID_STATUSES and _is_num(chk.get("latency_s")) and chk["latency_s"] >= 0 and isinstance(chk.get("soundness_clean"), bool) and isinstance(err, str), f"bad check {sid}")
            seen.add(sid)
            if status != "omitted": lats.append(float(chk["latency_s"]))
            edit, ok = slots[sid], False
            kind = edit["kind"]
            applied, edit_reset = (chk.get("applied_before_sha256") == edit["before_sha256"] and chk.get("applied_after_sha256") == edit["after_sha256"]), chk.get("post_edit_reset_sha256") == edit["before_sha256"]
            reset_ok = reset_ok and edit_reset
            if status == "omitted" or not applied: fails["omitted_edits"] += 1
            else:
                fails["sqlite_lock_failures"] += int(status == "lock_error" or err == "SQLITE_BUSY")
                if status in _STATUS_BUCKET and err != "SQLITE_BUSY": fails[_STATUS_BUCKET[status]] += 1
                if kind == "broken_proof":
                    bad_err = any(tok in err.lower() for tok in ("sqlite", "busy", "policy", "csimp", "audit", "refus", "timeout"))
                    ok, fails["wrong_answers"] = (status == "proof_rejected" and edit_reset and not bad_err), fails["wrong_answers"] + int(status == "verified")
                else:
                    ok = status == "verified" and chk["soundness_clean"] and edit_reset and err == ""
                    verified_valid += int(ok and kind == "valid_edit")
                    fails["wrong_answers"] += int(status == "proof_rejected" or (status == "verified" and not chk["soundness_clean"]))
                    fails["infra_errors"] += int(status == "verified" and err not in ("", "SQLITE_BUSY"))
            if not ok:
                failed_here.add(sid)
                if kind != "valid_edit": controls_ok, fails["invalid_controls"], isolation_ok = False, fails["invalid_controls"] + 1, isolation_ok and kind != "pollution_probe"
        missing = set(slots) - seen
        if missing:
            ctrl_miss = sum(1 for s in missing if slots[s]["kind"] != "valid_edit")
            fails["omitted_edits"], fails["invalid_controls"] = fails["omitted_edits"] + len(missing), fails["invalid_controls"] + ctrl_miss
            failed_here.update(missing)
            controls_ok, isolation_ok = controls_ok and ctrl_miss == 0, isolation_ok and not any(slots[s]["kind"] == "pollution_probe" for s in missing)
        round_failed.append(failed_here)
    exp_valid, total_fail = sum(1 for e in slots.values() if e["kind"] == "valid_edit") * len(rounds), sum(fails.values())
    reasons = sorted(set(reasons + [t for ok, t in ((controls_ok, "invalid_controls"), (isolation_ok, "isolation_failed"), (reset_ok, "reset_failed"), (verified_valid == exp_valid, "incomplete_valid_edits"), (total_fail == 0, "nonzero_failures")) if not ok]))
    lats.sort()
    return {"workers": w, "arm": arm, "arm_valid": not reasons, "invalid_reasons": reasons, "controls_ok": controls_ok, "isolation_ok": isolation_ok, "reset_ok": reset_ok, "provenance_ok": not prov_reasons and "bin_sha256_mismatch" not in reasons, "verified_valid_edits": verified_valid, "expected_valid_edits": exp_valid, "successes_per_machine_hour": round(verified_valid * 3600.0 / wall_s, 3), "successes_per_cpu_hour": round(verified_valid * 3600.0 / cpu_s, 3) if cpu_s > 0 else None, "failures": {**fails, "total_failures": total_fail, "failed_slots_stable": sorted(set.intersection(*round_failed))}, "tail": {"p50_s": _pct(lats, 0.50), "p95_s": _pct(lats, 0.95), "p99_s": _pct(lats, 0.99), "max_s": _pct(lats, 1.00)}, "resources": {"rounds": len(rounds), "wall_s": round(wall_s, 6), "wall_s_per_round": round(wall_s / len(rounds), 6), "cpu_s": round(cpu_s, 6), "peak_rss_mib": round(peak_rss, 3), "mem_available_min_mib": mem_min, "disk_free_min_gib": disk_min}, "_cmp": {"host": host, "rounds": len(rounds), "timeout_s": st["timeout_s"], "max_memory_mb": st["max_memory_mb"], "cold_reset_each_round": st["cold_reset_each_round"], "cache_topology": st.get("cache_topology"), "csimp_policy": st.get("csimp_policy"), "audit_policy": st.get("audit_policy"), "kernel_mode": st.get("kernel_mode"), "bin_sha256": st["bin_sha256"]}}

def score_run(trace: dict[str, Any], run: dict[str, Any]) -> dict[str, Any]:
    tv, prov, entries = verify_trace(trace), run.get("provenance"), run.get("runs")
    _req(run.get("schema") == RUN_SCHEMA and run.get("trace_sha256") == tv["trace_sha256"] and isinstance(entries, list) and bool(entries), "bad run header/runs")
    _req(isinstance(prov, dict) and all(_is_hex(prov.get(k), 40) for k in ("turbo_lean_rev", "turbo_lean_tree_sha", "corpus_rev")) and all(_is_hex(prov.get(k), 64) for k in ("lake_bin_sha256", "lean_bin_sha256", "turbo_bin_sha256")) and all(isinstance(prov.get(k), str) and prov[k] for k in ("lean_toolchain", "execution_adapter")), "invalid provenance")
    prov_norm = {**prov, "host": _check_host(prov.get("host"))}
    prov_reasons = [t for ok, t in ((prov["corpus_rev"] == trace["corpus"]["rev"], "corpus_rev_mismatch"), (prov["lean_toolchain"] == trace["corpus"]["lean_toolchain"], "lean_toolchain_mismatch"), (prov.get("digest_mode") == trace["corpus"]["digest_mode"], "digest_mode_mismatch"), (len({prov["lake_bin_sha256"], prov["lean_bin_sha256"], prov["turbo_bin_sha256"]}) == 3, "non_distinct_bin_sha256")) if not ok]
    cells: dict[tuple[int, str], dict[str, Any]] = {}
    for entry in entries:
        _req(isinstance(entry, dict), "run entry must be object")
        cell = _score_cell(entry, trace, tv["slots"], prov_norm, prov_reasons)
        key = (cell["workers"], cell["arm"])
        _req(key not in cells, f"duplicate cell: {key}")
        cells[key] = cell
    all_cells = list(cells.values())
    drift = sorted({f"ladder_drift:{k}" for k in ("host", "rounds", "timeout_s", "max_memory_mb", "cold_reset_each_round") if len({json.dumps(c["_cmp"][k], sort_keys=True) for c in all_cells}) > 1} | {f"arm_drift:{a}:{k}" for a in ARMS for k in ("cache_topology", "bin_sha256") if len({c["_cmp"][k] for c in all_cells if c["arm"] == a}) > 1} | {f"turbo_drift:{k}" for k in ("csimp_policy", "audit_policy", "kernel_mode", "bin_sha256") if len({c["_cmp"][k] for c in all_cells if c["arm"] != "stock_lake"}) > 1})
    promo_blocks = [OFFLINE_PROMOTION_BLOCK] + (["synthetic_spec_stub"] if trace["corpus"]["digest_mode"] != "corpus_files" else []) + (["fewer_than_5_rounds"] if trace["min_rounds"] < PROMOTION_MIN_ROUNDS or any(c["resources"]["rounds"] < PROMOTION_MIN_ROUNDS for c in all_cells) else [])
    comparisons, all_cmp = {}, True
    for w in WORKER_LADDER:
        w_cmp = {}
        for ca, ba in ARM_PAIRS:
            cname, cand, base = f"{ca}_vs_{ba}", cells.get((w, ca)), cells.get((w, ba))
            if cand is None or base is None: all_cmp, w_cmp[cname] = False, {"verdict": "missing_arm", "can_claim_win": False, "reasons": ["missing_arm"], "promotion_blocked_reasons": sorted(set(promo_blocks + ["missing_arm"]))}
            else:
                keys = ("host", "rounds", "timeout_s", "max_memory_mb", "cold_reset_each_round") + (("csimp_policy", "audit_policy", "kernel_mode", "bin_sha256") if ca != "stock_lake" and ba != "stock_lake" else ())
                diff = sorted(f"mismatch:{k}" for k in keys if cand["_cmp"][k] != base["_cmp"][k])
                if diff: all_cmp, w_cmp[cname] = False, {"verdict": "incomparable", "can_claim_win": False, "reasons": diff, "promotion_blocked_reasons": sorted(set(promo_blocks + diff))}
                elif not base["arm_valid"] or not cand["arm_valid"]:
                    tag = "invalid_both" if (not base["arm_valid"] and not cand["arm_valid"]) else ("invalid_baseline" if not base["arm_valid"] else "invalid_candidate")
                    inv = sorted(set(base["invalid_reasons"] + cand["invalid_reasons"]))
                    w_cmp[cname] = {"verdict": tag, "can_claim_win": False, "reasons": inv, "promotion_blocked_reasons": sorted(set(promo_blocks + inv))}
                elif drift: all_cmp, w_cmp[cname] = False, {"verdict": "incomparable", "can_claim_win": False, "reasons": drift, "promotion_blocked_reasons": sorted(set(promo_blocks + drift))}
                else:
                    spd = round((cand["verified_valid_edits"] / cand["resources"]["wall_s"]) / (base["verified_valid_edits"] / base["resources"]["wall_s"]), 6)
                    d = "faster" if spd > 1.0 else ("slower" if spd < 1.0 else "tie")
                    w_cmp[cname] = {"verdict": f"diagnostic_{d}", "diagnostic_direction": d, "can_claim_win": False, "speedup": spd, "wall_delta_pct": round(100.0 * (cand["resources"]["wall_s"] / base["resources"]["wall_s"] - 1.0), 3), "reasons": [], "promotion_blocked_reasons": list(promo_blocks)}
        comparisons[str(w)] = w_cmp
    missing = [{"workers": w, "arm": a} for w in WORKER_LADDER for a in ARMS if (w, a) not in cells]
    pub = {str(w): {a: {k: v for k, v in cells[(w, a)].items() if k != "_cmp"} for a in ARMS if (w, a) in cells} for w in WORKER_LADDER}
    return {"schema": REPORT_SCHEMA, "trace_sha256": tv["trace_sha256"], "promotion_claims_enabled": False, "promotion_blocked_reasons": promo_blocks, "contract_ok": not missing and not prov_reasons and not drift and all_cmp and all(c["arm_valid"] for c in all_cells), "ladder_complete": not missing, "provenance_ok": not prov_reasons and not drift, "provenance_reasons": sorted(prov_reasons + drift), "missing_cells": missing, "cells": pub, "comparisons": comparisons}

def _emit(payload: dict[str, Any], out: Path | None, code: int = 0) -> int:
    text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    if out is None: sys.stdout.write(text)
    else:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
    return code

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name, opts in (("freeze", (("--waves", int, 4, False), ("--min-rounds", int, PROMOTION_MIN_ROUNDS, False), ("--corpus-dir", Path, None, False), ("--out", Path, None, False))), ("verify-trace", (("--trace", Path, None, True),)), ("replay", (("--trace", Path, None, True), ("--run", Path, None, True), ("--out", Path, None, False))), ("run", ())):
        p = sub.add_parser(name)
        for flag, typ, default, req in opts: p.add_argument(flag, type=typ, default=default, required=req)
    args = ap.parse_args(argv)
    try:
        if args.cmd == "freeze": return _emit(build_trace(args.waves, args.min_rounds, args.corpus_dir), args.out)
        if args.cmd == "verify-trace":
            res = verify_trace(load_json_strict(args.trace))
            return _emit({"ok": True, "trace_sha256": res["trace_sha256"], "counts": res["counts"]}, None)
        if args.cmd == "replay":
            rep = score_run(load_json_strict(args.trace), load_json_strict(args.run))
            return _emit(rep, args.out, 0 if rep["contract_ok"] else 1)
        sys.stderr.write("live process adapter deferred; freeze inputs and use `replay` on captured runs\n")
        return 2
    except FormatError as exc:
        sys.stderr.write(f"format error: {exc}\n")
        return 2

if __name__ == "__main__": raise SystemExit(main())
