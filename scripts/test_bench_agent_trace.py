#!/usr/bin/env python3
"""Contract, replay CLI, pin-drift, and promotion-block tests for bench_agent_trace.py."""
from __future__ import annotations
import copy, json, subprocess, sys, tempfile, unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import bench_agent_trace as bat

SCRIPT = Path(__file__).resolve().parent / "bench_agent_trace.py"
HEX40_A, HEX40_B, BIN_LAKE, BIN_LEAN, BIN_TURBO = "a" * 40, "b" * 40, "1" * 64, "2" * 64, "3" * 64
HOST = {"arch": "x86_64", "kernel": "6.8.0", "cpu": "Ryzen-9", "vcpus": 16, "ram_gib": 64.0, "swap_gib": 0.0}

def _make_run(trace: dict, wall_by_arm: dict[str, float] | None = None) -> dict:
    wall, base_tree, runs = wall_by_arm or {"stock_lake": 10.0, "turbo_isolated": 12.0, "turbo_shared": 5.0}, trace["corpus"]["base_tree_sha256"], []
    for w in bat.WORKER_LADDER:
        for arm in bat.ARMS:
            st = {"cache_topology": bat.EXPECTED_TOPOLOGY[arm][-1], "timeout_s": 60.0, "max_memory_mb": 4096.0, "cold_reset_each_round": True, "forbid_sorry": True, "forbid_native_decide": True, "policy_bypass": False, "bin_sha256": BIN_LAKE if arm == "stock_lake" else BIN_TURBO, **({} if arm == "stock_lake" else {"csimp_policy": "pinned_v1", "audit_policy": "strict", "kernel_mode": "standard"})}
            iso = {"cross_worker_leakage": 0, "workspace_paths_disjoint": True, "pollution_probe_ok": True, **({} if arm == "stock_lake" else {"sqlite_integrity_ok": True})}
            rounds = [{"round_index": r, "wall_s": wall[arm], "cpu_s": wall[arm] * 2.0, "peak_rss_mib": 1024.0 + w * 10.0, "mem_available_min_mib": 24000.0, "disk_free_min_gib": 20.0, "dispatch_order": list(trace["dispatch_order"]), "isolation": dict(iso), "reset": {"pre_clean_tree_sha256": base_tree, "post_clean_tree_sha256": base_tree, "cache_reset_verified": True, "stale_artifacts_found": 0}, "checks": [{"slot": e["slot"], "worker_id": i % w, "status": e["expected_status"], "latency_s": round(0.1 + 0.01 * (i % 7), 4), "soundness_clean": True, "error_code": "", "applied_before_sha256": e["before_sha256"], "applied_after_sha256": e["after_sha256"], "post_edit_reset_sha256": e["before_sha256"]} for i, e in enumerate(trace["edits"])]} for r in range(trace["min_rounds"])]
            runs.append({"workers": w, "arm": arm, "settings": st, "rounds": rounds})
    return {"schema": bat.RUN_SCHEMA, "trace_sha256": trace["trace_sha256"], "runs": runs, "provenance": {"turbo_lean_rev": HEX40_A, "turbo_lean_tree_sha": HEX40_B, "corpus_rev": trace["corpus"]["rev"], "lean_toolchain": trace["corpus"]["lean_toolchain"], "digest_mode": trace["corpus"]["digest_mode"], "lake_bin_sha256": BIN_LAKE, "lean_bin_sha256": BIN_LEAN, "turbo_bin_sha256": BIN_TURBO, "execution_adapter": "recorded_fixture_v1", "host": copy.deepcopy(HOST)}}

def _cell(run: dict, w: int, arm: str) -> dict: return next(e for e in run["runs"] if e["workers"] == w and e["arm"] == arm)
def _slot(trace: dict, kind: str) -> int: return next(e["slot"] for e in trace["edits"] if e["kind"] == kind)
def _chk(cell: dict, slot: int, r: int = 0) -> dict: return next(c for c in cell["rounds"][r]["checks"] if c["slot"] == slot)
def _cli(*args: str) -> int: return subprocess.run([sys.executable, str(SCRIPT), *args], capture_output=True).returncode

class TestAgentTraceContract(unittest.TestCase):
    def setUp(self) -> None:
        self.trace, self.run = bat.build_trace(min_rounds=2), _make_run(bat.build_trace(min_rounds=2))

    def test_freeze_corpus_pins_and_unconditional_promotion_block(self) -> None:
        t5 = bat.build_trace()
        self.assertEqual((t5["min_rounds"], len(t5["edits"]), json.dumps(t5, sort_keys=True)), (5, 69, json.dumps(bat.build_trace(), sort_keys=True)))
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lean-toolchain").write_text(bat.PINNED_CORPUS["lean_toolchain"] + "\n", encoding="utf-8")
            for e in t5["edits"]:
                p = root / e["rel_path"]
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(f"-- real file {e['module']}\n", encoding="utf-8")
            real_t = bat.build_trace(corpus_dir=root)
            rep_real = bat.score_run(real_t, _make_run(real_t))
            self.assertEqual((real_t["corpus"]["digest_mode"], rep_real["contract_ok"], rep_real["promotion_claims_enabled"], rep_real["promotion_blocked_reasons"]), ("corpus_files", True, False, [bat.OFFLINE_PROMOTION_BLOCK]))
            self.assertTrue(real_t["trace_sha256"] != t5["trace_sha256"] and all(not c["can_claim_win"] and c["verdict"] != "win" for w in rep_real["comparisons"].values() for c in w.values()))
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            with self.assertRaises(bat.FormatError): bat.build_trace(corpus_dir=root)
            (root / "lean-toolchain").write_text(bat.PINNED_CORPUS["lean_toolchain"] + "\n", encoding="utf-8")
            (root / ".git").mkdir()
            with self.assertRaises(bat.FormatError): bat.build_trace(corpus_dir=root)
        with self.assertRaises(bat.FormatError): bat.build_trace(waves=1)

    def test_diagnostics_preserved_without_win_claims(self) -> None:
        rep = bat.score_run(self.trace, self.run)
        c64, cmp64 = rep["cells"]["64"]["turbo_shared"], rep["comparisons"]["64"]
        self.assertTrue(rep["contract_ok"] and rep["ladder_complete"] and rep["provenance_ok"] and not rep["promotion_claims_enabled"] and c64["tail"]["p50_s"] <= c64["tail"]["p95_s"] <= c64["tail"]["max_s"])
        self.assertEqual((rep["promotion_blocked_reasons"], c64["verified_valid_edits"], c64["failures"]["total_failures"]), ([bat.OFFLINE_PROMOTION_BLOCK, "synthetic_spec_stub", "fewer_than_5_rounds"], 120, 0))
        self.assertAlmostEqual(c64["successes_per_machine_hour"], 120 * 3600.0 / 10.0, places=3)
        self.assertEqual((cmp64["turbo_shared_vs_stock_lake"]["verdict"], cmp64["turbo_shared_vs_stock_lake"]["can_claim_win"], cmp64["turbo_shared_vs_stock_lake"]["speedup"], cmp64["turbo_isolated_vs_stock_lake"]["verdict"], cmp64["turbo_isolated_vs_stock_lake"]["can_claim_win"]), ("diagnostic_faster", False, 2.0, "diagnostic_slower", False))
        self.assertTrue(all(not c["can_claim_win"] and c["verdict"] != "win" for w in rep["comparisons"].values() for c in w.values()))

    def test_negative_gates_and_pin_drift_rejected(self) -> None:
        sv, sb, sr, sp = (_slot(self.trace, k) for k in ("valid_edit", "broken_proof", "repaired_control", "pollution_probe"))
        mchk = lambda s, arm="turbo_shared", **kw: (lambda r: _chk(_cell(r, 16, arm), s).update(kw))
        cases = [
            ("policy_refusal_valid", mchk(sv, status="policy_refused", error_code="csimp_refused"), "invalid_candidate"),
            ("policy_refusal_broken", mchk(sb, status="policy_refused"), "invalid_candidate"),
            ("mislabelled_policy_broken", mchk(sb, status="proof_rejected", error_code="csimp_refused"), "invalid_candidate"),
            ("repaired_control_fail", mchk(sr, status="policy_refused"), "invalid_candidate"),
            ("wrong_accept_broken", mchk(sb, status="verified"), "invalid_candidate"),
            ("wrong_reject_valid", mchk(sv, status="proof_rejected"), "invalid_candidate"),
            ("unsound_accept_valid", mchk(sv, soundness_clean=False), "invalid_candidate"),
            ("omitted_slot_dropped", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["checks"].pop(0), "invalid_candidate"),
            ("unapplied_noop_edit", lambda r: _chk(_cell(r, 16, "turbo_shared"), sv).update(applied_after_sha256=_chk(_cell(r, 16, "turbo_shared"), sv)["applied_before_sha256"]), "invalid_candidate"),
            ("sqlite_lock_failure", lambda r: [_chk(_cell(r, 16, "turbo_shared"), sv, i).update(status="lock_error", error_code="SQLITE_BUSY") for i in (0, 1)], "invalid_candidate"),
            ("pollution_probe_fail", mchk(sp, status="infra_error"), "invalid_candidate"),
            ("isolation_leak", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["isolation"].update(cross_worker_leakage=1), "invalid_candidate"),
            ("sqlite_integrity_fail", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["isolation"].update(sqlite_integrity_ok=False), "invalid_candidate"),
            ("dirty_tree_reset", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["reset"].update(post_clean_tree_sha256="f" * 64), "invalid_candidate"),
            ("dirty_edit_reset", mchk(sv, post_edit_reset_sha256="e" * 64), "invalid_candidate"),
            ("dispatch_order_drift", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["dispatch_order"].reverse(), "invalid_candidate"),
            ("invalid_baseline_lake", mchk(sb, arm="stock_lake", status="verified"), "invalid_baseline"),
            ("incomparable_timeout", lambda r: _cell(r, 16, "turbo_shared")["settings"].update(timeout_s=120.0), "incomparable"),
            ("incomparable_host", lambda r: _cell(r, 16, "turbo_shared").update(host={**HOST, "vcpus": 64}), "incomparable"),
            ("incomparable_csimp", lambda r: _cell(r, 16, "turbo_shared")["settings"].update(csimp_policy="relaxed"), "incomparable", "turbo_shared_vs_turbo_isolated"),
            ("ladder_pin_drift_n64", lambda r: [_cell(r, 64, a)["settings"].update(timeout_s=120.0) for a in bat.ARMS], "incomparable"),
            ("policy_bypass", lambda r: _cell(r, 16, "turbo_shared")["settings"].update(policy_bypass=True), "invalid_candidate"),
            ("wrong_topology", lambda r: _cell(r, 16, "turbo_shared")["settings"].update(cache_topology="per_worker_isolated"), "invalid_candidate"),
            ("corpus_rev_drift", lambda r: r["provenance"].update(corpus_rev="c" * 40), "invalid_both"),
            ("toolchain_pin_drift", lambda r: r["provenance"].update(lean_toolchain="leanprover/lean4:v4.36.0"), "invalid_both"),
            ("non_distinct_bins", lambda r: r["provenance"].update(lake_bin_sha256=BIN_TURBO), "invalid_both"),
            ("missing_arm_cell", lambda r: r["runs"].remove(_cell(r, 16, "turbo_shared")), "missing_arm"),
        ]
        for case in cases:
            name, mut, exp_verdict, pair = case[0], case[1], case[2], (case[3] if len(case) > 3 else "turbo_shared_vs_stock_lake")
            with self.subTest(case=name):
                bad = copy.deepcopy(self.run)
                mut(bad)
                rep = bat.score_run(self.trace, bad)
                cmp16 = rep["comparisons"]["16"][pair]
                self.assertFalse(rep["contract_ok"] or cmp16["can_claim_win"])
                self.assertEqual(cmp16["verdict"], exp_verdict)
                if name == "sqlite_lock_failure": self.assertEqual(rep["cells"]["16"]["turbo_shared"]["failures"]["failed_slots_stable"], [sv])

    def test_malformed_and_trace_pin_drift_fail_closed(self) -> None:
        def _reseal(mut) -> dict:
            t = copy.deepcopy(self.trace); mut(t); t["trace_sha256"] = bat.canonical_trace_digest(t); return t
        tampered = copy.deepcopy(self.trace)
        tampered["edits"][0]["snippet"] += " "
        for bad_t in (tampered, _reseal(lambda t: t["corpus"].update(rev="0" * 40)), _reseal(lambda t: t["corpus"].update(lean_toolchain="leanprover/lean4:v4.36.0")), _reseal(lambda t: t["corpus"].update(base_tree_sha256="f" * 64)), _reseal(lambda t: t["edits"][0].update(module="Fake.Mod", rel_path="Fake/Mod.lean")), _reseal(lambda t: (t.update(edits=[e for e in t["edits"] if e["kind"] != "repaired_control"]), t.update(dispatch_order=[e["slot"] for e in t["edits"]])))):
            with self.assertRaises(bat.FormatError): bat.verify_trace(bad_t)
        for bad_mut in (lambda r: r.update(trace_sha256="0" * 64), lambda r: _cell(r, 1, "stock_lake").update(workers=True), lambda r: _chk(_cell(r, 1, "stock_lake"), 1).update(worker_id=1), lambda r: _cell(r, 1, "stock_lake")["rounds"][0].update(wall_s=0.0), lambda r: r["runs"].append(copy.deepcopy(_cell(r, 1, "stock_lake")))):
            bad = copy.deepcopy(self.run); bad_mut(bad)
            with self.assertRaises(bat.FormatError): bat.score_run(self.trace, bad)
        with tempfile.TemporaryDirectory() as td:
            for name, raw in (("dup.json", '{"a":1,"a":2}'), ("nan.json", '{"x":NaN}'), ("list.json", "[]")):
                f = Path(td) / name; f.write_text(raw, encoding="utf-8")
                with self.assertRaises(bat.FormatError): bat.load_json_strict(f)

    def test_replay_cli_exit_codes_and_deferred_run(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tf, rf, bf, out = (Path(td) / n for n in ("trace.json", "run.json", "bad.json", "rep.json"))
            self.assertEqual((_cli("freeze", "--min-rounds", "2", "--out", str(tf)), _cli("verify-trace", "--trace", str(tf))), (0, 0))
            t = json.loads(tf.read_text(encoding="utf-8"))
            rf.write_text(json.dumps(_make_run(t)), encoding="utf-8")
            self.assertEqual(_cli("replay", "--trace", str(tf), "--run", str(rf), "--out", str(out)), 0)
            rep = json.loads(out.read_text(encoding="utf-8"))
            self.assertTrue(rep["contract_ok"] and not rep["promotion_claims_enabled"])
            bad = _make_run(t)
            _chk(_cell(bad, 64, "turbo_shared"), _slot(t, "valid_edit")).update(status="policy_refused")
            bf.write_text(json.dumps(bad), encoding="utf-8")
            self.assertEqual(_cli("replay", "--trace", str(tf), "--run", str(bf)), 1)
            bf.write_text('{"x": Infinity}', encoding="utf-8")
            self.assertEqual((_cli("replay", "--trace", str(tf), "--run", str(bf)), _cli("run")), (2, 2))

if __name__ == "__main__": unittest.main()
