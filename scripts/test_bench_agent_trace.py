#!/usr/bin/env python3
"""Contract, replay CLI, and negative/malformed tests for bench_agent_trace.py."""
from __future__ import annotations
import copy, json, subprocess, sys, tempfile, unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import bench_agent_trace as bat

SCRIPT = Path(__file__).resolve().parent / "bench_agent_trace.py"
HEX40_A, HEX40_B, BIN_LAKE, BIN_LEAN, BIN_TURBO = "a" * 40, "b" * 40, "1" * 64, "2" * 64, "3" * 64
HOST = {"arch": "x86_64", "kernel": "6.8.0", "cpu": "Ryzen-9", "vcpus": 16, "ram_gib": 64.0, "swap_gib": 0.0}

def _make_run(trace: dict, wall_by_arm: dict[str, float] | None = None) -> dict:
    wall = wall_by_arm or {"stock_lake": 10.0, "turbo_isolated": 12.0, "turbo_shared": 5.0}
    base_tree, runs = trace["corpus"]["base_tree_sha256"], []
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
        self.trace, self.run = bat.build_trace(), _make_run(bat.build_trace())

    def test_freeze_deterministic_and_corpus_dir(self) -> None:
        self.assertEqual((len(self.trace["edits"]), json.dumps(self.trace, sort_keys=True)), (69, json.dumps(bat.build_trace(), sort_keys=True)))
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for e in self.trace["edits"]:
                p = root / e["rel_path"]
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(f"-- real file {e['module']}\n", encoding="utf-8")
            real_t = bat.build_trace(corpus_dir=root)
            self.assertEqual(real_t["corpus"]["digest_mode"], "corpus_files")
            self.assertNotEqual(real_t["trace_sha256"], self.trace["trace_sha256"])
            (root / self.trace["edits"][0]["rel_path"]).unlink()
            with self.assertRaises(bat.FormatError): bat.build_trace(corpus_dir=root)
        with self.assertRaises(bat.FormatError): bat.build_trace(waves=1)

    def test_valid_full_ladder_scoring_and_metrics(self) -> None:
        rep = bat.score_run(self.trace, self.run)
        self.assertTrue(rep["contract_ok"] and rep["ladder_complete"] and rep["provenance_ok"])
        c64 = rep["cells"]["64"]["turbo_shared"]
        self.assertEqual((c64["verified_valid_edits"], c64["failures"]["total_failures"]), (120, 0))
        self.assertAlmostEqual(c64["successes_per_machine_hour"], 120 * 3600.0 / 10.0, places=3)
        self.assertTrue(c64["tail"]["p50_s"] <= c64["tail"]["p95_s"] <= c64["tail"]["max_s"])
        cmp64 = rep["comparisons"]["64"]
        self.assertEqual((cmp64["turbo_shared_vs_stock_lake"]["verdict"], cmp64["turbo_shared_vs_stock_lake"]["can_claim_win"]), ("win", True))
        self.assertEqual((cmp64["turbo_isolated_vs_stock_lake"]["verdict"], cmp64["turbo_isolated_vs_stock_lake"]["can_claim_win"]), ("loss", False))

    def test_negative_gates_block_false_wins(self) -> None:
        sv, sb, sr, sp = (_slot(self.trace, k) for k in ("valid_edit", "broken_proof", "repaired_control", "pollution_probe"))
        mchk = lambda s, arm="turbo_shared", **kw: (lambda r: _chk(_cell(r, 16, arm), s).update(kw))
        cases = [
            ("policy_refusal_valid", mchk(sv, status="policy_refused", error_code="csimp_refused"), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("policy_refusal_broken", mchk(sb, status="policy_refused"), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("mislabelled_policy_broken", mchk(sb, status="proof_rejected", error_code="csimp_refused"), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("repaired_control_fail", mchk(sr, status="policy_refused"), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("wrong_accept_broken", mchk(sb, status="verified"), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("wrong_reject_valid", mchk(sv, status="proof_rejected"), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("unsound_accept_valid", mchk(sv, soundness_clean=False), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("omitted_slot_dropped", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["checks"].pop(0), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("unapplied_noop_edit", lambda r: _chk(_cell(r, 16, "turbo_shared"), sv).update(applied_after_sha256=_chk(_cell(r, 16, "turbo_shared"), sv)["applied_before_sha256"]), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("sqlite_lock_failure", lambda r: [_chk(_cell(r, 16, "turbo_shared"), sv, i).update(status="lock_error", error_code="SQLITE_BUSY") for i in (0, 1)], "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("pollution_probe_fail", mchk(sp, status="infra_error"), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("isolation_leak", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["isolation"].update(cross_worker_leakage=1), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("sqlite_integrity_fail", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["isolation"].update(sqlite_integrity_ok=False), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("dirty_tree_reset", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["reset"].update(post_clean_tree_sha256="f" * 64), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("dirty_edit_reset", mchk(sv, post_edit_reset_sha256="e" * 64), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("dispatch_order_drift", lambda r: _cell(r, 16, "turbo_shared")["rounds"][0]["dispatch_order"].reverse(), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("invalid_baseline_lake", mchk(sb, arm="stock_lake", status="verified"), "invalid_baseline", "turbo_shared_vs_stock_lake"),
            ("incomparable_timeout", lambda r: _cell(r, 16, "turbo_shared")["settings"].update(timeout_s=120.0), "incomparable", "turbo_shared_vs_stock_lake"),
            ("incomparable_host", lambda r: _cell(r, 16, "turbo_shared").update(host={**HOST, "vcpus": 64}), "incomparable", "turbo_shared_vs_stock_lake"),
            ("incomparable_csimp", lambda r: _cell(r, 16, "turbo_shared")["settings"].update(csimp_policy="relaxed"), "incomparable", "turbo_shared_vs_turbo_isolated"),
            ("policy_bypass", lambda r: _cell(r, 16, "turbo_shared")["settings"].update(policy_bypass=True), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("wrong_topology", lambda r: _cell(r, 16, "turbo_shared")["settings"].update(cache_topology="per_worker_isolated"), "invalid_candidate", "turbo_shared_vs_stock_lake"),
            ("corpus_rev_mismatch", lambda r: r["provenance"].update(corpus_rev="c" * 40), "invalid_both", "turbo_shared_vs_stock_lake"),
            ("missing_arm_cell", lambda r: r["runs"].remove(_cell(r, 16, "turbo_shared")), "missing_arm", "turbo_shared_vs_stock_lake"),
        ]
        for name, mut, exp_verdict, pair in cases:
            with self.subTest(case=name):
                bad = copy.deepcopy(self.run)
                mut(bad)
                rep = bat.score_run(self.trace, bad)
                cmp16 = rep["comparisons"]["16"][pair]
                self.assertFalse(rep["contract_ok"] or cmp16["can_claim_win"])
                self.assertEqual(cmp16["verdict"], exp_verdict)
                if name == "sqlite_lock_failure": self.assertEqual(rep["cells"]["16"]["turbo_shared"]["failures"]["failed_slots_stable"], [sv])

    def test_malformed_and_tampered_inputs_fail_closed(self) -> None:
        tampered, unpaired = copy.deepcopy(self.trace), copy.deepcopy(self.trace)
        tampered["edits"][0]["snippet"] += " "
        unpaired["edits"] = [e for e in unpaired["edits"] if e["kind"] != "repaired_control"]
        unpaired["dispatch_order"] = [e["slot"] for e in unpaired["edits"]]
        unpaired["trace_sha256"] = bat.canonical_trace_digest(unpaired)
        for bad_t in (tampered, unpaired):
            with self.assertRaises(bat.FormatError): bat.verify_trace(bad_t)
        for bad_mut in (lambda r: r.update(trace_sha256="0" * 64), lambda r: _cell(r, 1, "stock_lake").update(workers=True), lambda r: _chk(_cell(r, 1, "stock_lake"), 1).update(worker_id=1), lambda r: _cell(r, 1, "stock_lake")["rounds"][0].update(wall_s=0.0), lambda r: r["runs"].append(copy.deepcopy(_cell(r, 1, "stock_lake")))):
            bad = copy.deepcopy(self.run)
            bad_mut(bad)
            with self.assertRaises(bat.FormatError): bat.score_run(self.trace, bad)
        with tempfile.TemporaryDirectory() as td:
            for name, raw in (("dup.json", '{"a":1,"a":2}'), ("nan.json", '{"x":NaN}'), ("list.json", "[]")):
                f = Path(td) / name
                f.write_text(raw, encoding="utf-8")
                with self.assertRaises(bat.FormatError): bat.load_json_strict(f)

    def test_replay_cli_exit_codes_and_deferred_run(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            tf, rf, bf, out = d / "trace.json", d / "run.json", d / "bad.json", d / "rep.json"
            self.assertEqual((_cli("freeze", "--out", str(tf)), _cli("verify-trace", "--trace", str(tf))), (0, 0))
            t = json.loads(tf.read_text(encoding="utf-8"))
            rf.write_text(json.dumps(_make_run(t)), encoding="utf-8")
            self.assertEqual(_cli("replay", "--trace", str(tf), "--run", str(rf), "--out", str(out)), 0)
            self.assertTrue(json.loads(out.read_text(encoding="utf-8"))["contract_ok"])
            bad = _make_run(t)
            _chk(_cell(bad, 64, "turbo_shared"), _slot(t, "valid_edit")).update(status="policy_refused")
            bf.write_text(json.dumps(bad), encoding="utf-8")
            self.assertEqual(_cli("replay", "--trace", str(tf), "--run", str(bf)), 1)
            bf.write_text('{"x": Infinity}', encoding="utf-8")
            self.assertEqual((_cli("replay", "--trace", str(tf), "--run", str(bf)), _cli("run")), (2, 2))

if __name__ == "__main__": unittest.main()
