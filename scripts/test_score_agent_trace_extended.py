"""Extended replay regressions for the offline scorer."""
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from .test_score_agent_trace import make_run, score
else:
    from test_score_agent_trace import make_run, score

class ReplayTests(unittest.TestCase):
    def setUp(self):
        self.trace = score.producer.build_trace(synthetic_unbound=True)
        score.producer.verify_trace(self.trace, allow_synthetic=True)
        self.run = make_run(self.trace)
        self.cell = self.run["runs"][-1]
        self.first = self.cell["rounds"][0]

    def report(self, ok=False):
        report = score.score_run(self.trace, self.run, allow_synthetic=True)
        json.dumps(report, allow_nan=False)
        self.assertEqual(report["contract_ok"], ok)
        self.assertFalse(report["promotion_claims_enabled"])
        for row in report["comparisons"].values():
            for pair in row.values():
                self.assertFalse(pair["can_claim_win"])
        return report

    def failed_cell(self):
        report = self.report()
        pair = report["comparisons"]["64"]["turbo_shared_vs_stock_lake"]
        self.assertNotIn("speedup", pair)
        return report["cells"]["64"]["turbo_shared"]

    def test_numeric_equality_and_nominal_metrics(self):
        self.run["runs"][0]["settings"]["timeout_s"] = 60
        report = self.report(True)
        cell = report["cells"]["64"]["turbo_shared"]
        self.assertEqual(cell["verified_valid_edits"], 300)
        self.assertEqual(cell["successes_per_machine_hour"], 43200)
        self.assertEqual(cell["successes_per_cpu_hour"], 21600)
        self.assertEqual(report["comparisons"]["64"]["turbo_shared_vs_stock_lake"]["speedup"], 2)

    def test_worker_coverage_each_round(self):
        for check in self.first["checks"]:
            check["worker_id"] = 0
        cell = self.failed_cell()
        self.assertIn("worker_coverage:round_0", cell["invalid_reasons"])
        self.assertEqual(cell["distinct_workers_active"], [1, 64, 64, 64, 64])

    def test_uniform_host_override(self):
        for cell in self.run["runs"]:
            cell["host"] = dict(self.run["provenance"]["host"], vcpus=64)
        self.assertFalse(self.report()["provenance_ok"])
        self.assertFalse(self.failed_cell()["provenance_ok"])

    def test_uniform_wrong_stock_binary(self):
        for cell in self.run["runs"]:
            if cell["arm"] == "stock_lake":
                cell["settings"]["bin_sha256"] = "a" * 64
        report = self.report()
        self.assertFalse(report["provenance_ok"])
        self.assertIn("bin_sha256_mismatch", report["provenance_reasons"])

    def test_rejection_needs_clean_evidence(self):
        check = self.first["checks"][15]
        for error in ("SQLITE_BUSY", "lock_error", "infra_error", "unknown", " "):
            with self.subTest(error=error):
                check["error_code"] = error
                failures = self.failed_cell()["failures"]
                self.assertEqual(failures["invalid_controls"], 1)
                self.assertEqual(failures["total_failures"], 1)
        check.update(error_code="", soundness_clean=False)
        self.assertFalse(self.failed_cell()["controls_ok"])

    def test_dirty_and_missing_slots(self):
        for rnd in self.cell["rounds"]:
            rnd["checks"][0]["post_edit_reset_sha256"] = "a" * 64
        self.assertEqual(self.failed_cell()["failures"]["total_failures"], 5)
        self.first["checks"].remove(self.first["checks"][15])
        cell = self.failed_cell()
        self.assertEqual(cell["verified_valid_edits"], 295)
        self.assertEqual(cell["failures"]["failed_slots_stable"], [1])
        self.assertEqual(cell["failures"]["total_failures"], 6)
        self.assertFalse(cell["controls_ok"] or cell["reset_ok"])

    def test_latency_limits(self):
        check = self.first["checks"][0]
        for latency, wall in ((900, 5), (6, 5), (61, 90)):
            check["latency_s"], self.first["wall_s"] = latency, wall
            self.assertEqual(self.failed_cell()["failures"]["invalid_latencies"], 1)

    def test_tiny_wall_and_derived_overflow(self):
        for rnd in self.cell["rounds"]:
            rnd["wall_s"] = 1e-8
        self.assertEqual(self.failed_cell()["failures"]["invalid_latencies"], 5 * len(self.trace["edits"]))
        for rnd in self.cell["rounds"]:
            for check in rnd["checks"]:
                check["latency_s"] = 1e-9
        pair = self.report(True)["comparisons"]["64"]["turbo_shared_vs_stock_lake"]
        self.assertEqual(pair["speedup"], 1e9)
        for rnd in self.cell["rounds"]:
            rnd["cpu_s"] = 1e-320
        with self.assertRaises(score.FormatError):
            score.score_run(self.trace, self.run, allow_synthetic=True)

    def test_comparison_overflow(self):
        for rnd in self.cell["rounds"]:
            rnd["wall_s"] = 2e307
        with self.assertRaises(score.FormatError):
            score.score_run(self.trace, self.run, allow_synthetic=True)

    def test_malformed_records(self):
        check = self.first["checks"][0]
        for record, key, bad in (
            (check, "status", []), (check, "worker_id", False), (check, "slot", True),
            (check, "latency_s", float("nan")), (self.first, "cpu_s", 10 ** 400),
            (self.first, "wall_s", float("inf")), (self.first, "checks", [check, check]),
        ):
            with self.subTest(key=key):
                previous, record[key] = record[key], bad
                with self.assertRaises(score.FormatError):
                    score.score_run(self.trace, self.run, allow_synthetic=True)
                record[key] = previous
        for rnd in self.cell["rounds"]:
            rnd["wall_s"] = 1e308
        with self.assertRaises(score.FormatError):
            score.score_run(self.trace, self.run, allow_synthetic=True)

    def test_isolation_reset_and_settings(self):
        settings = self.cell["settings"]
        for record, key, bad in (
            (self.first["isolation"], "sqlite_integrity_ok", False),
            (self.first["isolation"], "cross_worker_leakage", 1),
            (self.first["reset"], "post_clean_tree_sha256", "d" * 64),
            (self.first, "dispatch_order", list(reversed(self.trace["dispatch_order"]))),
            (settings, "audit_policy", ""), (settings, "policy_bypass", True),
            (settings, "csimp_policy", "other"), (settings, "timeout_s", 120),
            (settings, "cache_topology", "per_worker_isolated"),
            (self.run["provenance"], "corpus_rev", "c" * 40),
            (self.run["provenance"], "lean_toolchain", "drift"),
            (self.run["provenance"], "lean_bin_sha256", "1" * 64),
        ):
            with self.subTest(key=key):
                previous, record[key] = record[key], bad
                report = self.report()
                if record is settings or record is self.run["provenance"]:
                    self.assertFalse(report["provenance_ok"])
                record[key] = previous

    def test_expected_status_application_and_soundness(self):
        checks = self.first["checks"]
        for index, key, bad in (
            (0, "status", "proof_rejected"), (0, "status", "omitted"),
            (0, "status", "policy_refused"), (0, "soundness_clean", False),
            (0, "applied_after_sha256", checks[0]["applied_before_sha256"]),
            (15, "status", "verified"), (15, "status", "policy_refused"),
            (16, "status", "timeout"), (-1, "status", "infra_error"),
        ):
            with self.subTest(index=index, key=key, bad=bad):
                check = checks[index]
                previous, check[key] = check[key], bad
                cell = self.failed_cell()
                self.assertEqual(cell["controls_ok"], index == 0)
                self.assertEqual(cell["failures"]["total_failures"], 1)
                check[key] = previous

    def test_ladder_and_rounds(self):
        self.cell["rounds"].pop()
        self.assertIn("insufficient_rounds", self.failed_cell()["invalid_reasons"])
        self.run["runs"].pop()
        self.assertFalse(self.report()["ladder_complete"])
        self.run["runs"].extend([self.cell, self.cell])
        self.assertRaises(score.FormatError, self.report)

    def test_cli_strict_inputs_and_resealed_trace(self):
        with tempfile.TemporaryDirectory() as tmp:
            trace, run = Path(tmp) / "trace", Path(tmp) / "run"
            trace.write_text(json.dumps(self.trace))
            run.write_text(json.dumps(self.run))

            def cli(*flags):
                cmd = [sys.executable, "-B", score.__file__, "--trace", trace, "--run", run, *flags]
                return subprocess.run(cmd, capture_output=True, check=False)

            self.assertEqual(cli().returncode, 2)
            result = cli("--allow-synthetic")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertFalse(json.loads(result.stdout)["corpus_bound"])
            self.first["checks"][0]["status"] = "timeout"
            run.write_text(json.dumps(self.run))
            self.assertEqual(cli("--allow-synthetic").returncode, 1)
            for extra in ('"extra":NaN', '"extra":1e999', '"x":0,"x":1'):
                run.write_text("{" + extra + "," + json.dumps(self.run)[1:])
                self.assertEqual(cli("--allow-synthetic").returncode, 2)
            self.trace["dispatch_order"].reverse()
            self.run["trace_sha256"] = score.producer.canonical_trace_digest(self.trace)
            self.trace["trace_sha256"] = self.run["trace_sha256"]
            trace.write_text(json.dumps(self.trace))
            run.write_text(json.dumps(self.run))
            self.assertEqual(cli("--allow-synthetic").returncode, 2)

    def test_bad_identity_and_worker_range(self):
        for record, key, bad in (
            (self.run, "trace_sha256", "0" * 64), (self.cell, "workers", True),
            (self.first, "round_index", False), (self.first["checks"][0], "worker_id", 64),
            (self.first["checks"][0], "slot", 999), (self.first, "wall_s", 0),
        ):
            with self.subTest(key=key):
                previous, record[key] = record[key], bad
                self.assertRaises(score.FormatError, self.report)
                record[key] = previous

    def test_invalid_baseline_and_missing_arm(self):
        stock = self.run["runs"][-3]
        stock["rounds"][0]["checks"][15]["status"] = "verified"
        pair = "turbo_shared_vs_stock_lake"
        self.assertEqual(self.report()["comparisons"]["64"][pair]["verdict"], "invalid_baseline")
        self.run["runs"].remove(stock)
        self.assertEqual(self.report()["comparisons"]["64"][pair]["verdict"], "missing_arm")

    def test_serial_service_exceeds_wall(self):
        rnd = self.run["runs"][2]["rounds"][3]
        for duration in (0.1, rnd["wall_s"]):
            with self.subTest(duration=duration):
                for check in rnd["checks"]:
                    check["latency_s"] = duration
                report = self.report()
                cell = report["cells"]["1"]["turbo_shared"]
                self.assertEqual(cell["invalid_reasons"], ["service_exceeds_wall:round_3:worker_0"])
                self.assertEqual(cell["tail"]["max_s"], duration)
                self.assertEqual(cell["failures"]["total_failures"], 0)
                self.assertNotIn("speedup", report["comparisons"]["1"]["turbo_shared_vs_stock_lake"])

    def test_worker_skew_and_decimal_boundary(self):
        # Worker 3 handles two slots. Other workers can run concurrently.
        self.first["wall_s"] = 0.3
        checks = self.first["checks"]
        checks[3]["latency_s"] = 0.1
        checks[67]["latency_s"] = 0.2
        self.report(True)
        checks[67]["latency_s"] = math.nextafter(0.2, math.inf)
        self.assertLess(math.fsum(c["latency_s"] for c in checks), 64 * 0.3)
        cell = self.failed_cell()
        self.assertEqual(cell["invalid_reasons"], ["service_exceeds_wall:round_0:worker_3"])
        self.assertEqual(cell["tail"]["max_s"], checks[67]["latency_s"])

    def test_repeated_decimal_boundary(self):
        rnd = self.run["runs"][2]["rounds"][0]
        for check in rnd["checks"]:
            check["latency_s"] = 0.1
        rnd["wall_s"] = 6.9
        self.report(True)
        rnd["wall_s"] = math.nextafter(6.9, 0)
        self.report()

    def test_subnormal_service_still_counts(self):
        checks = self.first["checks"]
        checks[0]["latency_s"] = self.first["wall_s"]
        checks[64]["latency_s"] = math.ulp(0.0)
        self.assertIn("service_exceeds_wall:round_0:worker_0", self.failed_cell()["invalid_reasons"])

    def test_service_sum_exceeds_float_range(self):
        for entry in self.run["runs"]:
            entry["settings"]["timeout_s"] = 1e308
        self.first["wall_s"] = 1e308
        for index in (0, 64):
            self.first["checks"][index]["latency_s"] = 1e308
        cell = self.failed_cell()
        self.assertEqual(cell["invalid_reasons"], ["service_exceeds_wall:round_0:worker_0"])
        self.assertEqual(cell["tail"]["max_s"], 1e308)

    def test_private_residency_can_exceed_per_check_setting(self):
        self.first["peak_rss_mib"] = 8192
        cell = self.report(True)["cells"]["64"]["turbo_shared"]
        self.assertEqual(cell["resources"]["peak_rss_mib"], 8192)
        self.cell["settings"]["max_memory_mb"] = 8192
        self.assertIn("ladder_drift:max_memory_mb", self.report()["provenance_reasons"])

    def test_private_residency_is_bounded_by_physical_ram(self):
        host = self.run["provenance"]["host"]
        host["swap_gib"] = 128
        limit = host["ram_gib"] * 1024
        self.first["peak_rss_mib"] = limit
        self.report(True)
        for peak in (math.nextafter(limit, math.inf), 1_000_000, 1e308):
            with self.subTest(peak=peak):
                self.first["peak_rss_mib"] = peak
                cell = self.failed_cell()
                self.assertEqual(cell["invalid_reasons"], ["private_rss_exceeds_ram"])
                self.assertEqual(cell["resources"]["peak_rss_mib"], peak)

    def test_zero_cpu_invalidates_even_one_round(self):
        self.first["cpu_s"] = 0
        cell = self.failed_cell()
        self.assertEqual(cell["invalid_reasons"], ["zero_cpu_time"])
        self.assertIsNone(cell["successes_per_cpu_hour"])
        self.assertEqual(cell["failures"]["total_failures"], 0)
        for rnd in self.cell["rounds"]:
            rnd.update(cpu_s=0, mem_available_min_mib=0, disk_free_min_gib=0)
            for check in rnd["checks"]:
                check["latency_s"] = 0
        cell = self.failed_cell()
        self.assertIn("zero_cpu_time", cell["invalid_reasons"])
        self.assertIsNone(cell["successes_per_cpu_hour"])

    def test_cold_reset_disabled_locally_and_uniformly(self):
        self.cell["settings"]["cold_reset_each_round"] = False
        self.assertFalse(self.failed_cell()["reset_ok"])
        for entry in self.run["runs"]:
            entry["settings"]["cold_reset_each_round"] = False
        report = self.report()
        self.assertFalse(report["provenance_ok"])
        for row in report["cells"].values():
            for cell in row.values():
                self.assertFalse(cell["reset_ok"])
                self.assertIn("cold_reset_disabled", cell["invalid_reasons"])

    def test_safety_settings(self):
        for key in ("forbid_sorry", "forbid_native_decide"):
            with self.subTest(key=key):
                self.cell["settings"][key] = False
                cell = self.failed_cell()
                self.assertFalse(cell["provenance_ok"])
                self.assertIn("unsafe_or_bypassed_policy", cell["invalid_reasons"])
                self.cell["settings"][key] = True

    def test_round_flags_match_failures(self):
        for block, key, value, flag in (
            ("isolation", "workspace_paths_disjoint", False, "isolation_ok"),
            ("isolation", "pollution_probe_ok", False, "isolation_ok"),
            ("reset", "stale_artifacts_found", 1, "reset_ok"),
            ("reset", "cache_reset_verified", False, "reset_ok"),
            ("reset", "pre_clean_tree_sha256", "0" * 64, "reset_ok"),
        ):
            with self.subTest(key=key), patch.dict(self.first[block], {key: value}):
                self.assertFalse(self.failed_cell()[flag])
        self.first["checks"][-1]["status"] = "infra_error"
        self.assertFalse(self.failed_cell()["isolation_ok"])

    def test_sqlite_integrity_only_required_for_turbo(self):
        stock, isolated, shared = self.run["runs"][-3:]
        del stock["rounds"][0]["isolation"]["sqlite_integrity_ok"]
        self.report(True)
        for entry in (isolated, shared):
            iso = entry["rounds"][0]["isolation"]
            with self.subTest(arm=entry["arm"]), patch.dict(iso):
                del iso["sqlite_integrity_ok"]
                self.assertFalse(self.report()["cells"]["64"][entry["arm"]]["isolation_ok"])

    def test_bound_mode_scoring_with_fixture_bytes(self):
        # Exercise the bound branch without running Git or claiming real checkout verification.
        producer = score.producer
        files = {path: b"-- test fixture\n" for path in producer.PINNED_FILES}
        with patch.object(producer, "load_verified_corpus", return_value=files):
            trace = producer.build_trace(corpus_dir=Path("."))
            producer.verify_trace(trace, corpus_dir=Path("."))
        run = make_run(trace)
        report = score.score_run(trace, run)
        self.assertTrue(report["contract_ok"] and report["corpus_bound"])
        self.assertEqual(report["digest_mode"], "corpus_files")
        self.assertFalse(report["promotion_claims_enabled"])
        self.assertRaises(score.FormatError, score.score_run, trace, run, allow_synthetic=True)
