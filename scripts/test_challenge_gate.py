#!/usr/bin/env python3
"""Offline tests for the challenge registry and evidence boundary."""
import contextlib
import io
import json
import os
import subprocess
import unittest
from unittest import mock

if __package__:
    from . import challenge_gate as gate
else:
    import challenge_gate as gate


class ChallengeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = gate.registry()

    def setUp(self):
        env = mock.patch.dict(os.environ, TMPDIR="/tmp")
        env.start()
        self.addCleanup(env.stop)

    def cli(self, *args):
        stdout = io.StringIO()
        self.logs = io.StringIO()
        rows = {k: v.copy() for k, v in self.rows.items()}
        with mock.patch.object(gate, "registry", return_value=rows), \
                contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(self.logs):
            code = gate.main(args)
        return code, json.loads(stdout.getvalue())

    def test_contracts_and_distinct_commands(self):
        rows = self.rows
        self.assertEqual(list(rows), [f"TL-{i:02}" for i in range(1, 21)])
        self.assertEqual(len({tuple(row["argv"]) for row in rows.values()}), 20)
        self.assertIn("B3", rows["TL-12"]["Observable Contract"])
        for row in rows.values():
            self.assertEqual(row["promotion"], "blocked")
            self.assertTrue(row["evidence"] and row["outstanding"])
            self.assertFalse(row["clears_verification_gate"] or row["clears_promotion"] or row["executed"])

    def test_missing_metadata_and_paths(self):
        book = gate.BOOK.read_text(encoding="utf-8")
        with mock.patch.dict(gate.TARGETS, {"TL-01": gate.TARGETS["TL-02"]}):
            with self.assertRaisesRegex(ValueError, "duplicate challenge command"):
                gate.registry("TL-04")
        with mock.patch.object(gate, "BOOK") as source:
            source.read_text.return_value = book + "\n- **Reference Baseline**: spoofed"
            self.assertEqual(gate.registry("TL-20")["TL-20"], self.rows["TL-20"])
        for original, replacement in [("**Reference Baseline**", "**Removed**"),
                                      ("lean/lean-toolchain", "lean/nonexistent"),
                                      ("lean/lean-toolchain", "scripts/../../etc/passwd"),
                                      ("**Reference Baseline**:", "**Reference Baseline**: TODO:"),
                                      ("**Reference Baseline**:", "**Candidate Scope**:"),
                                      ("scripts/bench_mcp_eval.py --self-test", "scripts/missing.py --self-test"),
                                      ("### `TL-01`", "### `TL-02`")]:
            with self.subTest(original), mock.patch.object(gate, "BOOK") as source:
                source.read_text.return_value = book.replace(original, replacement, 1)
                with self.assertRaises(ValueError):
                    gate.registry()

    def test_inactive_declarations(self):
        test = "#[test]\nfn foo() {}"
        for source, group in [("mod tests {}\n" + test, "tests"),
                              ("mod sub { " + test + " }", None),
                              ("#[ignore]\n" + test, None)]:
            with self.assertRaises(ValueError):
                gate.check_test(source, group, "foo")

    def test_invalid_selectors(self):
        gate.command("pack::tests::test_is_loopback_http_url_rejects_lookalike_hosts")
        for selector in ("", "true", "TODO", "echo ok", "../test", "check::tests::",
                         "missing/fixture", "dag_scheduler::tests::missing",
                         "dag_scheduler::missing::contract_mutants_and_fallback",
                         gate.TARGETS["TL-10"][0].replace("s6_agent_ux_tests", "tests")):
            with self.subTest(selector), self.assertRaises((ValueError, FileNotFoundError)):
                gate.command(selector)

    @mock.patch.object(gate.subprocess, "run")
    def test_no_submission_commands_or_dry_run_evidence(self, spawn):
        for args in (("run", "TL-99"), ("run", "TL-04", "true"), ("run", "TL-04;true"),
                     ("list", "TL-04"), ("validate", "TL-04"), ("show",), ("run",),
                     ("show", "TL-04", "--dry-run"), ("run", "TL-04", "--dry")):
            with self.assertRaises(SystemExit):
                self.cli(*args)
        result = self.cli("run", "TL-04", "--dry-run")[1]
        self.assertEqual((result["status"], result["executed"]), ("dry_run", False))
        self.assertEqual(self.cli("show", "TL-04")[1]["status"], "not_run")
        spawn.assert_not_called()

    @mock.patch.object(gate.subprocess, "run")
    def test_require_named_success_and_clean_exit(self, spawn):
        selector = gate.TARGETS["TL-04"][0]
        header = f"running 1 test\ntest {selector} ... ok\n"
        summary = "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 4 filtered out\n"
        success = header + summary
        skip = "skipping adversarial: no working bwrap\n"
        zero = "test result: ok. 0 passed; 0 failed; 1 ignored; 0 measured; 4 filtered out\n"
        for output, code, err in [("", 0, ""), (zero, 0, ""), (success.replace(selector, "other"), 0, ""),
                                  (success, 1, ""), (header + skip + summary, 0, ""), (success, 0, skip),
                                  (success + zero, 0, ""), (zero + success, 0, ""), (success, 0, zero),
                                  (f"---- {selector} stdout ----\n" + success, 0, ""),
                                  (success + summary, 0, ""), (summary, 0, "")]:
            spawn.return_value = subprocess.CompletedProcess([], code, output, err)
            code, result = self.cli("run", "TL-04")
            self.assertEqual((code, result["status"]), (1, "failed"))
            self.assertIn(err, self.logs.getvalue())
        spawn.return_value = subprocess.CompletedProcess([], 0, header + "info: skipping cache\n" + summary)
        self.assertEqual(self.cli("run", "TL-04")[1]["status"], "focused_pass")

    @mock.patch.object(gate.subprocess, "run")
    def test_checker_requires_explicit_success(self, spawn):
        for key in ("TL-16", "TL-18"):
            for report in ("", "not-json", "[]", '{"ok": false}', '{}', '{"ok": "true"}', '{"ok": true}'):
                spawn.return_value = subprocess.CompletedProcess([], int(report == '{"ok": true}'), report)
                code, row = self.cli("run", key)
                self.assertEqual((code, row["status"], row["executed"]), (1, "failed", True))

    @mock.patch.dict(os.environ, TMPDIR=str(gate.ROOT))
    @mock.patch.object(gate.tempfile, "TemporaryDirectory")
    def test_preflight_and_real_alien_pin_canary(self, temp):
        for extra in ([], ["--dry-run"]):
            code, row = self.cli("run", "TL-12", *extra)
            self.assertEqual((code, row["executed"]), (1, False))
        code, result = self.cli("run", "TL-18")
        self.assertEqual((code, result["status"], result["promotion"]), (0, "pin_sync_pass", "blocked"))
        temp.assert_not_called()

    def test_private_environment(self):
        keys = "GIT_DIR TURBO_LEAN_KERNEL_ENGINE TURBO_LEAN_API_TOKEN RUSTC_WRAPPER LD_PRELOAD CARGO_TARGET_X_RUNNER"

        def inspect(argv, **kwargs):
            env = kwargs["env"]
            self.assertTrue(kwargs["capture_output"])
            self.assertFalse(set(keys.split()).intersection(env))
            self.assertEqual(env["TURBO_LEAN_WRITE_P5_BENCH"], "0")
            self.assertEqual(env["GIT_CONFIG_GLOBAL"], os.devnull)
            for key in ("TURBO_LEAN_STAGING_DIR", "TURBO_LEAN_HOME"):
                path = gate.Path(env[key])
                self.assertEqual(path.parent, gate.Path(env["TMPDIR"]))
                self.assertEqual(path.stat().st_mode & 0o777, 0o700)
            return subprocess.CompletedProcess(argv, 1, "")

        with mock.patch.dict(os.environ, dict.fromkeys(keys.split(), "ambient")), \
                mock.patch.object(gate.subprocess, "run", side_effect=inspect) as spawn:
            self.assertEqual(self.cli("run", "TL-02")[0], 1)
            spawn.assert_called_once()


if __name__ == "__main__":
    unittest.main()
