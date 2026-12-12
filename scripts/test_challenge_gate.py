#!/usr/bin/env python3
"""Offline tests for the challenge registry and evidence boundary."""
import contextlib
import io
import json
import subprocess
import unittest
from unittest import mock

if __package__:
    from . import challenge_gate as gate
else:
    import challenge_gate as gate


class ChallengeTests(unittest.TestCase):
    def cli(self, *args):
        stdout = io.StringIO()
        with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(io.StringIO()):
            code = gate.main(args)
        return code, json.loads(stdout.getvalue())

    def test_contracts_and_distinct_commands(self):
        rows = gate.registry()
        self.assertEqual(list(rows), [f"TL-{i:02}" for i in range(1, 21)])
        self.assertEqual(len({tuple(row["argv"]) for row in rows.values()}), 20)
        self.assertIn("B3", rows["TL-12"]["Observable Contract"])
        for row in rows.values():
            self.assertEqual(row["promotion"], "blocked")
            self.assertTrue(all(row.values()))

    def test_missing_metadata_and_paths(self):
        book = gate.BOOK.read_text()
        for original, replacement in [("**Reference Baseline**", "**Removed**"),
                                      ("lean/lean-toolchain", "lean/nonexistent"),
                                      ("### `TL-01`", "### `TL-02`")]:
            with self.subTest(original), mock.patch.object(gate, "BOOK") as source:
                source.read_text.return_value = book.replace(original, replacement, 1)
                with self.assertRaises(ValueError):
                    gate.registry()

    def test_invalid_selectors(self):
        for selector in ("", "true", "TODO", "echo ok", "../test", "check::tests::",
                         "missing/fixture", "dag_scheduler::tests::missing",
                         "dag_scheduler::missing::contract_mutants_and_fallback",
                         gate.TARGETS["TL-10"][0].replace("s6_agent_ux_tests", "tests")):
            with self.subTest(selector), self.assertRaises((ValueError, FileNotFoundError)):
                gate.command(selector)

    @mock.patch.object(gate.subprocess, "run")
    def test_no_submission_commands_or_dry_run_evidence(self, spawn):
        for args in (("run", "TL-99"), ("run", "TL-04", "true"), ("run", "TL-04;true")):
            with self.assertRaises(SystemExit):
                self.cli(*args)
        self.assertEqual(self.cli("run", "TL-04", "--dry-run")[1]["status"], "dry_run")
        self.assertEqual(self.cli("show", "TL-04")[1]["status"], "not_run")
        spawn.assert_not_called()

    @mock.patch.object(gate.subprocess, "run")
    def test_require_named_success_and_clean_exit(self, spawn):
        selector = gate.TARGETS["TL-04"][0]
        success = (f"test {selector} ... ok\n"
                   "test result: ok. 1 passed; 0 failed; 0 ignored; 4 filtered out\n")
        for output, code in [("", 0), ("test result: ok. 0 passed; 0 failed;", 0),
                             (success.replace(selector, "other"), 0), (success, 1),
                             ("skipping adversarial: no working bwrap\n" + success, 0)]:
            spawn.return_value = subprocess.CompletedProcess([], code, output)
            self.assertEqual(self.cli("run", "TL-04")[0], 1)
        spawn.return_value = subprocess.CompletedProcess([], 0, success)
        self.assertEqual(self.cli("run", "TL-04")[1]["status"], "focused_pass")

    @mock.patch.object(gate.subprocess, "run")
    def test_checker_requires_explicit_success(self, spawn):
        for report in ('{"ok": false}', '{}', '{"ok": "true"}'):
            spawn.return_value = subprocess.CompletedProcess([], 0, report)
            self.assertEqual(self.cli("run", "TL-18")[0], 1)

    def test_real_alien_pin_canary(self):
        code, result = self.cli("run", "TL-18")
        self.assertEqual((code, result["status"], result["promotion"]),
                         (0, "focused_pass", "blocked"))


if __name__ == "__main__":
    unittest.main()
