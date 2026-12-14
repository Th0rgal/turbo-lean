#!/usr/bin/env python3
"""Tests for Stage 1 deterministic trace freezing and canonical verification."""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bench_agent_trace as bat

SCRIPT = Path(__file__).resolve().parent / "bench_agent_trace.py"

def _run_git(root: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True, check=True).stdout.strip()

def _init_pinned_repo(root: Path) -> bat.CorpusPin:
    for git_args in (("init",), ("config", "user.name", "Test"), ("config", "user.email", "test@example.invalid")):
        _run_git(root, *git_args)
    tc_bytes = (bat.PINNED_CORPUS.lean_toolchain + "\n").encode("utf-8")
    (root / "lean-toolchain").write_bytes(tc_bytes)
    for rel in sorted(bat.PINNED_FILES):
        target = root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(f"-- fixture {rel}\n", encoding="utf-8")
    _run_git(root, "add", ".")
    _run_git(root, "commit", "--no-gpg-sign", "-m", "fixture")
    files = {rel: (_run_git(root, "rev-parse", f"HEAD:{rel}"), hashlib.sha256((root / rel).read_bytes()).hexdigest()) for rel in sorted(bat.PINNED_FILES)}
    return bat.CorpusPin(
        rev=_run_git(root, "rev-parse", "HEAD"), tree_sha=_run_git(root, "rev-parse", "HEAD^{tree}"),
        lean_toolchain_blob=_run_git(root, "rev-parse", "HEAD:lean-toolchain"),
        lean_toolchain_sha256=hashlib.sha256(tc_bytes).hexdigest(), files=files,
    )

def _reseal(trace: dict, mutate) -> dict:
    copy_t = copy.deepcopy(trace)
    mutate(copy_t)
    copy_t["trace_sha256"] = bat.canonical_trace_digest(copy_t)
    return copy_t

def _cli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run([sys.executable, "-B", str(SCRIPT), *args], capture_output=True, text=True, check=False)

class TestAgentTraceStage1(unittest.TestCase):
    def test_synthetic_freeze_explicitly_unbound_and_deterministic(self) -> None:
        t1 = bat.build_trace(synthetic_unbound=True)
        t2 = bat.build_trace(synthetic_unbound=True)
        self.assertEqual(json.dumps(t1, sort_keys=True), json.dumps(t2, sort_keys=True))
        self.assertEqual((t1["corpus_bound"], t1["corpus"]["digest_mode"], t1["corpus"]["tree_sha"]), (False, "synthetic_unbound", None))
        self.assertEqual((t1["waves"], t1["min_rounds"], len(t1["edits"])), (4, 5, 69))
        self.assertRaises(bat.FormatError, bat.verify_trace, t1)
        summary = bat.verify_trace(t1, allow_synthetic=True)
        self.assertEqual((summary["ok"], summary["corpus_bound"], summary["counts"]["valid_edit"]), (True, False, 60))
        for bad in ({"waves": 3, "synthetic_unbound": True}, {"min_rounds": 4, "synthetic_unbound": True}, {"waves": True, "synthetic_unbound": True}, {}):
            self.assertRaises(bat.FormatError, bat.build_trace, **bad)

    def test_real_corpus_git_binding_and_negative_checkout_gates(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo, plain = Path(td) / "batteries", Path(td) / "plain"
            repo.mkdir()
            plain.mkdir()
            pin = _init_pinned_repo(repo)
            trace = bat.build_trace(corpus_dir=repo, pin=pin)
            self.assertEqual((trace["corpus_bound"], trace["corpus"]["digest_mode"], trace["corpus"]["tree_sha"]), (True, "corpus_files", pin.tree_sha))

            # Disallow fake real-mode without corpus_dir, allow_synthetic on real trace, or resealed real tamper.
            self.assertRaises(bat.FormatError, bat.verify_trace, trace, pin=pin)
            self.assertRaises(bat.FormatError, bat.verify_trace, trace, corpus_dir=repo, allow_synthetic=True, pin=pin)
            verified = bat.verify_trace(trace, corpus_dir=repo, pin=pin)
            self.assertTrue(verified["ok"] and verified["corpus_bound"])
            self.assertRaises(bat.FormatError, bat.verify_trace, _reseal(trace, lambda t: t["dispatch_order"].reverse()), corpus_dir=repo, pin=pin)
            synth = bat.build_trace(synthetic_unbound=True, pin=pin)
            self.assertRaises(bat.FormatError, bat.verify_trace, synth, corpus_dir=repo, allow_synthetic=True, pin=pin)
            self.assertRaises(bat.FormatError, bat.load_verified_corpus, repo / "Batteries", pin=pin)
            self.assertRaises(bat.FormatError, bat.load_verified_corpus, plain, pin=pin)

            target = repo / "Batteries/Data/Nat/Lemmas.lean"
            orig, stray, ext = target.read_bytes(), repo / "Untracked.lean", Path(td) / "ext.lean"
            ext.write_bytes(orig)
            for corrupt, restore in (
                (lambda: target.write_bytes(orig + b"-- dirty\n"), lambda: target.write_bytes(orig)),
                (lambda: stray.write_text("-- rogue\n", encoding="utf-8"), stray.unlink),
                (lambda: (target.unlink(), target.symlink_to(ext)), lambda: (target.unlink(), target.write_bytes(orig))),
            ):
                corrupt()
                try:
                    self.assertRaises(bat.FormatError, bat.verify_trace, trace, corpus_dir=repo, pin=pin)
                finally:
                    restore()

            (repo / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            _run_git(repo, "add", "lean-toolchain")
            _run_git(repo, "commit", "--no-gpg-sign", "-m", "drift")
            self.assertRaises(bat.FormatError, bat.verify_trace, trace, corpus_dir=repo, pin=pin)

    def test_malicious_resealed_traces_and_strict_json_rejected(self) -> None:
        base = bat.build_trace(synthetic_unbound=True)
        b_idx = next(i for i, e in enumerate(base["edits"]) if e["role"] == "broken_proof")
        r_idx = next(i for i, e in enumerate(base["edits"]) if e["role"] == "repaired_control")
        attacks = [
            ("drop_slot_1", lambda t: t.update(edits=[e for e in t["edits"] if e["slot"] != 1], dispatch_order=[s for s in t["dispatch_order"] if s != 1])),
            ("duplicate_slot_2_as_1", lambda t: t["edits"].__setitem__(0, {**copy.deepcopy(t["edits"][1]), "slot": 1})),
            ("copy_repaired_into_broken", lambda t: t["edits"][b_idx].update({k: t["edits"][r_idx][k] for k in ("snippet", "patch_sha256", "before_sha256", "after_sha256")})),
            ("fake_corpus_files_mode", lambda t: t["corpus"].update(digest_mode="corpus_files")),
            ("fake_corpus_bound_flag", lambda t: t.update(corpus_bound=True)),
            ("reverse_dispatch", lambda t: t["dispatch_order"].reverse()),
            ("bool_slot_trap", lambda t: t["edits"][0].update(slot=True)),
            ("extra_top_key", lambda t: t.update(extra="injected")),
            ("rev_pin_drift", lambda t: t["corpus"].update(rev="0" * 40)),
        ]
        for name, mutate in attacks:
            with self.subTest(attack=name):
                self.assertRaises(bat.FormatError, bat.verify_trace, _reseal(base, mutate), allow_synthetic=True)

        tampered = copy.deepcopy(base)
        tampered["edits"][0]["snippet"] += " "
        self.assertRaises(bat.FormatError, bat.verify_trace, tampered, allow_synthetic=True)

        with tempfile.TemporaryDirectory() as td:
            for name, raw in (("dup.json", '{"a":1,"a":2}'), ("nan.json", '{"x":NaN}'), ("list.json", "[]")):
                path = Path(td) / name
                path.write_text(raw, encoding="utf-8")
                self.assertRaises(bat.FormatError, bat.load_json_strict, path)

    def test_cli_freeze_verify_and_removed_replay(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tf = Path(td) / "trace.json"
            self.assertEqual(_cli("freeze").returncode, 2)
            self.assertEqual(_cli("freeze", "--synthetic-unbound", "--out", str(tf)).returncode, 0)
            self.assertEqual(_cli("verify-trace", "--trace", str(tf)).returncode, 2)
            ok = _cli("verify-trace", "--trace", str(tf), "--allow-synthetic")
            self.assertEqual((ok.returncode, json.loads(ok.stdout)["corpus_bound"]), (0, False))
            fake_real = _reseal(json.loads(tf.read_text(encoding="utf-8")), lambda t: (t.update(corpus_bound=True), t["corpus"].update(digest_mode="corpus_files")))
            tf.write_text(json.dumps(fake_real), encoding="utf-8")
            self.assertEqual((_cli("verify-trace", "--trace", str(tf)).returncode, _cli("replay", "--trace", str(tf)).returncode), (2, 2))

if __name__ == "__main__":
    unittest.main()
