#!/usr/bin/env python3
"""Partitioned Rust test runner for turbo-lean CI.

Runs non-env-mutating integration test binaries and unit tests in parallel
(without global `RUST_TEST_THREADS=1`), runs env-mutating tests serially with
explicit `-- --test-threads=1`, and fails closed unless:
  1. Every test invocation exits 0 with 0 failed tests, and
  2. The sum of executed tests (passed + ignored) across the parallel and serial
     buckets equals the exact count listed by `cargo test -- --list --format terse`.

Self-tests: `python3 scripts/ci_rust_tests.py --self-test`
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import signal
import subprocess
import sys
import time
import unittest
from pathlib import Path
from typing import Sequence

ROOT = Path(__file__).resolve().parent.parent
TESTS_DIR = ROOT / "crates" / "turbo-lean" / "tests"
SERIAL_BIN_BATCH_SIZE: int = 160

# Integration test binaries (top-level files in crates/turbo-lean/tests/*.rs)
# that mutate process-wide environment variables or assert process-table quiescence
# (`daemon_lifecycle::check_no_daemon_leaves_no_processes_or_staging`) and must run
# isolated with --test-threads=1.
SERIAL_INTEGRATION_TESTS: frozenset[str] = frozenset({
    "daemon_lifecycle",
    "lean_option_policy",
    "pluggable_kernel_cli",
})

# Unit-test module prefixes in `--bin turbo-lean` that mutate process-wide env
# vars or explicitly rely on serial execution (`matryoshka::`).
# Passed verbatim to `-- --skip <p>` (parallel pass) and `-- <p> ... --test-threads=1`
# (serial pass), forming an exact mathematical partition of `--bin turbo-lean`.
# Note: `audit_spec` is mounted at `fast_check::audit_spec`, so `"fast_check::"`
# covers all `fast_check::*` and `fast_check::audit_spec::*` tests without redundancy.
BIN_SERIAL_FILTERS: tuple[str, ...] = (
    "check::",
    "db::",
    "global_cli_flag_tests::",
    "fast_check::",
    "invocation_receipt_tests::",
    "lake_build::",
    "matryoshka::",
    "mcp::",
    "module_builder::freshness::",
    "module_builder::tests::",
    "pack::",
    "pr_verify::",
    "receipt::",
    "remote_prebuild::",
    "server::",
    "shm_cache::",
    "splitter::",
    "trusted_tools::",
    "zygote::budget::",
    "zygote::closure::",
    "zygote::daemon::",
    "zygote::tests::",
)

TEST_RESULT_RE = re.compile(
    r"^test result: (?P<status>\w+)\. (?P<passed>\d+) passed; (?P<failed>\d+) failed; "
    r"(?P<ignored>\d+) ignored; (?P<measured>\d+) measured; (?P<filtered>\d+) filtered out",
    re.MULTILINE,
)


def discover_integration_tests(tests_dir: Path = TESTS_DIR) -> list[str]:
    """Return sorted integration test target names from `crates/turbo-lean/tests/*.rs`."""
    if not tests_dir.is_dir():
        raise RuntimeError(f"tests directory not found: {tests_dir}")
    return sorted(p.stem for p in tests_dir.glob("*.rs") if p.is_file())


def parse_listed_tests(stdout: str) -> list[str]:
    """Extract test names from `cargo test ... -- --list --format terse` output."""
    out: list[str] = []
    for line in stdout.splitlines():
        s = line.strip()
        if s.endswith(": test"):
            out.append(s[: -len(": test")])
    return out


def parse_test_results(output: str) -> tuple[int, int, int]:
    """Return (passed, failed, ignored) from the outer `cargo test` summary line.

    Each invocation in this runner targets a single test binary (`--bin` or `--test`),
    so its authoritative summary is the final `test result:` line. Taking `matches[-1]`
    avoids double-counting child `test result:` lines printed by self-re-execing tests
    (e.g. subprocess tests that invoke `current_exe() --exact <test>` with inherited stdout).
    """
    matches = list(TEST_RESULT_RE.finditer(output))
    if not matches:
        raise RuntimeError("No `test result:` summary line found in cargo test output")
    m = matches[-1]
    return int(m.group("passed")), int(m.group("failed")), int(m.group("ignored"))


def chunk_items(items: Sequence[str], batch_size: int) -> list[list[str]]:
    """Split `items` into contiguous non-empty batches of at most `batch_size`."""
    if batch_size <= 0:
        raise ValueError(f"batch_size must be positive, got {batch_size}")
    return [list(items[i : i + batch_size]) for i in range(0, len(items), batch_size)]


def parse_shard_spec(raw: str | None) -> tuple[int, int] | None:
    """Parse optional `--shard <idx>/<total>` (currently supports 1/2 and 2/2)."""
    if raw is None:
        return None
    parts = raw.strip().split("/")
    if len(parts) != 2 or not all(p.isdigit() for p in parts):
        raise ValueError(f"Invalid --shard value {raw!r}: expected '1/2' or '2/2'")
    idx, total = int(parts[0]), int(parts[1])
    if total != 2 or idx not in (1, 2):
        raise ValueError(f"Unsupported --shard value {raw!r}: supported shards are '1/2' and '2/2'")
    return idx, total


def split_serial_bin_two_shards(serial_names: Sequence[str]) -> tuple[list[str], list[str]]:
    """Deterministic disjoint 2-way split of `--bin turbo-lean` serial unit tests.

    Interleaves across modules (`i % 3 != 2` -> shard 1 (~2/3), `i % 3 == 2` -> shard 2 (~1/3))
    so shard 1 (2/3 serial unit + parallel unit) and shard 2 (1/3 serial unit + all integration
    test binaries) balance closely in wall time while forming an exact disjoint cover.
    """
    shard1: list[str] = []
    shard2: list[str] = []
    for i, name in enumerate(serial_names):
        if i % 3 == 2:
            shard2.append(name)
        else:
            shard1.append(name)
    return shard1, shard2


def self_and_ancestor_pids() -> set[int]:
    """Return this process's PID and its Linux `/proc` ancestor chain (never reapable)."""
    protected: set[int] = set()
    pid = os.getpid()
    while pid > 1 and pid not in protected:
        protected.add(pid)
        try:
            stat = Path(f"/proc/{pid}/stat").read_text(encoding="utf-8", errors="replace")
            rparen = stat.rfind(")")
            if rparen < 0:
                break
            fields = stat[rparen + 2 :].split()
            ppid = int(fields[1])
            if ppid <= 1 or ppid == pid:
                break
            pid = ppid
        except OSError:
            break
    return protected


def snapshot_user_pids() -> set[int]:
    """Return all PIDs currently owned by `os.getuid()` on Linux (`/proc`)."""
    proc_root = Path("/proc")
    if not proc_root.is_dir():
        return set()
    uid = os.getuid()
    out: set[int] = set()
    for entry in proc_root.iterdir():
        if not entry.name.isdigit():
            continue
        try:
            if entry.stat().st_uid == uid:
                out.add(int(entry.name))
        except OSError:
            continue
    return out


def is_reapable_test_orphan_process(comm: str, cmdline: str, workspace_root: str) -> bool:
    """Return True only for test-spawned turbo-lean daemons / zygote workers."""
    c = comm.strip()
    if c.startswith("turbo_zygote_"):
        return True
    if c == "turbo-lean":
        return (
            (bool(workspace_root) and workspace_root in cmdline)
            or "--daemon" in cmdline
            or "turbo_" in cmdline
        )
    return False


def reap_new_test_orphans(pre_pids: set[int], workspace_root: str = str(ROOT)) -> int:
    """Terminate newly-spawned test orphan daemons/zygotes created since `pre_pids`.

    Only inspects PIDs absent from `pre_pids`, owned by `os.getuid()`, outside this
    process's ancestor chain, and matching `is_reapable_test_orphan_process`, so
    unrelated host processes are never touched.
    """
    if not Path("/proc").is_dir():
        return 0
    protected = self_and_ancestor_pids()
    candidates = snapshot_user_pids() - pre_pids - protected
    targets: list[int] = []
    for pid in sorted(candidates):
        try:
            comm = Path(f"/proc/{pid}/comm").read_text(encoding="utf-8", errors="replace").strip()
            raw_cmd = Path(f"/proc/{pid}/cmdline").read_bytes()
            cmdline = raw_cmd.replace(b"\x00", b" ").decode("utf-8", errors="replace")
        except OSError:
            continue
        if is_reapable_test_orphan_process(comm, cmdline, workspace_root):
            targets.append(pid)
    if not targets:
        return 0
    for pid in targets:
        try:
            os.kill(pid, signal.SIGTERM)
        except OSError:
            pass
    deadline = time.monotonic() + 0.5
    alive = set(targets)
    while alive and time.monotonic() < deadline:
        for pid in list(alive):
            if not Path(f"/proc/{pid}").exists():
                alive.discard(pid)
        if alive:
            time.sleep(0.05)
    for pid in list(alive):
        try:
            os.kill(pid, signal.SIGKILL)
        except OSError:
            pass
    return len(targets)


def partition_bin_test_names(
    test_names: Sequence[str],
    serial_filters: Sequence[str] = BIN_SERIAL_FILTERS,
) -> tuple[list[str], list[str]]:
    """Mirror libtest's substring filter semantics for `--skip` vs positive filters."""
    parallel: list[str] = []
    serial: list[str] = []
    for name in test_names:
        if any(pat in name for pat in serial_filters):
            serial.append(name)
        else:
            parallel.append(name)
    return parallel, serial


def clean_env() -> dict[str, str]:
    """Return process environment with global RUST_TEST_THREADS stripped."""
    env = dict(os.environ)
    env.pop("RUST_TEST_THREADS", None)
    return env


def run_cmd(cmd: Sequence[str], *, env: dict[str, str], label: str) -> tuple[str, float]:
    """Run a cargo command, returning (combined stdout+stderr, elapsed seconds)."""
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    elapsed = time.monotonic() - t0
    if proc.returncode != 0:
        sys.stdout.write(proc.stdout)
        sys.stdout.flush()
        raise RuntimeError(
            f"[ci_rust_tests] {label} failed with exit code {proc.returncode} after {elapsed:.1f}s: "
            f"{' '.join(cmd)}"
        )
    return proc.stdout, elapsed


def verify_exact_count(label: str, executed: int, expected: int) -> None:
    if executed != expected:
        raise RuntimeError(
            f"[ci_rust_tests] {label} count mismatch (fail-closed): "
            f"executed={executed} != listed={expected}"
        )


def run_suite(jobs: int, shard: tuple[int, int] | None = None) -> int:
    env = clean_env()
    overall_t0 = time.monotonic()
    shard_tag = f"shard {shard[0]}/{shard[1]}" if shard else "full"

    # 1. Pre-compile all test targets once.
    print(f"[ci_rust_tests] ({shard_tag}) Pre-compiling Rust test binaries (--release --locked --no-run)...", flush=True)
    _, build_s = run_cmd(
        ["cargo", "test", "--release", "--locked", "--no-run"],
        env=env,
        label="cargo test --no-run",
    )
    print(f"[ci_rust_tests] Compiled test binaries in {build_s:.1f}s", flush=True)

    # 2. Discover integration test targets and verify all SERIAL_INTEGRATION_TESTS exist.
    integration_bins = discover_integration_tests()
    missing_serial = sorted(SERIAL_INTEGRATION_TESTS - set(integration_bins))
    if missing_serial:
        raise RuntimeError(f"Unknown SERIAL_INTEGRATION_TESTS entries: {missing_serial}")
    parallel_int_bins = [b for b in integration_bins if b not in SERIAL_INTEGRATION_TESTS]
    serial_int_bins = [b for b in integration_bins if b in SERIAL_INTEGRATION_TESTS]

    # 3. Query ground-truth listed test counts for the whole workspace & `--bin turbo-lean`.
    all_list_out, _ = run_cmd(
        ["cargo", "test", "--release", "--locked", "--", "--list", "--format", "terse"],
        env=env,
        label="list all workspace tests",
    )
    expected_workspace_total = len(parse_listed_tests(all_list_out))

    bin_list_out, _ = run_cmd(
        ["cargo", "test", "--release", "--locked", "--bin", "turbo-lean", "--", "--list", "--format", "terse"],
        env=env,
        label="list --bin turbo-lean tests",
    )
    bin_listed_names = parse_listed_tests(bin_list_out)
    expected_bin_total = len(bin_listed_names)
    expected_int_total = expected_workspace_total - expected_bin_total
    exp_bin_par, exp_bin_ser = partition_bin_test_names(bin_listed_names)
    ser_shard1, ser_shard2 = split_serial_bin_two_shards(exp_bin_ser)
    verify_exact_count("bin-unit:serial-shard-cover", len(ser_shard1) + len(ser_shard2), len(exp_bin_ser))

    if shard is None:
        selected_serial = exp_bin_ser
        run_bin_parallel = True
        run_integrations = True
        expected_shard_total = expected_workspace_total
    elif shard == (1, 2):
        selected_serial = ser_shard1
        run_bin_parallel = True
        run_integrations = False
        expected_shard_total = len(ser_shard1) + len(exp_bin_par)
    elif shard == (2, 2):
        selected_serial = ser_shard2
        run_bin_parallel = False
        run_integrations = True
        expected_shard_total = len(ser_shard2) + expected_int_total
    else:
        raise RuntimeError(f"Unsupported shard: {shard}")

    print(
        f"[ci_rust_tests] ({shard_tag}) Ground-truth listed tests: workspace={expected_workspace_total} "
        f"(bin={expected_bin_total}: {len(exp_bin_par)} parallel + {len(exp_bin_ser)} serial "
        f"[s1={len(ser_shard1)}, s2={len(ser_shard2)}]; "
        f"integration={expected_int_total} across {len(parallel_int_bins)} parallel + {len(serial_int_bins)} serial; "
        f"this shard expected={expected_shard_total})",
        flush=True,
    )

    total_passed = 0
    total_ignored = 0

    # 4. Run `--bin turbo-lean` unit tests BEFORE integration test binaries (matching
    #    `cargo test`'s natural order so CLI integration tests that spawn `turbo-lean`
    #    cannot pre-create default `/dev/shm/turbo-lean-staging-*` with umask 0o755
    #    before `check::identity::memo_tests::*` verify private 0o700 staging dirs).
    #    Split the env-mutating serial bucket (`--test-threads=1`) into bounded batches
    #    of `SERIAL_BIN_BATCH_SIZE` exact test names and reap any newly-spawned orphan
    #    `turbo_zygote_*` / test-daemon processes between batches to prevent ENOMEM.
    serial_batches = chunk_items(selected_serial, SERIAL_BIN_BATCH_SIZE)
    bs_p = bs_ig = 0
    bin_ser_dt = 0.0
    for idx, batch in enumerate(serial_batches, 1):
        pre_pids = snapshot_user_pids()
        try:
            out, dt = run_cmd(
                [
                    "cargo", "test", "--release", "--locked", "--bin", "turbo-lean",
                    "--", "--exact", *batch, "--test-threads=1",
                ],
                env=env,
                label=f"bin-unit:serial[{idx}/{len(serial_batches)}]",
            )
        finally:
            reaped = reap_new_test_orphans(pre_pids)
        bp, bf, big = parse_test_results(out)
        if bf != 0:
            raise RuntimeError(f"bin-unit:serial[{idx}/{len(serial_batches)}] reported {bf} failed tests")
        verify_exact_count(f"bin-unit:serial[{idx}/{len(serial_batches)}]", bp + big, len(batch))
        bs_p += bp
        bs_ig += big
        bin_ser_dt += dt
        reap_note = f", reaped {reaped} orphan(s)" if reaped else ""
        print(
            f"  [serial-bin {idx}/{len(serial_batches)}] {bp} passed, {big} ignored ({dt:.1f}s{reap_note})",
            flush=True,
        )
    verify_exact_count("bin-unit:serial", bs_p + bs_ig, len(selected_serial))
    total_passed += bs_p
    total_ignored += bs_ig
    print(f"  [serial-bin] total {bs_p} passed, {bs_ig} ignored ({bin_ser_dt:.1f}s)", flush=True)

    # 5. Run non-env-mutating `--bin turbo-lean` unit tests in parallel via `-- --skip ...`.
    if run_bin_parallel:
        skip_args: list[str] = []
        for pat in BIN_SERIAL_FILTERS:
            skip_args.extend(["--skip", pat])
        bin_par_out, bin_par_dt = run_cmd(
            ["cargo", "test", "--release", "--locked", "--bin", "turbo-lean", "--", *skip_args],
            env=env,
            label="bin-unit:parallel",
        )
        bp_p, bp_f, bp_ig = parse_test_results(bin_par_out)
        if bp_f != 0:
            raise RuntimeError(f"bin-unit:parallel reported {bp_f} failed tests")
        verify_exact_count("bin-unit:parallel", bp_p + bp_ig, len(exp_bin_par))
        if shard is None:
            verify_exact_count("bin-unit:total", (bp_p + bp_ig) + (bs_p + bs_ig), expected_bin_total)
        total_passed += bp_p
        total_ignored += bp_ig
        print(f"  [parallel-bin] {bp_p} passed, {bp_ig} ignored ({bin_par_dt:.1f}s)", flush=True)

    # 6. Run non-env-mutating integration test binaries in parallel across workers.
    if run_integrations:
        int_t0 = time.monotonic()
        max_workers = max(1, min(jobs, len(parallel_int_bins))) if parallel_int_bins else 1
        print(
            f"[ci_rust_tests] Running {len(parallel_int_bins)} non-env-mutating integration test binaries "
            f"across {max_workers} parallel workers...",
            flush=True,
        )

        def _run_int(target: str) -> tuple[str, int, int, float]:
            out, dt = run_cmd(
                ["cargo", "test", "--release", "--locked", "--test", target],
                env=env,
                label=f"integration:{target}",
            )
            p, f, ig = parse_test_results(out)
            if f != 0:
                raise RuntimeError(f"integration:{target} reported {f} failed tests")
            return target, p, ig, dt

        int_passed = int_ignored = 0
        pre_pids = snapshot_user_pids()
        try:
            with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
                futs = [pool.submit(_run_int, t) for t in parallel_int_bins]
                for fut in concurrent.futures.as_completed(futs):
                    target, p, ig, dt = fut.result()
                    int_passed += p
                    int_ignored += ig
                    print(f"  [parallel-int] {target}: {p} passed, {ig} ignored ({dt:.1f}s)", flush=True)
        finally:
            reap_new_test_orphans(pre_pids)
        print(f"[ci_rust_tests] Parallel integration bucket finished in {time.monotonic() - int_t0:.1f}s", flush=True)

        # 7. Run env-mutating integration test binaries serially with --test-threads=1.
        for target in serial_int_bins:
            pre_pids = snapshot_user_pids()
            try:
                out, dt = run_cmd(
                    ["cargo", "test", "--release", "--locked", "--test", target, "--", "--test-threads=1"],
                    env=env,
                    label=f"serial-integration:{target}",
                )
            finally:
                reap_new_test_orphans(pre_pids)
            p, f, ig = parse_test_results(out)
            if f != 0:
                raise RuntimeError(f"serial-integration:{target} reported {f} failed tests")
            int_passed += p
            int_ignored += ig
            print(f"  [serial-int] {target}: {p} passed, {ig} ignored ({dt:.1f}s)", flush=True)

        verify_exact_count("integration:total", int_passed + int_ignored, expected_int_total)
        total_passed += int_passed
        total_ignored += int_ignored

    # 8. Assert total executed tests in this shard exactly equals its listed target count.
    executed_total = total_passed + total_ignored
    verify_exact_count(f"shard:{shard_tag}:total", executed_total, expected_shard_total)
    total_s = time.monotonic() - overall_t0
    print(
        f"[ci_rust_tests] ({shard_tag}) OK: {total_passed} passed, {total_ignored} ignored "
        f"(total={executed_total} == expected={expected_shard_total}, workspace={expected_workspace_total}) in {total_s:.1f}s",
        flush=True,
    )
    return 0


class CiRustTestsSelfTest(unittest.TestCase):
    def test_partition_is_exact_disjoint_cover(self) -> None:
        sample = [
            "phase_timing::tests::t1",
            "c_abi::tests::t2",
            "kernel::tests::t3",
            "module_builder::dag::tests::t4",
            "module_builder::tests::t5",
            "pr_verify::pr_verify_tests::t6",
            "invocation_receipt_tests::t7",
            "global_cli_flag_tests::t8",
            "zygote::worker::pool_queue_tests::t9",
            "zygote::tests::t10",
            "matryoshka::tests::t11",
            "fast_check::audit_spec::tests::t12",
            "fast_check::s6_agent_ux_tests::t13",
        ]
        par, ser = partition_bin_test_names(sample)
        self.assertEqual(set(par) & set(ser), set())
        self.assertEqual(set(par) | set(ser), set(sample))
        self.assertIn("phase_timing::tests::t1", par)
        self.assertIn("module_builder::dag::tests::t4", par)
        self.assertIn("zygote::worker::pool_queue_tests::t9", par)
        self.assertIn("pr_verify::pr_verify_tests::t6", ser)
        self.assertIn("invocation_receipt_tests::t7", ser)
        self.assertIn("matryoshka::tests::t11", ser)
        self.assertIn("fast_check::audit_spec::tests::t12", ser)
        self.assertIn("fast_check::s6_agent_ux_tests::t13", ser)
        for i, p in enumerate(BIN_SERIAL_FILTERS):
            for j, q in enumerate(BIN_SERIAL_FILTERS):
                if i != j:
                    self.assertFalse(
                        q.startswith(p) or f"::{p}" in q,
                        f"Redundant BIN_SERIAL_FILTERS module prefix: {p!r} covered by/covers {q!r}",
                    )

    def test_count_mismatch_fails_closed(self) -> None:
        verify_exact_count("ok", 10, 10)
        with self.assertRaises(RuntimeError):
            verify_exact_count("drop", 9, 10)
        with self.assertRaises(RuntimeError):
            verify_exact_count("dup", 11, 10)

    def test_parse_results_and_list(self) -> None:
        listed = parse_listed_tests("foo::a: test\nfoo::b: test\n2 tests, 0 benchmarks\n")
        self.assertEqual(listed, ["foo::a", "foo::b"])
        out = (
            "running 5 tests\n"
            "test result: ok. 4 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 0.10s\n"
        )
        self.assertEqual(parse_test_results(out), (4, 0, 1))
        with self.assertRaises(RuntimeError):
            parse_test_results("no summary here")

    def test_parse_results_uses_outer_summary_ignoring_child_reexec_lines(self) -> None:
        out = (
            "running 829 tests\n"
            "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 889 filtered out; finished in 0.03s\n"
            "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 889 filtered out; finished in 0.02s\n"
            "test result: ok. 827 passed; 0 failed; 2 ignored; 0 measured; 61 filtered out; finished in 850.00s\n"
        )
        self.assertEqual(parse_test_results(out), (827, 0, 2))

    def test_chunk_items_exact_cover(self) -> None:
        names = [f"mod::t{i}" for i in range(350)]
        batches = chunk_items(names, 160)
        self.assertEqual([len(b) for b in batches], [160, 160, 30])
        self.assertEqual([x for b in batches for x in b], names)
        self.assertEqual(chunk_items([], 160), [])
        with self.assertRaises(ValueError):
            chunk_items(names, 0)

    def test_is_reapable_test_orphan_process_strict_filtering(self) -> None:
        ws = "/opt/actions-runner/_work/turbo-lean/turbo-lean"
        self.assertTrue(is_reapable_test_orphan_process("turbo_zygote_78aecb8e29ccb63d", "turbo_zygote_78aecb8e29ccb63d", ws))
        self.assertTrue(is_reapable_test_orphan_process("turbo-lean", f"{ws}/target/release/turbo-lean daemon", ws))
        self.assertTrue(is_reapable_test_orphan_process("turbo-lean", "/tmp/turbo_test/turbo-lean --daemon", ws))
        self.assertFalse(is_reapable_test_orphan_process("sshd", "/usr/sbin/sshd -D", ws))
        self.assertFalse(is_reapable_test_orphan_process("python3", "python3 scripts/ci_rust_tests.py", ws))
        self.assertFalse(is_reapable_test_orphan_process("turbo-lean", "/usr/local/bin/turbo-lean --version", ws))

    def test_repo_integration_discovery_and_serial_subset(self) -> None:
        bins = discover_integration_tests()
        self.assertGreaterEqual(len(bins), 10)
        self.assertIn("daemon_lifecycle", SERIAL_INTEGRATION_TESTS)
        self.assertIn("lean_option_policy", SERIAL_INTEGRATION_TESTS)
        self.assertIn("pluggable_kernel_cli", SERIAL_INTEGRATION_TESTS)
        self.assertTrue(SERIAL_INTEGRATION_TESTS.issubset(set(bins)))
        self.assertNotIn("support", bins)

    def test_shard_spec_and_exact_two_way_serial_cover(self) -> None:
        self.assertIsNone(parse_shard_spec(None))
        self.assertEqual(parse_shard_spec("1/2"), (1, 2))
        self.assertEqual(parse_shard_spec("2/2"), (2, 2))
        for bad in ("0/2", "3/2", "1/3", "abc", "1/2/3"):
            with self.assertRaises(ValueError):
                parse_shard_spec(bad)
        names = [f"mod::t{i}" for i in range(829)]
        s1, s2 = split_serial_bin_two_shards(names)
        self.assertEqual(set(s1) & set(s2), set())
        self.assertEqual(set(s1) | set(s2), set(names))
        self.assertEqual(len(s1) + len(s2), 829)
        self.assertEqual(len(s1), 553)
        self.assertEqual(len(s2), 276)

    def test_clean_env_strips_global_rust_test_threads(self) -> None:
        old = os.environ.get("RUST_TEST_THREADS")
        os.environ["RUST_TEST_THREADS"] = "1"
        try:
            self.assertNotIn("RUST_TEST_THREADS", clean_env())
        finally:
            if old is None:
                os.environ.pop("RUST_TEST_THREADS", None)
            else:
                os.environ["RUST_TEST_THREADS"] = old


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true", help="Run unit self-tests without invoking cargo")
    ap.add_argument(
        "--jobs",
        type=int,
        default=max(1, os.cpu_count() or 4),
        help="Parallel worker count for non-env-mutating integration test binaries",
    )
    ap.add_argument(
        "--shard",
        type=str,
        default=None,
        help="Optional 2-way shard specifier ('1/2' or '2/2'); omit to run full workspace suite",
    )
    args = ap.parse_args()
    if args.self_test:
        res = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(CiRustTestsSelfTest)
        )
        return 0 if res.wasSuccessful() else 1
    return run_suite(args.jobs, shard=parse_shard_spec(args.shard))


if __name__ == "__main__":
    raise SystemExit(main())
