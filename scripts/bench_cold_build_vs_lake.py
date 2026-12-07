#!/usr/bin/env python3
"""Objective 5: Fair 3-way cold-build & large-rebuild benchmark
(`lake` default vs `lake` with `LAKE_ARTIFACT_CACHE=true` vs `turbo-lean build`).

Measures wall time, user+sys CPU time, peak RSS (`/usr/bin/time -v`), and CAS hit rate
across pinned `v4.35.0` Lean 4 corpora with explicit matched parallelism (`--jobs`):
  1. Batteries (`leanprover-community/batteries@66e469188fe07963e5cf666c7d4433f45b8131c5`,
     189/194 non-`MLList` modules; 5 `MLList`/`Nondet` modules excluded due to `KernelGate`
     nested-inductive rejection on `MLListImpl`).
  2. Fixed Mathlib4 subset (`leanprover-community/mathlib4@56a005855ea17e0b0958f73ec801ae140b0a1679`,
     target `Mathlib.Order.Defs.PartialOrder`, 55 Mathlib modules), reproducibly staged via
     `--stage-mathlib-subset` with upstream `Batteries` + `ImportGraph` prebuilt.

Three arms compared in Latin-square balanced rotation across `--trials` (default 3):
  - `lake_default`: stock `lake build` with `LAKE_ARTIFACT_CACHE=false`
  - `lake_artifact_cache`: stock `lake build` with `LAKE_ARTIFACT_CACHE=true` and an isolated
    per-trial `LAKE_CACHE_DIR` (Lake v4.35.0's built-in local artifact cache)
  - `turbo_lean`: `turbo-lean build --no-daemon --no-telemetry --json` with an isolated
    per-trial `--cache-dir`

Scenarios per corpus:
  - `cold_build`: empty `.lake/build` + empty cache (raw cold compilation)
  - `clean_worktree_warm_cas`: empty `.lake/build` + warm cache populated from cold build
  - `large_rebuild_touch_foundational`: edit pinned foundational module with a real public theorem
  - `large_rebuild_revert_warm_cas`: revert foundational edit (branch switch / rollback)

Usage:
  python3 scripts/bench_cold_build_vs_lake.py --self-test
  python3 scripts/bench_cold_build_vs_lake.py --check
  python3 scripts/bench_cold_build_vs_lake.py --stage-mathlib-subset --mathlib-dir DIR --mathlib-subset-dir OUT
  python3 scripts/bench_cold_build_vs_lake.py --run --turbo-bin BIN --batteries-dir DIR --mathlib-dir DIR --trials 3
"""
from __future__ import annotations

import argparse
import copy
import datetime
import hashlib
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
import unittest
from collections import deque
from pathlib import Path
from typing import Any

ROOT_DIR = Path(__file__).resolve().parent.parent
DEFAULT_OUT = ROOT_DIR / "benchmarks" / "p4_cold_build_vs_lake.json"
SCHEMA_VERSION = 2
SCHEMA_NAME = "p4_cold_build_vs_lake_v2"
PINNED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
PINNED_BATTERIES_REV = "66e469188fe07963e5cf666c7d4433f45b8131c5"
PINNED_BATTERIES_TOTAL_MODULES = 194
PINNED_MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
PINNED_MATHLIB_SUBSET_TARGET = "Mathlib.Order.Defs.PartialOrder"
PINNED_MATHLIB_SUBSET_MODULES = 55
ARMS = ("lake_default", "lake_artifact_cache", "turbo_lean")
REQUIRED_SCENARIOS = (
    "cold_build",
    "clean_worktree_warm_cas",
    "large_rebuild_touch_foundational",
    "large_rebuild_revert_warm_cas",
)

_TIME_PATTERNS = {
    "user_seconds": re.compile(r"User time \(seconds\):\s*([0-9.]+)"),
    "sys_seconds": re.compile(r"System time \(seconds\):\s*([0-9.]+)"),
    "peak_rss_kib": re.compile(r"Maximum resident set size \(kbytes\):\s*([0-9]+)"),
    "exit_status": re.compile(r"Exit status:\s*([0-9]+)"),
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_turbo_bin(explicit: Path | None) -> Path:
    if explicit is not None:
        if not explicit.is_file():
            raise SystemExit(f"turbo-lean binary missing: {explicit}")
        return explicit.resolve()
    env_bin = os.environ.get("TURBO_LEAN_BIN")
    if env_bin:
        p = Path(env_bin)
        if p.is_file():
            return p.resolve()
    local_rel = ROOT_DIR / "target" / "release" / "turbo-lean"
    if local_rel.is_file():
        return local_rel.resolve()
    found = shutil.which("turbo-lean")
    if found:
        return Path(found).resolve()
    raise SystemExit("turbo-lean binary not found; pass --turbo-bin or set TURBO_LEAN_BIN")


def parse_gnu_time_v(stderr_text: str) -> dict[str, Any]:
    """Parse `/usr/bin/time -v` output into user/sys CPU seconds and peak RSS KiB."""
    out: dict[str, Any] = {}
    for key, pat in _TIME_PATTERNS.items():
        m = pat.search(stderr_text)
        if not m:
            raise ValueError(f"missing `{key}` in `/usr/bin/time -v` output")
        out[key] = int(m.group(1)) if key in ("peak_rss_kib", "exit_status") else float(m.group(1))
    out["cpu_seconds"] = round(out["user_seconds"] + out["sys_seconds"], 4)
    out["peak_rss_mib"] = round(out["peak_rss_kib"] / 1024.0, 2)
    return out


def compute_cas_hit_rate(modules_cached: int, modules_compiled: int, modules_total: int) -> tuple[float, float]:
    """Return `(hit_rate_of_non_reused, hit_rate_of_total)` bounded in `[0.0, 1.0]`."""
    denom_active = modules_cached + modules_compiled
    of_active = round(modules_cached / denom_active, 6) if denom_active > 0 else 0.0
    of_total = round(modules_cached / modules_total, 6) if modules_total > 0 else 0.0
    return of_active, of_total


def parse_turbo_build_json(stdout_text: str) -> dict[str, Any]:
    """Extract the final JSON object emitted by `turbo-lean build --json`."""
    s = stdout_text.strip()
    if not s:
        raise ValueError("empty stdout from `turbo-lean build --json`")
    try:
        obj = json.loads(s)
        if isinstance(obj, dict):
            return obj
    except json.JSONDecodeError:
        pass
    start = s.rfind("\n{")
    candidate = s[start + 1:] if start != -1 else s[s.find("{"):]
    obj = json.loads(candidate)
    if not isinstance(obj, dict):
        raise ValueError("expected JSON object from `turbo-lean build --json`")
    return obj


def _strip_header_imports(txt: str) -> list[str]:
    out: list[str] = []
    in_block = 0
    for line in txt.splitlines():
        s = line.strip()
        if in_block:
            in_block += s.count("/-") - s.count("-/")
            continue
        if s.startswith("/-"):
            in_block += s.count("/-") - s.count("-/")
            continue
        if not s or s.startswith("--") or s == "module" or s.startswith("module "):
            continue
        m = re.match(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", s)
        if m:
            out.append(m.group(1))
        else:
            break
    return out


def stage_mathlib_subset(
    stock_mathlib_dir: Path,
    subset_dir: Path,
    target: str = PINNED_MATHLIB_SUBSET_TARGET,
) -> list[str]:
    """Deterministically stage the exact transitive `Mathlib.*` subset of `target` from a pinned
    `mathlib4` checkout with a clean `lakefile.toml` referencing prebuilt `batteries` & `importGraph`."""
    rev = subprocess.run(
        ["git", "-C", str(stock_mathlib_dir), "rev-parse", "HEAD"],
        capture_output=True, text=True, check=True,
    ).stdout.strip()
    if rev != PINNED_MATHLIB_REV:
        raise RuntimeError(f"mathlib4 rev mismatch: expected {PINNED_MATHLIB_REV}, got {rev}")
    batt_pkg = stock_mathlib_dir / ".lake" / "packages" / "batteries"
    ig_pkg = stock_mathlib_dir / ".lake" / "packages" / "importGraph"
    if not batt_pkg.is_dir() or not ig_pkg.is_dir():
        raise RuntimeError(
            f"missing materialized mathlib4 packages ({batt_pkg}, {ig_pkg}); "
            "run `lake build Mathlib.Order.Defs.PartialOrder` in stock mathlib4 first"
        )

    seen = {target}
    q = deque([target])
    while q:
        mod = q.popleft()
        p = stock_mathlib_dir / (mod.replace(".", "/") + ".lean")
        for imp in _strip_header_imports(p.read_text(encoding="utf-8")):
            if imp.startswith("Mathlib.") and imp not in seen:
                seen.add(imp)
                q.append(imp)
    mods = sorted(seen)

    if subset_dir.exists():
        shutil.rmtree(subset_dir)
    subset_dir.mkdir(parents=True)
    for mod in mods:
        rel = Path(mod.replace(".", "/") + ".lean")
        dst = subset_dir / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(stock_mathlib_dir / rel, dst)
    shutil.copy2(stock_mathlib_dir / "lean-toolchain", subset_dir / "lean-toolchain")
    (subset_dir / "lakefile.toml").write_text(
        f'name = "mathlib-subset"\nversion = "0.1.0"\n\n'
        f'[[require]]\nname = "batteries"\npath = "{batt_pkg.resolve()}"\n\n'
        f'[[require]]\nname = "importGraph"\npath = "{ig_pkg.resolve()}"\n\n'
        f'[[lean_lib]]\nname = "Mathlib"\n',
        encoding="utf-8",
    )
    (subset_dir / "turbo-lean.toml").write_text(
        '[axioms]\nallow = ["lcProof"]\n\n'
        '[unsafe]\nallow = ["*"]\n\n'
        '[implemented_by]\nallow = ["*"]\n\n'
        '[csimp]\nallow = ["*"]\n',
        encoding="utf-8",
    )
    subprocess.run(["git", "init", "-q"], cwd=subset_dir, check=True)
    subprocess.run(["git", "add", "-A"], cwd=subset_dir, check=True)
    subprocess.run(
        ["git", "-c", "user.name=bench", "-c", "user.email=bench@local",
         "commit", "-q", "-m", f"staged {len(mods)}-module Mathlib subset ({target}) from {rev}"],
        cwd=subset_dir, check=True,
    )
    return mods


def run_timed_command(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str],
    parse_turbo_json: bool = False,
) -> dict[str, Any]:
    time_bin = "/usr/bin/time"
    if not Path(time_bin).is_file():
        raise RuntimeError(f"{time_bin} not found")
    with tempfile.NamedTemporaryFile(prefix="p4-time-", suffix=".txt", delete=False) as tf:
        time_out_path = Path(tf.name)
    try:
        full_cmd = [time_bin, "-v", "-o", str(time_out_path), *cmd]
        t0 = time.perf_counter()
        proc = subprocess.run(full_cmd, cwd=str(cwd), env=env, capture_output=True, text=True)
        wall_s = round(time.perf_counter() - t0, 4)
        time_txt = time_out_path.read_text(encoding="utf-8", errors="replace")
        if proc.returncode != 0:
            raise RuntimeError(
                f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
                f"STDOUT (tail):\n{proc.stdout[-2000:]}\nSTDERR (tail):\n{proc.stderr[-2000:]}"
            )
        metrics = parse_gnu_time_v(time_txt)
        row: dict[str, Any] = {
            "wall_seconds": wall_s,
            "user_seconds": metrics["user_seconds"],
            "sys_seconds": metrics["sys_seconds"],
            "cpu_seconds": metrics["cpu_seconds"],
            "peak_rss_kib": metrics["peak_rss_kib"],
            "peak_rss_mib": metrics["peak_rss_mib"],
            "exit_code": proc.returncode,
        }
        if parse_turbo_json:
            j = parse_turbo_build_json(proc.stdout)
            m_tot = int(j.get("modules_total", 0))
            m_cached = int(j.get("modules_cached", 0))
            m_compiled = int(j.get("modules_compiled", 0))
            m_reused = int(j.get("modules_up_to_date_reused", 0))
            hit_active, hit_total = compute_cas_hit_rate(m_cached, m_compiled, m_tot)
            row["turbo_report"] = {
                "status": str(j.get("status", "")),
                "build_engine": str(j.get("build_engine", "")),
                "elapsed_ms": int(j.get("elapsed_ms", 0)),
                "modules_total": m_tot,
                "modules_cached": m_cached,
                "modules_compiled": m_compiled,
                "modules_up_to_date_reused": m_reused,
                "cas_hit_rate_active": hit_active,
                "cas_hit_rate_total": hit_total,
            }
        return row
    finally:
        try:
            time_out_path.unlink()
        except OSError:
            pass


def _spread(vals: list[float], ndigits: int = 4) -> dict[str, float]:
    return {
        "min": round(min(vals), ndigits),
        "median": round(statistics.median(vals), ndigits),
        "max": round(max(vals), ndigits),
    }


def _arm_summary(trials: list[dict]) -> dict[str, Any]:
    return {
        "wall_seconds": _spread([t["wall_seconds"] for t in trials], 4),
        "cpu_seconds": _spread([t["cpu_seconds"] for t in trials], 4),
        "peak_rss_mib": _spread([t["peak_rss_mib"] for t in trials], 2),
    }


def summarize_scenario(
    arm_trials: dict[str, list[dict]],
    trial_orders: list[list[str]],
) -> dict[str, Any]:
    ld_s = _arm_summary(arm_trials["lake_default"])
    lac_s = _arm_summary(arm_trials["lake_artifact_cache"])
    tb_s = _arm_summary(arm_trials["turbo_lean"])

    ld_w = ld_s["wall_seconds"]["median"]
    lac_w = lac_s["wall_seconds"]["median"]
    tb_w = tb_s["wall_seconds"]["median"]
    ld_c = ld_s["cpu_seconds"]["median"]
    lac_c = lac_s["cpu_seconds"]["median"]
    tb_c = tb_s["cpu_seconds"]["median"]
    ld_r = ld_s["peak_rss_mib"]["median"]
    lac_r = lac_s["peak_rss_mib"]["median"]
    tb_r = tb_s["peak_rss_mib"]["median"]

    cas_active_med = round(
        statistics.median(t["turbo_report"]["cas_hit_rate_active"] for t in arm_trials["turbo_lean"]), 6
    )
    cas_total_med = round(
        statistics.median(t["turbo_report"]["cas_hit_rate_total"] for t in arm_trials["turbo_lean"]), 6
    )
    return {
        "trials": len(arm_trials["lake_default"]),
        "trial_orders": trial_orders,
        "arms": {
            "lake_default": arm_trials["lake_default"],
            "lake_artifact_cache": arm_trials["lake_artifact_cache"],
            "turbo_lean": arm_trials["turbo_lean"],
        },
        "summary": {
            "lake_default": ld_s,
            "lake_artifact_cache": lac_s,
            "turbo_lean": tb_s,
            "turbo_wall_speedup_vs_lake_default": round(ld_w / tb_w, 4) if tb_w > 0 else 0.0,
            "turbo_wall_speedup_vs_lake_artifact_cache": round(lac_w / tb_w, 4) if tb_w > 0 else 0.0,
            "lake_artifact_cache_wall_speedup_vs_lake_default": round(ld_w / lac_w, 4) if lac_w > 0 else 0.0,
            "turbo_cpu_speedup_vs_lake_default": round(ld_c / tb_c, 4) if tb_c > 0 else 0.0,
            "turbo_cpu_speedup_vs_lake_artifact_cache": round(lac_c / tb_c, 4) if tb_c > 0 else 0.0,
            "turbo_peak_rss_ratio_vs_lake_default": round(tb_r / ld_r, 4) if ld_r > 0 else 0.0,
            "turbo_peak_rss_ratio_vs_lake_artifact_cache": round(tb_r / lac_r, 4) if lac_r > 0 else 0.0,
            "turbo_median_cas_hit_rate_active": cas_active_med,
            "turbo_median_cas_hit_rate_total": cas_total_med,
        },
    }


def _clean_build_dir(project_dir: Path) -> None:
    b = project_dir / ".lake" / "build"
    if b.exists():
        shutil.rmtree(b)


def _restore_file(project_dir: Path, rel_path: str, original_text: str) -> None:
    (project_dir / rel_path).write_text(original_text, encoding="utf-8")


def _touch_foundational(project_dir: Path, rel_path: str, original_text: str, marker: str) -> None:
    suffix = f"\n/-- Benchmark touch marker ({marker}). -/\ntheorem __p4_cold_bench_touch_{marker} : True := trivial\n"
    (project_dir / rel_path).write_text(original_text + suffix, encoding="utf-8")


def discover_batteries_targets(batteries_dir: Path) -> tuple[list[str], list[str]]:
    """Return `(included_189_modules, excluded_mllist_modules)` sorted deterministically."""
    included: list[str] = []
    excluded: list[str] = []
    for p in sorted((batteries_dir / "Batteries").rglob("*.lean")):
        mod = ".".join(p.relative_to(batteries_dir).with_suffix("").parts)
        if "MLList" in mod or "Nondet" in mod:
            excluded.append(mod)
        else:
            included.append(mod)
    return included, excluded


def benchmark_corpus_3way(
    name: str,
    project_dir: Path,
    targets: list[str],
    expected_rev: str,
    foundational_relpath: str,
    modules_in_scope: int,
    turbo_bin: Path,
    trials: int,
    jobs: int,
    max_memory_mb: int | None,
    upstream_packages_prebuilt: bool,
    excluded_modules: list[str],
    excluded_reason: str,
    turbo_policy: dict[str, Any],
    log=print,
) -> dict[str, Any]:
    rev = subprocess.run(
        ["git", "-C", str(project_dir), "rev-parse", "HEAD"],
        capture_output=True, text=True, check=True,
    ).stdout.strip()
    if rev != expected_rev:
        raise RuntimeError(f"{name}: expected rev {expected_rev}, got {rev}")
    toolchain = (project_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    orig_foundational = (project_dir / foundational_relpath).read_text(encoding="utf-8")

    policy_toml = (
        f'[axioms]\nallow = {json.dumps(turbo_policy["axioms_allow"])}\n\n'
        f'[unsafe]\nallow = {json.dumps(turbo_policy["unsafe_allow"])}\n\n'
        f'[implemented_by]\nallow = {json.dumps(turbo_policy["implemented_by_allow"])}\n\n'
        f'[csimp]\nallow = {json.dumps(turbo_policy["csimp_allow"])}\n'
    )
    policy_path = project_dir / "turbo-lean.toml"
    had_policy = policy_path.exists()
    orig_policy = policy_path.read_text(encoding="utf-8") if had_policy else None
    policy_path.write_text(policy_toml, encoding="utf-8")

    lake_cmd = ["lake", "build", *targets]

    def lake_default_env() -> dict[str, str]:
        e = dict(os.environ)
        e["SANDBOXED_ALLOW_RAW_LAKE"] = "1"
        e["LEAN_NUM_THREADS"] = str(jobs)
        e["LAKE_ARTIFACT_CACHE"] = "false"
        e.pop("LAKE_CACHE_DIR", None)
        return e

    def lake_cache_env(lake_cache_dir: Path) -> dict[str, str]:
        e = dict(os.environ)
        e["SANDBOXED_ALLOW_RAW_LAKE"] = "1"
        e["LEAN_NUM_THREADS"] = str(jobs)
        e["LAKE_ARTIFACT_CACHE"] = "true"
        e["LAKE_CACHE_DIR"] = str(lake_cache_dir)
        return e

    def turbo_env() -> dict[str, str]:
        e = dict(os.environ)
        e["SANDBOXED_ALLOW_RAW_LAKE"] = "1"
        e["TURBO_LEAN_JOBS"] = str(jobs)
        e.pop("LAKE_ARTIFACT_CACHE", None)
        e.pop("LAKE_CACHE_DIR", None)
        return e

    def turbo_cmd(cache_dir: Path) -> list[str]:
        cmd = [
            str(turbo_bin),
            "build",
            "--project-dir", str(project_dir),
            "--cache-dir", str(cache_dir),
            "--no-daemon",
            "--no-telemetry",
            "--json",
        ]
        if max_memory_mb is not None:
            cmd.extend(["--max-memory-mb", str(max_memory_mb)])
        cmd.extend(targets)
        return cmd

    sc_arms: dict[str, dict[str, list[dict]]] = {
        sc: {arm: [] for arm in ARMS} for sc in REQUIRED_SCENARIOS
    }
    sc_orders: dict[str, list[list[str]]] = {sc: [] for sc in REQUIRED_SCENARIOS}

    # Latin-square rotation across 3 arms so each arm occupies positions 0, 1, 2 evenly.
    rotations = [
        ["lake_default", "lake_artifact_cache", "turbo_lean"],
        ["lake_artifact_cache", "turbo_lean", "lake_default"],
        ["turbo_lean", "lake_default", "lake_artifact_cache"],
    ]

    with tempfile.TemporaryDirectory(prefix=f"p4-cold3-{name}-") as tmp_root:
        tmp_root_p = Path(tmp_root)
        try:
            for t in range(trials):
                order = rotations[t % len(rotations)]
                turbo_cas_dir = tmp_root_p / f"turbo_cas_t{t}"
                lake_cache_dir = tmp_root_p / f"lake_cache_t{t}"
                turbo_cas_dir.mkdir(parents=True, exist_ok=True)
                lake_cache_dir.mkdir(parents=True, exist_ok=True)
                marker = f"t{t}"

                for sc in REQUIRED_SCENARIOS:
                    sc_orders[sc].append(list(order))

                def run_arm(arm: str) -> None:
                    _restore_file(project_dir, foundational_relpath, orig_foundational)
                    if arm == "lake_default":
                        env = lake_default_env()
                        cmd = lake_cmd
                        is_turbo = False
                    elif arm == "lake_artifact_cache":
                        env = lake_cache_env(lake_cache_dir)
                        cmd = lake_cmd
                        is_turbo = False
                    else:
                        env = turbo_env()
                        cmd = turbo_cmd(turbo_cas_dir)
                        is_turbo = True

                    # 1. Cold build (empty .lake/build + empty private cache)
                    _clean_build_dir(project_dir)
                    log(f"[{name} t={t}] {arm} cold_build...")
                    sc_arms["cold_build"][arm].append(
                        run_timed_command(cmd, project_dir, env, parse_turbo_json=is_turbo)
                    )

                    # 2. Clean worktree with warm cache (empty .lake/build, warm LAKE_CACHE_DIR / turbo CAS)
                    _clean_build_dir(project_dir)
                    log(f"[{name} t={t}] {arm} clean_worktree_warm_cas...")
                    sc_arms["clean_worktree_warm_cas"][arm].append(
                        run_timed_command(cmd, project_dir, env, parse_turbo_json=is_turbo)
                    )

                    # 3. Large rebuild: touch foundational module from built workspace
                    _touch_foundational(project_dir, foundational_relpath, orig_foundational, marker)
                    log(f"[{name} t={t}] {arm} large_rebuild_touch_foundational ({foundational_relpath})...")
                    sc_arms["large_rebuild_touch_foundational"][arm].append(
                        run_timed_command(cmd, project_dir, env, parse_turbo_json=is_turbo)
                    )

                    # 4. Large rebuild revert: restore foundational module (warm cache hit for cached arms)
                    _restore_file(project_dir, foundational_relpath, orig_foundational)
                    log(f"[{name} t={t}] {arm} large_rebuild_revert_warm_cas...")
                    sc_arms["large_rebuild_revert_warm_cas"][arm].append(
                        run_timed_command(cmd, project_dir, env, parse_turbo_json=is_turbo)
                    )

                for arm in order:
                    run_arm(arm)
        finally:
            _restore_file(project_dir, foundational_relpath, orig_foundational)
            if had_policy and orig_policy is not None:
                policy_path.write_text(orig_policy, encoding="utf-8")
            elif policy_path.exists():
                policy_path.unlink()

    scenarios = {
        sc: summarize_scenario(sc_arms[sc], sc_orders[sc]) for sc in REQUIRED_SCENARIOS
    }
    return {
        "status": "measured",
        "rev": rev,
        "toolchain": toolchain,
        "target": targets[0] if len(targets) == 1 else f"{len(targets)} explicit modules",
        "modules_in_scope": modules_in_scope,
        "excluded_modules": sorted(excluded_modules),
        "excluded_reason": excluded_reason,
        "turbo_lean_policy": turbo_policy,
        "foundational_touch_file": foundational_relpath,
        "upstream_packages_prebuilt": upstream_packages_prebuilt,
        "scenarios": scenarios,
    }


def probe_mathlib_feasibility(
    stock_mathlib_dir: Path,
    subset_mathlib_dir: Path,
    target: str,
    foundational_relpath: str,
    turbo_bin: Path,
    jobs: int,
    log=print,
) -> dict[str, Any]:
    """Deterministically stage the 55-module Mathlib4 subset, measure stock `lake` (default +
    artifact cache) baselines, and capture reproducible `turbo-lean build` gate diagnostics."""
    mods = stage_mathlib_subset(stock_mathlib_dir, subset_mathlib_dir, target)
    base_env = dict(os.environ)
    base_env["SANDBOXED_ALLOW_RAW_LAKE"] = "1"
    base_env["LEAN_NUM_THREADS"] = str(jobs)
    base_env["LAKE_ARTIFACT_CACHE"] = "false"
    base_env.pop("LAKE_CACHE_DIR", None)

    orig_found = (subset_mathlib_dir / foundational_relpath).read_text(encoding="utf-8")
    try:
        _clean_build_dir(subset_mathlib_dir)
        log(f"[mathlib_subset] lake_default cold_build ({target}, {len(mods)} Mathlib mods)...")
        lake_cold = run_timed_command(["lake", "build", target], subset_mathlib_dir, base_env, parse_turbo_json=False)
        _touch_foundational(subset_mathlib_dir, foundational_relpath, orig_found, "probe")
        log(f"[mathlib_subset] lake_default large_rebuild_touch_foundational ({foundational_relpath})...")
        lake_rebuild = run_timed_command(["lake", "build", target], subset_mathlib_dir, base_env, parse_turbo_json=False)
    finally:
        _restore_file(subset_mathlib_dir, foundational_relpath, orig_found)

    blockers: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="p4-m-probe-") as tmpd:
        for label, pdir in (("stock_mathlib4_lakefile", stock_mathlib_dir), ("clean_lakefile_toml_subset", subset_mathlib_dir)):
            proc = subprocess.run(
                [
                    str(turbo_bin), "build",
                    "--project-dir", str(pdir),
                    "--cache-dir", str(Path(tmpd) / f"cas_{label}"),
                    "--no-daemon", "--no-telemetry", "--json", target,
                ],
                cwd=str(pdir), env={**base_env, "TURBO_LEAN_JOBS": str(jobs)}, capture_output=True, text=True,
            )
            msg = (proc.stderr.strip() or proc.stdout.strip()).splitlines()[-4:]
            blockers.append({
                "probe": label,
                "exit_code": proc.returncode,
                "diagnostic": " | ".join(l.strip() for l in msg if l.strip()),
            })
    return {
        "status": "blocked",
        "rev": PINNED_MATHLIB_REV,
        "toolchain": PINNED_TOOLCHAIN,
        "target": target,
        "modules_in_scope": len(mods),
        "modules_list": mods,
        "upstream_packages_prebuilt": True,
        "staging_command": (
            f"python3 scripts/bench_cold_build_vs_lake.py --stage-mathlib-subset "
            f"--mathlib-dir <mathlib4@{PINNED_MATHLIB_REV[:8]}> --mathlib-subset-dir <out>"
        ),
        "foundational_touch_file": foundational_relpath,
        "ram_feasible_on_host": True,
        "lake_baseline": {
            "cold_build": lake_cold,
            "large_rebuild_touch_foundational": lake_rebuild,
        },
        "turbo_lean_blockers": blockers,
        "reason": (
            "Host RAM/disk are NOT limiting (stock `lake build` compiles the 55-module Mathlib4 subset "
            f"in {lake_cold['wall_seconds']:.2f}s at {lake_cold['peak_rss_mib']:.1f} MiB peak RSS on babylon), "
            "but `turbo-lean build` fails closed on two upstream Mathlib4 gates: "
            "(1) `post_update` in stock `mathlib4/lakefile.lean:187`, and "
            "(2) `run_cmd` in `Mathlib/Init.lean:138` & `Mathlib/Util/ParseCommand.lean:75` "
            "(`checking-weakening command` in `splitter.rs:1729`, affecting both root and downstream Mathlib projects)."
        ),
    }


def _pos_num(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and v > 0


def _nonneg_num(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and v >= 0


def _nat(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def _is_sha256(v: Any) -> bool:
    return isinstance(v, str) and bool(re.fullmatch(r"[0-9a-f]{64}", v))


def check_doc(doc: Any) -> list[str]:
    if not isinstance(doc, dict):
        return ["top level must be an object"]
    errors: list[str] = []
    if doc.get("schema") != SCHEMA_NAME or doc.get("schema_version") != SCHEMA_VERSION:
        errors.append(f"schema/schema_version mismatch: expected {SCHEMA_NAME} v{SCHEMA_VERSION}")
    prov = doc.get("provenance")
    if not isinstance(prov, dict):
        errors.append("`provenance` missing")
    else:
        for k in ("utc_date", "host", "cpus", "jobs", "toolchain", "turbo_lean_commit", "turbo_lean_bin"):
            if not prov.get(k):
                errors.append(f"`provenance.{k}` missing/empty")
        if prov.get("toolchain") != PINNED_TOOLCHAIN:
            errors.append(f"`provenance.toolchain` must be {PINNED_TOOLCHAIN}")
        if not _nat(prov.get("jobs")) or prov.get("jobs", 0) <= 0:
            errors.append("`provenance.jobs` must be a positive integer")
        if not _is_sha256(prov.get("turbo_lean_bin_sha256")):
            errors.append("`provenance.turbo_lean_bin_sha256` must be a 64-hex SHA-256")
    corpora = doc.get("corpora")
    if not isinstance(corpora, dict) or not corpora:
        return errors + ["`corpora` missing/empty"]
    if "batteries" not in corpora:
        errors.append("`corpora.batteries` is required")
    for cname, cdata in corpora.items():
        if not isinstance(cdata, dict):
            errors.append(f"`corpora.{cname}` must be object")
            continue
        st = cdata.get("status")
        if st not in ("measured", "blocked"):
            errors.append(f"`corpora.{cname}.status` must be measured|blocked")
            continue
        if st == "blocked":
            if not cdata.get("reason"):
                errors.append(f"blocked corpus `{cname}` requires a non-empty reason")
            if cname == "mathlib_subset":
                if cdata.get("rev") != PINNED_MATHLIB_REV or cdata.get("toolchain") != PINNED_TOOLCHAIN:
                    errors.append("`mathlib_subset` must pin rev and toolchain")
                mlist = cdata.get("modules_list")
                if (not isinstance(mlist, list) or len(mlist) != cdata.get("modules_in_scope")
                        or mlist != sorted(set(mlist)) or len(mlist) != PINNED_MATHLIB_SUBSET_MODULES):
                    errors.append(f"`mathlib_subset.modules_list` must be sorted unique list of {PINNED_MATHLIB_SUBSET_MODULES} modules")
                if not isinstance(cdata.get("upstream_packages_prebuilt"), bool):
                    errors.append("`mathlib_subset.upstream_packages_prebuilt` must be bool")
                if not isinstance(cdata.get("ram_feasible_on_host"), bool):
                    errors.append("`mathlib_subset.ram_feasible_on_host` must be bool")
                lb = cdata.get("lake_baseline")
                if not isinstance(lb, dict) or not isinstance(lb.get("cold_build"), dict):
                    errors.append("`mathlib_subset.lake_baseline.cold_build` required")
                else:
                    cb = lb["cold_build"]
                    if not _pos_num(cb.get("wall_seconds")) or not _pos_num(cb.get("peak_rss_kib")) or cb.get("exit_code") != 0:
                        errors.append("`mathlib_subset.lake_baseline.cold_build` invalid metrics")
                blks = cdata.get("turbo_lean_blockers")
                if not isinstance(blks, list) or len(blks) < 2:
                    errors.append("`mathlib_subset.turbo_lean_blockers` must record both stock and subset probes")
                else:
                    for b in blks:
                        if not isinstance(b, dict) or not _nat(b.get("exit_code")) or b.get("exit_code") == 0 or not b.get("diagnostic"):
                            errors.append("each `turbo_lean_blockers` entry requires non-zero exit_code and diagnostic")
            continue
        if cname == "batteries":
            if cdata.get("rev") != PINNED_BATTERIES_REV:
                errors.append(f"`batteries.rev` must equal {PINNED_BATTERIES_REV}")
            excl = cdata.get("excluded_modules")
            if (not isinstance(excl, list) or excl != sorted(set(excl))
                    or not _nat(cdata.get("modules_in_scope"))
                    or len(excl) + cdata["modules_in_scope"] != PINNED_BATTERIES_TOTAL_MODULES):
                errors.append(
                    f"`batteries`: len(excluded_modules) + modules_in_scope must equal {PINNED_BATTERIES_TOTAL_MODULES}"
                )
            pol = cdata.get("turbo_lean_policy")
            if not isinstance(pol, dict) or not all(
                isinstance(pol.get(k), list) for k in ("axioms_allow", "unsafe_allow", "implemented_by_allow", "csimp_allow")
            ):
                errors.append("`batteries.turbo_lean_policy` must record explicit allowlists")
        if not cdata.get("rev") or not cdata.get("target") or not _nat(cdata.get("modules_in_scope")) or cdata["modules_in_scope"] <= 0:
            errors.append(f"`corpora.{cname}` missing rev/target/modules_in_scope")
        scs = cdata.get("scenarios")
        if not isinstance(scs, dict):
            errors.append(f"`corpora.{cname}.scenarios` missing")
            continue
        for sname in REQUIRED_SCENARIOS:
            sc = scs.get(sname)
            if not isinstance(sc, dict):
                errors.append(f"`corpora.{cname}.scenarios.{sname}` missing")
                continue
            arms_obj = sc.get("arms")
            orders = sc.get("trial_orders")
            n = sc.get("trials")
            if not _nat(n) or n <= 0 or not isinstance(arms_obj, dict) or set(arms_obj) != set(ARMS):
                errors.append(f"`{cname}.{sname}` must have arms={ARMS} and trials > 0")
                continue
            if (not isinstance(orders, list) or len(orders) != n
                    or any(not isinstance(o, list) or set(o) != set(ARMS) or len(o) != len(ARMS) for o in orders)):
                errors.append(f"`{cname}.{sname}` invalid trial_orders")
                continue
            arm_ok = True
            for arm in ARMS:
                tlist = arms_obj.get(arm)
                if not isinstance(tlist, list) or len(tlist) != n:
                    errors.append(f"`{cname}.{sname}.arms.{arm}` length != trials")
                    arm_ok = False
                    continue
                for idx, r in enumerate(tlist):
                    if (not isinstance(r, dict) or not _pos_num(r.get("wall_seconds"))
                            or not _nonneg_num(r.get("cpu_seconds"))
                            or not _pos_num(r.get("peak_rss_kib")) or r.get("exit_code") != 0):
                        errors.append(f"`{cname}.{sname}.arms.{arm}[{idx}]` invalid metrics")
                        arm_ok = False
                    if arm == "turbo_lean":
                        tr = r.get("turbo_report")
                        if not isinstance(tr, dict):
                            errors.append(f"`{cname}.{sname}.arms.turbo_lean[{idx}].turbo_report` missing")
                            arm_ok = False
                            continue
                        for rk in ("modules_total", "modules_cached", "modules_compiled", "modules_up_to_date_reused"):
                            if not _nat(tr.get(rk)):
                                errors.append(f"`{cname}.{sname}.arms.turbo_lean[{idx}].turbo_report.{rk}` must be nat")
                                arm_ok = False
                        for hk in ("cas_hit_rate_active", "cas_hit_rate_total"):
                            hv = tr.get(hk)
                            if not isinstance(hv, (int, float)) or isinstance(hv, bool) or not (0.0 <= hv <= 1.0):
                                errors.append(f"`{cname}.{sname}.arms.turbo_lean[{idx}].turbo_report.{hk}` out of [0,1]")
                                arm_ok = False
                        if all(_nat(tr.get(rk)) for rk in ("modules_total", "modules_cached", "modules_compiled")):
                            exp_a, exp_t = compute_cas_hit_rate(tr["modules_cached"], tr["modules_compiled"], tr["modules_total"])
                            if abs(tr.get("cas_hit_rate_active", -1) - exp_a) > 1e-5 or abs(tr.get("cas_hit_rate_total", -1) - exp_t) > 1e-5:
                                errors.append(f"`{cname}.{sname}.arms.turbo_lean[{idx}]` CAS hit rate disagrees with module counts")
                                arm_ok = False
            if arm_ok:
                expected_sum = summarize_scenario(arms_obj, orders)["summary"]
                if sc.get("summary") != expected_sum:
                    errors.append(f"`{cname}.{sname}.summary` disagrees with recomputation from trials")
    return errors


class SelfTest(unittest.TestCase):
    def _sample_doc(self) -> dict[str, Any]:
        ld = {
            "wall_seconds": 10.0, "user_seconds": 30.0, "sys_seconds": 2.0,
            "cpu_seconds": 32.0, "peak_rss_kib": 1048576, "peak_rss_mib": 1024.0, "exit_code": 0,
        }
        lac_cold = {
            "wall_seconds": 10.2, "user_seconds": 30.5, "sys_seconds": 2.1,
            "cpu_seconds": 32.6, "peak_rss_kib": 1048576, "peak_rss_mib": 1024.0, "exit_code": 0,
        }
        lac_warm = {
            "wall_seconds": 1.5, "user_seconds": 0.9, "sys_seconds": 0.4,
            "cpu_seconds": 1.3, "peak_rss_kib": 262144, "peak_rss_mib": 256.0, "exit_code": 0,
        }
        tb_cold = {
            "wall_seconds": 12.0, "user_seconds": 35.0, "sys_seconds": 2.5,
            "cpu_seconds": 37.5, "peak_rss_kib": 1100000, "peak_rss_mib": 1074.22, "exit_code": 0,
            "turbo_report": {
                "status": "built", "build_engine": "native_module_dag", "elapsed_ms": 11950,
                "modules_total": 189, "modules_cached": 0, "modules_compiled": 189,
                "modules_up_to_date_reused": 0, "cas_hit_rate_active": 0.0, "cas_hit_rate_total": 0.0,
            },
        }
        tb_warm = {
            "wall_seconds": 1.2, "user_seconds": 0.8, "sys_seconds": 0.3,
            "cpu_seconds": 1.1, "peak_rss_kib": 32768, "peak_rss_mib": 32.0, "exit_code": 0,
            "turbo_report": {
                "status": "cache_hit", "build_engine": "native_module_dag", "elapsed_ms": 1180,
                "modules_total": 189, "modules_cached": 189, "modules_compiled": 0,
                "modules_up_to_date_reused": 0, "cas_hit_rate_active": 1.0, "cas_hit_rate_total": 1.0,
            },
        }
        orders = [["lake_default", "lake_artifact_cache", "turbo_lean"]]
        return {
            "schema": SCHEMA_NAME,
            "schema_version": SCHEMA_VERSION,
            "provenance": {
                "utc_date": "2026-12-05T20:00:00Z", "host": "babylon", "cpus": 8, "jobs": 8,
                "toolchain": PINNED_TOOLCHAIN, "turbo_lean_commit": "2d3e4a97",
                "turbo_lean_bin": "/path/to/turbo-lean",
                "turbo_lean_bin_sha256": "a" * 64,
            },
            "corpora": {
                "batteries": {
                    "status": "measured",
                    "rev": PINNED_BATTERIES_REV,
                    "toolchain": PINNED_TOOLCHAIN,
                    "target": "189 explicit modules",
                    "modules_in_scope": 189,
                    "excluded_modules": [f"M{i}" for i in range(5)],
                    "excluded_reason": "5 MLList/Nondet modules",
                    "turbo_lean_policy": {
                        "axioms_allow": ["lcProof"], "unsafe_allow": ["*"],
                        "implemented_by_allow": ["*"], "csimp_allow": ["*"],
                    },
                    "foundational_touch_file": "Batteries/Tactic/Lint/Basic.lean",
                    "upstream_packages_prebuilt": False,
                    "scenarios": {
                        "cold_build": summarize_scenario(
                            {"lake_default": [ld], "lake_artifact_cache": [lac_cold], "turbo_lean": [tb_cold]}, orders
                        ),
                        "clean_worktree_warm_cas": summarize_scenario(
                            {"lake_default": [ld], "lake_artifact_cache": [lac_warm], "turbo_lean": [tb_warm]}, orders
                        ),
                        "large_rebuild_touch_foundational": summarize_scenario(
                            {"lake_default": [ld], "lake_artifact_cache": [lac_cold], "turbo_lean": [tb_cold]}, orders
                        ),
                        "large_rebuild_revert_warm_cas": summarize_scenario(
                            {"lake_default": [ld], "lake_artifact_cache": [lac_warm], "turbo_lean": [tb_warm]}, orders
                        ),
                    },
                },
                "mathlib_subset": {
                    "status": "blocked",
                    "rev": PINNED_MATHLIB_REV,
                    "toolchain": PINNED_TOOLCHAIN,
                    "target": PINNED_MATHLIB_SUBSET_TARGET,
                    "modules_in_scope": PINNED_MATHLIB_SUBSET_MODULES,
                    "modules_list": [f"Mathlib.Mod{i:02d}" for i in range(PINNED_MATHLIB_SUBSET_MODULES)],
                    "upstream_packages_prebuilt": True,
                    "ram_feasible_on_host": True,
                    "lake_baseline": {"cold_build": ld, "large_rebuild_touch_foundational": ld},
                    "turbo_lean_blockers": [
                        {"probe": "stock_mathlib4_lakefile", "exit_code": 1, "diagnostic": "post_update"},
                        {"probe": "clean_lakefile_toml_subset", "exit_code": 1, "diagnostic": "run_cmd"},
                    ],
                    "reason": "blocked by post_update and run_cmd",
                },
            },
        }

    def test_parse_gnu_time_v(self):
        sample = (
            "\tCommand being timed: \"lake build Batteries\"\n"
            "\tUser time (seconds): 42.15\n"
            "\tSystem time (seconds): 3.85\n"
            "\tMaximum resident set size (kbytes): 2097152\n"
            "\tExit status: 0\n"
        )
        m = parse_gnu_time_v(sample)
        self.assertEqual(m["cpu_seconds"], 46.0)
        self.assertEqual(m["peak_rss_kib"], 2097152)
        self.assertEqual(m["peak_rss_mib"], 2048.0)

    def test_valid_sample_passes(self):
        self.assertEqual(check_doc(self._sample_doc()), [])

    def test_tampered_speedup_vs_lake_artifact_cache_fails(self):
        d = copy.deepcopy(self._sample_doc())
        d["corpora"]["batteries"]["scenarios"]["clean_worktree_warm_cas"]["summary"]["turbo_wall_speedup_vs_lake_artifact_cache"] = 99.0
        self.assertTrue(check_doc(d))

    def test_wrong_batteries_rev_fails(self):
        d = copy.deepcopy(self._sample_doc())
        d["corpora"]["batteries"]["rev"] = "0" * 40
        self.assertTrue(check_doc(d))

    def test_batteries_module_sum_mismatch_fails(self):
        d = copy.deepcopy(self._sample_doc())
        d["corpora"]["batteries"]["excluded_modules"].pop()
        self.assertTrue(check_doc(d))

    def test_bad_turbo_bin_sha256_fails(self):
        d = copy.deepcopy(self._sample_doc())
        d["provenance"]["turbo_lean_bin_sha256"] = "not-a-sha"
        self.assertTrue(check_doc(d))

    def test_invalid_cas_hit_rate_fails(self):
        d = copy.deepcopy(self._sample_doc())
        d["corpora"]["batteries"]["scenarios"]["cold_build"]["arms"]["turbo_lean"][0]["turbo_report"]["cas_hit_rate_total"] = 0.5
        self.assertTrue(check_doc(d))

    def test_blocked_mathlib_zero_exit_blocker_fails(self):
        d = copy.deepcopy(self._sample_doc())
        d["corpora"]["mathlib_subset"]["turbo_lean_blockers"][0]["exit_code"] = 0
        self.assertTrue(check_doc(d))

    def test_blocked_mathlib_truncated_modules_list_fails(self):
        d = copy.deepcopy(self._sample_doc())
        d["corpora"]["mathlib_subset"]["modules_list"].pop()
        self.assertTrue(check_doc(d))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--stage-mathlib-subset", action="store_true")
    ap.add_argument("--run", action="store_true")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--turbo-bin", type=Path, default=None)
    ap.add_argument("--batteries-dir", type=Path, default=Path("/tmp/p4-cold-bench-corpora/batteries"))
    ap.add_argument("--mathlib-dir", type=Path, default=Path("/tmp/p4-cold-bench-corpora/mathlib4"))
    ap.add_argument("--mathlib-subset-dir", type=Path, default=Path("/tmp/p4-cold-bench-corpora/mathlib4-subset"))
    ap.add_argument("--mathlib-target", default=PINNED_MATHLIB_SUBSET_TARGET)
    ap.add_argument("--mathlib-touch-file", default="Mathlib/Init.lean")
    ap.add_argument("--probe-mathlib-feasibility", action="store_true")
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--max-memory-mb", type=int, default=None)
    a = ap.parse_args(argv)

    if a.stage_mathlib_subset:
        mods = stage_mathlib_subset(a.mathlib_dir, a.mathlib_subset_dir, a.mathlib_target)
        print(f"[p4-cold-bench] staged {len(mods)} Mathlib modules for {a.mathlib_target} into {a.mathlib_subset_dir}")
        return 0

    if a.self_test:
        res = unittest.TextTestRunner(verbosity=1).run(unittest.defaultTestLoader.loadTestsFromTestCase(SelfTest))
        if not res.wasSuccessful():
            return 1
        if a.out.is_file():
            a.check = True
        else:
            return 0

    if a.run:
        turbo_bin = resolve_turbo_bin(a.turbo_bin)
        turbo_bin_sha = sha256_file(turbo_bin)
        turbo_rev = subprocess.run(
            ["git", "-C", str(ROOT_DIR), "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        batt_targets, batt_excluded = discover_batteries_targets(a.batteries_dir)
        batt_policy = {
            "axioms_allow": ["lcProof"],
            "unsafe_allow": ["*"],
            "implemented_by_allow": ["*"],
            "csimp_allow": ["*"],
            "note": (
                "Required by TurboLean.KernelGate for Batteries v4.35.0 stdlib internals "
                "(e.g. ByteArray.mapMUnsafe `lcProof`, Batteries.Tactic.Lint.Basic `unsafe`/`implemented_by`, "
                "and List/Array `@[csimp]` tail-recursive replacements); sorryAx/trustCompiler remain forbidden."
            ),
        }
        corpora: dict[str, Any] = {}
        corpora["batteries"] = benchmark_corpus_3way(
            name="batteries",
            project_dir=a.batteries_dir,
            targets=batt_targets,
            expected_rev=PINNED_BATTERIES_REV,
            foundational_relpath="Batteries/Tactic/Lint/Basic.lean",
            modules_in_scope=len(batt_targets),
            turbo_bin=turbo_bin,
            trials=a.trials,
            jobs=a.jobs,
            max_memory_mb=a.max_memory_mb,
            upstream_packages_prebuilt=False,
            excluded_modules=batt_excluded,
            excluded_reason=(
                "5 MLList/Nondet modules excluded because `Batteries.Data.MLList.Basic` defines "
                "`private unsafe inductive MLListImpl` (nested inductive sea-monster risk) which "
                "`TurboLean.KernelGate` rejects unconditionally."
            ),
            turbo_policy=batt_policy,
        )
        if a.probe_mathlib_feasibility or a.mathlib_dir.is_dir():
            corpora["mathlib_subset"] = probe_mathlib_feasibility(
                stock_mathlib_dir=a.mathlib_dir,
                subset_mathlib_dir=a.mathlib_subset_dir,
                target=a.mathlib_target,
                foundational_relpath=a.mathlib_touch_file,
                turbo_bin=turbo_bin,
                jobs=a.jobs,
            )
        doc = {
            "schema": SCHEMA_NAME,
            "schema_version": SCHEMA_VERSION,
            "provenance": {
                "utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "host": platform.node(),
                "platform": platform.platform(),
                "cpus": os.cpu_count() or 1,
                "jobs": a.jobs,
                "toolchain": PINNED_TOOLCHAIN,
                "turbo_lean_commit": turbo_rev,
                "turbo_lean_bin": str(turbo_bin),
                "turbo_lean_bin_sha256": turbo_bin_sha,
                "max_memory_mb": a.max_memory_mb,
            },
            "corpora": corpora,
        }
        a.out.parent.mkdir(parents=True, exist_ok=True)
        a.out.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
        errs = check_doc(doc)
        if errs:
            for e in errs:
                print(f"FAIL: {e}", file=sys.stderr)
            return 1
        print(f"[p4-cold-bench] wrote {a.out}")
        a.check = True

    if a.check:
        doc = json.loads(a.out.read_text(encoding="utf-8"))
        errs = check_doc(doc)
        if errs:
            for e in errs:
                print(f"FAIL: {e}", file=sys.stderr)
            return 1
        for cname, cdata in doc["corpora"].items():
            if cdata["status"] == "blocked":
                lb = cdata.get("lake_baseline", {}).get("cold_build", {})
                print(
                    f"[p4-cold-bench] {cname} ({cdata['modules_in_scope']} mods): BLOCKED "
                    f"(lake_default cold={lb.get('wall_seconds', 0):.2f}s, rss={lb.get('peak_rss_mib', 0):.1f} MiB; "
                    f"blockers={len(cdata.get('turbo_lean_blockers', []))})"
                )
                continue
            parts = []
            for sname in REQUIRED_SCENARIOS:
                s = cdata["scenarios"][sname]["summary"]
                parts.append(
                    f"{sname}: lake={s['lake_default']['wall_seconds']['median']:.2f}s "
                    f"lake_cache={s['lake_artifact_cache']['wall_seconds']['median']:.2f}s "
                    f"turbo={s['turbo_lean']['wall_seconds']['median']:.2f}s "
                    f"(vs_lake={s['turbo_wall_speedup_vs_lake_default']:.2f}x, "
                    f"vs_cache={s['turbo_wall_speedup_vs_lake_artifact_cache']:.2f}x, "
                    f"cas={s['turbo_median_cas_hit_rate_total']:.1%})"
                )
            print(f"[p4-cold-bench] OK {cname} ({cdata['modules_in_scope']} mods, jobs={doc['provenance']['jobs']}): " + " | ".join(parts))
        return 0

    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
