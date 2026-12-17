# Measured Performance Frontier

**Baseline Production Revision**: `4dca3bbc` + `EXP-B02` (`main`, 2026-12-17)

This document tracks the compact, current performance frontier across all three programs: best integrated results on `main`, best unmerged experimental results, external baselines, dominant remaining bottlenecks, and open vs. falsified hypotheses. Historical structured JSON receipts live in [`benchmarks/`](../benchmarks/).

---

## 1. Best Integrated Results on `main` vs. External Baselines

### Program A — Cold Build Performance

| Corpus & Workload | `turbo-lean` (`main`) | External Baseline (`lake`) | Relative / Status | Receipt |
| --- | --- | --- | --- | --- |
| `batteries` (`66e46918`, 189 mods, 16 vCPU `leanci:xlarge`, N=3 interleaved median) — `turbo-lean build` (cold) | `4j`: **24.65 s** (`16j`: **10.39 s**, `654 MiB` RSS) | `lake build`: `4j` **26.36 s** / `16j` **9.78 s** (`653 MiB` RSS) | Near parity (`16j` `-5.9%` behind Lake; compiler CPU within `1.9%`: `117.2` vs `115.1 CPU-s`) | [`programs/cold-build/EXP-A03.md`](programs/cold-build/EXP-A03.md) |
| `batteries` (`66e46918`, 189 mods, 16 vCPU `leanci:xlarge`, N=3) — `turbo-lean build --audit` (cold + full kernel replay & policy) | `4j`: **35.50 s** (`16j`: **14.67 s**) *(opt-in `POLICY_CHUNK=32`: `4j` **30.64 s**, `-13.7%`)* | `lake build` (unaudited): `4j` **26.36 s** / `16j` **9.78 s** | Policy+import CPU **`15.72 / 10.86 CPU-s`** (`65%` of worker CPU; `9.01 / 7.10 CPU-s` at chunk 32) | [`programs/cold-build/EXP-A03.md`](programs/cold-build/EXP-A03.md) |
| 15,020-module Mathlib-scale workspace (`--release`) — cold pre-scan & output preflight (`EXP-A01` + `EXP-A02`) | **3.725 s** total preflight (`2.230 s` output validation; `132 ms` debug for 30,040 shadow probes) | Pre-`EXP-A01` (`14edbd36`): **> 95 min** pre-scan stall (`7.691 s` post-`EXP-A01` preflight) | **`A1` eliminated (`> 1,500×` pre-scan reduction; `-51.6%` post-`A01` preflight)** | [`programs/cold-build/EXP-A01.md`](programs/cold-build/EXP-A01.md), [`EXP-A02.md`](programs/cold-build/EXP-A02.md) |
| `cedar-spec` (`b182068f`, 362 mods, depth 68, 16 vCPU `boat:xlarge`, N=3) — `turbo-lean build` (`TURBO_LEAN_EMIT_C=1`) | `4j`: **146.62 s** (`16j`: **89.07 s**, `1.38 GiB` RSS) | `lake build Cedar:irArts`: `4j` **163.19 s** / `16j` **85.52 s** (`lake build Cedar`: `166.26 s` / `88.35 s`) | **`-10.2%` faster at `4j` (`3/3` wins)**; `+4.2%` behind `Cedar:irArts` at `16j` | [`programs/cold-build/EXP-A05.md`](programs/cold-build/EXP-A05.md) |

### Program B — Incremental CI Performance

| Corpus & Workload | `turbo-lean` (`main`) | External Baseline (`lake`) | Relative / Status | Receipt |
| --- | --- | --- | --- | --- |
| `batteries` (`66e46918`, 196 mods, 4 vCPU `boat:xlarge`, N=3) — clean worktree, warm local CAS (usable `.olean`s + `runLinter`) | **13.55–14.95 s** allowlisted (`2.12–2.38 s` scheduler + `10.7–12.0 s` `link_exe`); **22.48–23.37 s** default | `lake build`: **94.26–107.66 s** (`LAKE_ARTIFACT_CACHE` `0.14 s` emits `0` `.olean`s — disqualified `R-12`) | **7.4× allowlisted / 4.5× default vs `lake build`** *(historical `456d55e0` without exe: `0.93 s`)* | [`programs/incremental-ci/EXP-B02.md`](programs/incremental-ci/EXP-B02.md) |
| `batteries` (`66e46918`, 189 mods, 4 vCPU) — foundational touch (`Lint/Basic.lean`) | **1.80 s** (`5.73 s` `--audit`) | `lake build`: **10.28 s** (`601 MiB`) | **5.72×** (`1.79×` with `--audit`) | [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| `batteries` (`66e46918`, 189 mods, 4 vCPU) — revert to warm CAS | **0.60 s** (`85 MiB` RSS) | `lake build`: **10.28 s** (`LAKE_ARTIFACT_CACHE`: **0.12 s**) | **17.2× vs default Lake** | [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| `batteries` (`66e46918`, 5 decls, 1 CPU pinned, `LEAN_NUM_THREADS=2`, N=5) — warm edited `check --decl` | **259–1,459 ms** | `lake env lean`: **2,967–11,267 ms** | **7.9× geomean speedup** (**23.4×** warm cache hit: `116–450 ms`) | `EXP-002` (`#416` on `032c2ec3`) |
| FUSE/NFS `TURBO_LEAN_HOME` cold `check` authority lookup (`#814` / `#885`) | **2 bulk SQLite queries/batch**, `mmap_size=0`, `256 MiB` page cache | Pre-`#885`: **> 1h55 stall** (`13.2M` `pread`s, `33.4 GB` read) | **Eliminated FUSE mmap amplification** | PR `#885` (`14edbd36`) |
| 3-repo unmodified onboarding (`cedar-spec`, `verity`, `teorth/analysis`) (`EXP-B02`, real Git 2.43.0) | **`4/5` PASS**: `cedar-spec` `3/3` warm **`0.16–0.31 s`** (`35–67×` vs `10.7 s`), edit `0.50–1.56 s`; `verity` **`PASS`** (`#813` fixed, warm `3.26–3.73 s`); `analysis` `0/1` (`H-B10`) | `lake build` succeeds on all 3 (`14edbd36` was `0/4`; `EXP-B01` was `3/5`) | **`cedar-spec` `< 315 ms` warm & `verity` onboarded; `srcDir=".."` `impact` (#792) PASS** | [`programs/incremental-ci/EXP-B02.md`](programs/incremental-ci/EXP-B02.md) |

### Program C — Multi-Agent Verification

| Corpus & Workload | `turbo-lean` (`main`) | External Baseline (`lake`) | Relative / Status | Receipt |
| --- | --- | --- | --- | --- |
| `riemann-hypothesis` (`ValuativeIntegrality.lean`, 15,020-mod closure) — single `check --decl` peak RSS (`#835`) | **337 MiB** peak RSS | Pre-`#835` `turbo-lean`: **28 GiB OOM** | **83× RSS reduction** (cone-scoped `ClosureSnapshot`) | `EXP-005` (`#836` clean-VM run) |
| `riemann-hypothesis` (16 vCPU / 32 GiB VM, `N=16` concurrent agents) — `turbo_eval` vs `559cef17` | **17.8–18.0 checks/min**, `p95`: **101.8–104.5 s**, `0` OOM | `559cef17`: **7.9 checks/min**, `p95`: **261–372 s** | **2.25× throughput, ~3× lower p95** | `EXP-005` (`#836` clean-VM run) |
| `riemann-hypothesis` (16 vCPU / 32 GiB VM, `N=32` concurrent agents, 384 checks) — `turbo_eval` vs `stock_lake` | **384/384 correct**, **12.2–12.6 GiB** system RAM used, `0` OOM | `stock_lake`: **14.9–15.3 GiB** system RAM used (`559cef17` timed out at `134/192`) | **2.7 GiB lower machine footprint & 100% completion at N=32** | `EXP-005` (`#836` clean-VM run) |
| `batteries` (`66e46918`, 8 vCPU / 31 GiB, `N=16` concurrent edits, `559cef17`) — `checks/min` | `turbo_isolated`: **80.3/min** (`3.35 GiB` RSS); `turbo_shared`: **57.1/min** (`7.12 GiB` RSS) | `lake_cache`: **196.0/min** (`9.64 GiB` RSS), `p95`: `3.63 s` | **`0.41×` throughput vs `lake_cache`** (`2.9×` lower RSS in isolated mode) | [`benchmarks/program_b_multi_agent_scaling.json`](../benchmarks/program_b_multi_agent_scaling.json) |
| Synthetic CoW Zygote pool (`N=8` forks, warm stats/fresh edit) | `p95`: **14.9 ms**, **91.0% RAM savings** (`~6.1 MiB` private delta/fork) | Unshared 8 workers: `~1.95 GiB` | **CoW mechanism proven; needs full real-repo `pool.attach` adoption** | [`benchmarks/p5_cow_zygote_pool.json`](../benchmarks/p5_cow_zygote_pool.json) |

---

## 2. Best Unmerged Experimental Results

- **Joined Phase-1+2 Audit Readers at `16j` (`EXP-A05b`, `691c0c38`)**: Cuts `Batteries` `16j` `build --audit` wall time by **`-9.21%` (`19.924 -> 18.089 s`, winning `3/3` paired rounds `-2.644 / -2.252 / -1.099 s`)** and post-compile audit tail from **`3.873 s -> 2.049 s`** (`812 ms` measured simultaneous replay+policy execution); kept unmerged while **`EXP-A06`** isolates width-gated (`>= 8j`) joined audit with sequential recovery fallback from `TURBO_LEAN_RESPONSIVE`.
- **Static / Tail-Adaptive `TURBO_LEAN_POLICY_CHUNK` (`EXP-A03` / `EXP-A04`)**: Cuts `Batteries` `4j` `build --audit` wall time by **`-13.70%` (`35.50 -> 30.64 s`)** and adaptive `4j` pairs by `-3.85 / -1.76 / -4.42 s`, kept opt-in while `16j` scheduling parity is addressed in **`EXP-A06`**.
- **`EXP-C01` Bound-Base Snapshot Amortization (`c79c4298`)**: Fitting replay workers inside cgroup memory limits reduced `riemann-hypothesis` `pool.attach` snapshot materialization from **`23 min -> <= 40 s` (`35×`)** and read I/O from **`414 GB -> 16.4 GB` (`25×`)**; superseded by **`EXP-C02`** (`1367a140`, unified Lean 4.37 snapshot + `TurboStore` authority persistence + cgroup v2 cap + in-process `/mcp` dispatch).

---

## 3. Dominant Remaining Bottlenecks

### A. Cold Build Bottlenecks
- **`A2` — Synchronous `CasHashFinished` SQLite Commits on Critical Chain, Narrow-Frontier Thread Clamp & `Cedar` Coverage Planning (`EXP-A04` / `EXP-A05b` -> `EXP-A06`)**: High-resolution `TURBO_LEAN_BUILD_TIMELINE=1` traces falsified `--setup` JSON (`8.3 ms`), BLAKE3 (`12.4 ms`), `resolve_project_config` (`0 ms` payload), and batch artifact validation (`206 µs` total) as bottlenecks, isolating three dominant causes: (1) **`618 ms` of `767 ms` (`80.6%`)** of `Batteries` `16j` critical-chain `> 10 ms` queue waits intersect synchronous `CasHashFinished` SQLite commits on the scheduler loop; (2) clamping `163/189` modules to `LEAN_NUM_THREADS=1` leaves cores idle when the 11-node critical chain narrows below `16` active modules; (3) `1.130 s` pre-spawn interval between `inputs_end` and `coverage_end` on `Cedar`.

### B. Incremental CI Bottlenecks
- **`B1` — Static Dependency Recipe Input Resolution (`teorth/analysis`) & `verity` Cold/Warm `setup` (`EXP-B02` -> `EXP-B03`)**: With `4/5` `#819` theorems passing (`cedar` warm `0.16–0.31 s`), three high-leverage bottlenecks remain:
  1. **`H-B10` (`teorth/analysis` `5/5`)**: `H-B9` cleanly defers unimported `verso`, but `materialize_lake_recipes` (`dag.rs:11811`) still calls `ensure_lake_may_load_workspace` to query dependency input targets via `lake` (which would evaluate `verso`'s `lakefile.lean`). Resolving literal dependency `input_file`/`input_dir` targets statically without invoking `lake` unlocks `5/5` zero-config onboarding.
  2. **`H-B11` (`verity` `530.7 s` cold / `3.26–3.73 s` warm)**: `verity` cold falls back to 1,089-module replay because `evmyul` depends on `Batteries.Lean.IO.Process` (`include_str`), while `4.16 s` of `4.34 s` warm time is spent in `setup`.
- **`B2` — Executable Artifact Caching (`H-B4'`)**: On `Batteries` clean-worktree restore (`13.55–14.95 s` allowlisted), **`10.69–12.00 s` (`~80%`)** is `link_exe` relinking `247 MB` `bin/runLinter` because linked executables are not cached in CAS.

### C. Multi-Agent Verification Bottlenecks
- **`C1` — `pool.attach` Pinned-Dependency Audit Scope, Double-Snapshot Copy & Sequential `chunks(8)` (`zygote/dispatch.rs:4500,5264`)**: `attach_worktree_internal` holds `LOCK_SH` on `closure-snapshots/blobs` for `base_closure` (`9.1 GiB`) while `run_cow_pool_zygote_audit` requests a second `ClosureSnapshot` (`LOCK_EX` fails -> **23-minute `9.1 GiB` byte copy**), runs **1,878 single-threaded `chunks(8)` audit batches**, scans non-importable `pkg.exes` roots (`scripts.Cache`, `runLinter`), refuses `srcDir = ".."`, and replays/audits all 14,200+ clean git-pinned upstream dependencies (`483/483` `KernelGate` rejections in `EXP-005` are inside `Mathlib`/`Batteries`/`ProofWidgets`/`Qq`/`Plausible`, including 77 unallowlistable `_unsafe_rec`/hygienic `.rec.` symbols, with **`0` violations in root-project modules**—missing `#491`/`#795` pinned-dependency trust parity).
- **`C2` — `/mcp` Empty-Policy Subprocess Spawn & Concurrent `ClosureSnapshot` Byte-Copy Fallback**: Code-confirmed in `EXP-C01`: (1) `server.rs:1069–1071` installs an empty caller policy on `/mcp`, making `has_inbound_mcp_policy()` always `true` (`mcp.rs:1828, 2083–2087`) so every `turbo_check_decl` spawns a fresh `agent-step` subprocess that discards warm Zygote pools and `.olean` hash memos; (2) `closure.rs:2121–2134` requires non-blocking `LOCK_EX` on the blob directory to hardlink while concurrent live snapshots hold `LOCK_SH`, forcing `N >= 2` concurrent checks into full byte copies.

---

## 4. Open vs. Rejected Hypotheses

### Priority Open Hypotheses (Epoch 1)
- **`H-A1`**: Memoizing expanded package/library module prefix claims once per `ProjectConfig` / build session reduces `riemann-hypothesis` cold `build` and `hydrate-traces` pre-scan from `> 95 min` to `< 3 s` (`> 1,000×` pre-scan speedup).
- **`H-A2`**: Pipelining asynchronous background `Kernel.Environment.replay` / `con-leche` verification off the critical elaboration DAG path closes ≥ 70% of the `+11.7 s` `build --audit` wall-time gap on `batteries` without weakening `"trusted"` CAS authority.
- **`H-B1`**: Confining `output_ownership_known` to root/escaping packages, passing `is_root_pkg=true` across all root callers, matching only top-level module heads in `names_meet_import_heads`, accepting inert `cache_service` + non-lifting `Qualified`, and verifying pinned `.lake/packages/*` commits safely on Git 2.39–2.45 unblocks `4/4` unmodified `#819` theorems and upstream `riemann-hypothesis`.
- **`H-B2`**: Eliminating redundant identity-probe/freshness work on `SHARD CACHE HIT` and batching hardlink/reflink CAS restore cuts `cedar-spec` warm `check --decl` from `~10.7 s` to `< 0.5 s` and `batteries` warm CAS restore from `0.93 s` toward `< 0.25 s`.
- **`H-C1`**: Reusing `base_closure` in `pool.attach` alongside parallel two-phase `replay_and_audit_modules_with_zygote_snapshot` (excluding non-importable `pkg.exes` roots and supporting `srcDir = ".."`) cuts `15,020`-module `pool.attach` from `~75 min` / `412 GB` I/O to `< 3 min` / `< 15 GB` I/O.
- **`H-C2`**: CoW-forked warm `Command.State` prefix pooling + load-aware admission scheduling increases sustainable `N=16` verified checks/min by `≥ 2×` while cutting `p95` latency by `≥ 40%` at bounded RAM.

### Falsified / Rejected Hypotheses (Do Not Rediscover)
- **`R-01` — SQLite `mmap_size = 256 MiB` with per-module point `SELECT`s on FUSE/NFS (`#814`)**: Falsified. Causes millions of 4 KiB FUSE page-fault round trips (`33.4 GB` read for a `1.18 GB` DB). Bulk batch snapshots + `mmap_size = 0` on remote/FUSE filesystems strictly dominates (`#885`).
- **`R-02` — Materializing full-workspace `.olean` `ClosureSnapshot` per `check --decl` (`#835`)**: Falsified. Allocates `> 28 GiB` RSS on 15k-module Mathlib closures and OOMs 32 GiB hosts. Target-cone closure (`337 MiB` RSS) is mandatory.
- **`R-03` — Unauthenticated cached NDJSON warm hits for external kernel replay (`#761` B1–B3)**: Rejected on soundness grounds. Fast hits without cryptographic binding to `(exporter_digest, olean_closure_digest, search_path)` admit stale/spoofed acceptance (`#764` authenticated manifest required).
- **`R-04` — Enforcing root `output_ownership_known` uniformly on `.lake/packages/*` dependencies (`#871`)**: Falsified on real corpora (`EXP-003`). Dependencies such as `proofwidgets` and `evmyul` routinely contain custom targets/defs while remaining confined inside `.lake/packages/<dep>/.lake/build`; root workspace output ownership only requires root-package ownership + confinement of dependency `build_root()`.
- **`R-05` — Hiding `≥ 70%` of the `build --audit` wall-time tax via async pipelining alone (`H-A2` -> falsified in `EXP-A01`)**: Falsified via 4-core CPU accounting (`456d55e0`): `10.12 s` of the `11.71 s` `--audit` tax (`40.48 CPU-s`) is raw CPU saturation, `publish.rs:7617–7638` already queues audit workers, and fixed-work overlap is bounded at `24.7%` (`2.89 s`). Audit CPU work itself must be reduced (e.g., batch coalescing / shared ancestor environment reuse).
- **`R-06` — First-component-only deferred-dependency matching in `names_meet_import_heads` (`EXP-B01`)**: Rejected on soundness grounds (`Test.Foo` colliding with root `Test`). Exact relative module path matching from each configured `srcDir` is required.
- **`R-07` — Fixed `< 16`-module cold `--audit` queue holdback as a universal default (`H-A4` -> falsified in `EXP-A02`)**: Falsified at 16 jobs (`+2.18%` wall vs `14edbd36` despite `-5.03%` at 4 jobs), and shown unnecessary for policy-import CPU reduction in `EXP-A03`.
- **`R-08` — `16 × 16 = 256` `LEAN_NUM_THREADS` oversubscription or unit-depth priority weights explaining `16j` cold parity (`H-A6` -> falsified in `EXP-A03`)**: Falsified via `ptrace`/`wait4` across 189 compiler leaders: `turbo-lean` already assigns `LEAN_NUM_THREADS=1` to `163/189` invocations (`164` peak live threads vs Lake's `192` at `LEAN_NUM_THREADS=16`), and neither a blanket 1-thread cap nor unit-depth weighting improved paired wall time.
- **`R-09` — Warm `SHARD CACHE HIT` latency on `cedar-spec` coming from Lake child re-elaboration (`EXP-B01`)**: Falsified (`22.8 MB` max RSS, zero Lake child). Dominated by `46·N²` `Path::starts_with` scans in `visit_workspace_outputs` (`10.7 s -> 0.64–1.41 s` once linearized).
- **`R-10` — `.ltar` unpack-order mtimes causing `--no-rebuild-upstream` rejection under default worktree-linking (`EXP-B01`)**: Not reproduced on clean `lake exe cache get` Mathlib cones (`verity` cold & warm accepted); parent/child `.olean` mtime comparisons only run when auto-worktree-linking is disabled or `hydrate-traces` has not run on symlinked layouts.
- **`R-11` — Sub-3-minute cold `pool.attach` on 15k-module Mathlib closures without persisted/shared replay authority (`H-C1` -> falsified in `EXP-C01`)**: Falsified (`~23.7k CPU-s` irreducible one-time kernel replay floor across 15,020 modules + `9–17+ GiB` `TauCeti` slice RSS). Sub-minute attach requires persisting and consulting HMAC-bound `TurboStore` replay authority (`D2`) + pinned-dependency policy-audit parity (`D5`).
- **`R-12` — "`LAKE_ARTIFACT_CACHE` restores a clean `batteries` worktree in `0.125 s`" as an equivalent baseline** (`EXP-B02`): Rejected as a like-for-like comparison. Lake v4.35's artifact-cache restore reports success in 0.14 s but leaves 0 `.olean`s in `.lake/build`, and `lake env lean` then cannot import `Batteries`; compare against a restore that materializes usable artifacts.
