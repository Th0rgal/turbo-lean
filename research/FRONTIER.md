# Measured Performance Frontier

**Baseline Production Revision**: `14edbd362779dd4a6e3ed80c629f0da1b3f6cf0b` (`main`, 2026-12-17)

This document tracks the compact, current performance frontier across all three programs: best integrated results on `main`, best unmerged experimental results, external baselines, dominant remaining bottlenecks, and open vs. falsified hypotheses. Historical structured JSON receipts live in [`benchmarks/`](../benchmarks/).

---

## 1. Best Integrated Results on `main` (`14edbd36`) vs. External Baselines

### Program A — Cold Build Performance

| Corpus & Workload | `turbo-lean` (`main`) | External Baseline (`lake`) | Relative / Status | Receipt |
| --- | --- | --- | --- | --- |
| `batteries` (`66e46918`, 189 mods, 4 vCPU, `--jobs 4`, N=5 median) — `turbo-lean build` (cold) | **25.13 s** (`652 MiB` RSS) | `lake build`: **24.06 s** (`652 MiB` RSS) | **`0.96×`** (near parity, `-4.3%` behind Lake) | [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| `batteries` (`66e46918`, 189 mods, 4 vCPU) — `turbo-lean build --audit` (cold + full kernel replay) | **36.84 s** | `lake build` (unaudited): **24.06 s** | `0.65×` (`+11.7 s` kernel replay tax) | [`benchmarks/p5_cold_build_vs_lake_audited.json`](../benchmarks/p5_cold_build_vs_lake_audited.json) |
| `riemann-hypothesis` (`6825a872`, 15,020-mod closure, 16 vCPU / 32 GiB VM, post-`cache get`) — `turbo-lean build --no-daemon` | **> 95 min** *(pre-scan bottleneck; see §3.A1)* | `lake build` (post-`cache get`): **~1–2 min** | **Major bottleneck identified (`EXP-004`)** | `EXP-004` (`#799` clean-VM run) |

### Program B — Incremental CI Performance

| Corpus & Workload | `turbo-lean` (`main`) | External Baseline (`lake`) | Relative / Status | Receipt |
| --- | --- | --- | --- | --- |
| `batteries` (`66e46918`, 189 mods, 4 vCPU) — clean worktree, warm local CAS | **0.93 s** (`85 MiB` RSS) | `lake build`: **24.19 s** (`654 MiB`) / `LAKE_ARTIFACT_CACHE`: **0.125 s** (`117 MiB`) | **25.9× vs default Lake** (`0.13×` vs native `LAKE_ARTIFACT_CACHE`) | [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| `batteries` (`66e46918`, 189 mods, 4 vCPU) — foundational touch (`Lint/Basic.lean`) | **1.80 s** (`5.73 s` `--audit`) | `lake build`: **10.28 s** (`601 MiB`) | **5.72×** (`1.79×` with `--audit`) | [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| `batteries` (`66e46918`, 189 mods, 4 vCPU) — revert to warm CAS | **0.60 s** (`85 MiB` RSS) | `lake build`: **10.28 s** (`LAKE_ARTIFACT_CACHE`: **0.12 s**) | **17.2× vs default Lake** | [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| `batteries` (`66e46918`, 5 decls, 1 CPU pinned, `LEAN_NUM_THREADS=2`, N=5) — warm edited `check --decl` | **259–1,459 ms** | `lake env lean`: **2,967–11,267 ms** | **7.9× geomean speedup** (**23.4×** warm cache hit: `116–450 ms`) | `EXP-002` (`#416` on `032c2ec3`) |
| FUSE/NFS `TURBO_LEAN_HOME` cold `check` authority lookup (`#814` / `#885`) | **2 bulk SQLite queries/batch**, `mmap_size=0`, `256 MiB` page cache | Pre-`#885`: **> 1h55 stall** (`13.2M` `pread`s, `33.4 GB` read) | **Eliminated FUSE mmap amplification** | PR `#885` (`14edbd36`) |
| 3-repo unmodified onboarding (`verity`, `cedar-spec`, `teorth/analysis`, Ubuntu 24.04 git 2.43) | `0/4` target theorems out-of-the-box on `14edbd36` *(config/ownership gates; see §3.B1)* | `lake build` succeeds on all 3 | **Top Epoch 1 CI compatibility priority (`EXP-003`)** | `EXP-003` (`#819` clean-VM run) |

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

- **Root-package `is_root_pkg=true` fix on `cedar-spec` (`EXP-003` control patch)**: Fixing the 2-line boolean argument bug in `crates/turbo-lean/src/check/identity.rs:457` and `crates/turbo-lean/src/module_builder/dag.rs:7638` (`optional_package_config`) immediately turns unmodified `cedar-spec` `applicative_none` and `and_bool_operands_is_boolean_and` (with Git 2.47) from config rejection to **PASS across Cold / Warm×3 / Edit / Revert at 60 MB RSS** (`10.8–16.0 s`).

---

- **`EXP-B01` real-repo compatibility + warm-hit fix (`exp/incremental-ci/epoch1-realrepo-compat`)**: five `B1` sub-fixes with regression tests and killed mutants, no `C04` / `#816` / `KernelGate` test weakened. Clean VM, unmodified repos, system Git: **cedar 3/3 PASS** (incl. `lub_comm`; was 0) with **warm cache hits `0.64–1.41 s`** (was `10.7 s`); verity and analysis still FAIL on newly isolated blockers (`H-B8`, `H-B9`). `validate_check_layout` is linear (`17.3×` at 800 modules, debug build).

## 3. Dominant Remaining Bottlenecks on `14edbd36`

### A. Cold Build Bottlenecks
- **`A1` — Quadratic Unmemoized Shadow-Check Directory Walk (`freshness.rs:828`)**: `pkg_libs_claim_module_prefix` invokes `expand_lib_configured_modules(pkg, lib)` on disk without memoization during per-import shadow validation. On a 15,020-module Mathlib/TauCeti workspace (~53,500 files), this re-walks package trees thousands of times (`> 95 min` pre-scan in `turbo-lean build --no-daemon` and `hydrate-traces`).
- **`A2` — Single-Module Cold Spawn & Critical-Path Overhead vs. Lake**: On `batteries` cold build (`25.13 s` vs `24.06 s`) and cold no-daemon `RBTree/Lemmas` `check --decl` (`8.7–12.4 s` vs `7.1–7.4 s`), per-module process startup, DAG pre-scan/hashing, and synchronous `--audit` replay (`+11.7 s`) trail Lake's lightweight scheduling.

### B. Incremental CI Bottlenecks
- **`B1` — Real-Repo Lakefile, Manifest & Partial-Clone Compatibility Gates (`EXP-003`)**:
  1. `lake_build/build.rs:448,494` (`visit_workspace_outputs`) enforces `output_ownership_known` on `.lake/packages/*` dependencies (`evmyul`, `proofwidgets`) whose `build_root()` is already confined inside their own package directory, and crashes with bare `ENOENT` on unmaterialized `lake-manifest.json` entries.
  2. `check/identity.rs:457` & `dag.rs:7638` pass `is_root_pkg = false` (or `is_untrusted`) when parsing the workspace root `lakefile.lean`.
  3. `dag.rs:8631` (`names_meet_import_heads`) matches nested file stems (`Verso/Parser/Lean.lean` -> `"Lean"`) against `import Lean`, refusing unimported dependencies (`Verso`), and rejects Lake's new inert `cache_service` declaration in upstream Mathlib `b19a33db`.
  4. `trusted_tools.rs` rejects Lake `--filter=tree:0` treeless dependency clones under Ubuntu 24.04 system Git 2.43 (`promisor=true`), disabling manifest-pinned freshness trust and triggering `.ltar` unpack-order mtime false staleness.
  5. `ZygoteWorker.lean:1794` rejects non-universe-lifting multi-constructor polymorphic plain containers (`Cedar.Validation.Qualified (α : Type u) : Type u`).
- **`B2` — Warm Hit Overhead & CAS Materialization Gap**: Warm `check --decl` `SHARD CACHE HIT` on `cedar-spec` still spends `~10.7 s` (`~5.5 s` inside the hit path), and warm clean-worktree CAS restore on `batteries` (`0.93 s`) is `7.5×` slower than `LAKE_ARTIFACT_CACHE` (`0.125 s`).

### C. Multi-Agent Verification Bottlenecks
- **`C1` — `pool.attach` Double-Snapshot Copy & Sequential `chunks(8)` Audit (`zygote/dispatch.rs:4500,5264`)**: `attach_worktree_internal` holds `LOCK_SH` on `closure-snapshots/blobs` for `base_closure` (`9.1 GiB`) while `run_cow_pool_zygote_audit` requests a second `ClosureSnapshot` (`LOCK_EX` fails -> **23-minute `9.1 GiB` byte copy**) and runs **1,878 single-threaded `chunks(8)` audit batches** (`~75 min`, `412 GB` read I/O), while also scanning non-importable `pkg.exes` roots (`scripts.Cache`, `runLinter`) and refusing `srcDir = ".."`.
- **`C2` — Per-Check Zygote Cold/Prefix Cost Under Multi-Agent Contention**: On `batteries` `N=16` (`57–80 checks/min` vs `lake_cache` `196 checks/min`) and `riemann-hypothesis` (`p95 ~103 s` at `N=16`), agents still pay per-request prefix/import setup and uncoordinated CPU contention instead of sharing warm forked `Command.State` prefix checkpoints with cost-aware batching.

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
- **`R-05` — Matching only a deferred dependency's first path component against import heads (`#819` suggestion for `names_meet_import_heads`)**: Rejected (`EXP-B01`). With the dependency's config refused its `srcDir` is unknown, so any path suffix may be a module name (unsound), and it would not unblock `teorth/analysis` anyway (Verso's top-level `doc/`, `test-projects/` collide with the noisy head set). Exact header imports + "a file importing `X` is not `X`" is sound and sufficient.
- **`R-06` — "Warm `SHARD CACHE HIT` cost on `cedar-spec` comes from the patched identity path / Lake re-elaboration"** (`#819` note): Falsified (`EXP-B01`). No Lake child runs (22.8 MB max RSS); the cost is the quadratic ownership scan in `visit_workspace_outputs` (fixed `e3f99ace`).
- **`R-07` — "`.ltar` unpack-order `.olean` mtimes make `--no-rebuild-upstream` reject a `lake exe cache get` Mathlib cone" (`#836` hypothesis)**: Not reproduced (`EXP-B01`). Every parent/child `.olean` mtime comparison on this path runs only when auto-worktree-linking is opted out (`module_builder/freshness.rs:3089/4931/5132`), and a clean `cache get` Mathlib cone (verity) was accepted cold and warm. The `#836` refusal more likely comes from its layout (symlinked `.lake/packages`) defeating clean-pinned trust for an input-bearing package (`proofwidgets`, `freshness.rs:3019`) — unconfirmed.
- **`R-04` — Enforcing root `output_ownership_known` uniformly on `.lake/packages/*` dependencies (`#871`)**: Falsified on real corpora (`EXP-003`). Dependencies such as `proofwidgets` and `evmyul` routinely contain custom targets/defs while remaining confined inside `.lake/packages/<dep>/.lake/build`; root workspace output ownership only requires root-package ownership + confinement of dependency `build_root()`.
