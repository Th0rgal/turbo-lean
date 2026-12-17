# Experiment Ledger

Append-only scientific record of completed, active, and falsified performance experiments across Programs A, B, and C. Record negative results with the same rigor as positive results so falsified ideas are never re-run.

### Entry Schema
Every entry records: **ID**, **Program / Epoch**, **Base SHA & Corpus**, **Hypothesis**, **Discriminating Test & Stopping Rule**, **Measured Result & Receipt**, and **Outcome** (`CONFIRMED` | `PARTIAL` | `FALSIFIED` | `IN_PROGRESS` | `INTEGRATED`).

---

## Seeded Baseline & Epoch 1 Experiments

### `EXP-001` — Bulk SQLite Authority Snapshot & FUSE/NFS `mmap` Elimination
- **Program / Epoch**: Program B (Epoch 0, `#814` -> PR `#885`)
- **Base SHA & Corpus**: `6ae547ba` -> `14edbd36`, cold `check` against `state.db` (`1.18 GB`) on FUSE/NFS vs. local ext4.
- **Hypothesis**: Per-module SQLite `SELECT`s over `PRAGMA mmap_size = 256 MiB` cause severe FUSE page-fault amplification; switching to a 2-query per-batch in-memory authority snapshot after 8 point lookups and setting `mmap_size = 0` + `256 MiB` page cache on FUSE/NFS eliminates the `> 1h55` stall without regressing small local checks.
- **Measured Result**: Eliminated `13.2M` small `pread()` faults (`33.4 GB` read amplification) on FUSE homes while keeping `≤ 8`-module checks on fast point lookups; HMAC verification preserved per row.
- **Outcome**: **`INTEGRATED`** (`14edbd362779dd4a6e3ed80c629f0da1b3f6cf0b`, PR `#885`).

### `EXP-002` — Single-Declaration Inner-Loop Benchmark vs. `lake env lean` (`#416`)
- **Program / Epoch**: Program B & Program A (Epoch 0 baseline)
- **Base SHA & Corpus**: `032c2ec3`, `batteries` `66e46918` (5 pinned declarations, 1 CPU pinned, `LEAN_NUM_THREADS=2`, 5 trials + 1 warmup).
- **Hypothesis**: Warm persistent Zygote `check --decl` outperforms `lake env lean` by `> 5×` on iterative proof edits, while cold `--no-daemon` matches single-file `lake env lean`.
- **Measured Result**: Warm edited `check --decl` achieved **7.9× geomean speedup** (`259–1,459 ms` vs `2,967–11,267 ms`, `5.1×–16.5×`) and **23.4×** on warm cache hits (`116–450 ms`). However, cold `--no-daemon` trailed `lake env lean` on `RBTree/Lemmas` (`8.7–12.4 s` vs `7.1–7.4 s`, `0.59×–0.81×`), and `lake serve` LSP comparison remains an open baseline gap.
- **Outcome**: **`PARTIAL`** (warm inner-loop confirmed; cold `--no-daemon` `RBTree` overhead and `lake serve` baseline handed to Programs A & B).

### `EXP-003` — Clean-VM 3-Repo Unmodified Onboarding Audit (`#819`)
- **Program / Epoch**: Program B (Epoch 0 -> Epoch 1 input)
- **Base SHA & Corpus**: `14edbd36`, clean 16 vCPU / 31 GiB Ubuntu 24.04 VM (system Git 2.43.0), unmodified `verity` (`c34c3a7bd96b`), `cedar-spec` (`b182068fb59a`), `teorth/analysis` (`554b68e71ada`).
- **Hypothesis**: Post-`#810..#818` `main` verifies all 4 onboarding theorems out-of-the-box on unmodified repositories.
- **Measured Result**: **Falsified on unmodified `14edbd36` (`0/4` theorems)** despite isolated sub-issue fixes (`#815` typo preflight `0.17–0.25 s`, `#817` MCP setup, `#818` `--project-dir`, `#790` dotted namespace, `#812` `Cedar.Spec.Value`). Isolated 5 exact cross-slice blockers: (1) `C04` `visit_workspace_outputs` rejecting `.lake/packages/{evmyul,proofwidgets}` and unmaterialized manifest entries; (2) `check/identity.rs:457` & `dag.rs:7638` passing `is_root_pkg=false` on root `lakefile.lean` (2-line control patch unblocked `cedar` `applicative_none` & `Evaluator` at `60 MB` RSS, revealing a secondary `~10.7 s` warm shard-hit latency); (3) `names_meet_import_heads` matching nested `Verso/Parser/Lean.lean` to `import Lean`; (4) Git 2.43 rejecting Lake `--filter=tree:0` dependency clones; (5) `ZygoteWorker.lean` rejecting polymorphic `Cedar.Validation.Qualified`.
- **Outcome**: **`FALSIFIED` (unmodified out-of-the-box claim) / Diagnostic Goldmine** -> directly seeds **`EXP-B01`** and **`EXP-B02`**.

### `EXP-004` — Clean-VM `riemann-hypothesis` Single-Agent Cold & Incremental Suite (`#799`)
- **Program / Epoch**: Program A & Program B (Epoch 0 active baseline -> Epoch 1 handoff)
- **Base SHA & Corpus**: `14edbd36`, clean 16 vCPU / 32 GiB VM, `leanprover-community/riemann-hypothesis` (`6825a872`, 15,020-module closure).
- **Hypothesis**: Measure end-to-end cold `build --no-daemon`, `hydrate-traces`, warm CAS restore, proof-edit early cutoff (`impact`), `check --decl`, `pr-verify`, `ci-verify`, and `export`/`import` vs `lake`.
- **Preliminary Discovery**: Uncovered **`A1`** (`crates/turbo-lean/src/module_builder/freshness.rs:828` `pkg_libs_claim_module_prefix` re-walking `~53,500` `.lean` files across Mathlib/TauCeti without memoization on every shadow check, holding `build --no-daemon` and `hydrate-traces` in pre-scan for `> 95 min`), plus `.ltar` unpack-order mtime skew when `.lake/packages/*` lacks manifest-pinned Git trust.
- **Outcome**: **`IN_PROGRESS`** (benchmark completing on clean VM; `freshness.rs` bottleneck immediately handed to **`EXP-A01`**).

### `EXP-005` — Clean-VM `riemann-hypothesis` Multi-Agent `1..32` Scaling Ladder & 15,020-Module Audit (`#836`)
- **Program / Epoch**: Program C (Epoch 0 active baseline -> Epoch 1 handoff)
- **Base SHA & Corpus**: `14edbd36`, clean 16 vCPU / 32 GiB VM, `riemann-hypothesis` (15,020-module closure, `N = 1, 2, 4, 8, 16, 32` concurrent agents).
- **Hypothesis**: Cone-scoped `check --decl` (`#835`) + `KernelGate` nested-inductive updates (`#834`) eliminate the `28 GiB` OOM and enable `N=32` completion within `32 GiB` RAM.
- **Measured Result (Preliminary)**: **Confirmed major scaling win on `turbo_eval`**: single-check RSS fell **83×** (`28 GiB` -> **`337 MiB`**); `N=32` completed **`384/384` checks (`0` OOM, `12.2–12.6 GiB` system RAM used vs `stock_lake` `14.9–15.3 GiB`)**; `N=16` `p95` dropped **~3×** (`261–372 s` -> **`101.8–104.5 s`**) and throughput rose **2.25×** (`17.8–18.0 checks/min`). Also uncovered **`C1`**: `pool.attach` double-materializes `9.1 GiB` `ClosureSnapshot` under `LOCK_SH`/`LOCK_EX` contention (`23 min` copy) and runs `1,878` sequential `chunks(8)` audits (`~75 min`, `412 GB` read I/O), scans non-importable `pkg.exes` roots (`scripts.Cache`, `runLinter`), and refuses `srcDir = ".."`.
- **Outcome**: **`IN_PROGRESS`** (final archive packaging; `pool.attach` & CoW prefix-sharing bottlenecks handed to **`EXP-C01`**).

---

## Active Epoch 1 Experiments

| ID | Program | Hypothesis | Cheapest Discriminating Test & Stopping Rule |
| --- | --- | --- | --- |
| **`EXP-A01`** | Program A (`cold-build`) | Memoizing `pkg_libs_claim_module_prefix` / `expand_lib_configured_modules` per `(pkg_root, lib_name)` in `freshness.rs` + profiling remaining DAG pre-scan eliminates the `O(\|modules\| × \|files\|)` walk (`> 95 min` -> `< 3 s` on 15k-module closures) and improves cold `batteries` build toward/below `lake build` (`24.06 s`). | Microbenchmark + `15,020`-module synthetic/real manifest pre-scan profile (`< 30 min` compute). Stop/pivot if pre-scan exceeds `5 s` after memoization (indicating a second quadratic walk in `dag.rs`). |
| **`EXP-B01`** | Program B (`incremental-ci`) | Surgically fixing the 5 `#819` / `#799` compatibility & ownership bugs (`visit_workspace_outputs` root-only ownership + unmaterialized skip, `is_root_pkg=true`, top-level `names_meet_import_heads` + `cache_service`, safe pinned `.lake/packages/*` commit check on Git 2.39–2.45, non-lifting polymorphic `Qualified`) + tracing the `~5.5 s` warm `SHARD CACHE HIT` overhead turns `0/4` -> `4/4` unmodified `#819` theorems GREEN with `< 1 s` warm hits. | Targeted unit/regression suite + clean re-check on `cedar-spec`, `verity`, `teorth/analysis` (`≤ 1` isolated VM run). Stop any sub-fix that weakens `C04` root-escape or `#816` `uploadpack` security tests. |
| **`EXP-C01`** | Program C (`multi-agent`) | Eliminating `pool.attach`'s second `ClosureSnapshot` (`LOCK_SH` self-deadlock), delegating to parallel two-phase `replay_and_audit_modules_with_zygote_snapshot`, excluding non-importable `pkg.exes` roots, and supporting `srcDir = ".."` cuts `pool.attach` wall time by `> 15×` (`~75 min` -> `< 5 min`) and I/O by `> 20×`, unlocking live CoW `pool.check` vs `turbo_eval` & `stock_lake` on `1..32` agents. | Unit test on multi-exe/`srcDir=".."` workspace + measured `pool.attach` & `N=1..16` `pool.check` run on `batteries` / `riemann-hypothesis` (`≤ 90 min` VM cap). Falsified if `pool.attach` remains `> 10 min` or CoW `pool.check` fails to beat unpooled `turbo_eval` throughput by `≥ 1.5×`. |

---

## Epoch 1 Results

### `EXP-B01` — Real-Repo Compatibility Fixes (`B1`) & Warm-Hit Trace (`B2`)
- **Program / Epoch**: Program B (Epoch 1), branch `exp/incremental-ci/epoch1-realrepo-compat`.
- **Base SHA & Corpus**: `14edbd36` (+ `research/`); unit/regression tests on a shared host (2 jobs); clean-VM re-run of the `#819` table on unmodified `verity` `c34c3a7b`, `cedar-spec` `b182068f`, `teorth/analysis` `554b68e7` with system Git (see *VM validation*).
- **Hypothesis**: `H-B1` + `H-B2` (FRONTIER §4).
- **Discriminating Test & Stopping Rule**: per sub-fix regression test + mutant; drop any sub-fix that weakens `C04` ownership, `#816` Git, or `KernelGate` tests. None had to be dropped: every pre-existing `output_ownership`, `trusted_tools`, `NestedContainerTests` and `ZygoteWorkerSplitPin` test passes unchanged.
- **Measured Result (per sub-fix, commit on the branch)**:
  - `B1.5` `09b92d1c` — `KernelGate` admits a home non-lifting polymorphic *sum* (`Option` shape: ≥ 2 ctors, params `Type u`, every universe bound, result = max of param universes). `Qualified`/`CedarType` admitted; `Poly`, `ULift`, `LiftSum`, `LiftSucc`, `PhantomSum`, `SortSum`, `NegSum`, `RecSum` rejected; 3/3 mutants killed.
  - `B1.2` `8a5026aa` — identity probe and `optional_package_config` parse the workspace root as the root (same as `resolve_project_config`); unsupported root fields fail closed instead of being recorded. Mutant killed.
  - `B1.3` `750c54f3` — "may be imported": exact header import names + the sound exemption "a file that imports `X` cannot be module `X`" (Lake import cycle); dependency side keeps the any-path-suffix over-approximation. Literal `lakefile.lean` `cache_service … := CacheService.downloadService "…" "…"` blanked like the passive TOML `[[cache_service]]` (Mathlib `b19a33db` now reads as a dependency). 3 mutants killed.
  - `B1.1` `3126c8a6` — `PackageConfig::output_dirs_known`: a dependency whose only unread parts are recipe bodies (`def`/`target`/`extern_lib`/`script`/`post_update`) keeps its confined build root owned (real `evmyul` and `proofwidgets` lakefiles: `dirs=true`, `ownership=false`); unknown fields / unread `package` statements / lexical failure still refuse (C04 `dep-unknown` unchanged). Unmaterialized manifest entries inside a package container own nothing instead of `ENOENT`.
  - `B1.4` `147cf715` — Git 2.39–2.45 reads a pinned partial-clone dependency through a private shadow `GIT_DIR` with no promisor remote (real-object store as read-only alternate). End-to-end test with the real Ubuntu `git 2.43` on a real `--filter=tree:0` clone with a malicious `uploadpack`: positive control runs it; the shadow never does even with `GIT_NO_LAZY_FETCH`, `GIT_ALLOW_PROTOCOL` and `protocol.allow` all stripped. Mutant killed.
  - `B2` `e3f99ace` — **Confirmed**: the cedar warm `SHARD CACHE HIT` (~10.6 s user CPU, 22.8 MB RSS, no Lake child) is dominated by a quadratic `check_source` scan in `visit_workspace_outputs` (`46·N²` `Path::starts_with`, run by `validate_check_layout` twice per `check --decl`). `validate_check_layout` microbenchmark (debug build): N = 100/200/400/800 → 210.8/766.7/2915.6/11579.8 ms before (×4 per doubling), 78.2/159.1/290.8/669.3 ms after an O(depth) ancestor lookup (17.3× at N = 800).
- **Falsified / rejected**: see `R-05`, `R-06` in FRONTIER §4.
- **Open**: `#813` stray `test/*.lean` (`BuildCoverage::plan` → `external_identity`) needs the verity tree; `0.93 s` vs `0.125 s` CAS restore (`batteries`) traced but not prototyped (Epoch 2 `H-B4`/`H-B5`).
- **Full unit suite** (`cargo test --bin turbo-lean`, 2 threads, `TURBO_LEAN_GIT` = Git 2.47.1, shared host without `bwrap`/`lean-native-core`): `1164 passed / 7 failed / 3 ignored` (29m48s). 5 failures reproduce identically on base `dda74e72` (2 untrusted `dep_cone` tests need `bwrap`; 2 `fast_check` tests need `lean-native-core`; `mcp` tools-list assertion). The other 2 (`db::sealpolicy::saturation_control`, `pr_verify_manifest_renamed_git_dep_and_path_excludes`) pass in isolation on the branch: load-sensitive, not regressions.
- **VM validation** (clean lean.ci `large` 8 vCPU / 31 GiB, Lean v4.36.0, `147cf715` release, system Git **2.53.0** — so `B1.4` was *not* exercised on the VM, only by its real-2.43 unit test; unmodified repos, porcelain clean; `#819` `bench.sh` with GNU time built from source; $0.34): **3/5 PASS**.
  | theorem (wall s) | cold | warm ×3 | edit | revert | verdict |
  | --- | --- | --- | --- | --- | --- |
  | cedar `applicative_none` | 21.13 (incl. one-time worker build) | 0.78 / 0.64 / 0.74 | 0.92 | 0.70 | **PASS** |
  | cedar `and_bool_operands_is_boolean_and` | 6.49 | 1.01 / 0.91 / 0.74 | 1.09 | 1.17 | **PASS** |
  | cedar `lub_comm` (`CedarType`, `B1.5`) | 10.11 | 0.98 / 1.41 / 1.01 | 1.74 | 0.98 | **PASS** |
  | verity `Uint256.add_comm` | 820.8 (rc 1) | 741.4 (rc 1) | – | – | **FAIL** (theorem verifies/hits, post-check refresh fails) |
  | analysis `Chapter2.Nat.add_comm` | 2.15 (rc 1) | ~2.0–2.5 (rc 1) | 2.24 | 2.05 | **FAIL** (verso gate) |

  Baseline `14edbd36`: 0/4 on the `#819` table; cedar warm hit `10.7–10.9 s` with the 2-line control patch. **Warm cache hit now `0.64–1.41 s` (≈ 8–17×)**; `--json` phases on a 1.64 s hit: `identity_probe` 588 ms, `dependent_recheck` 500 ms, `setup` 368 ms (→ `H-B3`).
  - *verity*: `SHARD VERIFIED` 8.7 s / `CACHE HIT` 4.9 s, then "Lake file inputs changed" refreshes 6 libraries: ~12–14 min of pre-Lake validation in `lake_build_modules_opts` (`lake_build/freshness.rs:2185-2222`; no Lake child, 0 bytes read, user ≈ sys), then `unidentified or shadowed prebuilt module test.ByteExternalCall.TransactionBoundary`. Deduced (not observed): `build_module_dag_with_trust` (`freshness.rs:4419`) returns `Err`, and the fallback (`4613-4633`) seeds every library and `collect_project_lean_files` (including the unowned `test/`), whose replay cannot resolve the `test/` module (`#813`).
  - *analysis*: `B1.3`'s self-import exemption is **insufficient**: `verso/src/verso/Verso/Parser/Lean.lean` imports `Lean.Parser` (not `Lean`) and `verso/test-projects/textbook/DemoTextbook/Meta/Lean.lean` imports `VersoManual`, so `import Lean` (e.g. `batteries/BatteriesTest/import_lean.lean`) still names a possible verso module.
  - *#836 handoff*: with `--no-rebuild-upstream`, verity's `lake exe cache get` Mathlib cone (same pins as analysis; all `--filter=tree:0` partial clones, HEAD = manifest rev, clean) was **accepted** cold and warm — the `.ltar` unpack-order false staleness did **not** reproduce. analysis never reached the frozen-cone logic (inconclusive).
- **Outcome**: **`PARTIAL`**. `H-B1` "4/4 green" **falsified as stated**: 2 of the 4 `#819` theorems (cedar `applicative_none`, `lub_comm`) plus cedar `Value` now pass unmodified (was 0/4); verity and analysis expose two deeper blockers (Epoch 2 `H-B8`, `H-B9`). `H-B2` **confirmed** on a real repo (warm hit 10.7 s → 0.64–1.41 s; `< 0.5 s` not yet reached).
