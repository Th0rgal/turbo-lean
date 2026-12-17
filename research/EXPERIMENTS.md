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
- **Program / Epoch**: Program A & Program B (Epoch 0 baseline -> Epoch 1/2 handoff)
- **Base SHA & Corpus**: `14edbd36`, clean 16 vCPU / 32 GiB VM, `leanprover-community/riemann-hypothesis` (`6825a872` & `6ad73e0`, 15,020-module closure).
- **Hypothesis**: Measure end-to-end cold `build --no-daemon`, `hydrate-traces`, warm CAS restore, proof-edit early cutoff (`impact`), `check --decl`, `pr-verify`, `ci-verify`, and `export`/`import` vs `lake`.
- **Measured Result**: Isolated **`A1`** (`freshness.rs:828` unmemoized 53,511-file TauCeti walk per Mathlib import holding `14edbd36` `build`/`hydrate-traces`/`ci-verify` in pre-scan — resolved on `main` in PRs `#887`/`#888`), Mathlib `b19a33db` `cache_service` & `ProofWidgets` `lakefile.lean:20` ownership refusal (resolved in **`EXP-B01`**), `impact` ignoring per-`lean_lib` `srcDir = ".."` (`src/Challenge.lean` -> `full_project_invalidated` `293–317 s`, handed to **`EXP-B02` `H-B8`**), and measured `lake` (`830.1 s` cold, `11.1–14.0 s` proof edit, `917.0 s` clean worktree without cache) vs `LAKE_ARTIFACT_CACHE` (`799.0 s` cold, `6.49 s` clean worktree, `5.55 s` revert) baselines alongside `#835` `ValuativeIntegrality` `308–327 MiB` RSS.
- **Outcome**: **`COMPLETED` (Baseline & Diagnostic Harvested, VM Destroyed)** -> feeds **`EXP-A01`/`A02`** (merged) and **`EXP-B01`/`B02`**.

### `EXP-005` — Clean-VM `riemann-hypothesis` Multi-Agent `1..32` Scaling Ladder & 15,020-Module Audit (`#836`)
- **Program / Epoch**: Program C (Epoch 0 active baseline -> Epoch 1 handoff)
- **Base SHA & Corpus**: `14edbd36`, clean 16 vCPU / 32 GiB VM, `riemann-hypothesis` (15,020-module closure, `N = 1, 2, 4, 8, 16, 32` concurrent agents).
- **Hypothesis**: Cone-scoped `check --decl` (`#835`) + `KernelGate` nested-inductive updates (`#834`) eliminate the `28 GiB` OOM and enable `N=32` completion within `32 GiB` RAM.
- **Measured Result**: **Confirmed `#835` memory fix (`336 MiB` peak RSS vs `> 28 GiB` OOM) and `N=32` `turbo_eval` completion (`384/384` checks, `0` OOM)**, while `stock_lake` still leads `turbo_eval` at `N=16` (`33–36` vs `18 checks/min`, `p95` `33–35 s` vs `102–105 s`) and `N=32` (`35–39` vs `13–14 checks/min`, `p95` `70–76 s`). Crucially, the full 15,020-module one-pass `KernelGate` inventory proved **`483/483` rejections (`Mathlib` 361, `Batteries` 96, `ProofWidgets` 13, `Qq` 9, `Plausible` 4, incl. 77 unallowlistable `_unsafe_rec`/hygienic `.rec.` symbols) and the 17 GiB `TauCeti` replay OOM occur 100% inside clean git-pinned dependencies (`0` in root modules)**—revealing that `pool.attach` omitted `#491`/`#795` pinned-dependency trust parity. Also confirmed `.ltar` unpack-order mtime false staleness (`LocalSubring.olean`) on `check --no-rebuild-upstream` and Mathlib `b19a33db` `cache_service` `lakefile.lean` refusal on upstream `main` `6825a872`.
- **Outcome**: **`COMPLETED` (Baseline & Diagnostic Harvested)** -> seeds **`EXP-C01`/`EXP-C02`** and **`EXP-B01`**.

---

## Active Epoch 1 Experiments

| ID | Program | Hypothesis | Cheapest Discriminating Test & Stopping Rule |
| --- | --- | --- | --- |
| **`EXP-A01`** | Program A (`cold-build`) | Memoizing `pkg_libs_claim_module_prefix` / `expand_lib_configured_modules` per `(pkg_root, lib_name)` in `freshness.rs` + profiling remaining DAG pre-scan eliminates the `O(\|modules\| × \|files\|)` walk (`> 95 min` -> `< 3 s` on 15k-module closures) and improves cold `batteries` build toward/below `lake build` (`24.06 s`). | Microbenchmark + `15,020`-module synthetic/real manifest pre-scan profile (`< 30 min` compute). Stop/pivot if pre-scan exceeds `5 s` after memoization (indicating a second quadratic walk in `dag.rs`). |
| **`EXP-B01`** | Program B (`incremental-ci`) | Surgically fixing the 5 `#819` / `#799` compatibility & ownership bugs (`visit_workspace_outputs` root-only ownership + unmaterialized skip, `is_root_pkg=true`, top-level `names_meet_import_heads` + `cache_service`, safe pinned `.lake/packages/*` commit check on Git 2.39–2.45, non-lifting polymorphic `Qualified`) + tracing the `~5.5 s` warm `SHARD CACHE HIT` overhead turns `0/4` -> `4/4` unmodified `#819` theorems GREEN with `< 1 s` warm hits. | Targeted unit/regression suite + clean re-check on `cedar-spec`, `verity`, `teorth/analysis` (`≤ 1` isolated VM run). Stop any sub-fix that weakens `C04` root-escape or `#816` `uploadpack` security tests. |
| **`EXP-C01`** | Program C (`multi-agent`) | Eliminating `pool.attach`'s second `ClosureSnapshot` (`LOCK_SH` self-deadlock), delegating to parallel two-phase `replay_and_audit_modules_with_zygote_snapshot`, excluding non-importable `pkg.exes` roots, and supporting `srcDir = ".."` cuts `pool.attach` wall time by `> 15×` (`~75 min` -> `< 5 min`) and I/O by `> 20×`, unlocking live CoW `pool.check` vs `turbo_eval` & `stock_lake` on `1..32` agents. | Unit test on multi-exe/`srcDir=".."` workspace + measured `pool.attach` & `N=1..16` `pool.check` run on `batteries` / `riemann-hypothesis` (`≤ 90 min` VM cap). Falsified if `pool.attach` remains `> 10 min` or CoW `pool.check` fails to beat unpooled `turbo_eval` throughput by `≥ 1.5×`. |

### `EXP-A01` — Cold Pre-Scan Ownership Indexing & Cold/Audit CPU Bounds (Program A, Epoch 1)
- **Base / Prototype**: `b214b00f` (code `14edbd36`) -> `91875542f63dc335280a63faec1a4ac577945bb6` ([`programs/cold-build/EXP-A01.md`](programs/cold-build/EXP-A01.md)).
- **Measured Result (`PARTIAL`, Stop Rule Triggered)**: Structural glob-head pruning + window-fenced positive-claim memoization reduced 30,040 alternating positive/negative prefix probes across a 15,020-file workspace to **`132 ms`** (debug build, 10 ownership/glob/symlink/precompile regressions green), alongside eliminating repeated package searches in `dag.rs` and linear protected-source scans in `lake_build/build.rs`. Unoptimized debug full 15,020-module preflight hit the `> 5 s` stop rule (`10.681 s` config+DAG, `9.940 s` `validate_module_outputs`) and advanced to **`EXP-A02`**. Falsified `H-A2` (`R-05`: fixed-work 4-core `--audit` overlap ceiling is `24.7%` = `2.89 s`).
- **Outcome**: **`INTEGRATED`** (`b8baef49b088b50403913dad010da261125aa207`, PR `#887`).

### `EXP-A02` — Deduplicated Output Preflight & Cold Audit Coalescing Screen (Program A, Epoch 2)
- **Base / Prototype**: `91875542` -> `5ff77cfffeb4a6f5655fd22a65dd5d4eafc0ac24` ([`programs/cold-build/EXP-A02.md`](programs/cold-build/EXP-A02.md)).
- **Hypothesis**: (`H-A3`) Deduplicating `LEAN_OUTPUTS` emission and per-file `dep_pkgs` canonicalization in `validate_module_outputs` / `reject_imported_macro_trigger_invocations` brings 15,020-module `--release` preflight below `5 s`; (`H-A4`) holding back `< 16`-module cold `--audit` batches reduces worker-import CPU and wall time across concurrency widths.
- **Measured Result**: **`H-A3` CONFIRMED**: 15,020-module `--release` output validation dropped **`6.142 s -> 2.230 s` (`-63.7%`)** and total preflight dropped **`7.691 s -> 3.725 s` (`-51.6%`)**; clean-VM `Batteries` (`N=3`, 16 vCPU) fast build improved **`-1.45%` (`4j`) / `-2.99%` (`16j`)** vs `14edbd36`. **`H-A4` FALSIFIED as universal default (`R-07`)**: queue holdback improved `4j` `--audit` (`-5.03%` vs `14edbd36`, `-24.9%` worker CPU) but reversed sign vs `14edbd36` at `16j` (`+2.18%`). Per-phase process-CPU attribution (`[audit-cpu]`) isolated `ZygoteWorker.lean` policy + policy-import at **`15.06 / 22.94 CPU-s` (`65.6%`)** vs `5.56 CPU-s` (`24.2%`) for `replayKernelConstants`.
- **Outcome**: **`H-A3` & `[audit-cpu]` INTEGRATED; `H-A4` queue holdback DROPPED** (superseded by **`EXP-A03`**).

### `EXP-A03` — Linear Scoped-CSimp Policy Indexing, Policy Chunking & Cold Thread-Budget Diagnostics (Program A, Epoch 3)
- **Base / Prototype**: `5ff77cff` -> `0c40dd32c1ca94520918916108ac9b91ba7e3372` ([`programs/cold-build/EXP-A03.md`](programs/cold-build/EXP-A03.md)).
- **Hypothesis**: (`H-A5`) Replacing per-target `O(|targets| × M)` scoped-CSimp environment scans, `O(M^2)` `List ++ [x]` appends, and redundant `Lean.findOLean`+`realPath` syscalls in `ZygoteWorker.lean` with single-pass `Array`/`Std.HashSet` indexing + decoupled policy chunking (`16`/`32` without queue holdback) cuts `--audit` policy CPU; (`H-A6`) cold 16-job parity gap vs `lake build` is caused by `16 × 16 = 256` `LEAN_NUM_THREADS` oversubscription or byte-weighted vs depth-weighted scheduling.
- **Measured Result (54 interleaved clean-VM cold builds + 6 `ptrace`/`wait4` compiler traces on `Batteries`)**:
  - **`H-A5` PARTIAL**: Linear `ZygoteWorker.lean` indexing reduced default policy+import CPU (`16.29 -> 15.72 CPU-s` at `4j`, `12.77 -> 10.86 CPU-s` at `16j`, `-5.62%` `16j` wall `15.543 -> 14.669 s`). Static `TURBO_LEAN_POLICY_CHUNK=32` cut policy+import CPU by **`-42.7%` (`15.72 -> 9.01 CPU-s`, `4j`) / `-34.6%` (`10.86 -> 7.10 CPU-s`, `16j`)** and `4j` wall by **`-13.70%` (`35.498 -> 30.636 s`)**, but shifted `16j` wall `+3.03%` (`14.669 -> 15.113 s`) due to end-of-build single-chunk drain tail -> kept opt-in pending tail-aware adaptive chunking (**`EXP-A04`**).
  - **`H-A6` FALSIFIED (`R-08`)**: `ptrace`/`wait4` compiler diagnostics proved `turbo-lean` already assigns `LEAN_NUM_THREADS=1` to `163/189` invocations at `16j` (peak `164` live OS threads vs Lake's `192` at `LEAN_NUM_THREADS=16` on all `189` invocations; compiler CPU `117.22` vs `115.07 CPU-s`), and neither blanket 1-thread cap nor unit-depth weighting beat default consistently -> both dropped.
- **Outcome**: **`INTEGRATED` (`207487f5`, PR `#888`: linear `ZygoteWorker.lean` indexing + `ZygoteWorkerSplitPin` + opt-in `TURBO_LEAN_POLICY_CHUNK`; falsified `TURBO_LEAN_COLD_DEPTH` omitted)** -> seeds **`EXP-A04`** (tail-aware adaptive policy chunking & critical-path phase decomposition).

### `EXP-B01` — Real-Repo Compatibility Fixes (`B1.1–B1.5` + `pr_verify.rs` Root Config) & Warm-Hit Linearization (`B2`) (Program B, Epoch 1)
- **Base / Prototype**: `14edbd36` -> `381e1bc5` (`09b92d1c..147cf715` + `pr_verify.rs:349` `is_root_pkg=true`; [`programs/incremental-ci/README.md`](programs/incremental-ci/README.md)).
- **Measured Result (Unit Suite + Clean-VM 3-Repo `#819` Benchmark)**:
  - Fixed all 5 `B1` sub-gates with killed mutants (`0` `C04` / `#816` / `KernelGate` tests weakened): (`B1.1` `3126c8a6`) `PackageConfig::output_dirs_known` for confined `.lake/packages/{evmyul,proofwidgets}` + unmaterialized manifest entries; (`B1.2` `8a5026aa` + `pr_verify.rs:349`) `is_root_pkg=true` across all workspace-root parses; (`B1.3` `750c54f3`) exact import names + self-import cycle exemption + Mathlib `b19a33db` passive `cache_service`; (`B1.4` `147cf715`) no-promisor shadow `GIT_DIR` for Git 2.39–2.45 partial-clone `.lake/packages/*` commit verification (verified with real Git 2.43 against malicious `uploadpack`); (`B1.5` `09b92d1c`) home non-lifting polymorphic sum containers (`Cedar.Validation.Qualified`, `CedarType`).
  - **Clean-VM Unmodified `#819` Result (`3/5` PASS vs `0` on `14edbd36`)**: All 3 unmodified `cedar-spec` theorems (`applicative_none`, `and_bool_operands_is_boolean_and`, `lub_comm`) **PASS** across Cold / Warm×3 / Edit / Revert, with **warm `check --decl` dropping `10.7 s -> 0.64–1.41 s` (`8–17×` speedup)** (`1.64 s` `--json` breakdown: `identity_probe` `588 ms`, `dependent_recheck` `500 ms`, `setup` `368 ms` -> **`H-B3`**).
  - **Falsified `H-B1` "4/4 green" & Isolated Epoch 2 Blockers**: `verity` verifies the theorem (`8.7 s` / `4.9 s` hit) and accepts cached Mathlib under `--no-rebuild-upstream`, then spends `12–14 min` in `lake_build_modules_opts` pre-Lake fallback pulling unowned `test/ByteExternalCall/TransactionBoundary` (`#813` -> **`H-B8`**); `teorth/analysis` exposes `verso/src/verso/Verso/Parser/Lean.lean` (`import Lean.Parser`) colliding with `BatteriesTest/import_lean.lean` (`import Lean` -> **`H-B9`**).
- **Outcome**: **`INTEGRATED`** -> seeds **`EXP-B02`** (`H-B8`, `H-B9`, `H-B3`, `H-B4`).

### `EXP-C01` — Bound-Base Two-Phase CoW `pool.attach` & Multi-Agent Contention Diagnosis (Program C, Epoch 1)
- **Base / Prototype**: `14edbd36` -> `c79c4298` / `6721a3d4` ([`programs/multi-agent/EPOCH1_REPORT.md`](programs/multi-agent/EPOCH1_REPORT.md)).
- **Measured Result (Clean-VM `riemann-hypothesis` Stage-1)**:
  - **Confirmed snapshot amortization**: Fitting worker memory to the VM cgroup cut `pool.attach` snapshot materialization from **`23 min -> <= 40 s` (`35×`)** and read I/O from **`414 GB -> 16.4 GB` (`25×`)** (`6/6` unit + `15/15` `p5_cow_zygote_pool` soundness tests green).
  - **Falsified `H-C1` under full-dependency replay (`R-11`)**: Uncached independent kernel replay of 15,020 Mathlib+TauCeti modules (`~23.7k CPU-s`) ran `1,911.6 s` before OOMing on `TauCeti.Analysis.Contour.Cycle.Winding` under `21.8 GB` `RLIMIT_DATA`, with `0` persisted `TurboStore` authority rows (`D2`) and Lean 4.37 `export_only` base snapshots triggering fallback (`F1`/`D4`).
  - **Isolated `D1..D5` & `C2-a..C2-e`**: Cgroup v2 memory-limit blindness (`D1`), missing `TurboStore` authority persistence (`D2`), missing `#491`/`#795` clean git-pinned dependency policy-audit parity (`D5`), `/mcp` empty-policy `agent-step` subprocess spawning (`C2-a`), `LOCK_EX` concurrent snapshot copy fallback (`C2-b`), and lethal `TurboStore` open failure daemon `SIGTERM` (`C2-e`).
- **Outcome**: **`PARTIAL` (Experimental Prototype; Superseded by `EXP-C02`)** -> active **`EXP-C02`** on `exp/multi-agent/epoch2-subminute-attach-and-mcp-scaling`.

### `EXP-B02` — Unmodified Onboarding (`H-B8`/`H-B9`), Sub-500 ms Warm Hits (`H-B3`), Clean-Worktree Restore (`H-B4`)
- **Program / Epoch**: Program B (Epoch 2), branch `exp/incremental-ci/epoch2-onboarding-and-sub500ms-warm` (code head `5b7051ff`). Full write-up: [`programs/incremental-ci/EXP-B02.md`](programs/incremental-ci/EXP-B02.md).
- **Measured Result (clean boat `xlarge`, system Git 2.43.0, unmodified repos, $0.50)**: `#819` table **4/5 green** (cedar ×3 + verity; EXP-B01 3/5, `14edbd36` 0/4). cedar warm hits **0.16–0.31 s** (EXP-B01 0.64–1.41 s, `14edbd36` 10.7 s). verity passes (`#813` gone) but cold 530 s / warm 3.3–3.7 s. analysis blocked by `ensure_lake_may_load_workspace` after H-B9's deferral succeeded. `B1.4` validated end-to-end (0 Trusted-Git warnings on `--filter=tree:0` clones). riemann-shaped `impact` precise (`full_project_invalidated=false`). batteries clean-worktree: turbo 13.6–15.0 s allowlisted (`link_exe` ~11 s) / 22.5–23.4 s default; `LAKE_ARTIFACT_CACHE` 0.14 s **but materializes 0 `.olean`s** (not an equivalent worktree; `R-12`).
- **Outcome**: **`PARTIAL`** — `H-B3` CONFIRMED (cedar < 500 ms); `H-B8` CONFIRMED for its mechanism; `H-B9` PARTIAL (next gate: `H-B10`); `H-B4` REFRAMED (non-equivalent baseline; executable caching is the gap). Next: `H-B10`, `H-B11`, `H-B4'`.
