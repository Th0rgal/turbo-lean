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

### `EXP-A01` — Cold pre-scan ownership indexing (Program A, Epoch 1)

- **Base / prototype:** `dda74e72` (code `14edbd36`) → `91875542f63dc335280a63faec1a4ac577945bb6`. Hypothesis: eliminating per-import glob expansion brings 15,020-module discovery below 3 s. Stop at >5 s and identify the remaining caller.
- **Stage 1: PARTIAL.** 30,040 alternating positive/negative prefix probes in 132 ms, including initial positive expansion. Full synthetic config + DAG 10.681 s, followed by 9.940 s output preflight, so the screening threshold failed. Separate instrumentation localized 4.889 s of an 8.289 s DAG to imported-macro hygiene. No real-repository speedup inferred. [Receipt and walk audit](programs/cold-build/EXP-A01.md).
- **A2 correction:** four-core fixed-work overlap alone cannot hide 70% of the Batteries audit premium (optimistic ceiling 24.7%). Cold RBTree import refresh dominates both declarations; elaboration explains most of the additional mid-file delay. Historical Batteries receipts identify `456d55e0`, not the frontier's current head.

### `EXP-A02` — Release preflight and audit CPU (Program A, Epoch 2)

- **PARTIAL** (`f523648a` → `5ff77cff`). Synthetic release preflight exceeded the 1.5 s intervention threshold. Deduplication cut the single 15,020-module screen from 7.691 to 3.725 s, mostly in output validation.
- **Keep coalescing opt-in.** Three interleaved Batteries rounds: audited wall vs `14edbd36` improved 5.03% at four jobs but regressed 2.18% at sixteen. The within-binary sixteen-job wall effect changed sign between campaigns. [Measurements, attribution and evidence limitations](programs/cold-build/EXP-A02.md).

### `EXP-A04` — Tail-aware policy scheduling and cold critical paths (Program A, Epoch 4)

- **PARTIAL** (`0c40dd32` → `b0576b90`). Keep adaptive opt-in. Median paired adaptive minus default audited wall −3.849 s at four jobs, +0.082 s at sixteen. Final adaptive 16-job batch spent 2.201 s before policy started in the separate trace.
- **No general cold parity.** Batteries 16-job fast chain spent 1.701 s waiting from exit to publication start. Turbo beat Lake's Cedar static target but lost all three 16-job pairs against `Cedar:irArts`. [Paired receipt and diagnostics](programs/cold-build/EXP-A04.md) · [64 observations](programs/cold-build/EXP-A04.csv).
