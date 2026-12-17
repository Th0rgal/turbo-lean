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
- **Measured Result (`PARTIAL`, Stop Rule Triggered)**: Structural glob-head pruning + window-fenced positive-claim memoization reduced 30,040 alternating positive/negative prefix probes across a 15,020-file workspace to **`132 ms`** (debug build, 10 ownership/glob/symlink/precompile regressions green), alongside eliminating repeated package searches in `dag.rs` and linear protected-source scans in `lake_build/build.rs`. Unoptimized debug full 15,020-module preflight hit the `> 5 s` stop rule (`10.681 s` config+DAG, `9.940 s` `validate_module_outputs`) and advanced to **`EXP-A02`** (`--release` preflight cut from `7.691 s` to `3.725 s` + coalesced `--audit` CPU batching). Falsified `H-A2` (`R-05`: fixed-work 4-core `--audit` overlap ceiling is `24.7%` = `2.89 s`).
- **Outcome**: **`INTEGRATED`** (independent cross-family adversarial audit `APPROVE`, zero semantic/fail-open regressions).

### `EXP-C01` — Fast `pool.attach`: bound-base two-phase audit, exe-only pruning, root `srcDir` (Stage 1)
- **Program / Epoch**: Program C (Epoch 1), branch `exp/multi-agent/epoch1-fast-pool-attach` @ `c79c4298`.
- **Base SHA & Corpus**: `14edbd36`; `riemann-hypothesis` (Lean `v4.37.0`, 15,020-module closure), lean.ci 16 vCPU / 64 GiB.
- **Hypothesis**: `H-C1` (cold `pool.attach` `~75 min` → `< 3 min`).
- **Measured Result (Stage 1, single runs, transcript-sourced; VM reclaimed before artifact harvest)**: snapshot phase `23 min` → `≤ 40 s`; the `412 GB` read signature reproduces only under cgroup thrash (`414 GB`) and drops `25×` (`16.4 GB`) with a fitting budget; cold attach still runs a full Mathlib+TauCeti kernel replay (`1,911.6 s` before a `21.8 GB`-cap OOM on one TauCeti slice; `~23.7k CPU-s` total per `EXP-005`). Lean 4.37 export-only closures force a second (audit) snapshot. Regressions: `6/6` unit + `15/15` `p5_cow_zygote_pool` (incl. forged-`.olean` rejection) pass.
- **Outcome**: **`FALSIFIED`** (`< 3 min` cold attach) / **`PARTIAL`** (C1 copy eliminated). New defects D1–D5 and the C2 mechanisms are recorded in [`programs/multi-agent/EPOCH1_REPORT.md`](programs/multi-agent/EPOCH1_REPORT.md). Pivot: persistent per-cone verified authority (no re-replay of verified content).

### `EXP-C02` — Sound bound-base CoW gate, dependency-trust parity, store-authority reuse, multi-agent contention fixes (Stage 1)
- **Program / Epoch**: Program C (Epoch 2), branch `exp/multi-agent/epoch2-subminute-attach-and-mcp-scaling` @ `1367a140` (base `origin/main` `b8baef49`).
- **Base SHA & Corpus**: unmodified `riemann-hypothesis` `6825a872` (Lean `v4.37.0`, Mathlib `b19a33db`, 15,930-module closure), boat `xlarge` 16 vCPU / 32 GiB, ext4, fresh store, 24 GiB block cgroup.
- **Hypothesis**: resolving review findings F1–F8 plus D1/D2/D4/D5/C2-a/C2-e yields a sound `pool.attach` under 2 min, with 0 false rejections on pinned dependencies, and in-process MCP scaling.
- **Measured Result**:
  - Tests: `81/81` focused unit + `15/15` `p5_cow_zygote_pool` (forged-`.olean` rejection, CoW isolation) on the VM.
  - Gate: unmodified project accepted (`cache_service`, `srcDir = ".."`); **15,930 replayed / 819 root modules policy-audited / 0 rejections** (EXP-005: 483).
  - Cold attach did not finish in `2 h 16 m`. Replay authority was recorded progressively, reaching `10,112/15,930`, before stalling on one `15.8 GB` slice: `5.8 TB` disk reads, page cache evicted under a 24 GiB cgroup.
  - Daemon-restart re-attach reused **9,920** modules from store authority (gate line at 470 s).
  - Ladder: `stock_lake` N=1/4/16/32 at `2.9/7.1/14.3/20.2` checks/min, p95 `28.6/50.3/82.2/126.4 s`, all correct. `turbo_mcp` ran in process (0 `agent-step` children) but refused every check via the host-effects gate on the unmodified project (0/185 valid verdicts, 0 wrong accepts), plus HTTP 404s from split daemons at N≥16. `turbo_pool` was not run.
  - Receipt: [`benchmarks/exp_c02_stage1_receipt.json`](../benchmarks/exp_c02_stage1_receipt.json).
- **Outcome**: **`PARTIAL`**. Confirmed: F1–F8 soundness fixes, D5 parity (0 rejections), D2 resume across restart, C2-a in-process `/mcp`. **`FALSIFIED`**: `< 2 min` cold attach on a fresh store, and "cgroup worker-count capping alone prevents replay thrash". New defects: D3 (memory-blind slices with no default per-worker cap), D6/D8 (daemon split: `EAGAIN` after a long request; `/mcp` 404 under concurrency), D7 (O(closure) warm re-attach), D9 (host-effects gate refuses clean pinned dependencies by default). C2-b not implemented on soundness grounds. Details: [`programs/multi-agent/EXP-C02.md`](programs/multi-agent/EXP-C02.md).
