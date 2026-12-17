# Open Autoresearch Challenges (`roadmap/OPEN_CHALLENGES.md`)

> **Canonical Challenge Registry**: 20 research contracts with independently runnable reference checks (`TL-01`..`TL-20`) aligned with the 4-Program Strategic Roadmap ([`ROADMAP.md`](./ROADMAP.md)), Architecture Decisions ([`ARCHITECTURE_DECISIONS.md`](./ARCHITECTURE_DECISIONS.md)), Validation Contracts ([`VALIDATION_CONTRACTS.md`](./VALIDATION_CONTRACTS.md)), and machine-readable scoreboard ([`benchmarks/scoreboard.json`](../benchmarks/scoreboard.json)).
> **Repository Boundary**: Native compiler/backend challenges (legacy `A4`, `A5`, `B3`–`B5`) live in standalone [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native).

---

## Run a focused check

From a trusted checkout, use the [standard-library runner](../scripts/challenge_gate.py).
The table below indexes research goals. Each **Verification Gate** describes
broader requirements, including work still to implement. Baselines and prior
results are historical snapshots. Benchmark `--check` reads an existing receipt.

```bash
python3 scripts/challenge_gate.py validate
python3 scripts/challenge_gate.py list
python3 scripts/challenge_gate.py show TL-12
python3 scripts/challenge_gate.py run TL-04 --dry-run
python3 scripts/challenge_gate.py run TL-18
python3 -B scripts/test_challenge_gate.py
```

The CLI accepts only registered IDs. It reads contract fields from this file
and constructs argv from fixed selectors in the runner. Never run candidate
checkouts as trusted code. Use an isolated environment for untrusted changes.
JSON goes to stdout and test logs to stderr. Validation checks paths and source
declarations. Only execution checks actual test selection. A dry run reports
`dry_run` with no evidence. Errors and failed tests exit nonzero.

Every result is scoped to the listed reference check. `evidence` describes
what the command exercises and `outstanding` lists gaps. TL-16 checks bridge
pins and source tokens. TL-18 compares the Alien revision and repository
strings. Both report `pin_sync_pass` on success without compiling Lean or
running a kernel. The other IDs require one exact Cargo test for `focused_pass`.
Neither result clears a verification gate or promotion. Review scope, frozen
dependencies, proofs and measurements separately.

Validation covers local Markdown links and explicit repo paths in inline code,
including scripts and receipts in Verification Gate bullets. Rust source lint
checks conventional test declarations and module nesting. Only libtest can
confirm discovery for the active build. The runner rejects explicit skip lines
and contradictory summaries. A test's silent internal branches can still vary.

Use Linux, Cargo, pinned Lean artifacts, Git >= 2.46 on PATH, zstd for TL-07
and working bubblewrap for TL-09. Run via this CLI. Copying argv alone omits
the environment controls. Cargo uses private temporary target, staging and
Turbo home directories and may perform a cold build. Keep TMPDIR short and
outside Git. The runner retains trusted PATH, HOME and toolchain homes,
filters environment overrides and ignores global and system Git configuration.
Use external confinement for filesystem and network isolation.

### Known limits from the 14c87665 worker run

- TL-03 failed cold during worker compilation and passed warm. Report cold
  failures separately. The runner never retries or prewarms the worker.
- TL-08 failed daemon respawn under confinement with EACCES. Its fixture
  overrides staging and long clone socket paths can reach the per-user
  shared memory socket directory. Use a private mount namespace for this test.
- TL-09 skipped without bubblewrap. The runner treats that as failure.
- TL-05 now uses detached materialization and corruption repair. The prior
  cross-device fixture writes directly to shared memory and silently allows a
  same-device substitute. Cross-device and symlink checks remain outstanding.

## Index (`TL-01`..`TL-20`)

| ID | Ver | Program | Title | Certified Slice / Gate |
| :--- | :--- | :--- | :--- | :--- |
| [`TL-01`](#tl-01) | `v1.0` | **A: Build & Elaboration** | Cold Whole-Package Build Parity & Worker Scheduling | Gate `G3` |
| [`TL-02`](#tl-02) | `v1.0` | **A: Build & Elaboration** | Exact Dependency-Cone Invalidation Closure & Early Cutoff | **Slice 2 (alt)** / `G7` |
| [`TL-03`](#tl-03) | `v1.0` | **A: Build & Elaboration** | Zero-Redundant-`statx` Freshness & Import-Cone Cache | Gate `G2`, `G3` |
| [`TL-04`](#tl-04) | `v1.0` | **A: Build & Elaboration** | Certified DAG Scheduler & Critical-Path Work Stealing | **Slice 1** / `G7` |
| [`TL-05`](#tl-05) | `v1.0` | **A: Build & Elaboration** | Warm Clean-Worktree Materialization Floor (`0.93 s → <= 0.25 s`) | Gate `G3` |
| [`TL-06`](#tl-06) | `v1.0` | **A: Build & Elaboration** | Cold Elaboration Distillation & Zero-TCB Tactic Accelerators | Legacy `A1`/`B2`/`T-A1` |
| [`TL-07`](#tl-07) | `v1.0` | **A: Build & Elaboration** | Verified CAS Materialization, TLCP v1 Shards & Atomic Publish | **Slice 2** / `G7` |
| [`TL-08`](#tl-08) | `v1.0` | **B: Multi-Agent Dev** | Shared-RAM CoW Zygote Pool Scaling (`N=8 → N=16..32`) | Gate `G4` |
| [`TL-09`](#tl-09) | `v1.0` | **B: Multi-Agent Dev** | Sandboxed Untrusted Subgoal-Cut Fission (`bwrap`, `#728`) | Gate `G4` / Legacy `A3` |
| [`TL-10`](#tl-10) | `v1.0` | **B: Multi-Agent Dev** | Fast Counterexample & Missing-Hypothesis Synthesis | Legacy `A2` |
| [`TL-11`](#tl-11) | `v1.0` | **B: Multi-Agent Dev** | Structural Proof-State Diff & Token-Minimal MCP Compaction | Program B |
| [`TL-12`](#tl-12) | `v1.0` | **C: Verification & `lean.ci`** | PR #761 Blocking Obligations Closure (`B1`, `B2`, `B3`) | **Gate `G1` (Blocking)** |
| [`TL-13`](#tl-13) | `v1.0` | **C: Verification & `lean.ci`** | Pure Policy Trait Extraction & Structural `PolicyGates` | **Gate `G2`** |
| [`TL-14`](#tl-14) | `v1.0` | **C: Verification & `lean.ci`** | Audited Cold Build & `ci-verify` Parallel Replay Overhead | Gate `G5` |
| [`TL-15`](#tl-15) | `v1.0` | **C: Verification & `lean.ci`** | Delta `tlpack` CI Sync & Transitive `@[csimp]` Attestation | Gate `G5` |
| [`TL-16`](#tl-16) | `v1.0` | **D: Alternative Kernel** | Proved Kernel Primitive — WHNF / DefEq & Universe Reduction | **Slice 3a** / `G7` |
| [`TL-17`](#tl-17) | `v1.0` | **D: Alternative Kernel** | Proved Kernel Primitive — Sparse `.olean` Decoder & Closure | **Slice 3b** / `G7` |
| [`TL-18`](#tl-18) | `v1.0` | **D: Alternative Kernel** | Direct `.olean` Ingestion for `tani/alien` (Eliminate Cold Export Tax) | Gate `G6` |
| [`TL-19`](#tl-19) | `v1.0` | **D: Alternative Kernel** | Live `con-leche` Runtime Integration & Toolchain Matrix | Gate `G6` / Legacy `B1` |
| [`TL-20`](#tl-20) | `v1.0` | **D: Alternative Kernel** | Differential Kernel Fuzzing & Dual-Auditor Lockstep Overhead | Gate `G6` |

---

## Program A — Build & Elaboration (`TL-01`..`TL-07`)

### `TL-01`
- **ID & Version**: `TL-01` (`v1.0`) — **Cold Whole-Package Build Parity & Worker Scheduling**
- **Observable Contract**: `turbo-lean build` produces bit-equivalent `.olean`/`.ilean` outputs to `lake build`, keeps `"local_unaudited"` CAS isolated from `"trusted"` CAS (`0` HMAC stamps, `0` trusted writes), and never exceeds host RAM bounds.
- **Frozen Semantic Dependencies**: `lean/lean-toolchain` (`v4.35.0` Batteries / `v4.36.0` repo), `crates/turbo-lean/src/db.rs` CAS isolation boundary, `scripts/bench_cold_build_vs_lake.py` harness.
- **Reference Baseline**: `lake_default` cold build on 189-module `Batteries` (`24.06 s`, `92.8 s` CPU, `652 MiB` RSS, `-j4`, N=5 Latin-square).
- **Candidate Scope**: `crates/turbo-lean/src/module_builder/dag.rs`, `crates/turbo-lean/src/lake_build/build.rs`, worker thread/process scheduling and `LEAN_NUM_THREADS` sizing.
- **Verification Gate**: `cargo test --locked --bin turbo-lean`, `python3 scripts/bench_cold_build_vs_lake.py --check --out benchmarks/p5_cold_build_vs_lake.json`, zero CAS boundary regressions.
- **Workloads & Metrics**: `cold` Batteries 189-mod wall-clock median (s), total CPU (s), peak RSS (MiB) at `N = 5` interleaved trials.
- **Promotion Criteria**: Fast-local `cold_build <= 23.6 s` (`<= 0.98×` `lake_default`) with peak RSS `<= 700 MiB` and `CV <= 3.0%` (Gate `G3`).
- **Current Champion & Prior Negative Results**: Champion `456d55e` (`#751`, `25.13 s`, `0.96×` `lake_default`, `652 MiB` RSS; [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json)). Prior negative result: pre-`#744` 24-module audit hold serialized cold builds to `36.84 s` (`1,578 MiB` RSS).

### `TL-02`
- **ID & Version**: `TL-02` (`v1.0`) — **Exact Dependency-Cone Invalidation Closure & Early Cutoff** *(Certified Vertical Slice 2 candidate)*
- **Observable Contract**: For any source/config/toolchain edit set `E`, the computed rebuild set `R(E)` contains every module whose elaborated `.olean` or transitive interface hash can change, and skips downstream modules when interface hashes are unchanged (early cutoff).
- **Frozen Semantic Dependencies**: `lean/TurboLean/Spec.lean` interface-hash invariants, `crates/turbo-lean/tests/pillar1_module_early_cutoff.rs`.
- **Reference Baseline**: Full transitive reverse-dependency closure from `lake` (`large_rebuild_touch_foundational`: `10.28 s` on `lake_default`).
- **Candidate Scope**: `crates/turbo-lean/src/module_builder/dep_cone.rs`, `crates/turbo-lean/src/lake_build/impact.rs`, and structural Lean proof module in `lean/TurboLean/Proofs/`.
- **Verification Gate**: `cargo test --locked --test pillar1_module_early_cutoff`, strict-proofs audit of the candidate Lean file, `0 sorryAx`, differential check against full cold rebuild on randomized edit graphs.
- **Workloads & Metrics**: `incremental` Batteries foundational-touch wall-clock (s), false-skip rate (must be `0`), unnecessary-rebuild count.
- **Promotion Criteria**: Machine-checked soundness proof of invalidation closure (`0` false skips across 1,000+ random DAG edits) and `>= 6.0×` speedup vs `lake_default` (`<= 1.70 s`).
- **Current Champion & Prior Negative Results**: Champion `#751`/`#758` (`1.80 s` fast-local / `5.72×` faster than `lake_default`, `74.6%` CAS hit rate; [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json)). Prior negative result: pruning cones with unimported manifest deps caused false cache misses (fixed in `#758`).

### `TL-03`
- **ID & Version**: `TL-03` (`v1.0`) — **Zero-Redundant-`statx` Freshness & Import-Cone Cache**
- **Observable Contract**: Freshness classification (`Fresh` vs `Stale`) is observationally identical to uncached SHA/BLAKE3 re-hashing of all source and `.olean` dependencies; `shm_cache` remains strictly advisory and safe under concurrent writers/crashes.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/src/db.rs` digest definitions, `scripts/bench_build_loop.py`.
- **Reference Baseline**: Uncached freshness scan (`2d3e4a97`: `build_noop_leannative` `438.67 ms`, `check_warm_heavy` `436.38 ms`, `14,218` `statx+readlink` syscalls).
- **Candidate Scope**: `crates/turbo-lean/src/module_builder/freshness.rs`, `crates/turbo-lean/src/lake_build/freshness.rs`, `crates/turbo-lean/src/shm_cache.rs` (after `TL-13` policy trait extraction).
- **Verification Gate**: Same-epoch uncached-vs-cached exact output parity, `strace` syscall count regression test, `cargo test --locked --bin turbo-lean`.
- **Workloads & Metrics**: `warm` no-op build (ms), `warm` heavy check (ms), `cold` check (ms), `statx+readlink` count, `max_opens_per_project_lean`.
- **Promotion Criteria**: `build_noop <= 40 ms`, `max_opens_per_project_lean <= 1` per invocation, `0` stale-read bugs under mtime-preserving/atomic-rename fault injection.
- **Current Champion & Prior Negative Results**: Champion `p4_h3` (`build_noop` `60.66 ms` / `7.23×`, `check_warm_heavy` `114.09 ms` / `3.82×`, `cold_path` `-13.65%`; [`benchmarks/p4_h3_import_cone_cache.json`](../benchmarks/p4_h3_import_cone_cache.json)). Prior negative result: advisory `shm_cache` `sync_all` added multi-second warm stalls (removed in `#743`).

### `TL-04`
- **ID & Version**: `TL-04` (`v1.0`) — **Certified DAG Scheduler & Critical-Path Work Stealing** *(Certified Vertical Slice 1)*
- **Observable Contract**: Given an acyclic module dependency graph `G = (V, E)` and worker budget `W`, the scheduler executes every node `v ∈ V` exactly once, strictly after all `u ∈ deps(v)` have completed, terminates without deadlock, and respects memory/thread caps.
- **Frozen Semantic Dependencies**: Structural DAG specification in `lean/TurboLean/PolicyGates.lean` / `lean/TurboLean/Spec.lean` (replacing boolean-proxy `verifyDagScheduleStep`), `crates/turbo-lean/src/module_builder/host_effects.rs`.
- **Reference Baseline**: Current `crates/turbo-lean/src/module_builder/dag.rs` priority queue scheduler (`25.13 s` cold Batteries, `36.84 s` audited).
- **Candidate Scope**: Existing `crates/turbo-lean/src/dag_scheduler.rs`, integration in `crates/turbo-lean/src/module_builder/dag.rs` plus Lean soundness proofs in `lean/TurboLean/Proofs/`.
- **Verification Gate**: `0 sorryAx`, strict-proofs audit of the candidate Lean file, mutant-kill test on cycle/premature-dispatch bugs, differential schedule-trace check on Batteries & `TurboLean` DAGs.
- **Workloads & Metrics**: `cold` & `audited` Batteries critical-path makespan (s), worker idle fraction (%), peak RSS (MiB).
- **Promotion Criteria**: Proved topological soundness + deadlock freedom over structural graphs (Gate `G7`) and `>= 3%` makespan reduction on `cold` or `audited` Batteries without RSS regression.
- **Current Champion & Prior Negative Results**: Champion `#744` (removed 24-mod audit hold + `LEAN_NUM_THREADS` cap; `25.13 s` fast-local / `36.84 s` audited). Prior negative result: unbounded per-worker Lean thread pools caused RSS spikes and scheduler thrashing.

### `TL-05`
- **ID & Version**: `TL-05` (`v1.0`) — **Warm Clean-Worktree Materialization Floor**
- **Observable Contract**: Restoring a clean worktree from warm CAS produces bit-identical `.lake/build/` artifacts with full BLAKE3 integrity guarantee and preserves `db.rs`'s `is_non_package_lake_build_path` symlink/traversal boundary.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/src/db.rs` security boundary, `crates/turbo-lean/tests/cache_sync_and_protected_paths.rs`.
- **Reference Baseline**: `lake_artifact_cache` (`0.12 s`, `117 MiB` RSS — hardlinks without BLAKE3 re-verification) vs `turbo-lean build` (`0.93 s`, `85 MiB` RSS — copies + BLAKE3-verifies ~122 MiB).
- **Candidate Scope**: `crates/turbo-lean/src/db.rs`, `crates/turbo-lean/src/module_builder/publish.rs` (safe reflink/`copy_file_range`, parallel I/O, or read-only immutable CAS hardlink modes with verified provenance).
- **Verification Gate**: `cargo test --locked --test cache_sync_and_protected_paths`, tamper-detection test (mutated CAS blob must fail closed), `python3 scripts/bench_cold_build_vs_lake.py --check --out benchmarks/p5_cold_build_vs_lake.json`.
- **Workloads & Metrics**: `warm` `clean_worktree_warm_cas` and `large_rebuild_revert_warm_cas` wall-clock median (s) and peak RSS (MiB) on Batteries 189-mod.
- **Promotion Criteria**: `clean_worktree_warm_cas <= 0.25 s` and `large_rebuild_revert_warm_cas <= 0.20 s` while preserving 100% tamper detection (Gate `G3`).
- **Current Champion & Prior Negative Results**: Champion `#743`/`#751` (`0.93 s` clean warm, `0.60 s` revert warm, `85 MiB` RSS; [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json)). Prior negative result: rewriting + `fsync`ing every uncompressed sidecar blob caused `27.6 s` warm regressions (fixed in `#743`).

### `TL-06`
- **ID & Version**: `TL-06` (`v1.0`) — **Cold Elaboration Distillation & Zero-TCB Tactic Accelerators**
- **Observable Contract**: Out-of-process JSONL-stdio accelerators (`plugins/*.py`) emit `rewritten_proof` proposals behind `SpeculativeGate`; every accepted rewrite replays in the Lean 4 kernel with `0 sorryAx` and identical kernel statement hash (`--disallow-statement-changes`), and warm hits replay distilled kernel `Expr`s via `HeaderPin`.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/src/mcp.rs`, `lean/TurboLean/ElabAudit.lean`, `lean/TurboLean/StatementHash.lean`.
- **Reference Baseline**: Stock Lean 4 elaboration (`simp`/`omega`/`bv_decide`/`aesop`) without external distillation.
- **Candidate Scope**: `plugins/*.py` (proposed bitvec_distill_plugin.py, legacy `T-A1`/`A1`), `lean/TurboLean/ElabAudit.lean` kernel-backed `ConstantInfo` `HeaderPin` (legacy `B2`).
- **Verification Gate**: Live plugin proposal replay through SpeculativeGate, kernel-backed HeaderPin spoofing mutants, `turbo-lean pr-verify --mode untrusted --disallow-statement-changes`, strict-proofs audit of the candidate Lean file.
- **Workloads & Metrics**: `cold` & `warm` check geomean wall-clock (ms) on `BitVec`/algebra benchmark corpus; `0` statement-spoofing escapes.
- **Promotion Criteria**: Reproducible `>= 1.0%` end-to-end check geomean speedup (`CV <= 3.0%`) for Track A plugins, or kernel-backed `ConstantInfo` `HeaderPin` discharging `>= 3` macro-spoofing mutants.
- **Current Champion & Prior Negative Results**: Champion `#716` (`T-B2`, two-sided mutant regression theorems on model `ElabAudit`); the proposed bitvec distillation plugin (`T-A1`) remains open. Prior negative result: `ElabAudit.lean` proofs on model types did not yet bind live `Lean.ConstantInfo`.

### `TL-07`
- **ID & Version**: `TL-07` (`v1.0`) — **Verified CAS Materialization, TLCP v1 Pack Shards & Atomic Publish** *(Certified Vertical Slice 2)*
- **Observable Contract**: Publishing and materializing `.olean`/`.ilean` artifacts via 32 MiB zstd TLCP v1 shards is atomic (no partial files visible on crash), digest-verified on read, and strictly non-interfering between `"local_unaudited"` and `"trusted"` CAS namespaces.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/src/pack/manifest.rs`, `crates/turbo-lean/src/db.rs` namespace rules, `lean/TurboLean/Spec.lean`.
- **Reference Baseline**: Unbundled per-file CAS publication and current `crates/turbo-lean/src/module_builder/publish.rs` + `#760` TLCP v1 pack writer.
- **Candidate Scope**: Pure `MaterializationPolicy` trait extracted from `crates/turbo-lean/src/module_builder/publish.rs`, `crates/turbo-lean/src/pack/`, and Lean refinement proof in `lean/TurboLean/Proofs/`.
- **Verification Gate**: `cargo test --locked --test p5_delta_tlpack_hydrate`, crash/truncation fault-injection suite, `0 sorryAx`, strict-proofs audit of the candidate Lean file.
- **Workloads & Metrics**: `warm` & `incremental` materialization throughput (MiB/s), shard compression ratio, `0` partial-write or cross-namespace contamination events.
- **Promotion Criteria**: Machine-checked non-interference + atomicity proof (Gate `G7`) with `<= 0%` wall-clock regression vs `#760` TLCP v1 baseline.
- **Current Champion & Prior Negative Results**: Champion `#760` (32 MiB TLCP v1 zstd pack shards) + `#751` (isolated `"local_unaudited"` CAS). Prior negative result: writing unaudited local builds into shared CAS broke `pr-verify` trust invariants (closed in `#751`).

---

## Program B — Multi-Agent Development (`TL-08`..`TL-11`)

### `TL-08`
- **ID & Version**: `TL-08` (`v1.0`) — **Shared-RAM CoW Zygote Pool Scaling (`N=8 → N=16..32`)**
- **Observable Contract**: Multiple concurrent agent worktrees share a single warm Lean base image via POSIX `fork()` CoW without cross-worktree file, environment, or cache leakage (`isolation_verified == true`).
- **Frozen Semantic Dependencies**: `crates/turbo-lean/tests/p5_cow_zygote_pool.rs`, `crates/turbo-lean/tests/daemon_lifecycle.rs`, `lean/TurboLean/ZygoteFork.lean`.
- **Reference Baseline**: `N=8` CoW Zygote pool (`353 MiB` total PSS, `91.0%` RAM savings, `14.86 ms` `warm_fresh_edit` p95; [`benchmarks/p5_cow_zygote_pool.json`](../benchmarks/p5_cow_zygote_pool.json)).
- **Candidate Scope**: `crates/turbo-lean/src/zygote/daemon.rs`, `crates/turbo-lean/src/zygote/dispatch.rs`, `crates/turbo-lean/src/zygote/worker.rs`, `crates/turbo-lean/src/zygote/budget.rs`.
- **Verification Gate**: `cargo test --locked --test p5_cow_zygote_pool --test daemon_lifecycle`, `smaps_rollup` PSS/CoW-bound assertions, worktree isolation checks.
- **Workloads & Metrics**: `warm` `warm_all` p50/p95 (ms), `warm_fresh_edit` p50/p95 (ms), `concurrent_pool_stats` (ms), total PSS (MiB), RAM savings (%) at `N=8, 16, 32`.
- **Promotion Criteria**: `N=16` sustains `>= 90%` RAM savings, `warm_fresh_edit` p95 `<= 20 ms`, `isolation_verified == true` (Gate `G4`).
- **Current Champion & Prior Negative Results**: Champion [`benchmarks/p5_cow_zygote_pool.json`](../benchmarks/p5_cow_zygote_pool.json) (`N=4`: `73.4%` saved, `15.09 ms` p95; `N=8`: `91.0%` saved, `14.86 ms` p95). Prior negative result: `concurrent_pool_stats_ms` grew 3.05× from `N=4` (`26.0 ms`) to `N=8` (`79.3 ms`), indicating lock/dispatch contention to fix before `N=16`.

### `TL-09`
- **ID & Version**: `TL-09` (`v1.0`) — **Sandboxed Untrusted Subgoal-Cut Fission (`bwrap`, `#728`)**
- **Observable Contract**: Untrusted external `subgoal_cuts` shards execute inside a `bwrap` filesystem/network/process sandbox (replacing the keyword token gate `reject_cut_shard_effects`), and only shards whose promoted hypotheses discharge the exact outer theorem signature with `0 sorryAx` are accepted.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/src/splitter.rs` implication-chain checker (`#725`), `lean/TurboLean/PolicyGates.lean` (`canSafelyFissionHavePrologue`).
- **Reference Baseline**: Keyword token filter `reject_cut_shard_effects` + kernel implication replay (`#725`, legacy `T-A3`/`A3`).
- **Candidate Scope**: `crates/turbo-lean/src/check.rs`, `crates/turbo-lean/src/zygote/**` (keep `reject_cut_shard_effects` until full `bwrap` sandbox is verified).
- **Verification Gate**: Escape/side-effect negative tests (file write, env read, network, metaprogramming `IO` in cut shard must fail closed), `cargo test --locked --bin turbo-lean`.
- **Workloads & Metrics**: `warm` & `cold` multi-hundred-line tactic theorem check wall-clock (ms) under parallel shard replay; `0` sandbox escapes.
- **Promotion Criteria**: `bwrap` sandbox passes 100% of effect-escape negative tests and delivers `>= 1.5×` wall-clock speedup on multi-`have` tactic proofs with `0` soundness regressions (Gate `G4`).
- **Current Champion & Prior Negative Results**: Champion `#725` (sound implication-chain verification, keyword gate active; [`ROADMAP.md`](../ROADMAP.md)). Prior negative result: lexical keyword blocking alone cannot guarantee isolation against arbitrary metaprograms ([#728](https://github.com/Th0rgal/turbo-lean/issues/728)).

### `TL-10`
- **ID & Version**: `TL-10` (`v1.0`) — **Fast Counterexample & Missing-Hypothesis Synthesis**
- **Observable Contract**: Refutes false `BitVec`/`UInt`/modular-arithmetic/bounded-quantifier conjectures within `budget_ms` using concrete verified witnesses (`0` false refutations on true theorems) and proposes non-vacuous `suggested_hypothesis` repairs (`vacuous_specs == 0`).
- **Frozen Semantic Dependencies**: `lean/TurboLean/FastCheckCore.lean`, `CounterexampleTriageInput` in `lean/TurboLean/Spec.lean`, `turbo-lean audit-spec`.
- **Reference Baseline**: Native diagonal/boundary probe schedule in `crates/turbo-lean/src/fast_check.rs` (`#712`, legacy `T-A2`/`A2`).
- **Candidate Scope**: `crates/turbo-lean/src/fast_check.rs`, `crates/turbo-lean/src/fast_check_synth.rs`, and zero-TCB JSONL plugins in `plugins/`.
- **Verification Gate**: `cargo test --locked --bin turbo-lean fast_check::`, `0` false refutations on true-theorem conformance corpus, `audit-spec` reports `vacuous_specs == 0`.
- **Workloads & Metrics**: `warm` refutation latency p50/p95 (ms), false-conjecture kill rate (%) on `BitVec`/arithmetic suite, false-positive rate (must be `0%`).
- **Promotion Criteria**: `>= 15%` higher false-conjecture kill rate on nonlinear/BitVec suite with p95 `< 5 ms` and `0` false refutations.
- **Current Champion & Prior Negative Results**: Champion `#712` (diagonal/boundary probe seeding `x = y`, `0`, `1`, `2^k - 1`). Prior negative result: pure uniform random sampling missed measure-zero boundary/diagonal counterexamples.

### `TL-11`
- **ID & Version**: `TL-11` (`v1.0`) — **Structural Proof-State Diff & Token-Minimal MCP Context Compaction**
- **Observable Contract**: `agent-step` and MCP diagnostic responses preserve exact goal/hypothesis semantics and error locations while eliminating redundant unchanged context across iterative tactic steps.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/tests/pillar3_mcp_fastcheck_diffs.rs`, `scripts/bench_mcp_eval.py`.
- **Reference Baseline**: Full-context tactic state serialization in `crates/turbo-lean/src/proof_state_diff.rs` and `crates/turbo-lean/src/mcp.rs`.
- **Candidate Scope**: `crates/turbo-lean/src/proof_state_diff.rs`, `crates/turbo-lean/src/mcp.rs`, `crates/turbo-lean/src/check/diagnostics.rs`.
- **Verification Gate**: `cargo test --locked --test pillar3_mcp_fastcheck_diffs`, `python3 scripts/bench_mcp_eval.py --self-test` for offline harness checks (requires corpus commit `ed3131c0317dd788174ac92ce6deacb53370bcac` in Git history).
- **Workloads & Metrics**: `warm` MCP response latency (ms), median output tokens per `agent-step` turn, agent solve-rate parity on `benchmarks/mcp_eval/`.
- **Promotion Criteria**: `>= 30%` median token reduction on multi-step tactic traces with `0` loss in diagnostic fidelity or eval solve rate.
- **Current Champion & Prior Negative Results**: Champion `main` (`pillar3_mcp_fastcheck_diffs` passing). Prior negative result: none recorded yet (`NEXT_MEASURABLE_OPPORTUNITY`).

---

## Program C — Verification & `lean.ci` (`TL-12`..`TL-15`)

### `TL-12`
- **ID & Version**: `TL-12` (`v1.0`) — **PR #761 Blocking Obligations Closure (`B1`, `B2`, `B3`)**
- **Observable Contract**:
  - `B1`: Cached NDJSON warm hits are cryptographically bound to `BLAKE3(exporter_bin_sha256 || export_format || resolved_olean_closure_digests || partition_roots || semantics_flags)` and verified before replay.
  - `B2`: Multi-root `.olean` search mirrors exact Lean package-root resolution and fails closed on any missing or non-UTF-8 entry.
  - `B3`: `VerificationReceipt` binds `exporter_digest`, `export_format`, `resolved_olean_closure_digest`, `ndjson_digest`, and `partition_manifest` inside `compute_receipt_blake3` and `ed25519-v1` signatures, with fail-closed `verify-receipt` checks.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/src/receipt.rs` (`schema_version = 2` backwards compatibility for `v1`/`v2` standard receipts), `docs/TRUSTED_BASE.md`.
- **Reference Baseline**: PR #761 (`559cef1`) in `crates/turbo-lean/src/kernel.rs` and `crates/turbo-lean/src/receipt.rs`.
- **Candidate Scope**: `crates/turbo-lean/src/kernel.rs`, `crates/turbo-lean/src/receipt.rs`, `crates/turbo-lean/tests/pluggable_kernel_cli.rs`, `crates/turbo-lean/tests/receipt_publish_diagnostics.rs`.
- **Verification Gate**: Negative tests for stale/swapped cached NDJSON (`B1`), shadowed/missing/non-UTF-8 roots (`B2`), and tampered receipt fields (`B3`); `cargo test --locked --test pluggable_kernel_cli --test receipt_publish_diagnostics`.
- **Workloads & Metrics**: `warm` 28-mod `ci-verify --kernel both-alien` wall-clock (s), `0` bypasses on all 3 negative-test suites.
- **Promotion Criteria**: All 3 obligations (`B1`, `B2`, `B3`) closed with passing tamper tests and `< 2%` warm overhead vs `50.44 s` (clears **Gate `G1`**).
- **Current Champion & Prior Negative Results**: Historical snapshot `559cef1` recorded 3 `OPEN_CORRECTNESS_OBLIGATION` defects (`B1`–`B3`); warm speedups (`1.68×` / `2.53×`) cannot be promoted until `G1` clears.

### `TL-13`
- **ID & Version**: `TL-13` (`v1.0`) — **Pure Policy Trait Extraction & Structural `PolicyGates`**
- **Observable Contract**: Policy decisions in `dag`, `freshness`, `publish`, and `pr_verify` are isolated behind pure, deterministic, side-effect-free Rust traits, and critical `PolicyGates.lean` checks operate over structural inputs rather than Rust-computed boolean proxies.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/build.rs` (`TURBO_EXPORTS`), `scripts/sync_docs_inventory.py`, `lean/TurboLean/Spec.lean`.
- **Reference Baseline**: Current monolithic `dag.rs` (592 KB), `freshness.rs` (409 KB), `publish.rs` (389 KB), `pr_verify.rs`, and boolean-proxy `PolicyGates.lean`.
- **Candidate Scope**: `crates/turbo-lean/src/module_builder/`, `crates/turbo-lean/src/pr_verify.rs`, `lean/TurboLean/PolicyGates.lean`, `lean/TurboLean/Spec.lean`.
- **Verification Gate**: `python3 scripts/sync_docs_inventory.py --check`, `./scripts/ci_verify.sh`, `cargo test --locked`, `0` behavioral diff on existing CLI/integration suites.
- **Workloads & Metrics**: Zero regression on `cold`/`warm`/`audited` Batteries receipts; count of pure trait boundaries extracted (`>= 4`); count of proxy-boolean gates replaced by structural gates (`>= 2`).
- **Promotion Criteria**: All 4 monolithic subsystems expose pure policy traits with unit-level property tests and `>= 2` structural Lean gates discharged with `0 sorryAx` (clears **Gate `G2`**).
- **Current Champion & Prior Negative Results**: Historical snapshot `559cef1` recorded monolithic coupling and boolean-proxy gates (`OPEN_CORRECTNESS_OBLIGATION`).

### `TL-14`
- **ID & Version**: `TL-14` (`v1.0`) — **Audited Cold Build & `ci-verify` Parallel Replay Overhead**
- **Observable Contract**: `turbo-lean build --audit`, `ci-verify`, and `pr-verify` perform full `Kernel.Environment.replay` + `KernelGate` axiom/hygiene checks and emit valid HMAC stamps and `VerificationReceipt`s with zero relaxation of the trusted base.
- **Frozen Semantic Dependencies**: `lean/TurboLean/ZygoteWorker/KernelAudit.lean`, `lean/TurboLean/Inspector.lean`, `docs/TRUSTED_BASE.md`.
- **Reference Baseline**: `benchmarks/p5_cold_build_vs_lake_audited.json` (`36.84 s` cold Batteries `--audit`, `1,578 MiB` RSS — `+11.71 s` over `25.13 s` fast-local).
- **Candidate Scope**: `crates/turbo-lean/src/module_builder/dag.rs`, `crates/turbo-lean/src/zygote/audit.rs`, `lean/TurboLean/ZygoteWorker/KernelAudit.lean`.
- **Verification Gate**: `python3 scripts/test_kernel_gate_audit.py`, `python3 scripts/bench_cold_build_vs_lake.py --check --out benchmarks/p5_cold_build_vs_lake_audited.json`, negative-control axiom/sorry fixtures (`#759`) must still fail closed.
- **Workloads & Metrics**: `audited` / `cold` Batteries 189-mod wall-clock (s), peak RSS (MiB); `audited` / `incremental` foundational-touch wall-clock (s).
- **Promotion Criteria**: Reduce `--audit` cold build overhead by `>= 30%` (`<= 33.3 s` on Batteries `-j4`) and peak RSS `<= 1,200 MiB` with `0` audit escapes (Gate `G5`).
- **Current Champion & Prior Negative Results**: Champion `456d55e` (`36.84 s` cold `--audit`, `5.73 s` incremental `--audit` / `1.77×` faster than `lake_default`; [`benchmarks/p5_cold_build_vs_lake_audited.json`](../benchmarks/p5_cold_build_vs_lake_audited.json)).

### `TL-15`
- **ID & Version**: `TL-15` (`v1.0`) — **Delta `tlpack` CI Sync & Transitive `@[csimp]` Attestation**
- **Observable Contract**: Remote CI cache sync transfers only affected-cone delta `tlpack` shards bound to a verified base attestation, rejects unaudited local blobs on push, and binds transitive compiled-import `@[csimp]` attestations into CAS keys and `VerificationReceipt`s.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/tests/cas_lean_ci_sync.rs`, `crates/turbo-lean/tests/p5_g1_csimp_posture.rs`, `crates/turbo-lean/tests/p5_delta_tlpack_hydrate.rs`.
- **Reference Baseline**: `benchmarks/p5_delta_tlpack.json` (`96.97%` byte reduction, `122.34 ms` trace hydration) and Stage A `@[csimp]` posture (`p5_g1_csimp_posture`).
- **Candidate Scope**: `crates/turbo-lean/src/cache_sync.rs`, `crates/turbo-lean/src/pack/http_sync.rs`, `crates/turbo-lean/src/receipt.rs`, `lean/TurboLean/ZygoteWorker/KernelAudit.lean`.
- **Verification Gate**: `cargo test --locked --test cas_lean_ci_sync --test p5_g1_csimp_posture --test p5_delta_tlpack_hydrate`, transitive `@[csimp]` tamper negative test.
- **Workloads & Metrics**: `incremental` delta `tlpack` export/import latency (ms), transfer byte reduction (%), `lake --no-build` hydration latency (ms).
- **Promotion Criteria**: Transitive `@[csimp]` bound into CAS keys & `VerificationReceipt` with `100%` tamper rejection and `>= 95%` delta byte reduction on real multi-module repos (Gate `G5`).
- **Current Champion & Prior Negative Results**: Champion [`benchmarks/p5_delta_tlpack.json`](../benchmarks/p5_delta_tlpack.json) (`21.6 KB` vs `713.8 KB` / `-96.97%`, `122.34 ms` hydrate).

---

## Program D — Alternative Kernel (`TL-16`..`TL-20`)

### `TL-16`
- **ID & Version**: `TL-16` (`v1.0`) — **Proved Kernel Primitive — WHNF / Definitional Equality & Universe Reduction** *(Certified Vertical Slice 3a)*
- **Observable Contract**: Pure, executable WHNF/defeq/universe-level reduction primitives agree with upstream `leanprover/con-leche` semantics and preserve ZFC model soundness without shadow namespaces.
- **Frozen Semantic Dependencies**: `verification/con-leche-bridge/` pinned upstream `leanprover/con-leche`, `scripts/check_con_leche_bridge_sync.py`, `lean/TurboLean/Proofs/AxiomAudit.lean`.
- **Reference Baseline**: `lean/TurboLean/ConLeche.lean` self-contained model + `31` audited bridge theorems in `verification/con-leche-bridge/`.
- **Candidate Scope**: `verification/con-leche-bridge/ConLecheBridge/`, `lean/TurboLean/Proofs/KernelElabProofs.lean` (also covers legacy `T-B1` proof-body compression).
- **Verification Gate**: `python3 scripts/check_con_leche_bridge_sync.py`, `./scripts/ci_verify.sh`, `0 sorryAx`, `0` nonstandard axioms, `0` shadow namespaces.
- **Workloads & Metrics**: Audited theorem count (`bridgedTheorems.Nodup`), `kernel_only` reduction throughput on `Init` & `TurboLean` expressions, net proof LOC delta.
- **Promotion Criteria**: Discharges WHNF/defeq/universe soundness lemmas against pinned upstream `con-leche` with `0 sorryAx` and `>= 1` mutant-kill regression (Gate `G7`).
- **Current Champion & Prior Negative Results**: Champion `#714` (`T-B3`, `31` audited bridge theorems). Prior negative result: `T-B1` proof-body algebraic compression in `KernelElabProofs.lean` remains open.

### `TL-17`
- **ID & Version**: `TL-17` (`v1.0`) — **Proved Kernel Primitive — Sparse `.olean` Binary Decoder & Constant-Closure Validator** *(Certified Vertical Slice 3b)*
- **Observable Contract**: Zero-copy sparse `.olean` binary decoding (`frontierExpr`/`sparseEntry`) and deferred constant-closure filling (`readOleans_filled`) reject truncated/corrupted/dangling `.olean` shards fail-closed and preserve exact declaration graphs.
- **Frozen Semantic Dependencies**: `verification/con-leche-bridge/`, `scripts/check_con_leche_bridge_sync.py`, `benchmarks/h3_con_leche_native_receipt.json` mutant suite.
- **Reference Baseline**: Existing `con-leche` sparse `.olean` decoder and `31` bridge theorems (`#714`).
- **Candidate Scope**: `verification/con-leche-bridge/ConLecheBridge/`, `lean/TurboLean/ConLeche.lean`, `.olean` shard validation harness.
- **Verification Gate**: `python3 scripts/check_con_leche_bridge_sync.py`, `truncated_olean` + `false_theorem_skip_kernel` + 24-seed byte-flip mutant parity (`100%` agreement).
- **Workloads & Metrics**: `kernel_only` `.olean` decode throughput (MiB/s), mutant kill rate (`100%`), `0 sorryAx`.
- **Promotion Criteria**: Discharges `olean_mmap_bridge_sound` over real `.olean` binary layout constraints with `100%` mutant kill rate (Gate `G7`).
- **Current Champion & Prior Negative Results**: Champion `benchmarks/h3_con_leche_native_receipt.json` (`6/6` mutants killed, `24/24` byte-flip verdict parity).

### `TL-18`
- **ID & Version**: `TL-18` (`v1.0`) — **Direct `.olean` Ingestion for `tani/alien` (Eliminate Cold Export Tax)**
- **Observable Contract**: `tani/alien` verifies Lean 4 `.olean` closures directly (or via an incremental per-module binary bridge) with `100%` declaration agreement against `standard` kernel replay and `0` reliance on whole-closure `lean4export` NDJSON serialization.
- **Frozen Semantic Dependencies**: `scripts/check_alien_pin_sync.py`, `crates/turbo-lean/src/kernel.rs` SHA-256 allowlist & fail-closed standalone ban on CI paths.
- **Reference Baseline**: `benchmarks/alien_corpus_receipt.json` (`10.22 s` kernel-only vs `32.72 s` `leanexport`+check on 28-mod `TurboLean`) and `benchmarks/phase1_cached_leanexport.json` (`90.30 s` cold streaming vs `84.83 s` before = `+6.44%` slower; `39.22 s` cold `Spec.lean` vs `30.42 s` = `+28.94%` slower).
- **Candidate Scope**: `crates/turbo-lean/src/kernel.rs`, upstream/pinned `tani/alien` `.olean` reader integration, `benchmarks/alien_corpus_receipt.json`.
- **Verification Gate**: `4/4` security checks (`standalone` rejected, SHA-256 mismatch rejected, `both-alien` verified, `mutate.py` rejected), `0` disagreements on `TurboLean` 29-mod and `Init` 668-mod, Gate `G1` (`B1`–`B3`) satisfied.
- **Workloads & Metrics**: `cold` end-to-end wall-clock (s), `warm` wall-clock (s), `kernel_only` wall-clock (s), peak RSS (MiB) on 28/29-mod `TurboLean` and 668-mod `Init`.
- **Promotion Criteria**: Eliminates the cold `+6.44%` / `+28.94%` regression: `cold` `alien` end-to-end `<= 1.00×` `ci-verify --kernel standard` (`<= 18.0 s` on 28-mod `TurboLean`) with `100%` agreement (Gate `G6`).
- **Current Champion & Prior Negative Results**: Champion `559cef1` (`1.68×` warm CI / `2.53×` warm `Spec.lean`, `1.76×`–`5.77×` kernel-only). **Prior negative result**: PR #761 cold streaming was `+6.44%` slower on `ci-verify` and `+28.94%` slower on `Spec.lean` because `lean4export` full-closure NDJSON export dominates cold wall time.

### `TL-19`
- **ID & Version**: `TL-19` (`v1.0`) — **Live `con-leche` Runtime Integration & Toolchain Matrix**
- **Observable Contract**: `--kernel con-leche`, `--kernel both`, and `--kernel auto` execute pinned upstream `con-leche --olean --verified --jobs=<n>` directly over real `.olean` shards for compatible toolchains, fail closed on incompatible toolchains or digest mismatches, and bind `con_leche_rev` + `con_leche_bin_digest` into `VerificationReceipt`.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/src/kernel.rs` (`probe_con_leche_support_for_selection`), `scripts/test_kernel_gate_audit.py`, `verification/con-leche-bridge/`.
- **Reference Baseline**: `benchmarks/h3_con_leche_native_receipt.json` (stock `con-leche` `60.37 s` on 160 `Proofs/**` modules / `253,774` decls; `leanchecker` timed out at `1800 s` on 117 modules).
- **Candidate Scope**: `crates/turbo-lean/src/kernel.rs`, `crates/turbo-lean/tests/pluggable_kernel_cli.rs`, toolchain compatibility registry.
- **Verification Gate**: `python3 scripts/test_kernel_gate_audit.py`, `python3 scripts/check_con_leche_bridge_sync.py`, TOCTOU binary-swap negative test, exit-code `1`/`2`/`3` handling tests.
- **Workloads & Metrics**: `kernel_only` & `cold` `ci-verify --kernel con-leche` / `--kernel both` wall-clock (s), peak RSS (GiB), agreement rate (`100%`).
- **Promotion Criteria**: End-to-end `ci-verify --kernel both` green on `TurboLean` and `Batteries` (`v4.35.0`/`v4.36.0`) with `0` disagreements and `< 2.5 GiB` peak RSS (Gate `G6`).
- **Current Champion & Prior Negative Results**: Champion `benchmarks/h3_con_leche_native_receipt.json` (stock `con-leche` `100%` parity, `0` mismatches). **Prior negative result**: partial `LeanNative` compilation (`con-leche-native`, 2.76% native symbols) regressed to `0.93×` (`64.78 s` vs `60.37 s`) because hot kernel loops remained stock-linked.

### `TL-20`
- **ID & Version**: `TL-20` (`v1.0`) — **Differential Kernel Fuzzing & Dual-Auditor Lockstep Overhead**
- **Observable Contract**: Automated differential fuzzing (byte-flip, truncated `.olean`, `debug.skipKernelTC`, NDJSON mutation) verifies verdict equivalence across `standard`, `con-leche`, and `alien`, while dual-auditor lockstep (`--kernel both` / `--kernel both-alien`) overlaps standard replay and second-kernel checking to cut wall-clock latency.
- **Frozen Semantic Dependencies**: `crates/turbo-lean/src/kernel.rs`, `benchmarks/alien_corpus_receipt.json`, `benchmarks/h3_con_leche_native_receipt.json`.
- **Reference Baseline**: Sequential lockstep `ci-verify --kernel both-alien` (`53.40 s` cold on 28-mod `TurboLean`, `50.44 s` warm cached; `3,159 MiB` RSS).
- **Candidate Scope**: `crates/turbo-lean/src/kernel.rs`, `scripts/test_kernel_gate_audit.py`, differential fuzzing harness in `scripts/`.
- **Verification Gate**: `100%` kill rate on all known unsound/corrupted proof mutants (`mutate.py`, `false_theorem_skip_kernel`, `truncated_olean`), `0` silent downgrades, `verify-receipt` passes.
- **Workloads & Metrics**: `cold` & `warm` `audited` lockstep `both-alien`/`both` wall-clock (s), peak RSS (MiB), differential fuzz seeds tested (`>= 100`).
- **Promotion Criteria**: Lockstep `both-alien` / `both` wall-clock `<= 1.15× max(standard, second_kernel)` via concurrent execution, plus `>= 100`-seed differential fuzz receipt with `0` uninvestigated disagreements.
- **Current Champion & Prior Negative Results**: Champion `benchmarks/alien_corpus_receipt.json` (`100%` agreement, `4/4` security checks) + `benchmarks/h3_con_leche_native_receipt.json` (`24/24` byte-flip parity, `6/6` mutants killed).

---

## Contributor & Autoresearch Workflow

1. **Pick one challenge (`TL-01`..`TL-20`)**: Verify it does not conflict with active globs in root [`ROADMAP.md`](../ROADMAP.md) and check whether Gate `G1` (`TL-12`) or `G2` (`TL-13`) is a prerequisite for your target subsystem.
2. **Respect frozen semantic dependencies**: Never weaken a theorem, bypass a fail-closed check, or mix `cold` / `warm` / `incremental` / `audited` / `kernel_only` metrics in a receipt.
3. **Collect the evidence required by the challenge’s Verification Gate**. The following commands cover individual checks only.
   - **Docs / JSON / Inventory**:
     ```bash
     python3 scripts/sync_docs_inventory.py --check
     python3 -m json.tool benchmarks/scoreboard.json > /dev/null
     ```
   - **Focused counterexample check (`TL-10`)**:
     ```bash
     python3 scripts/challenge_gate.py run TL-10
     ```
   - **Core Verification & Formal Proofs (`TL-01`..`TL-20`)**:
     ```bash
     python3 scripts/ci_impact_plan.py --self-test
     ./scripts/ci_verify.sh
     ```
4. **Commit honest receipts (including negative results)**: If a candidate regresses or fails to beat the current champion, record the measurement honestly under `NEGATIVE_RESULT` in [`benchmarks/scoreboard.json`](../benchmarks/scoreboard.json) and in the challenge's *Prior Negative Results* line so subsequent runs do not repeat it.

## Contributor Experiments (migrated from #703)

[#703](https://github.com/lfglabs-dev/turbo-lean/issues/703) collected five
contributor experiments. This section replaces its checklist. It was reconciled
against [#416](https://github.com/lfglabs-dev/turbo-lean/issues/416) and the
contributor PRs #686, #691 and #700 (merged) and #688 (closed without merge).
None of these is an accepted optimization. Each result is scoped to its pinned
revision, input and machine.

### Completed measurements

- **Agent VM cache baseline**: done. Harness fix
  [Th0rgal/lean-sys#36](https://github.com/Th0rgal/lean-sys/pull/36) merged as
  `81ae59ff`. It measured the parent `36e6b875`, whose main CI published a
  23-module CAS pack. Setup: one fresh `lean.ci` VM (4 vCPU, 16 GiB, x86_64),
  Lean 4.36.0, verifier `c27459cc` and cache client `8b9ba300` built on the
  guest, `TURBO_LEAN_JOBS=2`. Result: `3/3` cold/restored pairs exit `0`.
  Every pull is an exact ancestor-0 CAS hit: 23 of 27 modules, 14.7 MB pack,
  0.70–1.16 s. A restored build compiles 4 modules; a cold build compiles 27.
  Time to first successful check went from 58.9 s to 21.2 s in pair 1, and
  from 37.5 s and 30.4 s to about 21.3–21.5 s in pairs 2 and 3. The pairs share
  the OS page cache, so the cold times fall across pairs and the wall-time
  ratio is not a cold-cache number. The module counts are stable. The earlier
  attempt at `661b5c70` was blocked by the harness and measured `0/3` pairs.
- **Step 2B tactic-certificate cache**: measured and closed as DO-NOT-SHIP in
  [#754](https://github.com/lfglabs-dev/turbo-lean/pull/754)
  ([`roadmap/STEP2B_TACTIC_CERT_CACHE.md`](./STEP2B_TACTIC_CERT_CACHE.md)).
  On `Batteries/Data/Fin/Lemmas.lean` (v4.36.0, 102 shards), an exact `simp?`
  oracle was +5.0% slower in wall-clock time (4,491 ms vs 4,279 ms) despite
  −2.23% heartbeats. Only the synthetic `HeavySimp.lean` cone improved
  (−13.7%). This is a recorded negative result. It does not test the prefix
  snapshots below.

### Open experiments

Claim one item at a time. Comment on the linked challenge's tracking issue, or
open a draft PR, with the corpus, the expected artifact and the oracle command.
Link a branch or result before another contributor takes the same item. Claims
follow the 7-day expiry in root [`ROADMAP.md`](../ROADMAP.md). Negative results
and reproducible blockers count as results.

| Experiment | Challenge | Status (`032c2ec3`) | Required evidence |
| --- | --- | --- | --- |
| **Elaboration baseline** | `TL-06`, `TL-08` | Open, unclaimed. No pinned run exists. | Pin Lean 4.36 and 4.37, revisions, inputs and machine. Compare stock batch, warm Zygote, one candidate race and concurrent agent races during a background build, at race widths 1, 2 and 4. Cover cold Mathlib import, 100 alternative proof attempts and a single-declaration edit. Report time to first kernel-accepted proof, proofs per minute, interactive p50/p95, CPU time, memory and setup time. Report shared-prefix savings separately from extra CPU use. |
| **Reusable tactic prefix snapshots** | `TL-06` | Open, unclaimed. Step 2B measured certificate replay, not prefix snapshots. | Branch two candidates from one elaborated prefix. Replay the winner in pinned stock Lean. Edit a relevant import and show invalidation. Include a shared-metavariable fixture and a postponed-constraint fixture, both of which must be rejected. Compare against the current warm path. |
| **A2 counterexample repair** | `TL-10` | Open. At `59afe256` both `0x80` and `0xff` refuted the 8-bit sign-mask conjecture, and the proposed repair assumed the conclusion. | Use a different fixture where `0x80` is the only refuter. Check the true control. Show a non-vacuous hypothesis repair, motivated independently of the conclusion, with the unchanged verifier. |
| **A3 proof fission** | `TL-09` | Open. A scratch Lean 4.36 run on a typed `Nat.mod_add_mod_lt` adaptation verified three subshards and abstained on the intro-first control. Manual shard replay took 0.72 s against 0.29 s for the whole proof. No performance claim. | Use a longer pinned real proof and a pinned executable. Emit the shard artifacts, reconstruct the unchanged theorem, check with stock Lean, audit for new axioms, and time split plus replay against the original over matched repeated runs. Include a shared-state or too-small fixture where the planner must abstain. |

Maintainers own checker policy, final acceptance and merge order. Keep batch
elaboration available and checker choice independent of compilation. Preserve
fail-closed verification.

### Legacy Track Reconciliation
- **Legacy Track A (`A1`–`A3`)**: Mapped to `TL-06` (`A1`/`T-A1`), `TL-10` (`A2`/`T-A2`), and `TL-09` (`A3`/`T-A3`/`#728`).
- **Legacy Track B (`B1`–`B2`)**: Mapped to `TL-16`/`TL-17`/`TL-19` (`B1`/`T-B3`), `TL-06` (`B2`/`T-B2`), and `TL-16` (`T-B1`).
- **Legacy Native Compiler Tracks (`A4`, `A5`, `B3`–`B5`)**: Moved permanently to [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native).
