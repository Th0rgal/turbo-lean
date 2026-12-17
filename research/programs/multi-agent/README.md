# Program C — Multi-Agent Verification

**Mission**: Make `turbo-lean` the best verification infrastructure for large-scale autonomous mathematical research (particularly Maxwell), maximizing useful kernel-verified mathematical progress per unit of time and compute.

---

## 1. Scope & Research Agenda

Program C optimizes sustainable verified throughput (`checks/min`, verified theorems per CPU-hour and dollar), tail latency (`p50`/`p95`/`p99`), memory per concurrent agent (PSS / private dirty delta), isolation, and fast failure across `1..32+` agents concurrently exploring related declarations, tactic branches, worktrees, and speculative edits:
- **Zero-Copy Shared Environments (`pool.*` & CoW Zygotes)**: Instantaneous `pool.attach` over 15,000-module Mathlib closures, CoW-forked `Command.State` prefix trees, shared read-only `.olean` memory mappings.
- **Fine-Grained Invalidation & Speculative Verification**: Sub-file declaration cuts, fast counterexample / syntax / type-error rejection before full cone replay, deduplicating overlapping import cones across concurrent agent requests.
- **Contention-Aware Scheduling & Batching**: Cost-aware worker admission, `LEAN_NUM_THREADS` dynamic sizing under high `N`, grouping checks that share identical prefix states onto warm forks.
- **Strict Cross-Agent Isolation**: Zero state bleed, zero orphan processes, deterministic cgroup/memory ceilings, and strict epistemic separation between speculative tactic races and kernel-certified acceptance.

---

## 2. Current Frontier & Dominant Bottlenecks (`14edbd36`)

- **Integrated Wins (`EXP-005`)**: Cone-scoped `check --decl` cut single-agent `ValuativeIntegrality` RSS **83×** (`28 GiB` -> **`337 MiB`**); `N=32` `turbo_eval` on `riemann-hypothesis` completed **`384/384` checks in `12.2–12.6 GiB` system RAM** (`0` OOM, `2.7 GiB` below `stock_lake`), and `N=16` throughput rose **2.25×** to **`17.8–18.0 checks/min`** (`p95`: `101.8–104.5 s`).
- **`C1` — `pool.attach` Double-Snapshot `LOCK_SH`/`LOCK_EX` Self-Contention & Sequential Audit (`crates/turbo-lean/src/zygote/dispatch.rs:4500,5264`)**:
  `attach_worktree_internal` materializes `base_closure` (`9.1 GiB`, holding `LOCK_SH` on `closure-snapshots/blobs`) and then `run_cow_pool_zygote_audit` materializes a second `ClosureSnapshot` (forced into a **23-minute `9.1 GiB` byte copy** because `LOCK_SH` blocks `LOCK_EX` hardlinking!) followed by **1,878 single-threaded `chunks(8)` audits** (`~75 min`, `412 GB` read I/O). In addition, `scan_worktree_modules_and_sources` includes non-importable `pkg.exes` roots (`scripts.Cache`, `runLinter`) and `resolve_worktree_src_roots` refuses `srcDir = ".."`.
- **`C2` — Multi-Agent Throughput & Tail-Latency Gap**:
  Without live CoW `pool.attach`/`pool.check` on Mathlib-scale repos, `turbo_eval` pays repeated per-check startup/import overhead (`N=16` `p95 ~103 s` on `riemann-hypothesis`; on `batteries` `N=16`, `57.1–80.3 checks/min` vs `lake_cache` `196.0 checks/min`).

---

## 3. Epoch 1 Bounded Objective (`EXP-C01`)

1. **Eliminate the `pool.attach` Bottleneck & Unblock Real-Repo Attachment (`exp/multi-agent/fast-pool-attach`)**:
   - Reuse the already-materialized `base_closure` (or cone-scoped imported closure) instead of double-materializing under `LOCK_SH`, and delegate auditing to the parallel two-phase `replay_and_audit_modules_with_zygote_snapshot` pipeline (`zygote/audit.rs`).
   - Exclude non-importable `pkg.exes` root `.olean`s from `base_module_set`, support `srcDir = ".."` in worktree source-root resolution, and classify any remaining upstream library meta-code blockers from the 15,020-module inventory without weakening theorem soundness.
2. **Design Epoch 2 Shared-Prefix Scheduling Architecture**: Analyze the `1..32` scaling curve from `EXP-005` and `program_b_multi_agent_scaling.json` to design the highest-leverage next-generation multi-agent architecture (hierarchical CoW `Command.State` prefix forks + shared-prefix request batching + adaptive thread budgeting).

### Context Recovery
On session start or resumption, read: (1) your mission board, (2) [`../../CHARTER.md`](../../CHARTER.md), [`../../FRONTIER.md`](../../FRONTIER.md), and [`../../EXPERIMENTS.md`](../../EXPERIMENTS.md), and (3) your active `exp/multi-agent/*` branch state.
