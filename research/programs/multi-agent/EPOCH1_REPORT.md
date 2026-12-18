# Program C — Epoch 1 Report (`EXP-C01`)

**Prototype**: `exp/multi-agent/epoch1-fast-pool-attach` @ `c79c4298` (base `main` `14edbd36` + `research/`).
**Status**: experimental only; not eligible for production claims.

## 1. What the prototype changes

| Change | File | Purpose |
| --- | --- | --- |
| `replay_and_audit_on_bound_snapshot` | `zygote/audit.rs` | Two-phase gate factored out of `replay_and_audit_modules_with_zygote_snapshot` and run against an already bound snapshot. Phase 1: parallel closure-slice kernel replay. Phase 2: parallel `--audit-modules --skip-child-replay`. An optional per-request policy hook replaces the ambient env. |
| Bound-base audit | `zygote/dispatch.rs` | `pool.attach` gates the `base_closure` that the master imports instead of materializing a second snapshot. This also closes a window on `main` where the audited (second) snapshot could differ from the loaded (first) one. |
| Per-cone verdict memo | `zygote/dispatch.rs` | Cone digest = the module's artifact digest, recursively hashed with the digests of every module it imports. Key = (cone digest, policy digest, toolchain policy, pinned-FFI allowances). Delta overlays and fallback closures re-gate only new cones. |
| `ExeScope` pruning | `zygote/dispatch.rs` | Modules reachable only from `lean_exe` roots that no `lean_lib` root or glob selects (e.g. `runLinter`, `scripts.Cache`) are excluded from the base. |
| Root-package `srcDir` | `zygote/dispatch.rs` | Worktree source roots resolve the workspace as the root package. A refused root-target `srcDir = ".."` is recorded on that target instead of failing attach. |

Tests:
- Locally, 8/8 focused unit tests pass: exe pruning, lib-glob scope, a cone digest that binds the bytes of every transitive import (a stale `.olean` whose own bytes are unchanged still gets a new digest), and fanout.
- On the VM, 6/6 unit tests and 15/15 `tests/p5_cow_zygote_pool.rs` tests pass. These include `regression_f2`: a forged `skipKernelTC` `.olean` is still rejected by `pool.attach` and `pool.check`. They also cover CoW fork isolation, policy, `srcDir` and eviction.

## 2. Stage-1 measurement: `riemann-hypothesis` `pool.attach`

Environment:
- Lean `v4.37.0`, a 15,020-module closure over Mathlib + TauCeti.
- lean.ci `xlarge` VM: 16 vCPU / 64 GiB, ext4, 148 GB disk.
- After `lake exe cache get`, `lake build` was fully cached: 5 s, 31,853 jobs.

Provenance:
- The worker transcript is the source. The VM was reclaimed by the provider at 18:18Z, 3 h before its TTL, so `results.json` and `logs.tar.gz` were never harvested.
- No N≥3 repeats, so this is Stage 1 only.

| Attempt | Settings | Outcome |
| --- | --- | --- |
| 1 | Default budget | 3 replay workers with summed RSS of 46 GB inside a cgroup whose `memory.high` is well below `MemTotal`. Workers spent 95% of time in the kernel (`folio_wait_bit_common`) with user time frozen. Cumulative `read_bytes` was **414 GB**, matching the `#836` "412 GB" signature. Stopped manually. |
| 2 | 3 workers, per-worker share 10.9 GB | The snapshot phase was finished by **40 s** (99% of the final 12.46 GB home). Then **1,911.6 s** of replay ended with `INTERNAL PANIC: out of memory` on slice `TauCeti.Analysis.Contour.Cycle.Winding` under the 21,844 MiB `RLIMIT_DATA` cap. Peak summed RSS 36.3 GB, `read_bytes` 16.4 GB (**25× less** than attempt 1), `rchar` 79.6 GB. **0 authority rows recorded**, so nothing can resume. |
| 3 | `TURBO_LEAN_MAX_MEMORY_MB=40960`, 2 jobs | After a **~37 s** base snapshot, attach asked for a *second* 11,876 MiB audit snapshot and the disk preflight refused it. That confirms the fallback path ran. On relaunch, heavy slices (`…Brauer…` 9 GB, `Measure.TotalVariation…` 14 GB) were running when the Director's stop rule fired and the VM was reclaimed. |

## 3. Confirmed and falsified findings

**Confirmed: the C1 snapshot cost is gone from the attach critical path.**
- `main` (`#836`): a 23-minute 9.1 GiB byte copy.
- Prototype: ≤ 40 s for the snapshot phase.
- The 412 GB read I/O signature reproduced only under cgroup memory thrash (attempt 1). It fell 25× once the budget fit the cgroup (attempt 2).

**Falsified: `H-C1` as stated (cold attach in under 3 min).**
- Cold attach on this closure is dominated by a full independent kernel replay of Mathlib + TauCeti: about 23.7k CPU-s per the `EXP-005` inventory.
- Single replay slices need 9–17 GB RSS.
- No scheduling change inside attach gets this under 3 min on 16 vCPU / 64 GiB. The irreducible lever is *not re-replaying already-verified content* (§4.1).

**Partial: reusing `base_closure`.**
- It works for full closures.
- Lean 4.37 module-system closures snapshot export-only entries, which cannot feed kernel replay. The prototype's `export_only` guard therefore falls back to a second snapshot.
- Fix (Epoch 2): materialize the CoW base as one full closure that serves both import and audit.

**New production defects found (both `main` and the prototype):**
- **D1 — replay budget ignores cgroup limits.** The replay/audit worker budget is sized from host memory instead of cgroup v2 `memory.high` / `memory.max`. Under a cgroup this means page-cache thrash (attempt 1).
- **D2 — the CoW audit records no authority.** Its recorder is a no-op, so an OOM after 32 minutes, or a daemon restart, re-replays everything. It should use `snapshot_authority_recorder` (#795 parity).
- **D3 — replay slices are not memory-aware.** Slice sizing ignores per-slice import footprint, so a single TauCeti slice exceeds a 21.8 GB cap that the operator chose.
- **D4 — the disk preflight overcounts.** It demands the full closure bytes for the second snapshot even when blobs already exist.
- **D5 (from `EXP-005`) — dependency trust differs from `build`/`check`.** `pool.attach` lacks the `#491`/`#795` git-pinned manifest dependency trust that `build` and `check` use. Legacy replay ends in 483 dependency-only `KernelGate` rejections (0 in root modules).

**C2: the multi-agent throughput and tail-latency gap.** Mechanisms verified in code:
- **C2-a — MCP checks always run in a subprocess.** For `/mcp`, the daemon always installs an inbound policy, possibly empty (`server.rs:1069-1071`). So `has_inbound_mcp_policy()` is always true and every `turbo_check_decl` runs as an `agent-step` subprocess (`mcp.rs:1828`, `2083-2087`). Every per-process cache (worker pool, digest memo) starts cold on every check.
- **C2-b — concurrent materializations always copy.** New snapshots hardlink blobs only under a non-blocking `LOCK_EX`, and every live snapshot holds `LOCK_SH` (`closure.rs:2121-2134`). Under concurrency, materialization therefore always byte-copies. This is C1's mechanism on the per-check path.
- **C2-c — each check hashes its closure 2–3 times.** It also runs 3–5 Lean processes, each importing the closure (identity probe, decl-identity reader, outline, main request), and walks the whole closure in several per-call pre-checks. This is consistent with the `batteries` profile: CPU 1.2–1.4× Lake, wall time 2.5–3.5×.
- **C2-d — warm workers rarely match.** Pool keys use the exact imports plus closure label, with ≤ 4 cached masters. 16 distinct modules therefore thrash the pool. No global Lean-process or thread admission control exists.
- **C2-e — `turbo_shared` lock failures.** A failed store open closes the connection with no response, and the client then SIGTERMs the shared daemon. This is consistent with the stagger result: a 150 ms stagger gave 0 lock failures and 14/16 OK.

## 4. Ranked Epoch 2 architectures

1. **Verify once per content, reuse everywhere** (persistent cone authority). Expected gain: cold attach from ~23.7k CPU-s to seconds when dependencies are pinned or already audited.
   - Persist the per-cone verdict (cone digest × policy) as HMAC-bound authority in `TurboStore`.
   - Consult it, plus the existing replay/audit rows from `build --audit` / `ci-verify` and pinned-manifest dependency trust (D5), before replaying.
   - Record as slices pass (D2).
   - This is the only lever that makes Mathlib-scale attach sub-minute, and it fixes the 483 rejections.
2. **One daemon-resident hierarchical CoW prefix tree.**
   - Run MCP checks in-process under a scoped policy instead of a subprocess (C2-a).
   - Key forks by an import-prefix lattice: Mathlib-level master → project prefix → file.
   - Keep snapshot labels and digests daemon-resident.
   - Targets `H-C2`: ≥ 2× throughput at N=16 and ≥ 40% lower p95.
3. **Snapshot amortization.**
   - One full base snapshot serving both import and audit (fixes the export-only fallback).
   - A cross-process, stat-fenced digest cache.
   - A link strategy that does not degrade to copy under shared leases (C2-b, D4).
4. **Admission control and adaptive budgets.**
   - Size budgets from cgroup limits (D1).
   - A daemon-global Lean-process semaphore with `LEAN_NUM_THREADS` sizing.
   - Memory-aware replay slicing (D3).
   - Never let the store-open race kill the shared daemon (C2-e).
5. **Cone deduplication and speculative fast-fail.**
   - Singleflight concurrent requests on (prefix, decl).
   - Return elaboration errors before kernel replay, labelled *speculative*, never `trusted`.
   - Mainly an agent-UX latency win; less throughput leverage than items 1–4.
