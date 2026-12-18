# `EXP-C05` — Full-closure authority bundle and 32-agent ladder (pre-VM prototype)

**Branch**: `exp/multi-agent/epoch5-full-authority-bundle-and-32agent-ladder`, rebased on `origin/main` `07adea60` (PR `#894`: TauCeti `downloadCacheService` ownership, the `Mathlib.Init` D9 clearance, and `current_policy_identity()`). It carries the EXP-C04 commits and `exp_c04_stage1_receipt.json`.
**Status**: awaiting the pre-VM delta review. No VM spend yet (cap `$1.20`).

## 1. Changes

| Item | Commit | Change |
| --- | --- | --- |
| D04-03 (HIGH) | `4e9029b` | The per-module validator accepts identical copies of Lean-realized auxiliary constants (`*.congr_simp`, `*.eq_1`, …) declared outside the module's import closure C(m). Details below. `ZYGOTE_REPLAY_VERSION` 5 → 6. |
| D04-04 (MEDIUM) | `0e37851` | `file_digest_index` row MACs bind `FILE_DIGEST_INDEX_SCHEMA_VERSION` (2) and `OLEAN_IMPORT_PARSER_VERSION` (1) instead of `TURBO_LEAN_BUILD_EPOCH`. Old epoch-bound tables are dropped (rows miss, then get rewritten). Rows survive Rust-only rebuilds. |
| `Winding` RLIMIT | `a8544e0` | Root cause below. No cgroup-derived `RLIMIT_DATA` on replay/audit/spine children unless the operator sets `--max-memory-mb`; one rule for all three (`ReplayWorkerBudget::child_rlimit_mb`). |
| D04-05 (MEDIUM) | `3a4f31a` | Attach freshness is classified by the Lake `.trace`, reusing `verify_module_lake_sidecars_inner_opts_ext`. A cache-restored `.olean` whose trace matches the current source is base (policy-audited in the gate), not delta; without a usable trace the mtime rule still applies. The narrow `.olean`-only delta path now imports the audited snapshot. |
| C04-07, C04-11, C04-13 | `9bb8b58` | Details below. |
| Test flake | `8f15878` | A test intentionally poisons the global `ZYGOTE_MASTERS` lock; sibling tests read that map with `.lock().unwrap()` and flaked. Tests now recover like production code. |

**D04-03 acceptance rules:**
- **Check 4 (references):** keeps its O(1) fast path. Only the residual unresolved names trigger a bounded scan of C(m)'s base `ModuleData`. A reference is accepted only if a module in C(m) declares an `eqConstantInfo` copy of `base.find? r`, or a duplicate theorem whose own proof is kernel-checked through `dupProofChecks`.
- **Check 5 (collisions):** identical copies are admitted; duplicate theorems are admitted only with a kernel-checked proof. Any other redeclaration is a spine refusal (classic fallback) and a classic hard error.

**Why `Winding` hit its cap.** Without an operator budget, the per-child cap fell back to the cgroup budget itself (17,327 MiB) with no headroom. `RLIMIT_DATA` counts writable private *virtual* memory (malloc arenas, stacks, the imported environment heap), so a process at 13.5 GiB RSS hit it. Removing the cap is safe because the cgroup's `memory.max`/`memory.high` bound real usage, and D3 admission bounds concurrency.

**C04-07, C04-11, C04-13 (`9bb8b58`):**
- **C04-07:** `VERIFIER_RUST_BOUNDARY` hashes the text of the named Rust functions that decide acceptance into `zygote_verifier_digest`. They span reply and exit acceptance, worker args and env, the FFI allowlist, the recorder, the replay and audit executors, spine verdict parsing, `CowAuditPolicy`, `plan_pool_gate_authority`, source gating, the zygote compile recipe, replay/environment digests, and the authority row checks. `verifier_rust_boundary_is_pinned` checks the exact list and that `main.rs` is outside it.
- **C04-11:** stat-identity assumptions documented and tested: the trust window is re-checked at lookup, and rows with a future or recent ctime never hit.
- **C04-13:** `authority_invariant_end_to_end_through_a_real_pool_gate` records authority through a real gate, mutates one dependency (no reuse for it or its dependents), and imports a bundle that grants exactly the unchanged modules.

## 2. Tests (this host, merged head)

| Test or suite | Result |
| --- | --- |
| Combined unit set (validator, verifier, spine, replay, admission, digest index, pool gate, scope, authority, budget, cgroup, `zygote::tests`) | 288/290 |
| `test_concurrent_daemon_startup_has_one_authenticated_leader`, `test_mismatched_record_replaces_only_an_authenticated_leader` | 2/2 on a rebuilt binary |
| `master_with_poisoned_lock_is_retired_and_replaced` | 3/3 alone after the flake fix |
| `p5_cow_zygote_pool` | 15/15 |
| `daemon_lifecycle` | 18/18 |
| `ZygoteWorkerSplitPin` | passes |

The 2 failures in the combined set were those two real-daemon tests, run against a binary built before the last `tests.rs` edit changed the build epoch. Every new positive D04-03 and D04-05 test fails on the pre-fix code.

## 3. Planned Stage-1 VM (after review)

- **Machine:** lean.ci `xlarge` (16 vCPU / 64 GiB / 150 GiB, ~$0.134/h), or `lean-24vcpu` (24 vCPU / 96 GiB) if available. That is 2–3× the RAM of boat `xlarge` for the same or lower hourly cost. Harvest per phase, since lean.ci can reclaim VMs early.
- **Corpus:** unmodified `riemann-hypothesis` `6825a872`. SHA frozen before launch.
- **Phases:**
  1. Full cold attach: replay authority for all 15,930 modules, plus root-module policy audits (D04-05).
  2. Rust-only rebuild + restart: H-C4a row reuse, plus H-C4b index hits (target < 15 s to the gate).
  3. `authority export` → fresh-store import → cold attach (< 60 s) and a 2nd worktree (< 5 s).
  4. The 3-arm `N = 1, 4, 16, 32` ladder (`stock_lake`, `pool.check`, `turbo_mcp`), with valid/broken/`sorry` correctness.
