# `EXP-C04` — Verifier-scoped authority, persistent digest index, CoW spine replay (pre-VM prototype)

**Branch**: `exp/multi-agent/epoch4-cow-prefix-replay-and-persistent-digest-memo`, stacked on the frozen EXP-C03 head `b8a4c6c5` (PR `#893` candidate, base `origin/main` `db80f594`).
**Status**: prototype, awaiting the pre-VM cross-family review. No VM spend yet (cap `$1.20`).

## 1. Changes

| Hypothesis | Commit | Change |
| --- | --- | --- |
| H-C4a (D11) | `d87e387` | Replay and audit authority (row MACs v4, import-cone MAC v2, schema v10, bundle format v2) is bound to `zygote_verifier_digest`, not `build_epoch`. The digest is BLAKE3 over length-prefixed inputs: `AUTHORITY_SEMANTICS_VERSION` (manual; its doc comment lists when to bump), `ZYGOTE_REPLAY_VERSION`, `ZYGOTE_SCANNER_VERSION`, every embedded verifier Lean module (name, path, emission, C opt level, source text, link order), and the Lean githash. A Rust-only rebuild keeps authority; any verifier, protocol or toolchain change invalidates it. Audit rows stay bound to the audit-policy digest. Migrating to v10 drops build-bound rows. |
| 729-row gap | `d854235` | Diagnosis: the pool gate records replay rows slice by slice, but records audit rows only after the whole replay phase. On resume it looked policy-audited modules up by audit row only, so every interrupted root/FFI/unpinned module was replayed again (2,474 − 1,745 = 729). `plan_pool_gate_authority` now sends a module with a verified replay row but no audit row to the audit-only set (`--skip-child-replay`), exactly as after a completed replay phase. Changed bytes still reuse nothing. |
| H-C4b (D7) | `1ef1090` | New `file_digest_index` table: `(canonical path, dev, ino)` → size, mtime_ns, ctime_ns, BLAKE3, imports; each row MAC'd with the store's HMAC key. Bulk-loaded per closure, written in one transaction. |
| H-C4c (D3) | `cedf963` | Opt-in (`TURBO_LEAN_REPLAY_SPINE=1`) CoW-forked spine kernel replay. `--kernel-replay-spine-server` imports a spine once and forks one child per slice request, under socket isolation, `LEAN_ABORT_ON_PANIC`, no core dumps, and with diagnostics identical to classic replay. The orchestrator routes slices heaviest first while spine plus slice imports fit `TURBO_LEAN_REPLAY_SPINE_PCT` (default 50%) of the budget estimate. It runs up to `TURBO_LEAN_REPLAY_SPINE_JOBS` forks at once. Any refusal, error, crash, timeout, panic or dead server makes the slice re-run on the classic path. |

**When `file_digest_index` (H-C4b) hits.** It is consulted only inside `read_file_digest_opts`, after an `O_NOFOLLOW` open and `fstat` of the opened handle. A hit requires all of:
- the same canonical path and `(dev, ino)`;
- the exact same stat tuple, on a regular file;
- proven sub-second timestamps, and ctime outside `STAT_TRUST_WINDOW_NS`;
- a local filesystem (NFS/FUSE always miss in this persistent tier; the in-process memo does not repeat the locality check);
- a valid MAC.

It is written only where the in-process memo is filled. Any DB error counts as a miss, and `TURBO_LEAN_PERSISTENT_DIGEST_INDEX=0` turns it off. It serves snapshot take, the worktree scan and `authority import`.

**What it assumes.** A stat-tuple match is not a proof of identical bytes. It assumes every write updates ctime and that ctime cannot be set back, which root and raw block-device writes violate. It has the same same-user HMAC-key exposure as the existing replay-authority rows.

**H-C4c soundness checks (all tested).** A slice is refused (and falls back to classic) when:
- (a) any import of a slice module is outside spine ∪ slice;
- (b) any constant used by a slice module comes from neither the module itself nor its own transitive import closure;
- (c) a slice module is already in the spine;
- a constant shared with the spine is not from the module's own import closure.

## 2. Tests

All on this host, on the merged head `cedf963`:

**New tests:**
- `zygote_verifier_digest_changes_with_every_verifier_input_only`
- `authority_rows_follow_verifier_digest_across_builds`
- `sqlite_v9_to_v10_migration_drops_build_bound_authority_rows_only`
- `authority_bundle_imports_across_builds_with_equal_verifier_digest_only`
- `pool_gate_resume_reuses_replay_rows_of_interrupted_run`
- `digest_index_*` ×6, plus `test_worktree_scan_reuses_persistent_digest_index_after_restart` (real Lean `.olean`)
- Spine (real Lean fixtures):
  - the forged `skipKernelTC` `.olean` is rejected through the spine;
  - the out-of-closure reference `Sp.Leak` is rejected;
  - a module already in the spine is refused;
  - 3 concurrent forks run, and the server survives a failed child;
  - orchestrator routing and fallback work.

**Results:**
- Focused set: 110/110.
- `p5_cow_zygote_pool`: 15/15.
- `zygote::` + `db::`: 307/310. The 3 failures:
  - `zygote::audit::tracked_files_*` ×2 need Git ≥ 2.46; this host has 2.43.
  - `db::sealpolicy::saturation_control` is a parallel-run interaction; it passes alone.

## 3. Finding for the Director (pre-existing, on `main`)

Classic multi-module `--kernel-replay-closure` replays a slice's constants together. It never checks that each module references only constants from its own transitive import closure. A forged `.olean` could therefore use a constant from another module in the same slice that it does not import, and classic replay would accept it. The referenced constant is itself kernel-checked, so this has not been shown to prove `False`, but it breaks the closure-integrity guarantee.

The spine path enforces the per-module check (b). **Recommendation:** add check (b) to the classic closure path, with the `Sp.Leak` regression test, before relying on per-slice authority across stores (H-C3a bundles).

## 4. Pre-VM open questions

- No Mathlib measurement yet. The planned Stage-1 VM run (`boat:xlarge`, ≤ `$1.20`) measures:
  - spine start time and per-fork RSS;
  - modules/min, spine vs classic (target ≥ 8 concurrent forks, ≥ 4× the ~82 modules/min of D3 v2);
  - a full cold attach (target < 25 min);
  - warm re-attach after a daemon restart with the digest index (target < 5 s before the gate);
  - authority import into a fresh store (target < 60 s attach);
  - the 3-arm `N = 1, 4, 16, 32` ladder once Program B's EXP-B04 D9/D10 fixes are on `main`.
- Memory estimates are still uncalibrated: about 2× low per EXP-C03, and the spine's per-fork estimate (512 MiB + 1.5× own bytes) is a guess.
- Smaller items:
  - killing a timed-out fork by PID has a small PID-reuse race;
  - check (b) can refuse a duplicate theorem first recorded outside the module's import chain, which only costs a classic fallback;
  - a turbo-lean upgrade re-hashes once, because `file_digest_index` rows are build-epoch bound.

## 5. Pre-VM hardening (cross-family review `fbafc4ad`)

| Commit | Items | Change |
| --- | --- | --- |
| `2e80072` | C04-01 (BLOCKER), C04-05, C04-12 | `plan_pool_gate_authority` looks up replay and audit authority only against the bound snapshot's own `.olean` files and pinned search path. It shares the identity helper `snapshot_module_authority_identity` with the recorder. A module the snapshot cannot resolve fails the gate. The digest index decides locality with `fstatfs` on the opened descriptor, and rows a session writes are added to the in-memory view. |
| `3bc27f9` | C04-02 (BLOCKER), C04-03, C04-08 | One per-module validator, `replayValidatedModules`, for `--kernel-replay-module`, `--kernel-replay-closure` **and** spine children. This closes the §3 classic closure-integrity gap, and classic fallback can no longer accept a slice the spine rejected. Contract below. `ZYGOTE_REPLAY_VERSION` 4 → 5, and the verifier digest changes, so pre-fix authority is invalidated. |
| `a67f183` | C04-04, C04-06, C04-09, C04-10 | Spine fork lifecycle and admission. Details below. |

**Validator contract (`3bc27f9`).** Each module is checked on its own, regardless of the rest of the batch:
1. Its name is unique and not in the base environment.
2. `constNames.size == constants.size`, and the names are aligned and unique, checked before any ownership is computed.
3. Every transitive import is a batch member or a present base module, and the module does not import itself.
4. Every referenced name is owned by the module itself or by a module in its own import closure. The walk covers types, values, recursor rules, projection struct names and operands, literal types, and every mutual-block `all` list, `ctors` and `induct`.
5. A constant that collides with the base comes from a base module in the module's closure.
6. Kernel replay.

**Spine fork lifecycle (`a67f183`).**
- **C04-04:** a slice passes only on an exact `spine-replay ok`, both channels read to the end without error, **and** a `waitpid` exit status of 0 reported by the server.
- **C04-06:** one deadline covers each whole request (non-blocking write, `poll` reads). The server kills only children it has not yet reaped. Any failed exchange stops the server.
- **C04-09:** a true cap of `TURBO_LEAN_REPLAY_SPINE_JOBS` live forks, held from fork request until reap.
- **C04-10:** the resident spine is held as a reservation in admission. Every slice, including one running alone, must fit beside it, otherwise the spine is stopped first.
- **Lean protocol:** the server gains `status` and `kill` commands answering `running`, `exited <status>` or `unknown`, plus a non-blocking `waitpid` primitive.

**Verification on the merged head:**

| Check | Result |
|---|---|
| Spine, replay, admission, digest-index, pool-gate, scope, authority, verifier, daemon, `server::`, transport, `zygote::tests` | 280/281 |
| `daemon_lifecycle` | 18/18 |
| `p5_cow_zygote_pool` | 15/15 |
| `ZygoteWorkerSplitPin` | passes |

The one failure in the first row, `test_eval_mode_prefix_checkpoint_preserves_exact_line_numbers_and_accelerates_warm_eval`, is a known intermittent; it passes 2/2 alone.

Each new test was confirmed to fail against the pre-fix code:
- the snapshot-binding and directory-swap tests failed against the old pathname-based code;
- the old worker accepted `Extra+Leak`, `Extra+ProjLeak` and both forged module-data files.

**Deferred to pre-merge (review §9):**
- C04-07: compile-recipe and Rust acceptance semantics still rely on the manual `AUTHORITY_SEMANTICS_VERSION`.
- C04-11: the stat-identity assumption across restarts.
- C04-13: end-to-end authority-invariant tests.

## 6. Stage-1 measurement (boat `xlarge`, frozen SHA `9e57f686`, `$0.50`)

Environment: unmodified `riemann-hypothesis` `6825a872`, 16 vCPU / 32 GiB, job scope `memory.high` 22.6 GiB, cgroup-derived replay budget 17,327 MiB.

Receipt: [`benchmarks/exp_c04_stage1_receipt.json`](../../../benchmarks/exp_c04_stage1_receipt.json).

| Phase | Result |
| --- | --- |
| 0 setup | `lake exe cache get` 228 s, `lake build` 4 s (31,853 jobs), 32 worktrees in 9 s, release build 91 s |
| 1 tests | **67/67** focused unit tests (spine, admission, validator, digest index, pool gate, authority, verifier, scope); **15/15** `p5_cow_zygote_pool` |
| 2 cold attach, `TURBO_LEAN_REPLAY_SPINE=1` | **Failed after 1,757.7 s**. One isolated replay of `TauCeti.Analysis.Contour.Cycle.Winding` died with `std::bad_alloc` under the 17,327 MiB `RLIMIT_DATA` cap (EXP-C01 saw the same module fail at 21.8 GB). Rows reached 3,968: 136 rows/min overall, peak 320/min. PSI ≤ 0.19 %, 0 OOM kills, cgroup peak 21.4 GiB, 36.6 GB read. |
| 3 Rust-only rebuild + daemon restart | **H-C4a PASS**: 3,968 of 3,968 replay rows reused across the rebuild (EXP-C03: 0 of 8,126). **H-C4b: 0 hits** (cause below; 95,582 index rows rewritten, 18.1 GiB re-read). Gate line at 152 s (EXP-C03: 180 s); hygiene 15.5 s. |
| 4 classic replay, 15-min cap | 2,176 rows: **183.6 rows/min after the gate line** (spine run at the same mark: 2,240 rows, 177/min). Max 4 children, PSI ≤ 0.1 %, 0 OOM kills. |
| 5 bundle import + ladder | Skipped: the phase 2 attach did not complete. |

Details behind phases 2 and 3:
- **Spine routing:** the spine started in 4.3 s (1,591 roots, 1,968 MiB of `.olean`). It was routed only **8 of 473 slices**, and **all 8 were refused by `ReplayValidator`** (D04-03). Those slices then replayed through the classic fallback. The final live child was `TauCeti…Brauer.MaximalUnramified` replaying alone, growing past 13.5 GiB.
- **H-C4b cause:** each `file_digest_index` row MAC binds `TURBO_LEAN_BUILD_EPOCH`, which `build.rs` derives from every Rust source. So any Rust edit invalidates the whole index.

## 7. Findings

**Confirmed:**
- **H-C4a:** verifier-scoped authority survives Rust-only releases.
- **D3 / C04-10 / D04-01:** no reclaim livelock and 0 OOM kills under both replay modes (PSI ≤ 0.19 %).
- **Replay rate:** about 180 rows/min in the first 15 minutes, against 82/min averaged over 30 min in EXP-C03 D3 v2. This is not like-for-like: the window is shorter, and the 819 root modules were deferred as delta modules (0 policy-audited, 15,111 gated).

**Falsified, or not achieved:**
- **H-C4c (spine speedup): not demonstrated.** Only 8 of 473 slices were routed (a 50 % spine share holds only about 2 GiB of spine), and the validator refused all 8. Spine and classic ran at equal rates (177 vs 184 rows/min).
- **Full cold attach on a 32 GiB machine: infeasible as built.** A single-module replay of `TauCeti.Analysis.Contour.Cycle.Winding` needs more than about 17–22 GB. Next step: either a ≥ 64 GiB VM (lean.ci `xlarge` 64 GiB / `2xlarge` 96 GiB), or reducing replay memory for that module.

**New defects:**
- **D04-03 (HIGH, false positives):** the shared per-module validator rejects legitimate Lean 4.37 modules. Lean realizes auxiliary constants such as `X.congr_simp` and `X.eq_1` on demand in each module that needs them, so modules that do not import each other declare identical copies. The validator treats such a duplicate, or a reference resolved to the environment's first copy, as an import-closure violation.
  - Examples: `AlgEquiv.ofCommutes.congr_simp`; `MonoidHom.mk.congr_simp` referenced from `TauCeti.GroupTheory.SemidirectProduct.Graph`; `TypeVec.appendFun.eq_1` in `Mathlib.Data.QPF.Multivariate.Constructions.Fix`.
  - The same validator now guards classic replay, so it needs this fix before any merge.
  - Fix: accept byte-identical duplicates of realizable auxiliary declarations (same name, type and value), and resolve references through the module's own declared copy (module data), not the environment's first-owner map. Keep rejecting any non-identical collision.
- **D04-04 (MEDIUM):** the `file_digest_index` row MAC must not bind the build epoch. Content digests do not depend on the turbo-lean build, so bind the store HMAC key plus an index schema version instead.
- **D04-05 (MEDIUM, to confirm):** in the main checkout the gate audited 0 policy modules, because the 819 root modules are classified as delta (source mtime newer than the cache-restored `.olean`). Their compile-on-import path stays gated, but the root-module audit coverage of a fresh attach needs confirming.

## 8. Pre-merge hardening (D04-05, C04-07, C04-11, C04-13)

**D04-05 (confirmed, fixed).** Attach classed a module as delta when its `.lean` mtime was newer than its `.olean`. `lake exe cache get` restores `.olean`s with cache-time mtimes below the checkout's, so all 819 root modules were deferred and the base gate policy-audited none of them.
- (a) No unaudited import was possible. A delta module with a source is recompiled into a private, content-addressed overlay. The overlay is kernel-replayed and policy-audited (every module, since the overlay is outside the packages) before its `.verified` marker is written or any worker gets its path. A failed audit returns before any worker request. The CoW fork path runs only when there are no delta imports, and the base is closed under imports.
- One narrow gap was found and closed. An `.olean`-only delta import (outside a Lake project; inside one, such an `.olean` already fails the source gate) was audited on its own snapshot but then imported from the live search path. The worker now imports that audited snapshot.
- (b) The `.olean` of a module whose source is newer by mtime is now current when its Lake `.trace` binds it to the current source (`attach_stale_source_modules`, reusing `verify_module_lake_sidecars_inner_opts_ext`). That needs full recorded inputs whose source hash is the source's Lake hash, a `depHash` over them, and `.olean`/`.ilean` outputs equal to the bytes on disk. Without such a trace (absent or synthetic), the mtime order still decides.
- Tests (`cow_attach_scope_*`):
  - trace-matching on v4.36 and v4.37: current. Stale when the source is edited, the `.olean` is not the traced one, or the trace is missing;
  - a cache-restored checkout: both root modules are in the base with an audit row each, and a root axiom fails the attach;
  - an edited root module is delta, and the check passes through the audited overlay. With a disallowed axiom, the overlay audit rejects it before the target is reached;
  - the `.olean`-only fallback is audited on the snapshot it imports.
- The first two tests fail against the mtime-only rule.

**C04-07.** `zygote_verifier_digest` now also hashes `VERIFIER_RUST_BOUNDARY`: the text of the named acceptance items in six files. An edit outside these items keeps authority. `main.rs` and every other file are outside. `AUTHORITY_SEMANTICS_VERSION` stays for changes outside the boundary, and its doc now requires a bump in both directions. The boundary:
- `zygote/audit.rs`: reply and exit acceptance, worker args and environment, recorder, the replay and audit executors;
- `zygote/spine.rs`: verdicts;
- `zygote/dispatch.rs`: `CowAuditPolicy`, gate planning, source gate;
- `zygote/worker.rs`: compile recipe, panic detection;
- `module_builder/freshness.rs`: replay and environment digests, store lookups;
- `db.rs`: row and import-cone checks.

`verifier_rust_boundary_is_pinned` pins this list.

**C04-11.** The assumptions are documented at `STAT_TRUST_WINDOW_NS` (`zygote/closure.rs`), and `digest_index.rs` is unchanged. Two tests, through crate functions, show:
- the trust window is enforced again at lookup;
- a MAC-valid row with a future or recent `ctime` never hits;
- honest rows have `ctime` more than the window older than their write time.

**C04-13.** `authority_invariant_end_to_end_through_a_real_pool_gate` records authority through a real gate (plan, replay and audit workers, snapshot recorder), then changes one dependency's bytes. No row is reused for it or its dependent, and a bundle exported before the change grants a fresh store exactly the 2 unchanged modules.
