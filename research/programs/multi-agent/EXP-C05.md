# `EXP-C05` — Full-closure authority bundle and 32-agent ladder (pre-VM prototype)

**Branch**: `exp/multi-agent/epoch5-full-authority-bundle-and-32agent-ladder`, rebased on `origin/main` `07adea60` (PR `#894`: TauCeti `downloadCacheService` ownership, the `Mathlib.Init` D9 clearance, and `current_policy_identity()`). It carries the EXP-C04 commits and `exp_c04_stage1_receipt.json`.
**Status**: Stage 1 ran on frozen `7fc24dd` and was incomplete (§5). Spend `$0.54` of the `$1.20` cap.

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

## 4. Pre-integration items (Director GO conditions, after `7fc24dd`)

Stage 1 runs the frozen `7fc24dd`. The items below land on top of it. They change the verifier digest, so authority recorded by `7fc24dd` is not reused by this build (fail closed).

### Transitive helpers of the verifier boundary

Hashing the full call closure of the boundary items would hash most of the crate. A name-based scan reaches more than 3,500 functions, which amounts to the CLI build epoch again and would lose H-C4a. So every Rust input to a stored verdict is now covered by one of four categories, documented on `AUTHORITY_SEMANTICS_VERSION`:

| Category | Covers | Effect of a change |
| --- | --- | --- |
| 1. Hashed | Boundary items, plus helpers that shape a verdict at record time whose output no row binds | Invalidates authority by itself |
| 2. Value-bound | Helpers whose output each row binds: policy identity, closure / `.olean` / environment digests, toolchain | A changed output misses the rows; an unchanged output attests the same thing |
| 3. Re-checked on use | Source gate and hygiene, snapshot binding, MAC verification, freshness | Applies at once; nothing cached |
| 4. Reviewed tripwire | Every other crate function a boundary item calls directly | Fails a test until classified |

For category 4, `verifier_boundary_direct_callees_are_reviewed` pins the direct callees. Calling a new helper, or editing a pinned one, fails the test until the author does one of three things: moves the helper into the boundary, bumps `AUTHORITY_SEMANTICS_VERSION`, or re-pins it as non-semantic.

**What is pinned, reconciled.** A name the crate defines exactly once is pinned with a digest of its body. A name defined more than once (`?::name`) is pinned by name only: it enters the list, but not the digest (`filter_map` over resolved entries).

| Commit | Pinned names | With body digest | Name-only | Hashed boundary entries |
| --- | --- | --- | --- | --- |
| `4fab301` | 88 | 68 | 20 | 66 (65 Rust items + `PolicyGates.lean`) |
| `4f9f1f0` | 105 | 85 | 20 | 86 (85 Rust items + `PolicyGates.lean`) |
| `85b0d53` (D05-01) | 116 | 96 | 20 | 87 |
| this commit (row-writer coverage) | 126 | 105 | 21 | 97 (96 Rust items + `PolicyGates.lean`) |

**Name-only entries: actual implementations reviewed.** Each `?::` name below was resolved by hand at every call site in the boundary items:

| Name | Implementation called | Classification |
| --- | --- | --- |
| `as_ref`, `as_str`, `get`, `is_empty`, `next`, `from`, `send`, `spawn`, `read`, `write`, `load`, `drop` | std, `rusqlite`, channels, atomics, `fs`; one nested `impl Drop` lies inside the hashed item | library; nothing to classify |
| `default` | `HashMap::default`; derived `PoolGatePlan::default` | library / derived |
| `new` | `blake3::Hasher`, `Command`, collections; `MemoryAdmission`, `Permits`, `ResidentBudgetRelease`, `ReplayLookupBatchCache::new` | constructors. The cache's lookup methods `is_{replayed,audited}_in_store_with_binds_policy` are hashed. |
| `command` | local closure in `compile_embedded_zygote_modules` → `zygote_compile_command` | inside a hashed item; the callee is hashed |
| `acquire`, `retire`, `start` (`SpineRouting::start`) | admission/spine permits, spine retirement and routing | non-verdict: they route, admit or fall back to classic replay, never accept |
| `begin` | `DigestIndexSession::begin` (a digest-index cache session, from `import_bundle`) | plumbing |
| `canonical_digest`, `is_hex64`, `lp` (`authority_pack.rs`; other files define the same names) | the bytes the bundle signature covers, their length-prefix encoding, and entry-digest well-formedness | **verdict-bearing: hashed** |
| `binding` | `ClosureSnapshot::binding` → `MaterializedClosure::binding` | **verdict-bearing: now hashed** (qualified headers) |
| `replay` | `SpineRouting::replay` → `SpineForks::replay` → `confirm` (exit status 0 plus the per-module verdict) → `wait_exit` → `SpineServer::child_status`; `SpineServer::start` builds the spine worker's arguments | **verdict-bearing: now hashed** |
| `snapshot_pinned_dir_raw_fd` (pinned name-only at `4fab301`) | the pinned snapshot directory the worker reads | **verdict-bearing: now hashed.** Its two `cfg` variants were merged into one function with identical behaviour. |

Hashing `binding` exposed its helpers. These are now hashed too:
- `rebind`;
- the stat signatures (`fstatat_dir_sig`, `OleanFileStatSig::from_meta` / `ctime_ns`);
- the timestamp trust (`dev_records_subsecond_timestamps`, `forced_ts_granularity_ns`, `probe_subsecond_ctime`);
- the digest and resolution that rebind compares (`digest_olean_path_entry_tiered`, `read_file_digest`, `resolve_closure_module*`, `olean_companion_paths`).

The next layer (`read_file_digest_opts`, `probe_ctime_fence`, the toolchain-builtin checks) is pinned with body digests.

**Qualified headers.** `impl T / fn m` names a method whose name its file defines more than once. Such methods are never taken as "already hashed" by name, so other same-named calls stay listed. The scanner also ignores `fn` inside header strings.

**Row-writer coverage.** Hashing the import writers (`import_bundle`, `import_attested_replayed_oleans`) exposed their verdict-bearing callees. These are hashed:
- bundle signature verification and header checks (`verify_bundle`, `check_header`, `canonical_digest`, `lp`, `is_hex64`);
- import-side closure binding (`ensure_live_closure_unchanged`, `materialize_bound_audit_closure`);
- the indexed artifact digest (`compute_replayed_olean_ilean_digest_indexed`);
- the disallowed replay roots (`project_disallowed_replay_store_roots`).

The next layer (`bind_audit_closure`, `ClosureSnapshot::materialize`, bundle bounds, hex decoding) is pinned with body digests.

**Revisit at integration.** Classify the new direct callees and re-review the name-only entries when integrating #896 (`bf0cde02`) and #897. Both move code under `snapshot_authority_recorder`, `install_authority_rows` and `kernel_replay_modules_exec_pinned`.

At `4fab301`, reviewing the direct-callee set moved **30 Rust items into the hashed boundary** (35 → 65 items; this commit adds 20 more, above). They decide verdicts but were neither hashed nor bound per row:
- the worker bootstrap environment, `PATH`s (`verifier_path`, `trusted_sys_path`) and env scrubbing;
- sandbox search-path validation;
- FFI allow parsing;
- replay batching and slice partitioning;
- the bound audit closure;
- the trusted-toolchain `.olean` check and its header parsing;
- the built-in axiom set (`STANDARD_AXIOMS`, `allowed_axioms*`, `axiom_allowed_under`, `glob_match`) and the `native_decide` / macro-command item rules;
- the strict-standard-axioms switch;
- the worker compile command and scratch sources;
- the authority row writers.

**Gap found and closed:** `lean/TurboLean/PolicyGates.lean`, the Lean spec linked into the CLI through the C ABI that decides hygiene item admission (`turbo_spec_verify_hygiene_item_admitted`), was hashed nowhere. It is now hashed whole: 497 lines, 7 commits in its history.

**Residual limits, stated:**
- Helpers two or more calls deep are covered by categories 2 and 3, or by review when their callers change. A deep helper that decides acceptance belongs in the boundary.
- The scan is name-based. It cannot follow trait dispatch or closures passed in. Names defined more than once are pinned by name only.

### D04-05: equal timestamps

The freshness rule skipped the trace check whenever the source was *not newer* than the `.olean`, so equal mtimes counted as fresh. Linux file times come from a coarse clock: an edit within one tick of a build, or a `cp -p` / `tar` restore, gives equal mtimes. That edited module was classed base, and the stale `.olean` was served for it. This is a freshness error, not a kernel-soundness one: the base `.olean` is still replayed and audited.

**Fix:** only an `.olean` strictly newer than its source skips the trace check.

**Test:** `cow_attach_scope_equal_mtimes_with_stale_trace_are_stale` sets the mtimes equal to the nanosecond and checks three cases:

| Case | Expected |
| --- | --- |
| Stale trace | stale |
| Matching trace | current |
| No trace | stale |

It fails on the old rule (`left: [] right: ["Dz.A"]`).

### Tests

| Run | Result |
| --- | --- |
| Unit subset: validator, digest index, pool gate, authority, admission, spine, budget, cgroup, verifier, scope | 119/119 |
| Equal-mtime test on the pre-fix rule | fails as expected |

### Integration with #896 (`bf0cde02`, EXP-A09)

#896 moves acceptance logic out of wrappers that the C05 boundary names:

| Wrapper the C05 boundary names | Logic moved to (#896) |
| --- | --- |
| `snapshot_authority_recorder` (`zygote/audit.rs`) | `snapshot_authority_preparer`, `VerifiedAuthorityRow::as_row` |
| `install_authority_rows` (`db.rs`) | `install_authority_rows_inner`, plus the grouped publication path `publish_verified_group` → `stage_batch_inner` → `install_verified_group_rows` (`db.rs:2753`: `self.install_verified_group_rows(rows, Some(&tx))`) |
| `kernel_replay_modules_exec_pinned` (`zygote/audit.rs`) | `replay_with_slot_limit` |

A trial rebase of C05 onto `bf0cde02` conflicts in `kernel_replay_modules_exec_pinned`, which the spine, D3 and D04-01 commits rewrote. It was aborted; integration resolves it after #896 merges.

**Rule at integration.** Each moved helper becomes a named boundary item:
- `fn snapshot_authority_preparer`;
- `impl VerifiedAuthorityRow`, or `fn as_row` if that name is unique in its file;
- `fn install_authority_rows_inner`;
- `fn replay_with_slot_limit`;
- the whole authority path of the grouped publication, hop by hop. Traced at `bf0cde02`:
  1. **Selection:** in `module_builder/publish.rs` (inside `build_project_modules_native_inner`, ~line 9024), `snapshot_authority_preparer(store, &cfg, &snap, …)` prepares `VerifiedAuthorityRow`s for `rep_mods`/`aud_mods`. They are routed to accepted jobs by `row.module` and grouped (~7056). This selection site must be extracted into a named function and hashed; hashing all of `build_project_modules_native_inner` would bind every build edit.
  2. **Publish:** `publish.rs:7079` calls `publish_verified_group(group, observations, &rows, …)` (`db.rs:2573`). It enforces the trusted domain for rows, then goes either directly to `install_verified_group_rows(rows, None)` (no CAS actions, `db.rs:2603`) or through `stage_batch_inner(…, rows)` (`db.rs:2609`), which installs inside its CAS transaction at `db.rs:2753`: `self.install_verified_group_rows(rows, Some(&tx))`.
  3. **Group install:** `install_verified_group_rows` (`db.rs:3613`) requires a single `roots` set, maps rows through `VerifiedAuthorityRow::as_row`, and calls `install_authority_rows_inner(…, outer)` (`db.rs:3621`).

  So `fn publish_verified_group`, `fn stage_batch_inner`, `fn install_verified_group_rows`, `fn install_authority_rows_inner`, `fn as_row` (or `impl VerifiedAuthorityRow / fn as_row`), `fn snapshot_authority_preparer` and the extracted selection function all become boundary items. `stage_batch_inner` is large CAS staging code: hashing it whole binds CAS edits too, so the alternative is to narrow the hop by moving the in-transaction install into a small hashed function.

Moved logic that no item can name, such as a closure, is bound by bumping `AUTHORITY_SEMANTICS_VERSION` instead.

**Enforcement, not memory.** On the rebase, the wrappers' text changes, so the digest changes once (a one-time invalidation). `verifier_boundary_direct_callees_are_reviewed` then fails and names every new direct callee of a boundary item.

That tripwire alone would **miss** the grouped publication path: it enters from `build_project_modules_native_inner` (not a boundary item) and reaches `install_authority_rows_inner` without passing through the hashed `install_authority_rows`. So the integration also extends `AUTHORITY_ROW_SINKS` with `install_authority_rows_inner` and `install_verified_group_rows`. `verifier_boundary_covers_every_authority_row_writer` then fails until every function that calls a sink is a hashed item.

That test is on this branch now with the current sink, `install_authority_rows`. It found two unhashed row writers, now hashed:
- `authority_pack.rs::import_bundle`;
- `db.rs::import_attested_replayed_oleans` (signed-bundle import, which selects the rows a bundle grants).

**Guard by position (Director review of `47682c5`; separate from the D05-01 HOLD).** The first version matched callers to hashed items **by name**, line by line. The Director reproduced two escapes with a scanner-only `.rs` file:
- `fn new_writer` calling `store.install_authority_rows(&[], &[])?` failed the test, as intended; but renamed to `import_bundle` in a different file, it passed;
- a space or a line break between `install_authority_rows` and `(` also passed.

The test now works by position:
- Comments and string, raw-string, byte-string and char literals are blanked with offsets kept.
- A call is `name`, then optional whitespace or newlines, an optional turbofish, then `(`. Definitions and longer identifiers do not count.
- Every call site of `AUTHORITY_ROW_CALLS` must lie inside the **byte span of a hashed boundary item of the same file**. Whole `impl` blocks cover their methods; a qualified `impl T / fn m` header covers only that method.

`authority_row_writer_guard_mutations` covers each case:
- the reproduced `new_writer`, and its renames to `writer` and `import_bundle` in another file;
- whitespace, a split line and turbofish forms;
- comments, strings, a definition and a longer identifier, which are not calls;
- whole versus qualified `impl` coverage;
- the #896 pattern.

Against the real guard, the Director's probes, re-run with a temporary scanner-only file (`new_writer`, `import_bundle` in another file, a space before `(`, a newline before `(`), all fail now. A comment-only control passes.

**Reconciled with Director `753b48c`** (`exp/multi-agent/director-writer-guard-f8df332e`, based on `f8df332`). That commit was not cherry-picked: its base still had the name-based test this branch had replaced, so it would conflict and duplicate. Instead, its stronger element is merged into the position guard: **function references** count as uses, so a path or receiver use without a call (`let write = Store::install_authority_rows;`, a method value passed on) must also lie in a hashed span. Its controls were added to `authority_row_writer_guard_mutations`: a block-comment gap before `(`, and `impl A` / `impl B` namesake methods under a qualified header. Against the real guard, scanner-only probes fail for `new_writer`, a namesake with a space, a function reference and a comment gap; a comment-only control passes.

**Selection decisions, as the Director scoped them on `5c45d6c` (head `bfb9bcc`):**

| Director detail | Hashed item | Behavioral test |
| --- | --- | --- |
| `publish.rs:8405-8444`: trust, hygiene, `record_rep`/`record_aud`, snapshot grouping | `impl SnapshotRecordPlan` (`accept`, `record`) | `snapshot_record_plan_selects_only_flagged_trusted_kernel_audited_modules` |
| Ambient conditional in the dispatch callback (`:5220`) | `fn pool_gate_recorded_audits` (+ `impl CowAuditPolicy`, `fn audit_cow_pool_closure_oleans`) | `pool_gate_records_audit_rows_only_under_the_ambient_policy` (ambient, extra axiom, strict mismatch) |
| Both pack guards, signature and verification semantics | `fn import_pack_replay_authority` (one copy), `fn pack_manifest_has_verified_ed25519`, `fn verify_pack_manifest_ed25519`, `fn compute_pack_attestation_digest_with_version`, `fn hash_lp`, `fn decode_hex_fixed` | `import_pack_replay_authority_gates_domain_signature_and_toolchain` |
| dep_cone ownership, FFI, closure, producer env | `fn record_dep_cone_authority`, `impl DepConeSet` (`owner`, `lib_dirs`), `fn dep_cone_set`, `fn dep_cone_set_for`, `fn module_has_allowed_ffi` | gate cases added to `test_dep_cone_retains_authority_…` on real published cones: local source, env mismatch, no env, allowed FFI, closure outside the cones |

**Batch-worker snapshot authority (selection residual, `b88e83d`).**
- **One constructor.** The five `ModuleAuditAuthority::Snapshot` constructors in the native batch worker now call one hashed function, `snapshot_pass_authority(snap, replayed_now, audited_now, untrusted, already_replayed)`:
  - a replay row only for a module replayed now, in a trusted build, not yet covered by a row;
  - an audit row only for a module audited now, in a trusted build.
- **No other way to build one.** `ModuleSnapshotAuthority` is a struct whose fields are private to `host_effects`, so that function is its only constructor; `publish.rs` reads it through `snapshot()` and `parts()`.
- **Behavior.** Flags are unchanged, except that the dependency single replay no longer marks a replay row in untrusted builds (`SnapshotRecordPlan` already dropped those).
- **Tests and mutations.**
  - `snapshot_pass_authority_grants_only_new_trusted_rows` checks the full flag table, plus a source check of the single struct literal.
  - The 4 flag-condition mutations are all killed.
- **Still outside the hash:** the native scheduler's acceptance arm (which pass outcome counts as accepted), as noted before.

**Exhausted-headroom correction, explicit (`f052612`).** `exhausted_headroom_wait_rechecks_without_spinning_and_strands_nothing` checks five properties:
- **No spinning:** over a 1.2 s bounded wait the probe is read 2 to 6 times, on the condition variable's 500 ms timeout.
- **Nothing stranded:** after `Exhausted`, no slot and no charge remain, and the reserved and resident amounts are unchanged.
- **No residue:** the next fitting start is admitted at once.
- **Resident retired once:** a resident process is retired exactly once, and the request still ends `Exhausted`.
- **Cancellable:** a waiter can be cancelled mid-wait with nothing held.

**Mutation run of the actual decisions** (`research/programs/multi-agent/c05_mutation_run.py`; results in `benchmarks/exp_c05_mutation_results.json`, sha256 `010fdcbf…00f6`). Each mutation was applied alone to the real source, the test binary rebuilt, the named tests run, and the file restored; the tree was clean afterwards. **19 of 22 killed.**

| Decision | Mutation | Result |
| --- | --- | --- |
| dep_cone pinned source | drop `source != Pinned` | killed |
| dep_cone FFI | `module_has_allowed_ffi` → false | killed |
| dep_cone producer env | drop the env equality | killed |
| dep_cone owner | owner check → false | **survived** |
| dep_cone closure in cones | drop `!closure_in_cones` | **survived** |
| pack domain | `td != "trusted"` → false | **survived** |
| pack signature | drop the signature gate | killed |
| record plan: kernel audit, untrusted, negative control, record flags, `record`'s gate | each disabled | killed (5/5) |
| pool gate ambient conditional; `matches_ambient` computation | always record; always ambient | killed (2/2) |
| scheduler terminal arm; terminal recovery branch | removed; disabled | killed (2/2) |
| audit resource needs blank stdout | → true | killed |
| classify: rejection first | rejection markers no longer first | killed |
| `attempt_outcome`: forgive only a `Resource` end | `&&` → `\|\|` | killed |
| ladder: exact coverage; split keeps siblings | commit on empty queue; no `SoloParts` on split | killed (2/2) |
| OOM: attribution needs a rise | `>` → `>=` | killed |

The three survivors are defense in depth that no test can isolate today:
- **Closure in cones** cannot fail on its own. The lookup that computes the closure resolves only along the cone directories plus the toolchain (`olean_search_dirs`), so every non-toolchain member is in a cone: an equivalent mutant.
- **Owner** matters alone only for a module held by two cones (ambiguous ownership). A dropped cone already fails resolution. That case cannot be built through `install_dep_cones` without fabricating cone indexes; it is untested, not covered.
- **Pack domain**: the hashed sink `import_attested_replayed_oleans` refuses non-trusted domains itself.

**Real-child rejection** (Director `c05-5c45-real.patch`, folded with the env lock, since its `SIGKILL` lands in the global ledger). It passes on this head (fixed in `8b9c349`). `rejection_before_owned_sigkill_controls` adds:
- the classifier gives `Correctness`;
- the attempt is the child's own failure, and its `SIGKILL` is kept in the ledger;
- the ladder `Fail`s after one run;
- non-vacuity: the same owned kill without the rejection is a forgiven `ReplayPreempted`.

**Scanner and boundary after the Director's review of `77bd468` and `55f4d76`.**
- **Raw identifiers** (`Store::r#install_authority_rows`) and a `fn` definition at the start of a file were misread (Director patch `c05-55f-raw.patch`, folded in `ed03f01`).
- **Production code after a test module was never scanned.** `production_sources` cut each file at its first `#[cfg(test)] mod`, which dropped nearly all of `check.rs` (it declares `mod tests;` near the top) and everything after `freshness.rs`'s first inline test module. Following the Director draft, `mask_test_modules` now blanks only the test-module items, keeping offsets and lines. Files declared by `mod name;` stay excluded as test-only.
- **Tests:**
  - `production_after_test_mod_is_checked` (synthetic);
  - `production_after_real_test_modules_is_scanned`: on the real `check.rs` and `freshness.rs`, a writer appended after their test modules is lost by the old truncation and reported by the new scan.
- With the full scan, the writer guard still passes.
- **Boundary.** The 15 `ReplayLookupBatchCache` lookup helpers are qualified boundary items, among them `verify_replayed_in_store_authority`, `verify_audited_in_store_authority`, `capture_verified_closure_authority` and `verified_dep_digest`. So are the row lookups `has_kernel_replayed_olean_with_key` and `has_kernel_audited_olean_with_key`, which choose the policy digest.
- **Tripwire, reviewed delta (174 → 203; +31, −2):**
  - 14 are the new hashed methods calling one another;
  - 11 are their deep helpers, pinned by text: closure graph and memo, module resolution along directories, the stat signature, the RSS guard;
  - `load_verified_replay_hmac_key` and `reset_authority_snapshot` are key and snapshot plumbing;
  - `build_root` and `olean_search_dirs` are path plumbing;
  - `run` and `set` are method names that the wider scan resolves to other files (−`clear`, −`run`).

**At the #896 integration**, `AUTHORITY_ROW_CALLS` grows by:
- the grouped sinks, `install_authority_rows_inner` and `install_verified_group_rows`;
- explicitly, the selection and dispatch calls that an inner-sink check cannot see: `snapshot_authority_preparer` (`publish.rs:9024`) and `publish_verified_group` (`publish.rs:7079`).

Both sites sit in the unhashed `build_project_modules_native_inner`, so the guard fails until they are extracted into named, hashed functions. The mutation test shows both states.

**Open finding (not changed here).** Hashed row *writers* have unhashed production callers that decide which rows get written:
- `module_builder/dep_cone.rs::install_dep_cones` → `record_kernel_replayed_olean`;
- `pack/archive.rs` (`finish_import_from_prestaged_shared_cas_inner`, `import_pack_bytes_with_policy`) → `import_attested_replayed_oleans`;
- `publish.rs::build_project_modules_native_inner` (line 8696) → `record_snapshot_modules_in_store`;
- `audit_cow_pool_closure_oleans` (`dispatch.rs`), `replay_and_audit_modules_with_zygote_snapshot` and `kernel_replay_modules_with_zygote` (`audit.rs`) → `snapshot_authority_recorder`.

Adding these writers to `AUTHORITY_ROW_CALLS` would make the guard fail on all of them. Several sit in very large functions, so the fix is to extract their selection steps into named hashed functions, as for #896.

**Resolved: selection extraction (Director-approved; local, no VM).** `AUTHORITY_ROW_CALLS` now lists all six writers: `install_authority_rows`, `record_kernel_replayed_olean`, `record_kernel_audited_olean`, `import_attested_replayed_oleans`, `record_snapshot_modules_in_store` and `snapshot_authority_recorder`. Before the change, the guard reported exactly the ten sites above. Each now lies in a hashed item:

| Site(s) | Now | How |
| --- | --- | --- |
| `dep_cone.rs:1176` | `fn record_dep_cone_authority` | Extracted verbatim: pinned source only; owned, non-FFI module; closure entirely in cones; producer environment digest equal. |
| `pack/archive.rs:1607`, `:2084` | `fn import_pack_replay_authority` | The two identical copies became one: trusted domain, non-empty list, manifest Ed25519 verified against the trusted key. `pack_manifest_has_verified_ed25519` and `verify_pack_manifest_ed25519` are boundary items too. |
| `publish.rs:8696` | `impl SnapshotRecordPlan` (in `audit.rs`) | Per accepted module: kernel-audit build, trusted, not a hygiene negative control, only the flagged halves, grouped by snapshot; `record` writes only in a kernel-audit build. |
| `audit.rs:1072`, `:1116`, `:1171` | `fn audit_compiled_modules_with_zygote_snapshot` | Hashed whole (227 lines): every chunk branch is audit, re-check, `should_record_chunk`, record. |
| `audit.rs:1251` | `fn replay_and_audit_modules_with_zygote_snapshot` | Hashed whole (38 lines). |
| `audit.rs:2889` | `fn kernel_replay_modules_with_zygote` | Hashed whole (30 lines): the `record(slice, &[])` wiring decides that replay slices get no audit rows. |
| `dispatch.rs:5207` | `fn audit_cow_pool_closure_oleans` | Hashed whole (189 lines): audit rows only under `policy.matches_ambient`, plus the memo and cone-memo skips. |

**Why whole functions for the audit and dispatch entry points.** A narrower helper would take its gates (`is_untrusted`, extra binds, `matches_ambient`) as parameters, chosen by unhashed code. Hashing the whole entry point leaves no unhashed wiring. The cost is a one-time authority invalidation when someone edits their scheduling code.

**Helpers that decide selection** became boundary items instead of tripwire entries: `ensure_live_closure_matches_snapshot`, `imported_module_needs_policy_audit`, `hygiene_negative_control_module`, `module_has_allowed_ffi`. The other 25 new direct callees are wiring, configuration resolution and digest helpers. They are re-pinned under the tripwire (142 → 167 names, digest `284cc2a7…f764`).

**Mutation tests:**
- `authority_row_writer_guard_catches_reinlined_selection_in_real_files`: on the real production files, re-inlining any of the six writers into an unhashed function of each extracted file is reported at that line.
- `db::tests::authority_rows_follow_every_verifier_boundary_item` iterates the live boundary, so it now also proves that an edit inside each new item makes replay, audit and import-cone rows miss.
- `import_pack_replay_authority_gates_domain_signature_and_toolchain`: each gate closed alone installs nothing. A trial deletion of the signature gate fails the test ("no trusted key" granted a row). A trial deletion of the domain gate passes, because the hashed sink `import_attested_replayed_oleans` refuses non-trusted domains itself: the domain check is defense in depth.
- `snapshot_record_plan_selects_only_flagged_trusted_kernel_audited_modules`: each gate closed alone selects nothing; the grouping is unchanged. A trial deletion of the negative-control gate fails it.
- The existing dep-cone authority tests (`test_dep_cone_*`) and pack import tests run unchanged against the extracted code.

**Residual (not changed here).** Which modules carry `record_replay`/`record_audit` flags in their `ModuleAuditAuthority::Snapshot` is set by the batch orchestration in `module_builder/host_effects.rs`, five constructors near lines 4065–4393. Each sets a flag only after a hashed replay or audit exec returned `Ok`, but the orchestration itself is unhashed. Likewise, the native scheduler decides which steps count as accepted (the `Ok(Some)` arm). The same extraction applies: one hashed constructor for snapshot authority from a passed exec. Proposed next, with #896.

**Mutation tests (on this branch):**
- `verifier_boundary_extracted_helper_is_flagged_then_bound` reproduces the #896 pattern on a synthetic crate:
  - the tripwire names the extracted helper;
  - while the helper is uncovered, an acceptance edit inside it keeps the boundary digest (the gap);
  - once it is an item, the same edit changes the digest, and an edit of an unrelated function does not.
- `db::tests::authority_rows_follow_every_verifier_boundary_item`, end to end on a real store:
  - records replay, audit and import-cone rows;
  - an edit inside each hashed entry (123 now: 122 Rust items plus the whole-file Lean spec) makes all three rows miss;
  - edits outside every item of every boundary file keep all three.
  The test iterates the live boundary, so items added at integration are mutation-tested automatically.

## 5. Stage 1 results (frozen `7fc24dd`, lean.ci `xlarge`, `$0.54`)

**Settlement.**
- The provider state is `reaped`; the VM is destroyed and the ledger closed at `$0.54`. There will be no paid retry before review.
- Settled Phase 2 figures: through 11:20:28Z, **15,866/15,930 replay rows and 0 audit rows**. The 819 is the gate's selection only.
- Sanitized partial evidence: `benchmarks/exp_c05_stage1_evidence/` (see `PROVENANCE.md` there). It holds the Director's reconstruction from persisted events: `partial.json` (from the phase0/phase1/stall `rj.py` inputs), `observations.json` (including the seq 299 72/72 and 15/15), `dlog.c` and `compile.txt` (seq 221), and `gtime.py` (seq 336).
- The Director's original hashes are recorded alongside the sanitized ones. `dlog.c` and `gtime.py` match an independent recovery byte for byte.
- The original `results.json`, `libdlog.so` and `logs.tar.gz` are unverified.
- Results path: the seq 30 harness rewrite and the seq 31 `R = "$W/results.json"` show that every result write went to progc5.

**Custody.** Provider harvest failed for every path (`harvest_provider_output_missing`), and lean.ci reaped the VM at about 11:25Z, 3 h 14 min before its TTL. Every number below comes from the worker's persisted mission events. `benchmarks/exp_c05_stage1_receipt.json` is the compact reconstruction (sha256 `38e288ca…b012`) and lists the event sequence numbers.

| Phase | Result |
| --- | --- |
| 0 | Capacity: 16 vCPU, 64.3 GiB; job scope `memory.max` 50.23 GiB, `memory.high` 45.21 GiB, no swap. Build 70 s (binary `d37cec85…`); `lake build` 31,853 jobs; 32 worktrees |
| 1 | Unit set 72/72; `p5_cow_zygote_pool` 15/15 |
| 2 | **Incomplete**: stalled at the job scope's `memory.high`, then the VM was reaped |
| 3–5 | Not reached |

**Phase 2: cold attach, classic replay.** It started at 10:54:21Z.

**Gate.** 15,930 modules; hygiene took 12.1 s. **819 modules were selected for policy audit.** That is the gate's selection: no audit row had completed when replay stalled, since audits follow replay. D04-05's effect is confirmed only at the selection level.

**Plan.** 498 slices; budget 34,719 MiB; children admitted within 17,359 MiB; heaviest estimates 4,799 / 4,145 / 4,049 MiB.

| Point | Replay rows | Audit rows | Anon | Max children | Largest child |
| --- | --- | --- | --- | --- | --- |
| Minute 5 (11:00Z) | 1,338 | 0 | 3.52 GiB | 5 | 7.49 GiB |
| Minute 16 (11:10Z) | 15,866 | 0 | 37.28 GiB | 8 | 31.3 GiB |
| **Phase-wide peak** | 15,866 (frozen from ≤ 11:10:45Z to ≥ 11:20:28Z) | 0 | **44.48 GiB** | **8** | **34,081 MiB** HWM |

Phase-wide memory peaks:
- the attach cgroup peaked at 46,069 MiB and the job scope at 46,304 MiB, against `memory.high` 46,295 MiB (45.21 GiB);
- the job scope logged ≥ 1,063,111 high events; the attach cgroup logged 0 high and 0 max events;
- PSI full avg60 reached 56.08;
- OOM kills: 0; `bad_alloc`: none.

The largest child was pid 177111, a slice headed by `Mathlib.MeasureTheory.Measure.TotalVariation.Defs`, `Probability.Kernel.WithDensity` and `Probability.Kernel.RadonNikodym`. Its observed HWM was **34,081 MiB (33.28 GiB)**, 7.1× the heaviest estimate.

**Slice size: about 32 modules (inferred).** The full argv was never retrieved, so this is an inference, not a measurement:
- the worker measured `wc -w` = 34 on pid 177111's cmdline (seq 573/574);
- at `7fc24dd`, `audit.rs:2116-2117` builds the closure child as the binary, then `--kernel-replay-closure`, then one argument per module;
- 34 − 2 = 32 modules, which matches the 64 modules still remaining across the two live children (15,930 − 15,866). The second was a `TauCeti.NumberTheory.ClassFieldTheory…` slice at 11,876 MiB HWM.

**Findings.**
1. **D3 cost model (R-16 follow-up).** Per-slice estimates come from `.olean` sizes, and one slice of about 32 modules (inferred, above) peaked at 34,081 MiB. Its estimate was below a quarter of the budget, so the heavy-slice split into runs of 4 never applied. Admission kept live anon (44.5 GiB) above its own 34.7 GiB budget because it admits on estimates rather than observed RSS. Two children then held the cgroup at `memory.high`: replay stopped advancing, with no kill and no error. That is the infeasible-memory STOP class, by stall rather than OOM.
   Candidate fixes for Stage 2:
   - admission on measured RSS (or a per-module RSS table recorded from replay);
   - a slice-size cap of 1 for modules above an RSS threshold;
   - a stall detector (no rows within N minutes while pinned at `memory.high`) that fails the slice and re-plans it alone.
2. **The rate before the stall is a new data point.** The run reached 15,866 rows in about 16 min (about 990 rows/min, against about 82 in EXP-C04 classic D3 v2). It is not comparable as a completion time, because the last 64 modules never finished.
3. **Infrastructure.** lean.ci harvest was unavailable, and the reap came 46 min after T0. The next brief must print a compact `results.json` with its sha256 in the transcript after every phase (it was planned, but my receipt notes arrived only between the worker's turns).

## 6. D05-01: memory admission on observed RSS, with preemption (local; no VM; for review)

> **HOLD (Director) on `85b0d53`, repaired locally in §6a.** In this version, a slot selected for preemption made *any* attempt `ReplayPreempted` (`audit.rs:2423`), even when the kill was not delivered, or when the child had already exited with a real rejection or I/O error. It also killed by pid with a cmdline-only ownership check. The table below describes `85b0d53` as it was.

**What Stage 1 showed.** The two final slices were admitted on estimates (4,799 + 4,145 MiB, inside the 17,359 MiB anon share) and grew to 34,081 and 11,876 MiB. Admission charged each child its estimate for life, so nothing reacted. The pair held the cgroup at `memory.high`, and replay made no progress, with no kill and no error.

**Change.**

| Part | Behaviour |
| --- | --- |
| Charge | Each admitted slot is charged the larger of its estimate and its child's peak observed anonymous RSS (`RssAnon`, sampled every 500 ms). A grown child holds the budget it really uses and keeps newcomers out. |
| Preemption | When two or more children run and their charges, plus reserved and resident memory, exceed the whole replay budget (34,719 MiB in Stage 1), one victim is killed (`SIGKILL` to its process group, and only if `/proc/<pid>/cmdline` is still a `--kernel-replay` child). The anchor, the largest charge, keeps running, as it would alone. The victim is the youngest other child; there is one victim at a time. A child running alone is never preempted, as before. |
| Preempted attempt | No verdict: nothing is recorded, nothing is reported as a failure, and the exit status is forgiven. The slice is set aside and replayed after the parallel phase, one at a time, with nothing else running, so it is never preempted twice and each slice runs at most twice. If a solo run fails, the existing closure fallback (each module alone) applies. |
| Calibration | A slice whose observed peak exceeded its estimate logs both numbers, as data for a per-module cost table. |
| Opt-out | `TURBO_LEAN_REPLAY_PREEMPT=0`. Untrusted replay is single-worker and unaffected. |

The parallel scheduling loop moved into `drive_replay_slices`, a generic driver that is now a hashed boundary item. It is the same loop as before: first error cancels; each successful slice is recorded once, on the calling thread; recording stops after a recording error; panic safety is unchanged. A spawn hook (`run_command_with_timeout_pinned_fd_observed`) exposes the child's pid to the sampler.

**Tests.**

| Test | What it checks |
| --- | --- |
| `observed_rss_charges_the_slot_and_blocks_admission` | Using the Stage 1 numbers, a child at 34,081 MiB keeps newcomers out. |
| `preemption_keeps_the_largest_child_and_takes_one_younger_victim_at_a_time` | The Stage 1 pair keeps the 34,081 MiB child and preempts its 11,876 MiB sibling. No preemption below the threshold, alone, or when disabled. |
| `driver_replays_the_stage1_tail_without_coresident_peaks` | The real driver on the simulated Stage 1 tail (two heavy slices plus six small, 4 workers): every slice recorded exactly once, only from a successful attempt; the 34 GiB slice never preempted; the sibling preempted and replayed after the parallel phase; at most 2 attempts per slice; no co-resident completion. With preemption off, the two heavy slices run side by side to their peaks. The simulation has no memory ceiling, so there they complete; **on the VM they did not complete**: the same co-residence pinned the job scope at `memory.high` and replay stalled (§5). That stall is what the stall stop (§6a) addresses. Passed 5 of 5 repeats. |
| `driver_fails_closed_on_errors_and_never_records_a_preempted_attempt` | A rejection still cancels the run, and no later slice is recorded. A preempted slice is recorded once, after its solo replay. |
| `preemption_kill_reaches_only_kernel_replay_children` | On real processes: the RSS sampler works, and the kill refuses a non-replay process. |

Regression: the unit suites pass 197/197 (verifier, mutation, closure, scope, spine, admission, authority, replay), and `p5_cow_zygote_pool` passes 15/15 with real replay children running through the new driver. The tripwire now pins 116 names: 96 with body digest and 20 name-only.

### 6a. D05-01 repair (after the HOLD): verdicts preserved; cancellation through the owning wait loop; stall stop; preemption off by default

| Defect in `85b0d53` | Repair |
| --- | --- |
| A selected victim made any attempt `ReplayPreempted` | `attempt_outcome` returns `ReplayPreempted` **only** when the cancellation was delivered **and** the reaped child terminated by `SIGKILL`. Success, a real rejection, a crash, an I/O error and a timeout all stay the attempt's actual result, even when a cancellation was requested or delivered. |
| The sampler killed by pid; ownership rested on a `/proc/<pid>/cmdline` check | Cancellation is a request on the slot's `ChildCancel` token. The **owning wait loop**, the only code holding the child unreaped (so its pid and process group cannot have been reused), delivers `SIGKILL` to the child's process group once per child and records whether `kill` succeeded. The sampler never signals; the pid is telemetry only. `kill_replay_child_group` is removed. |
| No answer to a stall | **Stall stop, on by default** (`TURBO_LEAN_REPLAY_STALL_STOP=0` disables it; window `TURBO_LEAN_REPLAY_STALL_WINDOW_SECS`, default 120 s). Every 5 s the monitor samples three things. **Effective ancestor pressure:** `memory.events` `high` summed over the replay cgroup and every ancestor, so a rise anywhere counts, plus the largest PSI `full avg10`. **Completions.** **Children's cumulative user CPU** (`/proc/<pid>/stat` utime). A stall is sustained pressure plus no progress over the window (`stall.rs`, the same detector as the Stage 2 model). On a stall the run **stops**, a single child included: the stall error is set first, every child is cancelled through its wait loop, reaped and released, nothing is retried and nothing is recorded for the stalled slices. Single-worker runs now go through the same monitored driver. |
| Preemption on by default | **Off by default pending evidence** (`TURBO_LEAN_REPLAY_PREEMPT=1` enables it). When enabled, a cancelled slice replays after the parallel phase in a monitored one-worker pass; a second cancellation there is a fail-closed error. |

**Tests (repair).** 31 tests, which passed 6 of 6 repeats.

| Test | What it shows |
| --- | --- |
| `owning_wait_loop_cancels_only_what_it_killed` (real processes) | A delivered cancel ends in `SIGKILL` and is cancelled, and the child is reaped (`ECHILD`) before the slot is released. A **failed delivery** leaves the child's real success. An **I/O error** (spawn failure) stays an error. A `SIGKILL` we did not deliver, and a rejection after a delivered request, stay failures. **Race:** 30 requests timed against a fast `exit 3`: either the rejection stands, or the child really died of our delivered `SIGKILL`, never a real exit turned into a cancellation. |
| `driver_preserves_a_rejection_that_raced_a_cancellation` | With preemption on, a slice cancelled by request that ends with a real rejection fails the run with that rejection; it is not replayed and not recorded. |
| `stall_stop_cancels_a_single_stalled_child` | With 1 worker and with 3 workers: a stall error, every child cancelled, nothing retried or recorded, no slot left. |
| `stall_stop_leaves_slow_healthy_work_alone` (controls) | A long child without completions is left alone with no pressure, with pressure but user CPU advancing, and with no pressure telemetry (well past the window in virtual time). |
| `driver_concurrent_cancellation_has_no_deadlock_and_no_stale_rows` | Correctness failure during cancellation: 10 s watchdog, all slots released, only successful attempts recorded. |
| `preemption_keeps_the_largest_child_and_requests_one_younger_cancellation_at_a_time` | Requests only; never the anchor; one at a time; never a lone child; off by default (environment). |
| `ancestor_pressure_sums_events_and_takes_the_largest_psi` | The ancestor walk on a fake cgroup tree; a tree without files gives no telemetry. |

**Classifier repair after the HOLD on `da820ad` (production).** `run_replay_slice` used to replay each member alone after **any** closure failure: a rejection, an unexplained `SIGKILL`, anything. That re-ran correctness failures, and it could bypass a closure-level rejection (for example a collision between members) by replaying the members apart. Now the closure child's end is classified with `recovery::classify`. OOM evidence comes from the ancestors' `oom_kill` counters read at spawn and at reap. Only `Resource` takes the per-module path. Any other class fails the slice with the closure child's own error: the slice's modules (first 8) and the kernel's reason, marked "not retried".

The end-to-end test `test_kernel_replay_closure_argv_and_per_module_retry_ladder_end_to_end` was updated to the new semantics:
- a rejection is not retried (only the closure child runs);
- an unattributed `SIGKILL` is unexplained: it fails, is not retried, and stays in the failed-child ledger;
- an allocation failure is a resource failure: replayed per module and recovered.

The verifier boundary hashes the classifier, its markers, `impl ChildEnd` and `impl OomEvidence` (106 entries). The tripwire pins 140 names (118 + 22). The stall test's slow-healthy control now derives the fake children's user CPU from the virtual clock: it had flaked under load, because real-time CPU met a virtual monitor clock. Unit suites 224/224; `p5_cow_zygote_pool` 15/15; the focused tests (38) passed 6 of 6 repeats.

**Policy-audit repair (Director decision; separate delta).**
- **Classification.** `audit.rs` used to bisect every multi-module audit failure. The child's raw output is now classified before any formatting, by `classify_audit_attempt` (hashed):
  - a structured JSON reply is a verdict: a pass, or terminal;
  - with no structured reply, `recovery::classify` decides: only an allocation failure with no rejection is `Resource`;
  - spawn, transport and timeout errors are terminal.
- **Retries.** Only `Resource` is retried on halves. "Capped" now comes from that classification plus the applied cap, not from matching formatted text. The whole-batch cap attribution, the child-exit ledger (forgiven only after recovered halves) and all-or-nothing publication are unchanged.
- **Never retried:**
  - a structured rejection; violations; an invalid OK reply or module list;
  - failing diagnostics;
  - a timeout; an unexplained signal;
  - a spawn or transport error.

**Sibling roots (`App.MainA`/`App.MainB`, each with `main`).**
- **Audit path.** The worker's own `auditModuleSlice` already isolates such roots before any verdict: when importing the whole batch fails, it audits the halves in fresh child processes and validates every child reply strictly. That path is unchanged.
- **Replay path: a regression of mine, now fixed.** `ba0bf31` (no per-module replay after a closure rejection) had made the sibling-`main` replay fail with ``App.MainB` redeclares closure constant `main``. My regression filters did not include that test's name; the full `zygote::` run found it. It is fixed with a **typed, batch-only incompatibility** reported **before any replay**:
  - `sliceIncompatibility` (`ZygoteWorker.lean`) looks for two slice members, neither in the other's import closure, declaring the same name differently (not identical copies, not duplicate theorems).
  - The classic closure child then prints one JSON line, `{"slice_incompatible":{first,second,constant}}`, and exits 3 without replaying anything.
  - `replay_slice_incompatibility` (hashed) accepts exactly that form: exit 3, a single line, two distinct members of the slice, and no rejection marker. Only then are the members replayed apart, each with its own verdict.
  - A collision with a module of the declarer's own import closure stays a validator error. There is no generic stderr matching.

**Tests.**

| Test | What it shows |
| --- | --- |
| `test_audit_batch_retries_only_evidenced_resource_failures` (fake auditor; each member passes alone) | rejection, violations under `ok`, wrong module list, non-JSON, rejection mixed with an allocation marker, unexplained `SIGKILL`, timeout: one child run each, never retried. Allocation failure: retried on halves and passes. Spawn failure: an error, nothing ran. |
| `test_uncapped_outer_death_is_terminal_and_never_bisected` | replaces the old nested-cap expectation: an outer death without allocation evidence runs once and carries no cap attribution |
| `replay_slice_incompatibility_is_typed_and_narrow` | wrong exit code, rejection marker, extra output, a module outside the slice, the same module twice, extra keys and untyped text are all refused |
| `test_audit_compiled_modules_bisects_colliding_root_main_modules_across_processes` (real worker; trusted, untrusted and the `sorryAx` control) | passes again |

**Results.**
- Full `zygote::` tree: everything passes except two Git-version tests (`tracked_files_in_*` need Git ≥ 2.46; the host has 2.43).
- Other suites: 123/124; the one failure is the `bwrap`-gated `test_dep_cone_publish_install_and_untrusted_build`.
- `p5_cow_zygote_pool` 15/15. The daemon tests pass on a rebuilt binary.
- Verifier boundary: 108 entries, now including `classify_audit_attempt` and `replay_slice_incompatibility`; the Lean change is hashed through the embedded worker modules. Tripwire: 140 names, 117 with body digest and 23 name-only.

**Open (policy-audit path), superseded by the repair above.** `audit_compiled_module_batch…` bisects a failing audit batch into halves and then single modules on any failure; per `error_names_definite_memory_cap`, "a SIGSEGV or SIGKILL with no allocation signature takes the plain bisection path". That path also retries unexplained and correctness failures. It awaits a decision.

**Second review (on `85b0d53`), also repaired.**

| Finding | Repair |
| --- | --- |
| The RSS sampler was gated on `preempts()`, so turning preemption off also stopped admission charges and calibration. The deferred serial retries ran unsampled. (`f8df332` still gated the monitor on preemption **or** the stall stop.) | The monitor thread now **always** runs, in both the parallel and the solo (serial retry) pass. Observation, meaning admission charges and calibration, is unconditional. Preemption and the stall stop are gated separately. |
| `preemption_victim` chose the anchor over all slots, reservations included. A larger slot without a live child could become the anchor and select the **sole** running child. | The victim rule now needs **≥ 2 live owned attempts** (slots whose child is running, with a pid set by the owning spawn hook). The anchor and the victim are chosen among those only. Reservations (admitted slots with no live child, before spawn or between children) still count toward the total but are never the anchor or the victim. A lone live attempt is never preempted, whatever reservations stand beside it. |

Tests:

| Test | What it shows |
| --- | --- |
| `preemption_ignores_reservations_without_a_live_child` | One live attempt beside a larger reservation is never selected. With two live attempts, the anchor is chosen among them. A between-children slot is not a candidate. |
| `observation_runs_without_preemption_or_stall_stop` | Observation-only growth: a child grown to 30,000 MiB keeps the next slice out until it ends, and its slot records the peak. |
| `serial_retry_is_observed_and_stall_monitored` | The solo retry is charged its RSS, and a stall during it stops the run: no third attempt, nothing recorded. |

The first two **fail on the old logic** (checked by temporarily restoring it: the sole live attempt was selected, and observation stopped); the third guards the monitored solo pass that replaced `85b0d53`'s unsampled loop. The admission, stall and model tests (34) passed 6 of 6 repeats. The tripwire's names are unchanged; only its digest moved (the victim body), now re-pinned.

**Regression.** Unit suites 219/219 after the second review (216/216 after the first); `p5_cow_zygote_pool` 15/15 (real replay children through the repaired driver). One unrelated test, `test_dep_cone_publish_install_and_untrusted_build`, fails on this host's fail-closed sandbox gate because `bwrap` is not installed.

**Verifier boundary** (101 entries) now hashes `attempt_outcome`, `drive_replay_pass`, `impl ChildCancel` and the owning wait loop (`run_command_with_timeout_pinned_fd_observed`). The tripwire pins 135 names: 114 with body digest and 21 name-only. `StallDetector::observe` was renamed `assess` so that `MemoryAdmission::observe` keeps its body digest.

**What this does not establish.**
- Whether the inferred ~32-module slice (HWM 34,081 MiB) completes alone under 45 GiB. On the VM it held flat at 34,078 MiB while throttled.
- Whether smaller slices (for example 4 modules, or singletons) would have lower peaks. That depends on where the RSS goes, which only a VM run with the new calibration logs can show.

A Stage 2 VM would test both. It needs Director review first; no paid retry has been made.

## 7. Stage 2 proposal: memory control (local model and tests only; for review before any paid work)

**Status.** This is a deterministic model (`zygote/replay_model.rs`, test-only, not wired into replay) plus tests on real driver code. There is no VM and no spend. D05-01 (`85b0d53`, §6) is an interim mechanism; §7.8 lists what Stage 2 changes in it.

**Corrected Stage 1 fact.** The earlier "one 4-module slice needed 34 GiB" was unsupported and is withdrawn (§5). The evidence: the stalled child (pid 177111) held a slice of **about 32 modules**. This is inferred, because the full argv was never retrieved: `wc -w` = 34 on its cmdline at seq 573/574, and `audit.rs:2116-2117` at `7fc24dd` builds binary + `--kernel-replay-closure` + one argument per module. Its observed HWM was **34,081 MiB (33.28 GiB)**. Its estimate was below a quarter of the budget, so the 4-module heavy split never applied.

### 7.1 Separation

| Layer | Decides | Inputs | Never does |
| --- | --- | --- | --- |
| Prediction | A slice's expected peak: the closure-size model, raised to a calibrated observed peak when one is known (`predict_mb`) | `.olean` closure bytes; D05-01 calibration log (observed vs estimated) | read live memory |
| Admission | Whether a child may start now (`admit`) | effective capacity over all ancestors (§7.2); predictions; realized per-child memory | kill anything |
| Recovery | What to do with running children that stall or fail (`StallDetector`, `stall_victim`, `classify`, `Ladder`) | pressure telemetry, completions, user CPU; child exits | admit children beside a solo retry |

### 7.2 Capacity: every ancestor (corrected after the Director's probes on `da820ad`)

For each level from the job scope up to the root that has a limit:
- **limit** = min(`memory.high`, `memory.max`);
- **consumed** = `memory.current`: every page charged to the level, counted once, kernel charges included;
- **headroom** = limit − consumed.

The proposal summed `memory.stat` `anon` + `file_mapped` + `shmem`, which double counts. The Director measured a live 32 MiB `MAP_SHARED` anonymous mapping: it raised `file_mapped` 0.25 → 32.25 MiB **and** `shmem` 0 → 32 MiB, and both reverted on close. So consumption is now conservatively `memory.current`. Reclaimable page cache counts as consumed: admission is stricter, never an overcommit.

The effective headroom is the smallest, and that level binds; siblings under a shared parent count this way. An operator budget competes as one more level, charged with the job scope's `memory.current` when known. Stage 1 had the job scope and its parent slice both at max 53,934,419,968 B and high 48,540,975,104 B, with every level above at `max`.

### 7.3 Admission: reservations for starts, held apart from consumption

A child predicted at *p* starts only if everything already charged, plus *p*, fits the binding headroom:

| Base | Charged besides *p* |
| --- | --- |
| **Job counters contain the children** (a cgroup level, or the operator budget charged with the job's `memory.current`) | starts' reservations Σ max(0, pᵢ − ownᵢ) + reserved budget. Realized memory and the resident spine are already in `memory.current`. |
| **No job counters** (operator budget alone, `MemAvailable`) | Σ max(pᵢ, ownᵢ) + resident + reserved: every child at least its prediction **or** its observation |

- A child without per-child telemetry keeps its whole prediction reserved.
- Nothing running: the child is admitted alone, bounded by the cgroup and the stall stop.
- The Director's second probe: `effective_capacity(None, Some(1000), None)` with a running child {prediction 800, observed 800} admitted 800 more, because realized bytes were subtracted though no base contained them. Now 200 fits and 201 does not.
- Production `MemoryAdmission` already charges each slot max(estimate, observed) and never subtracts.

### 7.3a A start with nothing of ours running: unknown capacity versus measured zero headroom (Director)

The model admitted a first start unconditionally, so with `high` = `current` = 1000 MiB a first 800 MiB start was admitted. Unknown capacity is not zero headroom, and zero headroom is not unknown.

- **Committed memory** for this decision is `memory.current` − `memory.stat` `inactive_file`. That is the cheaply reclaimable file LRU, a disjoint subset (shmem sits on the anon LRU); every kernel charge stays counted. Page cache from reading the closure therefore never blocks a start. Admission beside running children keeps the conservative `memory.current`.
- **Idle headroom** is the smallest (limit − committed) over the limited ancestors. An explicit operator limit is known even without counters, so a prediction above it is exhausted. `MemAvailable` also counts as known. No readable limit at all means `None`, capacity unknown, and then the start goes ahead alone, bounded by the cgroup, `RLIMIT_DATA` and the stall stop, as before.
- **Known headroom below the prediction:**
  - **model:** wait (bounded, rechecked every tick, `max_start_wait_s`), then split the unit into halves, then stop at a singleton as *infeasible at this capacity*, naming the module;
  - **executor:** `MemoryAdmission::acquire_bounded` waits on the condition variable, rechecking until `TURBO_LEAN_REPLAY_START_WAIT_SECS` (default 60) expires, then reports `Exhausted`. The driver stops the run with that error and no child started. A production split arrives with the §7.8 ladder port.
  - **both:** cancellable, never holding a slot while waiting, so no scheduler deadlock. An unknown-cost estimate still starts alone.

Tests:

| Test | What it shows |
| --- | --- |
| `a_start_alone_distinguishes_unknown_capacity_from_exhausted_headroom` (model) | `high` = `current` = 1000 refuses 800; unknown capacity starts; reclaimable cache does not block; operator limit; `MemAvailable`; a tighter parent binds |
| `model_waits_for_exhausted_capacity_then_starts` | release during the wait → start, with no split |
| `model_splits_into_exhausted_capacity_when_halves_fit` | one split; halves serial; atomic commit |
| `model_stops_when_even_a_singleton_cannot_fit_exhausted_capacity` | 8 → 4 → 2 → 1, infeasible stop, no start, no record, bounded |
| `stall::tests::ancestor_idle_headroom_uses_limits_current_and_reclaimable_cache` | the production probe on a fake cgroup tree |
| `idle_start_into_known_exhausted_capacity_waits_then_reports` (executor) | exhausted after the bounded wait; fits; unknown estimate; released while waiting; unknown probe; cancellation |
| `concurrent_idle_starts_into_exhausted_capacity_never_deadlock` | two waiters, both `Exhausted`, no slot left |
| `driver_stops_instead_of_starting_into_exhausted_capacity` | no child started, nothing recorded, the error says why |

Results: full `zygote::` tree 314/316 (only the Git ≥ 2.46 environment tests fail), `p5_cow_zygote_pool` 15/15 (on this host's real cgroup the probe never blocks a genuine start). Tripwire re-pinned at 142 names (119 + 23).

### 7.4 Missing telemetry

| Missing | Fallback |
| --- | --- |
| cgroup tree or limits | operator budget, then `MemAvailable`, then *unknown*: count-only, with slices predicted at ≥ 4,096 MiB run alone. Without job counters every child is charged in full (§7.3). |
| per-child memory | the whole prediction stays reserved; the stall anchor is chosen by prediction |
| per-child **user CPU** (any running child unreadable in any sample) | **no stall verdict** (undiagnosable): unknown progress is not zero progress. The replay timeout bounds. |
| PSI **or** `memory.events` | stall window doubles (2 × 120 s) |
| PSI **and** `memory.events` | undiagnosable; the replay timeout bounds |
| `memory.events` `oom_kill` | a `SIGKILL` without owned delivery is **unexplained**, never retried (§7.6) |
| change of pressure-counter scope, of pressure sources, or a counter going backwards | the stall window restarts |

### 7.5 Stall diagnosis: pressure plus *evidenced* no progress

**Telemetry review of `f8df332` (Director).** In `f8df332`, `utime_known` latched true after the first good read (`audit.rs:2115–2131`). Later missing reads, of part of the live set or of a changed pid, silently reused stale cumulative ticks and could stop healthy work. In `stall.rs:88`, missing CPU counted as no progress, with 100 Hz hardcoded. `be3d5b1` already required every running child to be read each sample, turned missing CPU into `Undiagnosable`, and used `CLK_TCK`. The repair now goes further:
- The monitor reports the **identity of the live set**, `(slot, pid)` pairs, with the **absolute** user ticks of exactly that set, read in this sample. The cumulative per-pid map is removed.
- The detector **restarts its window** on:
  - a gap (any member unreadable);
  - a sample with no running child;
  - a different live set (a child started or ended, a changed or reused pid);
  - ticks going backwards;
  - a change of pressure-counter scope, of sources, or a backward counter.
- So ticks of different processes, or from before a gap, are never compared.

Regressions:
- `stall::tests::telemetry_loss_after_good_samples_restarts_the_window`: the Director's case, a partial live set after good samples, then a full window needed after the gap.
- `stall::tests::live_set_changes_and_empty_sets_restart_the_window`: pid change, ticks back, empty set.
- `memory_admission_tests::stall_stop_survives_telemetry_loss_after_good_samples`: the real driver, paced by the virtual clock. Readable → gap with a pid change → readable again, each stretch under the window; the run is never stopped, and the `f8df332` latch would have stopped it.

Results: unit suites 231/231, `p5_cow_zygote_pool` 15/15, focused 45 tests 6 of 6 repeats. Tripwire digest re-pinned (the `assess` body; names unchanged).

**Idle samples (Director probe `c05-1420-probe.rs`).** The probe: t = 0..120 s, step 10, fixed scope, `high` = t, PSI 30, user CPU `Some(0)`, no completions, no running child until one appears at t = 120. On the probed candidate this was `Stalled` on the first live sample, because idle samples accumulated. On this branch, since `6132bc7`, a sample with no running child (or no live set) clears the history and is never stored, and a stall needs a full window of live samples.

The driver now also reports no CPU at all when nothing runs (previously `Some(0)` from an empty set, with `all_read` true).

Regressions:
- `stall::tests::idle_samples_never_count_toward_a_live_window`: the exact probe sequence. Not stalled at 120 s nor before 240 s; stalled at 240 s; inconsistent idle samples count too.
- `memory_admission_tests::stall_stop_ignores_periods_without_live_children` (real driver): 300 s of a reservation without a live child under pressure, then a live child for under a window. Never stopped.

Full `zygote::` tree 306/308 (only the Git ≥ 2.46 environment tests fail), `p5_cow_zygote_pool` 15/15.

Over a full window (120 s), a **stall** requires all of:
1. **Sustained pressure.** Either `memory.events` `high` (summed over the ancestors, with a fixed scope) rose between every pair of consecutive samples, or PSI `full avg10` ≥ 20% in every sample.
2. **No completion.**
3. **Evidence of no user progress.** The children's user CPU is known for every running child in every sample, and advanced less than 10% of one CPU per running child. Ticks are in real `sysconf(_SC_CLK_TCK)` units, not an assumed 100 Hz.

| State | Condition | Action |
| --- | --- | --- |
| Progressing | completions in the window | none |
| SlowHealthy | no completions and no sustained pressure (or the window has not yet filled) | none |
| Pressure | sustained pressure but user CPU advancing | none |
| Undiagnosable | no pressure source, **or** sustained pressure with user CPU unknown | none (timeout bounds) |
| Stalled | all three above | stop (production), or recovery (model) |

The Director's third probe: missing `children_utime` with sustained pressure gave `Stalled` at 120 s. It now gives `Undiagnosable` at any window length.

### 7.6 Recovery: cancel, reap, release; bounded and resource-only

**Victim.** With two or more children, the youngest child other than the anchor. The anchor has the largest realized memory, or the largest prediction without telemetry, and keeps running as it would alone. A lone stalled child is itself the victim.

**Cancellation order.**
1. `SIGKILL` its process group (only if `/proc/<pid>/cmdline` is still a `--kernel-replay` child).
2. `waitpid` (reap).
3. Only then release its admission slot and classic permit.
4. Ladder bookkeeping.

On a stop (correctness, timeout, unexplained, or infeasible), every running child is cancelled, reaped and released before the run returns its error, and nothing is recorded afterwards.

**Failure classes (`classify`).** Corrected after the Director HOLD on `da820ad`: the earlier table let a recovery request turn `exit 1` + "kernel exception" into `Resource`. One production classifier (`zygote/recovery.rs`) now serves both the model and the replay executor. It does not even take "requested": a request never overrides a child's actual end.

| End | Class | Retried |
| --- | --- | --- |
| timeout | Timeout, whatever was requested or observed | never |
| exit 0, clean diagnostics | success, even after a requested or delivered cancellation | — |
| exit 0, failing diagnostics | Correctness | never |
| non-zero exit with a rejection marker (`(kernel)`, `[TurboLean.ReplayValidator]`, `[TurboLean.KernelGate]`, `uncaught exception`, …) | Correctness, **also when mixed with an allocation marker** | never |
| non-zero exit with only an allocation marker (`std::bad_alloc`, `out of memory`, …) | Resource (the child's own evidence) | bounded |
| other non-zero exit | Correctness | never |
| `SIGKILL` delivered by the owning wait loop (confirmed owned cancellation) | Resource | bounded |
| `SIGKILL` with **attributable** OOM evidence (`memory.events` `oom_kill` rose between spawn and reap at a level containing the child) | Resource | bounded |
| any other `SIGKILL`: failed delivery, no `oom_kill` rise, **or missing `memory.events`** | Unexplained | never |
| other signals | Unexplained | never |

**Second probe (Director, `c05-1359-probe.rs`).** Two issues, both repaired:
- **Shared-level OOM is not attribution.** With the attempt's scope at `oom_kill` 0 throughout and only a shared parent going 0 → 1 (a sibling's OOM), the summed ancestor counter rose, and the old code labelled an unrelated `SIGKILL` `Attributable`, hence `Resource`. Now `Attributable` comes only from an **attempt-private** counter (`OomEvidence::for_attempt`). Replay runs no attempt in a private cgroup, so production evidence is `Unknown` and an unowned `SIGKILL` stays unexplained and terminal; the replay path no longer reads ancestor `oom_kill` at all. In the model, a new `per_attempt_cgroups` flag (off by default, as in production) is the only way an OOM kill becomes attributable.
- **A rejection stands first.** `classify(Signaled(9), delivered, NotSeen, diagnostics_ok = false, "kernel exception: declaration type mismatch")` returned `Resource`. An explicit rejection marker, or failing diagnostics, is now `Correctness` before cancellation, OOM evidence, a timeout or an allocation marker. `attempt_outcome` no longer short-circuits a delivered kill: such a kill is a cancellation only if the child's own report classifies as `Resource`.

Tests:
- `a_shared_level_oom_never_attributes_a_kill`: the probe's cgroup tree.
- 5 new `race_table` rows: rejection plus delivered `SIGKILL`, rejection plus attributable OOM, rejection plus timeout, failing diagnostics plus delivered `SIGKILL`.
- `attempt_outcome_preserves_a_rejection_before_a_delivered_kill`.
- `model_retries_an_oom_kill_only_with_attributable_evidence`: shared events, no retry.

Results: unit suites 234/234, `p5_cow_zygote_pool` 15/15, focused 48 tests 6 of 6 repeats. The tripwire was re-pinned (140 = 118 + 22): `ancestor_pressure` left the replay path, and `OomEvidence::for_attempt` is inside the hashed `impl OomEvidence`.

**Hardening after the Director's review of `6132bc7`** (both counterexamples were open on that SHA and fixed in `8b9c349`):
- `OomEvidence::from_counters` is now private, as `from_private_counters`, reachable only through `for_attempt`. Shared-level sums can no longer be turned into `Attributable` anywhere in the crate. The summed ancestor field is renamed `Pressure::oom_kill_pressure` and documented as pressure, never attribution.
- **The actual wait path is tested on real processes** (`wait_path_keeps_rejections_and_unexplained_kills_in_the_ledger_and_never_retries`):
  - A child prints `kernel exception: declaration type mismatch`, then the owning wait loop delivers our `SIGKILL`. `attempt_outcome` keeps the failure (it is not a cancellation), the `SIGKILL` stays in the failed-child ledger (not forgiven), and the class is `Correctness`, never retried.
  - A foreign `SIGKILL` with no attempt-private OOM evidence is `Unexplained`, with the ledger kept.

  Full `zygote::` tree 315/317 (Git ≥ 2.46 environment tests only); `p5_cow_zygote_pool` 15/15.

**Classifier repairs after the Director's reviews of `f300836`, `4ec8a96` and `77bd468`:**
- **Provenance, not privacy** (review of `4ec8a96`: `for_attempt(Some(shared pair))` or a directly built `Attributable` still meant `Resource`). `OomEvidence::Attributable` now carries a witness, `AttemptPrivate`, whose field is private, so no code outside `recovery.rs` can build it. `for_attempt` takes an `AttemptPrivateOomCounter`, a type with no production constructor (only a `cfg(test)` fixture): replay never runs an attempt in a private cgroup, so production can only pass `None` (`Unknown`). A shared or summed counter cannot even be expressed as one. Test: `oom_evidence_needs_an_attempt_private_counter_and_a_rise` (it also source-checks that the only constructor sits in `recovery.rs` production code).
- **Strict replies** (Director `c05-1544-repair.patch`, folded): an audit reply permits resource recovery only with blank stdout; malformed stdout (`garbage`, truncated JSON, `"ok":"bad"`) with an allocation marker is terminal. The typed `slice_incompatible` reply is parsed strictly: `deny_unknown_fields`, no duplicate key, valid UTF-8, exactly one line. Tests: `director_invalid_reply_with_allocation`, `director_strict_incompatible`. One predicate, `audit_child_failure_is_resource` (boundary item), now serves the zygote audit executor and the native scheduler alike.
- **Native scheduler audit chunks** (`module_builder/host_effects.rs`, review of `77bd468`). Before: an ordinary failure bisected, `recover_failed_chunk` retried unmarked failures per module, `recover_capped_chunk` retried half errors, and a failed union replay fell through to per-dependency singles. A structured rejection, a kernel exception or a foreign `SIGKILL` on a 4-module chunk therefore came back as four passes with the ledger cleared. Now:
  - `run_audit_chunk_subprocess_inner` bisects only a resource failure. Any other failure (structured verdict, rejection, unexplained signal, spawn error) is wrapped in the transparent `AuditChunkTerminal` (it displays as the original error). A typed `CommandTimedOut` stays as it is, terminal by its type.
  - `recover_failed_chunk` and `recover_capped_chunk` never retry a terminal error. A terminal failure anywhere in a chunk (chunk, half, nested level or single) fails **every** module of the chunk, so no module keeps authority. Nothing is forgiven: the ledger keeps the failure.
  - A union replay error (now terminal: the §7.6 ladder runs inside it) fails the batch instead of falling through.
  - These functions and `parse_worker_audit_reply_with_csimp` are boundary items.
  - Tests:
    - Director `director_terminal_chunk_must_stop` (structured, kernel and foreign cases: no singles, nothing accepted).
    - `recover_failed_chunk_withdraws_recovered_child_crashes_from_ledger`, rewritten. An unexplained chunk `SIGKILL` is terminal with the `SIGKILL` kept. A terminal single fails its whole chunk. A resource-only single keeps per-module attribution.
  - Consequence: `test_speed2_warm_adopted_audit_failure_falls_back_before_dependent_starts` now recompiles the valid warm peer of a rejected candidate too (reuse 1 → 0). That is the cost of "no partial authority" (a performance cost, not a soundness one). The alternative, an "explained failure" rule (split for attribution only; a unit fails unless a sub-unit fails), keeps the reuse but grants partial authority. It is not adopted without the Director.

`recovery::tests::race_table` holds 24 rows covering requested or not, delivered or not, each end, OOM evidence, diagnostics and stderr. Residual limit: with several children running, an `oom_kill` rise is attributed to whichever child died of `SIGKILL` in that window; a coincidental foreign `SIGKILL` in the same window would be counted as memory.

**Ladder (`Ladder`), resource failures only.**
1. Parallel.
2. The whole slice alone.
3. Its halves alone, serially.
4. A failing half's singletons alone.
5. A singleton failing for resources while alone is **infeasible at this capacity**: stop the attach with that module named and no authority.

That is at most 2 + 2 + n child runs per slice. **Authority is atomic per slice**: recorded once, after every unit of the final rung passed, so a failed or cancelled slice leaves no partial authority.

**Ported to the executor (§7.8 item 3).** `Ladder`, `Rung` and `Step` moved from the test-only model into `zygote/recovery.rs` (`impl Ladder` is a boundary item). The model re-exports them, so the model and `kernel_replay_modules_exec_pinned` run one implementation. In the executor:
- **Parallel attempt.** A resource end (`classify` on the child's own end and report, or a delivered and observed admission cancellation) moves the slice's ladder to *whole slice alone*. With several workers the slice is deferred: its ladder and failed exit statuses are parked, and `drive_replay_slices` runs it in the one-worker solo pass. With one worker it is already alone and continues in place.
- **Solo pass.** The same ladder continues: whole slice, then halves, then a failing half's singletons, each alone. A singleton failing for resources alone stops the run as *infeasible at this capacity*, naming the module.
- **Any other class** stops at once with the child's own report and is never retried.
- **Ledger.** Failed exit statuses are forgiven only when the slice commits; a stop keeps them in the failed-child ledger.
- **Atomicity.** Authority is recorded once per slice, after its final rung passed.
- **Spine.** A resumed slice no longer goes back to the spine.
- **Typed batch-only incompatibility** (`slice_incompatible`) is isolation, not a retry: each member alone, and any member's failure is its verdict.

**Ladder repairs (Director HOLD on `f300836`/`4ec8a96`; Director model patch `c05-4ec8-model.patch`, ported into the production `Ladder`):**
- **Pending siblings are kept.** A capacity split moves the slice to serial parts (`SoloParts`). Before, after the split ABCD → AB | CD, a resource failure of AB replaced the queue with A, B, and the ladder committed without C and D.
- **Exact coverage.** `Commit` requires the modules that passed to equal the slice's modules, in order. Otherwise the step is `Fail("… coverage incomplete")`.
- **Bounded runs.** At most n + 4 runs per slice. Once only one run per unfinished module is left, multi-module parts run as singletons. Before, 8 modules with room for 1 took 16 attempts against a maximum of 12. Typed-isolation member runs count against the same budget in the executor.
- **Outside memory at the first start.** The model's idle `admit` charges outside memory: reserved, and resident unless the capacity already counts it. Before, 800 MiB plus 300 MiB resident was admitted under an operator-only limit of 1000 MiB. The simulator's split now moves the slice to the solo queue.
- **Executor.** A ladder limit (attempt budget, coverage) stops the run with a message naming the slice and the run count. A child's own verdict keeps its own report.
- **Tests:**
  - `director_capacity_split_preserves_pending_siblings`;
  - `director_split_resource_bounds`: every 2 ≤ n ≤ 32 and every capacity 1 ≤ fits < n give ordered coverage within n + 4 runs, and a last singleton is infeasible after exactly 8 runs for 8 modules;
  - `director_commit_requires_all_modules`;
  - `director_first_start_charges_outside`.

Tests on the real executor, through the argv spy (`test_kernel_replay_closure_argv_and_per_module_retry_ladder_end_to_end`):
- an allocation failure climbs closure → closure alone → `Rc.Base`, `Rc.Good` alone, then commits with the ledger cleared;
- every child failing an allocation stops after closure → closure alone → `Rc.Base`: infeasible, `Rc.Base` named, ledger kept, no further child;
- with two workers, a one-time allocation failure defers its slice, which runs again last and alone, and the ledger is cleared;
- the rejection and unexplained-kill cases are unchanged: one child, not retried.

### 7.7 Tests

All pass with no warnings. The two concurrency tests passed 8 of 8 repeats, each with 5 internal rounds.

**Regressions for the Director's three probes on `da820ad`:**

| Test | What it shows |
| --- | --- |
| `capacity_uses_memory_current_over_all_ancestors` | Consumption is `memory.current`, never a `memory.stat` sum (the `MAP_SHARED` case). `includes_children` holds only with job counters. |
| `admission_never_subtracts_realized_memory_the_base_does_not_contain` | The operator-only probe: 800 is refused, 200 fits, 201 does not. An observation above the prediction is charged. Resident and reserved memory are charged without counters. `MemAvailable` charges in full. |
| `stall::tests::unknown_cpu_progress_is_not_zero_progress` | Sustained pressure with unknown CPU is never `Stalled`, including one unknown sample in a window. |
| `stall::tests::window_restarts_when_the_counter_changes_scope` | Scope change, a counter going backwards, and a change of sources each restart the window. |
| `stall::tests::user_cpu_threshold_uses_clk_tck` | 50 ticks/s is progress at 100 Hz and no progress at 1000 Hz. |
| `model_telemetry_fallbacks` | Per-child CPU unreadable: no recovery, horizon reached. |
| `memory_admission_tests::stall_stop_needs_cpu_evidence` (real driver) | Sustained pressure with unreadable child CPU: never stopped; the slow child completes and is recorded. |

Results: unit suites 228/228, `p5_cow_zygote_pool` 15/15, the focused 42 tests passed 6 of 6 repeats. The tripwire digest was re-pinned (names unchanged: `assess` and `ancestor_pressure` bodies changed).

| Test | What it shows |
| --- | --- |
| `capacity_takes_the_smallest_headroom_over_all_ancestors` | binding level over ancestors (busy sibling), page cache not pinned, missing `memory.stat`, operator level, fallbacks |
| `admission_reserves_starts_without_double_counting` | the Stage 1 pair admitted on estimates, nothing beside the grown pair, unrealized remainders only, no telemetry, unknown capacity |
| `stall_requires_sustained_pressure_and_no_progress` | only after a full window; slow healthy; pressure with user progress; bursts; doubled window; undiagnosable; completions |
| `stall_victim_keeps_the_anchor`, `only_resource_failures_are_retryable`, `ladder_is_bounded_resource_only_and_atomic` | victim, classes, ladder bound (≤ 2 + 2 + n), no run after a correctness failure, atomic commit |
| `model_reproduces_the_stage1_stall_without_recovery` | two children growing after admission (34,081 / 11,876 MiB peaks, predicted 4,799 / 4,145, high 46,293 MiB) pin the scope until the horizon |
| `model_recovers_the_stage1_tail` | after one window B (the younger non-anchor) is killed, reaped and then released; A completes alone; B replays alone; both recorded once |
| `model_stops_on_an_infeasible_singleton` | the ladder walks to the singleton and stops; no partial authority; every child reaped and released |
| `model_never_retries_a_correctness_failure` | stop at once; the others cancelled, reaped and released; nothing recorded after |
| `model_leaves_slow_healthy_work_alone` | a 6,000 s slice and half-speed throttling are never cancelled |
| `model_telemetry_fallbacks` | no PSI (later, doubled window), no per-child RSS (anchor by prediction), neither pressure source (no action; the timeout bounds) |
| `driver_concurrent_cancellation_has_no_deadlock_and_no_stale_rows` (real driver, real threads) | correctness failure during preemption: returns within a 10 s watchdog, all slots released, records only successful attempts, never the rejected slice or a preempted attempt |
| `a_cancelled_child_is_reaped_before_its_slot_is_released` (real process) | when the runner returns from a killed child, `waitpid` finds no such child, and the slot is released only after that |

The tripwire's source scanner now skips `#[cfg(test)] mod x;` files, so the model's names cannot make production names ambiguous.

### 7.8 What Stage 2 changes in the code (after review, before any VM)

1. Replace D05-01's accounting (Σ per-child `RssAnon` against the replay budget) with §7.2/§7.3. D05-01 over-counts CoW-shared pages of spine forks and ignores siblings and ancestors.
2. Replace D05-01's threshold preemption with §7.5 stall diagnosis. Add the PSI, `memory.events` and per-child user-CPU sampler.
3a. **Production split before start, and operator-fallback parity (local, Director-approved shared closure-union approach).**
   - **Estimator.** `ClosureUnionEstimator` is the planner's estimator, now shared: any set of modules is costed from the `.olean` bytes of the union of their closures, memoized per module.
   - **Driver.** When a slice's start alone meets known exhausted headroom (`Acquired::Exhausted`), the driver calls a `split` hook instead of stopping. The executor parks the slice's ladder with `split_front_for_capacity` (serial parts) and defers it to the solo pass. A single module cannot be split, so it still stops as infeasible.
   - **Solo pass.** A parked slice is admitted there without a charge. `climb_slice_ladder` (hashed; the per-slice loop, extracted and unit-tested) gates **every** solo start with `MemoryAdmission::gate_solo_unit` and that unit's own estimate. The gate waits a bounded time, rechecking on the condvar's 500 ms timeout. Exhausted headroom splits the unit further, and a single module that still does not fit stops without being started. Solo retries after a resource failure are gated the same way (exhausted capacity per retry).
   - **Operator fallback.** When the cgroup probe reports no capacity, the operator budget is the known capacity: headroom is the budget less our resident and reserved memory, as in the model. Retiring the resident can let an idle start through.
   - **Behavior change.** With an operator budget on a host without cgroup limits, a single module predicted above that headroom now stops as infeasible instead of running alone.
   - **Tests:**
     - `capacity_split_recurses_to_parts_that_fit_and_commits_in_order`;
     - `capacity_exhausted_single_module_stops_without_starting`;
     - `solo_retries_are_gated_split_deferred_and_terminal_as_the_ladder_says`;
     - `solo_unit_gate_and_operator_fallback`;
     - `driver_defers_a_capacity_split_slice_to_the_solo_pass`.
3b. **Director reviews of `5b71cab` and `63e7ddd`.** Folded: `c05-5b71-local.patch` (sha256 `3a457c52…`) unchanged, the classic-fallback hunk of `c05-b88e-spine-reviewed.patch` (`4e88e332…`), and `c05-b88e-selection.patch`, adapted.
   - **Terminal setup.** Errors before launch (`kernel_reader_command`, an empty module name, `ensure_bound_audit_closure` before or after a chunk, half or single) are terminal on the scheduler path: never sent to the per-module retry. The per-module retry stops at the first terminal single. Test: `director_prelaunch_failure_is_terminal`.
   - **Sibling ledger.** A typed isolation's exit status joins the slice's failed statuses, so it is forgiven only when the slice commits. Real sibling `main` roots leave no ledger residue (the test is extended).
   - **Isolation gate.** Each isolated member is gated against the measured headroom before its child starts. Test: `director_isolation_rechecks_before_each_child`.
   - **Operator competes.**
     - The operator budget caps the measured headroom even when an ancestor reports a limit, at the job level (`idle_headroom_at`). `MemAvailable` is the last resort when no cgroup is readable.
     - In `MemoryAdmission`, the tighter of the measured headroom and the operator budget less resident binds.
     - Tests: `director_operator_competes_with_readable_ancestor`, `idle_operator_competes_at_job_only`.
   - **Reserved everywhere.** Reserved memory (ours, in no counter) is charged against every source, the measured headroom included, for idle starts and solo units alike. Resident memory is charged only against the operator budget, since the counters include it. An exhausted idle start retires the resident and remeasures before any grant. Test: `idle_headroom_charges_reserved_on_every_source`.
   - **`inactive_file`** is a reclaim estimate only. It is credited for idle starts, and nowhere else (admission beside running children charges `memory.current` in full).
   - **Spine fallback.** The classic fallback after a spine non-pass is admitted with `acquire_bounded`, and exhausted headroom is reported as infeasible, not as a cancellation.
   - **Snapshot selection.**
     - The authority moved to `zygote::SnapshotAuthority`, with private flags: the hashed `for_pass` is its only constructor and the hashed `SnapshotRecordPlan::accept` its only reader. `publish.rs` passes it through and cannot fabricate flags (a type error, not a review rule).
     - The batch worker `run_audit_or_replay_batch_worker_bound_with_csimp` (543 lines; its five call sites decide which pass each module had) is a boundary item.
     - `snapshot_selection_edits_change_the_boundary_digest` (adapted from the Director probe) checks that each selection edit (flag rules, two call sites, the reader) changes the digest.
     - Tripwire 210 → 214, reviewed: `for_pass` (hashed), the csimp chunk wrapper, csimp dump helpers, the batch-size knob, and −`acquire_with`.
3. Replace the any-failure per-module fallback with `classify` plus the ladder. D05-01's deferred solo re-run becomes rung 2; halves, singletons and the infeasible stop are new. **Done (local)**: see the §7.6 port note. Not yet ported: splitting a unit before its start when the idle-headroom probe reports known exhausted capacity (`Ladder::split_front_for_capacity`, used by the model). Until then the executor stops the run with no child started (§7.3a).
4. Keep the calibration log, and feed calibrated peaks into prediction.
5. Each piece lands with its model test ported to the real executor; the verifier boundary and tripwire are re-pinned with review.

### 7.9 Stage 2 VM (only after approval)

**Machine.** One lean.ci `xlarge`, at $0.1336/h. Three hours would be $0.4008, so a strict ≤ $0.40 needs a TTL of **≤ 179 min** ($0.3986), excluding any provider fees. $0.66 of the epoch cap remains. **No VM is approved.** Unmodified riemann-hypothesis `6825a872`; the SHA is frozen before launch.

**Phases.**
- **0:** capacity of every ancestor (high, max, current, `memory.stat`), telemetry availability (PSI, events, smaps).
- **1:** tests.
- **2:** cold attach with the Stage 2 controller.
- **3–5:** as in EXP-C05, if time remains.

**Phase 2 acceptance.** The attach completes: 15,930 replayed and the 819 selected modules audited, i.e. audit rows exist. No stall lasts longer than one window plus recovery, and every recovery action is logged with its class.

**STOP rules** as in EXP-C05, plus an infeasible singleton.

### 7.10 Phase custody protocol (in the launch prompt itself)

Stage 1 showed that mid-run notes reach a worker only between turns, and that lean.ci can reap the VM with harvest unavailable. So every rule is in the prompt:
1. **Frozen inputs.** The prompt carries the exact SHA and clone URL. Shim sources are attached (not rebuilt), and Phase 0 prints their sha256 and the binary's.
2. **Receipts in the transcript.** After every phase, and every 10 min during long phases, the worker prints one line `RECEIPT <phase> <utc> sha256=<sha256 of results.json>` followed by that phase's compact JSON. Mission events persist this; it is the recovery channel.
3. **Files.** `results.json` and logs stay world-readable. The parent attempts `harvest_managed_file` after each RECEIPT. On harvest failure, the parent extracts the persisted events into `receipts/` with sequence pointers.
4. **Final message.** The full `results.json` inline with its sha256, plus `logs.tar.gz` sha256 and size.
5. **On a reap.** Settle from persisted events; record "unverified" for anything never retrieved. No retry without review.
