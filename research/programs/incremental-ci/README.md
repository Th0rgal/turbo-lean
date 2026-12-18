# Program B — Incremental CI Performance

**Mission**: Make `turbo-lean` the best verification infrastructure for Lean continuous integration (particularly `boost.ci`) and realistic developer inner-loop workflows.

---

## 1. Scope & Research Agenda

Program B optimizes end-to-end latency, cache hit rate, resource footprint, compatibility, and operational simplicity across real developer and CI transitions:
- **Clean Worktrees with Warm Local or Remote Caches** (`build`, `cache pull`, `.tlpack` / `TLCP` dependency cones)
- **No-Op Builds, Branch Switches & Reverts** (sub-second verification vs. `LAKE_ARTIFACT_CACHE`)
- **Small Proof Edits & Early Cutoff** (`impact`, private-body hash stability, zero downstream rebuilds)
- **Declaration & Foundational Dependency Changes** (minimal cone invalidation, declaration-level dependency tracking)
- **Pull Request & Trusted CI Gates** (`pr-verify --disallow-statement-changes`, `ci-verify` skipping pinned upstream cones)
- **Zero-Friction Real-Repo Onboarding** (unmodified `lakefile.lean`/`lakefile.toml`, `lake-manifest.json`, `lake exe cache get` `.ltar` artifacts, and Ubuntu/CI system Git installations).

---

## 2. Current Frontier & Dominant Bottlenecks (`14edbd36`)

1. **`B1` — Unmodified Real-Repo Compatibility Blockers (`EXP-003` / `#819` & `#799`)**:
   - `lake_build/build.rs:448,494` (`visit_workspace_outputs`): enforces `output_ownership_known` on `.lake/packages/*` dependencies (`evmyul`, `proofwidgets`) whose `build_root()` stays confined inside their own `pkg_root`, and fails with `ENOENT` on unmaterialized `lake-manifest.json` entries.
   - `check/identity.rs:457` & `module_builder/dag.rs:7638` (`optional_package_config`): pass `is_root_pkg = false` (or `is_untrusted`) when parsing the workspace root `lakefile.lean`.
   - `module_builder/dag.rs:8631` (`names_meet_import_heads`): matches nested path components (`Verso/Parser/Lean.lean` -> `"Lean"`) against `import Lean`, refusing unimported dependencies; also needs inert `cache_service` acceptance for upstream Mathlib `b19a33db`.
   - `trusted_tools.rs`: rejects Lake `--filter=tree:0` dependency clones under system Git 2.39–2.45 (`promisor=true`), disabling manifest-pinned dependency freshness and exposing `.ltar` unpack-order mtime skew.
   - `lean/TurboLean/ZygoteWorker.lean:1794`: rejects non-universe-lifting multi-constructor polymorphic plain containers (`Cedar.Validation.Qualified (α : Type u) : Type u`).
2. **`B2` — Warm Hit & Clean-Worktree Restore Latency**:
   - Warm `SHARD CACHE HIT` on `cedar-spec` `check --decl` takes `~10.7 s` (`~5.5 s` inside the hit path, vs `116–450 ms` on `batteries`).
   - Clean-worktree warm CAS restore on `batteries` takes `0.93 s` vs `LAKE_ARTIFACT_CACHE` `0.125 s` (`7.5×` gap).

---

## 3. Epoch 1 Bounded Objective (`EXP-B01`)

1. **Unblock Unmodified Real-Repo CI & Onboarding (`exp/incremental-ci/realrepo-compat`)**: Design, prototype, and test clean, sound fixes for the `B1` blockers without weakening `C04` root/escape ownership tests, `#816` `uploadpack`/hook security tests, or `KernelGate` `ULift`/negative-occurrence soundness tests.
2. **Trace & Cut Warm `SHARD CACHE HIT` Latency**: Profile where the `~10.7 s` (`~5.5 s` post-hit) goes on `cedar-spec` warm `check --decl`, plus identify the dominant cost in `0.93 s` vs `0.125 s` clean-worktree warm CAS restore, proposing concrete Epoch 2 hypotheses (e.g., fast-path manifest/cone fingerprint caching, `lake serve` parity benchmark).

### Context Recovery
On session start or resumption, read: (1) your mission board, (2) [`../../CHARTER.md`](../../CHARTER.md), [`../../FRONTIER.md`](../../FRONTIER.md), and [`../../EXPERIMENTS.md`](../../EXPERIMENTS.md), and (3) your active `exp/incremental-ci/*` branch state.

---

## 4. Epoch 1 Outcome & Ranked Epoch 2 Hypotheses

Epoch 1 (`EXP-B01`, branch `exp/incremental-ci/epoch1-realrepo-compat`): all five `B1` blockers fixed with regression tests and killed mutants; the `B2` warm-hit cost was traced to a quadratic ownership scan and made linear. Details and receipts: [`EXPERIMENTS.md`](../../EXPERIMENTS.md) `EXP-B01`.

Ranked by expected value (impact × confidence ÷ cost):

1. **`H-B3` — One layout validation per command, memoized root config.** `validate_check_layout` still runs twice per warm `check --decl` (before the hit and in the post-hit dependent recheck, which only needs it before a write), and the root `meta if` source walk re-reads every root `.lean` on each of ≥ 6 root parses per command. Validate once per command (or only on write branches) and memoize the root `PackageConfig` per memo window keyed on lakefile stat. *Expected*: `cedar-spec` warm hit `→ < 0.5 s`. *Test*: `--json` `phase_timings` on the VM receipt; stop if warm hit is already `< 0.5 s` after `e3f99ace`.
2. **`H-B4` — Hash once on CAS restore.** Clean-worktree restore reads and hashes each artifact 3–4 times (install verify, re-open verify, `read_consistent`, sidecar murmur) plus one SQLite write transaction per module and two DAG builds. Seed the hash cache from install-verified bytes bound to the new inode, batch the per-module transactions, build the DAG once. *Expected*: `batteries` `0.93 s → ~0.4–0.5 s`. *Test*: `TURBO_LEAN_PROFILE_PHASES=1` + `strace -c`, N ≥ 5 on an isolated VM.
3. **`H-B5` — Parallel restore across modules.** Derive every module key from CAS digests first, then materialize in one parallel pass (reflink/hardlink where detached copies are not required). *Expected*: approach `LAKE_ARTIFACT_CACHE` (`0.125 s`). Higher risk (authority ordering); prototype after `H-B4`.
4. **`H-B6` — Behavioral `GIT_NO_LAZY_FETCH` probe.** Ubuntu 24.04's `git 2.43.0` already honors `GIT_NO_LAZY_FETCH` (observed in `EXP-B01`); a one-time probe on a synthetic partial clone (does it refuse to lazily fetch?) would admit patched distro Git everywhere (root partial clones, `pr-verify`) without the shadow repository. Must keep `#816` semantics for unpatched builds.
5. **`H-B7` — boost.ci end-to-end receipt.** Measure clean worktree + `cache pull` + `pr-verify` + `ci-verify` on a real PR of a Mathlib-dependent repo against `lake exe cache get && lake build` and `lake serve` (missing baseline from `EXP-002`).
6. **`H-B8` — verity Lake-file-input refresh (blocks verity; 12–14 min per check).** Log and fix the `Err` from `build_module_dag_with_trust` (`lake_build/freshness.rs:4419`) instead of falling back to *all* libraries + `collect_project_lean_files` (which drags the unowned `test/` tree into replay → `#813`), restrict any fallback to lib/exe-owned files, and stop `lake_build_modules_opts` from re-running the DAG build + macro-trigger scan its caller just did. *Expected*: verity 2/2 phases green and the post-check phase `14 min → seconds`. Overlaps Program A's `A1` walk memoization — coordinate through the Director.
7. **`H-B9` — Unblock analysis' refused Verso soundly.** Exact import names + self-import exemption (`B1.3`) is not enough (`Verso/Parser/Lean.lean` imports `Lean.Parser`). Candidates, cheapest first: (a) compare only imports of modules turbo-lean will actually build or load (root + dependency *library* modules), not every `.lean` in each package tree (`BatteriesTest/import_lean.lean` is a test file); (b) read the refused lakefile's literal `srcDir`/`roots`/`globs` when they parse even though other constructs do not; (c) refuse packages that would shadow builtin toolchain modules. Must stay sound under an unknown `srcDir`.
8. **Residual compatibility**: Mathlib-as-root `post_update` hook (blocks `ci-verify` *on* Mathlib); `#836` frozen-cone refusal under symlinked `.lake/packages` (see `R-07`); toolchain gate rejects a canonical toolchain path without a `toolchains/` component (`dag.rs:1395`, seen on the VM).

---

## 5. Epoch 2 Outcome (`EXP-B02`)

See [`EXP-B02.md`](EXP-B02.md): `#819` table 4/5 green unmodified with system Git 2.43 (cedar warm hits 0.16–0.31 s; verity green but slow; analysis blocked by the Lake-load gate after a correct Verso deferral). Ranked Epoch 3 queue: `H-B10` (analysis: keep a deferred dependency out of Lake), `H-B11` (verity cold 530 s / warm 3.5 s: reuse clean pinned host-state `.olean`s, then trace warm `setup`), `H-B4'` (executable CAS + whole-build publish with explicit exclusions, against an equivalent Lake baseline).
