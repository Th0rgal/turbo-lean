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
