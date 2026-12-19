# EXP-B03 — Static inputs for unimported dependencies (`H-B10`), verity warm/cold (`H-B11`), executable cache (`H-B4'`)

- **Program / Epoch**: Program B, Epoch 3. Branch `exp/incremental-ci/epoch3-static-inputs-verity-and-exe-cache`,
  rebased onto `main` after PR `#890`/`#891`. VM-measured code `e5e291f3`; the merge head adds the delta-review
  hardening of `H-B4'` (`review-astra-exp-b03-delta-e5e291f3` §5.3/§5.5, below).
- **Budget**: `$0.70` of `$1.50` (one boat `xlarge`, extended once by 60 min, destroyed; 0 idle VMs).
- **Outcome**: **`PARTIAL`** — `H-B4'` CONFIRMED for restore equivalence (byte-identical, Lake replays; Batteries allowlisted restore 13.6–15.0 → 6.2–6.7 s) but `link_exe` 0.9–2.7 s misses < 0.2 s; `H-B11` PARTIAL (verity warm 3.3–3.7 → 2.0–2.4 s; cold unchanged after the `H-B11a` revert); `H-B10` PARTIAL (one consistent recipe plan; analysis still fails closed at the ownership preflight). `#819` 4/5.
- **Review**: cross-family `review-astra-exp-b03` (`CHANGES_REQUESTED` on `ff6e8b53..bdbb0b97`) — every
  finding is fixed, reverted or explicitly deferred below; the clean-VM run used the post-review head only.
- **Stopping rule**: no `C04` ownership, `#816` Git or `KernelGate` test weakened. One sub-fix was dropped under it
  (left-out-package ownership, see `H-B10`).

## Commits

| Item | Commit(s) | What | Local evidence |
| --- | --- | --- | --- |
| `H-B10` | `ff6e8b53`, `6a94dc6d`, `eef2e1a6` | When the static gate refuses to let Lake load the workspace (a refused dependency config was left out: analysis' verso), a dependency the root cannot import gets `recipes_deferred` instead of a Lake query. One plan for every consumer: artifact validation and the Lake-inputs digest skip exactly those packages (`deferred:<pkg>` folded in), and every module-DAG entry point refuses a DAG reaching one (node or prebuilt import), so an explicit target such as `@leansqlite/Sqlite` fails closed. A workspace Lake may load materializes every recipe as before. | analysis-shaped fixture through config, digest, validation, DAG and explicit targets; mutants (always-skip → 6 existing tests fail; never-skip; validator; DAG backstop) killed. |
| `H-B11a` | `81536134` → **reverted** `25933a54` | (Reverted) reuse of Lake's `.olean` for a clean pinned module with no recognized elaboration trigger. Review: absence of a finite lexical trigger set does not prove host-independent elaboration (imported elaborators, attributes, deriving handlers), importers can reach a re-exported reader, and cached/raw policy paths diverged. | Policy back to the previous verdict on every path. |
| `H-B11b` | `f288446f`, `586cbcbf`, `e5e291f3` | Refresh preflight (`validate_check_layout`): one directory listing per artifact parent instead of an `lstat` per candidate; per-parent owner/protection state; a per-preflight memo of resolved prefixes (`realpath(p) = realpath(parent)/name` for a non-symlink); ancestor metadata checks remembered per directory. Listing misses are trusted only for all-ASCII names and directories (else `lstat`). | verity `c34c3a7` tree (13,034 specs, ~600k candidates): 6.2 s → 2.2 s → **0.8 s** locally; under strace `readlink` 805k → 76k, `statx` 950k → 362k. Memo equals the uncached resolver (symlinked, dangling, missing-tail, file-mid-path); a symlinked artifact dir is still refused; mutants killed (root-free fast-path key is an equivalent mutant). |
| `H-B4'` | `bdbb0b97`, `e5e291f3` | Executable-link CAS (`exe_link`): binary, `.hash`, `.trace`, `.rsp` and every linked object with sidecars, restored instead of relinking with Lake — independent of `module_full`, which is never published once any module is cache-excluded (Batteries). Fast-local (`local_unaudited`) builds only; hermetic subset only (no extern libs, no `native_unsupported`/`unsupported`/`link_unsupported`, no `LEAN_CC`/`LEAN_AR`/`LEAN_SYSROOT`/`LEAN_GITHASH`). Key v2: BLAKE3 of each `.c` in source-determined closure order, exe declaration, package set with config digests and raw lakefiles, and every toolchain file under `bin/`, `include/`, `lib/` (top level of `lib/lean`) by dev/inode/size/mtime/ctime/mode/link target. Restore: exact closure file set, `validate_cached_outputs`, `exe`-kind binary, `0o111`, Lake-trace freshness; a rejected restore removes what it materialized. | Fixture with an `implemented_by` module (module_full unpublished): `link_exe` ~360 → ~60 ms; `lake build -v` then replays `tool:exe` (no relink, same inode). Mutants killed: file-set check, freshness check, `.c` digest, raw lakefile, audit gate, residue removal, native gate. Surviving: `validate_cached_outputs` before materializing (exact path-set check precedes it), non-ASCII fallback (byte-exact FS). |

Delta review (`review-astra-exp-b03-delta-e5e291f3`): H-B10, the H-B11a revert, H-B11b/c and the H-B4' `local_unaudited`
restriction PASS. Its two remaining H-B4' items are fixed after the VM run (no benchmark impact expected; restore
does more validation): **§5.3** — the native-tool identity is defined only when the bundled `bin/clang` and
`bin/ld.lld` exist inside the toolchain and every symlink under `bin/`, `include/`, `lib/` resolves inside it
(stamped by the resolved target's metadata); every absolute path in the link response file must be in the
toolchain or project, with `-fuse-ld=lld` and no `-B`/`--ld-path`/`--gcc-toolchain`; the response file's object
order must equal Lake's traced `moreLinkObjs` order with no duplicates. **§5.5** — restore is a transaction:
existing outputs are renamed aside, the candidate is materialized and must pass `validate_cached_outputs`,
`exe` kind + `0o111`, Lake-trace freshness and publication's response-file/link-trace checks, then commits or
rolls back to the exact previous files; every error propagates. A forged-output-kind test now kills the former
`validate_cached_outputs` survivor; 7/7 new mutants killed.

Not done: whole-build manifests with an explicit excluded-module set. Excluded modules must be compiled locally
whatever the manifest says, and per-module restore already covers the rest (Batteries allowlisted: 193 cached
in ~2.3 s), so the remaining cost was the executable link (`H-B4'`).

Dropped under the stopping rule: admitting a left-out package (verso) in the output-ownership preflight. Its
refused config leaves its output directories statically unknown, which is exactly #819's `semi-top` refusal;
the relaxation failed `dependency_recipe_bodies_keep_confined_build_root_owned_819`. analysis therefore
still fails closed at the preflight (pinned by `analysis_shape_resolves_without_running_lake_hb10`).

## Local test receipt

Full suite at `e5e291f3` (2 threads, Git 2.47.1 for Git-backed tests): **1182 passed / 6 failed**, identical to
the EXP-B02 baseline — 5 environment failures (`lean_native` ×2, bwrap `dep_cone` ×2, MCP tools list) and the
load-flaky `pr_verify_manifest_renamed_git_dep_and_path_excludes` (passes isolated). An intermediate head
(`586cbcbf`) had 6 real H-B10 regressions, fixed in `6a94dc6d`.

## Clean-VM receipt

Boat `xlarge` (16 vCPU / 31 GiB, Ubuntu 24.04.4), `turbo-lean 0.1.0 (e5e291f3)` release, **system Git 2.43.0**,
unmodified repos (`git status --porcelain` empty throughout). Steps 3–4 ran strictly sequentially with no other load.
A complete run on the superseded `6a94dc6d` finished before the hold reached the child; it was discarded (not used
below). Raw: `incr-ci-epoch3-vm/results/` (`b03-results.tgz` sha256 `07d5b5cc…3a17`).

`#819` table (`bench.sh`, wall s; "hit" = `SHARD CACHE HIT`):

| theorem | cold | warm ×3 | edit | revert | verdict | vs EXP-B02 |
| --- | --- | --- | --- | --- | --- | --- |
| cedar `applicative_none` | 4.61 | 0.21 / 0.23 / 0.21 | 1.56 | 1.25 | **PASS** | warm 0.16 → 0.21 |
| cedar `and_bool_operands_is_boolean_and` | 11.95 | 0.44 / 0.41 / 0.37 | 1.92 | 1.45 | **PASS** | warm 0.24–0.28 → 0.37–0.44 |
| cedar `lub_comm` | 14.11 | 0.50 / 0.44 / 0.42 | 3.09 | 1.54 | **PASS** | warm 0.28–0.31 → 0.42–0.50 |
| verity `Uint256.add_comm` | 782.68 (`SHARD VERIFIED` at 26.7 s) | 2.31 / 1.95 / 2.36 | 27.37 | 1.95 | **PASS** — cold slow | warm 3.3–3.7 → **1.95–2.36** |
| analysis `Chapter2.Nat.add_comm` | 12.83 | 8.3–8.9 | 9.65 | 9.79 | **FAIL** (fail-closed ownership preflight) | new blocker |

- **4/5 green**, as in EXP-B02. cedar warm hits stay **< 500 ms** (0.21–0.50 s) but are 0.05–0.15 s slower than
  EXP-B02's VM; not yet explained (different VM, cold-run ordering, or a per-check cost added this epoch) — Epoch 4.
- **verity warm: `setup` 4.16 s → 1.60–1.79 s** (`--json` runs 2–3: 1976 / 2023 ms total; `setup` ~81 %). The
  layout preflight is no longer the whole of `setup`; the rest is unprofiled. Run 1 (first after the bench) spent
  1.25 s in `identity_probe`.
- **verity cold: 782.7 s** (EXP-B02 530.7 s; the run ordering and `.lake` state differ). With `H-B11a` reverted the
  DAG still fails on evmyul's lakefile (`Unsupported indented declaration … GitRepo.clone …`), and the owned-module
  fallback spends ~40–60 s refreshing with Lake, ~65–575 s replaying and ~580–775 s hydrating traces.
- **analysis**: every phase fails with exactly `Error: cannot resolve Lake output ownership for all active
  packages` (the dropped relaxation). execve trace (warm, edit): only `turbo-lean` ran — no `lake`/`lean`, 0 lines
  mention `verso` — but turbo-lean stops before spawning anything, so this says nothing about a successful check.

Batteries `66e46918` clean-worktree restore (Lean v4.35.0, `TURBO_LEAN_JOBS=4`, no `--audit` → `fast_local`; wall s):

| arm | cold | restores | modules (cached / compiled) | `link_exe` restores (cold) | `executables_restored` |
| --- | --- | --- | --- | --- | --- |
| turbo-lean, default policy | 96.4 | **21.7 / 19.9 / 18.4** (EXP-B02 22.5–23.4) | 155 / 41 | **2.67 / 1.31 / 0.87 s** (41.7 s) | 1 / 1 / 1 |
| turbo-lean, `ALLOWED_{CSIMP,UNSAFE,IMPLEMENTED_BY}='*'` | 14.3* | **6.65 / 6.67 / 6.24** (EXP-B02 13.6–15.0) | 193 / 3 | **1.29 / 1.06 / 0.98 s** (4.1 s*) | 1 / 1 / 1 |

\* ran on the previous arm's `.lake/build` (193 up-to-date reused), not a true cold build.

- Equivalence: the restored `runLinter` is **byte-identical** to Lake's own fresh link (sha256 `4728ca97…6718`);
  `lake build runLinter -v` afterwards replays `runLinter:exe` with 0 `Linking`/`Compiling` lines; the binary runs;
  porcelain clean. No `[turbo-lean] executable …` warning in any run.
- `link_exe` is **0.9–2.7 s, not the < 0.2 s target**: restoring re-reads and Lake-hashes the binary and every
  object (`executable_closure_is_fresh`) and BLAKE3-hashes every `.c` for the key. Allowlisted restores are now
  dominated by the scheduler (4.3–4.6 s for 193 cached + 3 compiled modules).


## Epoch 4 queue

1. **`H-B10b` — analysis**: a Lake-equivalent, output-directories-only reader for a refused dependency config
   (verso), so the output-ownership preflight can place a left-out package without weakening #819's `semi-top`
   refusal (unknown output dirs must still refuse). Then re-run analysis with the execve evidence on a passing check.
2. **`H-B11a'` — verity cold**: a reviewed, content-digest- and package-scoped rule for pure host-helper definition
   modules (`Batteries.Lean.IO.Process`), with binding taint still propagated to importers, local `.olean` reuse kept
   separate from trusted publication, and cached/raw verdict parity tests under both audit modes. Alternative: make
   the evmyul DAG resolvable so the fallback is not the owned-module Lake refresh.
3. **`H-B11c` — verity warm `setup` 1.6–1.8 s → < 0.5 s**: profile the non-layout remainder on a built tree; a
   persisted, stat-validated layout result is the next lever if the preflight still dominates.
4. **`H-B4''` — `link_exe` < 0.2 s**: trust CAS-verified blob digests on restore instead of re-reading and
   Lake-hashing the binary and objects; memoize `.c` digests by stat signature.
5. **cedar warm drift** (+0.05–0.15 s vs EXP-B02): attribute per phase with `--json` on the same VM.
6. Survivors: a forged-output-kind test for `validate_cached_outputs` before an executable restore; the non-ASCII
   listing fallback on a casefolding filesystem.
7. Deferred: whole-build manifest with an explicit excluded-module set.

