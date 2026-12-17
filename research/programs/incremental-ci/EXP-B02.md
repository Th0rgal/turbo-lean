# EXP-B02 — Unmodified onboarding (`H-B8`/`H-B9`), sub-500 ms warm hits (`H-B3`), clean-worktree restore (`H-B4`)

- **Program / Epoch**: Program B, Epoch 2. Branch `exp/incremental-ci/epoch2-onboarding-and-sub500ms-warm`
  (EXP-B01 rebased onto `main` `207487f5`; EXP-B01's `B2` change resolved to `main`'s identical `#888`
  ancestor lookup). Code head `5b7051ff`.
- **Budget**: `$0.50` of `$1.50` (one boat `xlarge`, destroyed; 0 idle VMs).
- **Stopping rule**: no `C04` ownership, `#816` Git or `KernelGate` test weakened (all pass unchanged);
  every new relaxation fails closed when its precondition cannot be established, has a regression test,
  and a killed mutant.

## Commits

| Item | Commit | What | Local evidence |
| --- | --- | --- | --- |
| `H-B9` | `aa554556` | A refused dependency is judged by the literal `lean_lib`/`lean_exe` namespaces of its lakefile (`LeanLib.isLocalModule`) plus prebuilt `.olean`s at imported paths; anything that could register a library otherwise (macro/syntax/elab/notation/attribute/`run_*`/`initialize`/`meta`/`#eval`, non-header or indented `lean_lib`, `LeanLibConfig`, foreign imports, package `buildDir`, non-literal `roots`/`globs`) falls back to EXP-B01's path-suffix rule. | Vendored verso `6674cf83` lakefile: still refused by the gate, namespaces enumerable, `Lean` not claimed. 10 dynamic forms fall back. Mutant (no prebuilt check) killed. |
| `H-B8a` | `dbc1ba05` | A partly `[project] exclude`d library seeds only its in-scope modules (`@pkg/+Module`); when the DAG still fails, the reason is logged and the refresh/replay covers only modules a root library/executable owns. | Reproduced on the real verity `c34c3a7` tree: `@verity/Assurance` pulled the deliberately unsound `UnionAxiomsFixture.*` → `Err` → fallback over every project file incl. `test/` (`#813`). Now `Assurance` → `+AxiomAudit`; fallback 1388 → 1089 files, 0 under `test/`. |
| `H-B8b` | `11ef1c62` | `impact`: a root library whose configured roots cannot be found (riemann `Challenge`, `srcDir = ".."`) is not a DAG seed; its files are tracked as standalone modules. | Mutant reproduces REPORT_799's `Root module Challenge not found …/src/Challenge.lean`. 85 impact/closure tests pass. |
| ProofWidgets | `b72bdb15` | Regression test only: `} (quiet := true)` (REPORT_799 finding 2) is in a recipe body EXP-B01's `output_dirs_known` already exempts. | Vendored lakefiles `2f0f3520`, `b73b2425`. |
| `H-B3` | `5b7051ff` | Post-hit dependent recheck validates the layout only in its write branches; the `meta if`/refused-dependency source-import walk is memoized per process under a stat-signature watch list (never inside the stat trust window). | Local batteries warm hit 216–228 → 148–152 ms (`dependent_recheck` 68–84 → 3.7 ms). Memo test (fresh/aged/added/rewritten/removed); mutant killed. |

## Clean-VM receipt (boat `xlarge`, 16 vCPU / 31 GiB, Ubuntu 24.04.4, `5b7051ff` release, **system Git 2.43.0**, unmodified repos, porcelain clean throughout)

`#819` table (`bench.sh`, wall s; "hit" = `SHARD CACHE HIT`):

| theorem | cold | warm ×3 | edit | revert | verdict |
| --- | --- | --- | --- | --- | --- |
| cedar `applicative_none` | 25.95 (incl. one-time worker build) | 0.16 / 0.16 / 0.16 | 0.50 | 0.40 | **PASS** |
| cedar `and_bool_operands_is_boolean_and` | 6.87 | 0.28 / 0.24 / 0.24 | 0.69 | 0.52 | **PASS** |
| cedar `lub_comm` | 8.82 | 0.28 / 0.30 / 0.31 | 1.56 | 0.55 | **PASS** |
| verity `Uint256.add_comm` | 530.68 (`SHARD VERIFIED` at 18.8 s) | 3.73 / 3.65 / 3.26 | 5.54 | 3.32 | **PASS** (was FAIL) — slow |
| analysis `Chapter2.Nat.add_comm` | 3.18 | 1.6–1.8 | 2.82 | 2.71 | **FAIL** (new blocker, `H-B10`) |

- **4/5 green** (EXP-B01: 3/5; `14edbd36`: 0/4). All cedar warm hits **0.16–0.31 s** (< 500 ms; EXP-B01 0.64–1.41 s;
  `14edbd36` 10.7 s). cedar `--json` warm phases: runs 2–3 **291 / 313 ms** (`setup` ~200 ms,
  `import_refresh` ~77 ms, `identity_probe` 8–9 ms); run 1 1315 ms (`identity_probe` 782 ms) right after
  the other benchmarks — a first-hit outlier, not yet explained.
- **`B1.4` validated end-to-end**: every run used the system Git 2.43.0 on Lake's `--filter=tree:0`
  dependency clones; 0 "Trusted Git unavailable" warnings (`#819` with this Git: cedar `lub_comm` refused).
- **verity**: the `test.ByteExternalCall` failure (`#813`) is gone. The new DAG-failure log names the real
  reason: `Cannot build module EvmYul.EVM.Gas of package evmyul like Lake … turbo-lean builds it only because
  it did not reuse Lake's .olean of Batteries.Lean.IO.Process: that source reads host state … and
  [host_effects] trust … does not list it`. The owned-module fallback then spends ~512 s refreshing six
  libraries with Lake (cold), and warm hits spend ~4.2 s in `setup` (`H-B11`).
- **analysis**: H-B9's deferral now succeeds, and the next gate refuses:
  `Lake would load dependency verso, whose Lake config the gate refuses (left out because nothing imports it)`.
  Config resolution queries Lake for a dependency's recipe-backed input artifacts (`lake query @pkg/input`,
  `module_builder/dag.rs:11811`), and `ensure_lake_may_load_workspace` (`dag.rs:8774`) refuses to let Lake
  elaborate verso's unvetted lakefile (`H-B10`).
- **`impact` on a riemann-shaped `srcDir = ".."` workspace: PASS** — `full_project_invalidated=false`,
  affected `Challenge`, `Main`, `Main.A`; `Main.B` not affected.

Batteries `66e46918` clean-worktree warm restore (Lean v4.35.0, `TURBO_LEAN_JOBS=4`, N=3, wall s):

| arm | cold | restores | notes |
| --- | --- | --- | --- |
| `lake build` (no cache) | 138.6 | 105.9 / 107.7 / 94.3 | full rebuilds |
| `LAKE_ARTIFACT_CACHE=true` | 98.9 | **0.14 / 0.14 / 0.14** | ⚠ leaves **0 `.olean`s** in `.lake/build`; `lake env lean` on `import Batteries` then fails (`Batteries.olean does not exist`) |
| turbo-lean, default policy | 40.7 | 23.4 / 22.5 / 23.2 | 155 cached / 41 recompiled (host-effect exclusions); `link_exe` 11.6–12.1 s |
| turbo-lean, `TURBO_LEAN_ALLOWED_{CSIMP,UNSAFE,IMPLEMENTED_BY}='*'` | 40.5 | 13.6 / 14.0 / 15.0 | 193 cached / 3 recompiled; `link_exe` 10.7–12.0 s (~80 %) |

**`H-B4` findings.** (1) The `0.125 s` `LAKE_ARTIFACT_CACHE` baseline is **not an equivalent worktree**: Lake
v4.35 reports success without materializing `.olean`s, so plain `lean` cannot use the result; comparing it
against a turbo-lean restore that materializes every artifact is not honest equivalence (CHARTER §3.3; `R-12`).
(2) turbo-lean's clean-worktree restore is now dominated by relinking the `runLinter` default-target
executable (`link_exe` ~11 s), because the whole-build action is never published while any module is
cache-excluded (`module_full_published=false`, `artifacts_stored=0`), plus recompiling the host-effect
cone. The EXP-B01-era `0.93 s` receipt (on `456d55e0`) is not reproducible on `main`.

## Outcome

**`PARTIAL`.** `H-B3` **CONFIRMED** on cedar (warm hits 0.16–0.31 s, < 500 ms). `H-B8` **CONFIRMED** for its
stated mechanism (verity green; `#813` gone; riemann-shaped `impact` precise) but verity's cold/warm costs
remain (`H-B11`). `H-B9` **PARTIAL** (deferral correct; next gate blocks: `H-B10`). `H-B4` **REFRAMED**
(baseline non-equivalent; executable caching is the real gap). 4/5 `#819` theorems green unmodified.

## Ranked next hypotheses

1. **`H-B10` — analysis: let a deferred dependency stay out of Lake.** Resolve recipe-backed input artifacts
   statically when their declarations are literal, or query Lake only for packages that do not load the
   refused one; otherwise needs a Director decision on whether trusted mode may let Lake elaborate an
   unvetted dependency lakefile (an operator opt-in would be the conservative form). Expected: 5/5.
2. **`H-B11` — verity cold/warm.** The DAG fails because `EvmYul` would have to be rebuilt when Lake's
   `Batteries.Lean.IO.Process` `.olean` is not reused (host-state taint). Reuse Lake's verified `.olean`
   for a clean manifest-pinned dependency module with host-state reads (now trustable with `B1.4`), then
   find what the 4.2 s warm `setup` does on verity (likely the Lake-input refresh preflight). Expected:
   cold 530 s → < 60 s, warm < 0.5 s.
3. **`H-B4'` — executable CAS.** Cache linked executables (and their native objects) keyed by their
   inputs, and publish the whole-build action with an explicit excluded-module list instead of not at all.
   Measure against an *equivalent* Lake baseline (artifact cache + materialized `.olean`s).
4. **cedar first-hit outlier** (1.3 s run, `identity_probe` 782 ms): instrument sub-spans; check identity
   cache eviction under concurrent benchmark load.
5. **Soundness follow-up (from the H-B3 trace):** the project-config memo's watch list omits the `meta if`
   walk's inputs; add them (the new `SourceImports` memo already watches them).

Receipt: VM child mission `2aec5b6c` final message (RESULTS.md + metrics.json verbatim) and harvested
`b02-results.tgz` (sha256 `e90ba101…3823`).
