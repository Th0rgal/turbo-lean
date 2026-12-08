# Lean 4.37 readiness (Verity Lean Stack)

Status as of 2026-12-08, from a canary of `leanprover/lean4:v4.37.0-rc2` (`97c12b4b3a30`) on
`lean-sys`, `turbo-lean`, `lean-ui` and `lean-native`. `main` stays on `v4.36.0` until GA.

## Already on `main` (works on both 4.36.0 and 4.37)

| Repo | Change |
|---|---|
| turbo-lean | #696 (`40ed668`): `.olean` v4 header (`root_ptr` 88 -> 96), skew gate fails closed on unknown formats, passive Lake `[[cache_service]]` (`downloadCacheService` stays unsupported) |
| lean-sys | #22 (`7cbea91`): `scripts/ci_verify.sh` derives the toolchain `PATH` from `lean-toolchain` instead of hardcoding `v4.36.0` |

## What 4.37 changes (measured, not assumed)

| Area | Delta | Impact |
|---|---|---|
| `.olean` header | v4: region size at 88..96 (`= size - 104`), `root_ptr` at 96, objects from 104; v3 (`allowClosures`) layout gone | turbo-lean needs #696; `TurboLean.ConLeche` real-header validator is pinned per toolchain (below) |
| Lake package config | `[[cache_service]]`, `cache_service` DSL decl, `downloadCacheService` (auto-downloads a dependency's artifacts) | #696 accepts the declaration only; `downloadCacheService` and the `lakefile.lean` DSL form fail closed |
| Lake manifest / trace | manifest `1.3.0`, trace `schemaVersion` `2025-09-10` unchanged; `extraDep` stored flat with the same hash | none |
| `Lean.Compiler.LCNF` | no constructor changes (`LitValue.isPossibleRef` added; `Void.nonemptyType` -> `ST.Internal.Void.nonemptyType`) | lean-native ingestion compiles unchanged |
| `Lean.collectAxioms` / `exportedAxiomsExt` | byte-identical | none |

## Canary results under `v4.37.0-rc2` (`LEAN_NUM_THREADS=2`)

| Repo | Build | Gates |
|---|---|---|
| lean-sys | `lake build` 81 jobs, 0 warnings | `self-test` ok, 48 C-ABI gates, 0 `import Lean`, TCB `nm` clean; `ci_verify.sh` 5/5 (66/66 + 2/2 + 2/2 tight) with turbo-lean #696 |
| turbo-lean `lean/` | 139 jobs, 0 warnings (`ZygoteWorker`, `KernelAudit`, `AxiomAudit`) | `audit-spec` `Spec.lean` 100/100; `ConLeche` real-header pin flipped on the readiness branch (below) |
| turbo-lean `verification/con-leche-bridge` | **fails**: upstream `leanprover/con-leche` @ `525bff7` does not compile on rc2 (`BlockShapeInv` `rw`, `Cached/Grind` type mismatch, `CheckPool` / `OwnerParse` instance synthesis) | blocked on upstream: con-leche `master` (`e43b32c`) is still on `v4.36.0`; the bridge keeps its own `v4.36.0` pin |
| lean-ui `lean/` | `LeanUI` + `LeanUISpec` + `LeanUIRuntime` (4 C11 shims), `warningAsError` | `lean-ui-selftest` ok (lavapipe, CPU vs GPU readback); `audit-spec` 10/10 shards, 233/233 tight |
| lean-native | `LeanNative`, `lean-native`, `LeanNativeProofs`, `LeanNativeTests` 142 jobs, 0 warnings | lint 0 findings, self-test, fast-check, 3 backend plans, emit-llvm + `llvm-as`, runtime ABI 39/39, `audit-spec` 863/863; Wave 1 heads #16 / #17 also build + self-test |

Unpatched turbo-lean `main` cannot build any 4.37 project (`Missing module 'Init' ... toolchain
leanprover/lean4:v4.37.0-rc2`); every repo's turbo-lean CI step needs a binary that includes #696.

## GA-day flip (`chore/lean-4.37-rc2` branches)

Each repo has a `chore/lean-4.37-rc2` branch that builds on rc2. On GA day:

1. Bump the turbo-lean pin in each repo's CI to a commit that includes #696 (`TURBO_LEAN_COMMIT` in
   lean-sys and lean-ui, `TURBO_LEAN_AUDIT_REV` in lean-native).
2. In each readiness branch, replace `v4.37.0-rc2` with `v4.37.0` in every `lean-toolchain`
   (`lean-sys/`, `turbo-lean/lean/`, `lean-ui/lean/`, `lean-native/`). The con-leche bridges
   (`turbo-lean/verification/con-leche-bridge/`, `lean-native/verification/con-leche-bridge/`)
   stay on `v4.36.0` until upstream con-leche publishes a 4.37-compatible rev; then bump `rev` in
   their `lakefile.toml` / `lake-manifest.json` together with the toolchain.
3. turbo-lean only (mutually exclusive with 4.36, so not on `main`):
   `lean/TurboLean/ConLeche.lean` pins the real `.olean` header: set `realOleanLeanVersion` to
   `asciiBytes "4.37.0" ++ List.replicate 27 0` and `realOleanGithash` to the GA githash
   (`lean --githash`), and update `crates/turbo-lean/tests/m2_con_leche_model_contract.rs`
   (`lean_version`) and `docs/TRUSTED_BASE.md` item 4 (version, githash, file count). The layout
   (104-byte header, version 4, `root_ptr` at 96) is already ported and kernel-checked on rc2.
4. Rebuild, run each repo's CI gates, and merge the readiness PRs in dependency order:
   lean-sys -> turbo-lean -> lean-native / lean-ui (turbo-lean and lean-native pin `lean-sys` by commit).

## Known gaps (not 4.37-specific)

- `lakefile.lean` `cache_service` declarations are rejected by turbo-lean's static scanner; a
  dependency using them fails closed.
- Lake's pre-4.37 auto-download paths for dependencies (`preferReleaseBuild`, Reservoir barrels
  for `leanprover`/`leanprover-community` scopes) are still classified passive by turbo-lean.
- Optional tightening: the `ConLeche` header spec could also bind the region-size field at 88
  (`= size - 104` on all 2,657 rc2 `.olean`s).
