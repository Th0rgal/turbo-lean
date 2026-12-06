# Trusted base (`docs/TRUSTED_BASE.md`)

> **Purpose**: the statement of what the proofs in this repository rest on, as required by
> [`roadmap/HORIZONS.md`](../roadmap/HORIZONS.md) ("A written trusted base (`docs/TRUSTED_BASE.md`):
> Lean's kernel, the `LCNF` semantics, the `LNIR` semantics, the LLVM printer, LLVM, the Lean runtime.").
>
> **Provenance**: written by R0b from `main` at `2ede4dd` (2026-11-16). Every entry cites a file and
> line, or a command whose output shows the claim. An entry that could not be supported from the
> repository is marked **not yet inventoried**, with the reason. Nothing here changes any statement
> in [`roadmap/VALIDATION_CONTRACTS.md`](../roadmap/VALIDATION_CONTRACTS.md).

## 1. Lean's kernel — trusted, upstream

- The toolchain is pinned by `lean/lean-toolchain` (`cat lean/lean-toolchain` → `leanprover/lean4:v4.36.0`).
  The kernel that finally accepts proofs is the upstream Lean 4 v4.36.0 kernel shipped by that toolchain.
- `turbo-lean` wraps kernel *selection*, not the kernel itself: `crates/turbo-lean/src/kernel.rs`
  (`parse_selection`, `resolve_kernel_engine_in_workspace`), with the routing rule
  defined and proved in Lean: `routeKernelEngine`, `lean/TurboLean/PolicyGates.lean:113-118`.
- Production routing (`G1c`, landed): `auto` is routed by `PolicyGates.routeKernelEngine` to
  `con-leche` when `probe_con_leche_support_for_selection` succeeds (exact `leanprover/lean4:v4.35.0`
  toolchain match, checkout-boundary check, single-pass SHA-256 digest computation with optional
  `TURBO_CON_LECHE_REQUIRE_RECEIPT_SHA256=1` / `TURBO_CON_LECHE_ALLOWLIST_SHA256` pin check, and
  bounded 2 s `--help` capability probe verifying `--olean`, `--search-path`, `--verified`, and
  `--jobs`), and falls back cleanly to `standard` otherwise (with `shard_cache_digest() == None`).
  Exec sites (`check.rs`, `pr_verify.rs`) re-verify the pinned binary SHA-256 right before spawn
  (killing TOCTOU swaps) and bind `con_leche_bin_digest` into `turbo-lean-kernel-audit-v2` CAS keys,
  CI action keys (`:kernel:{engine}:{rev}:{bin_digest}`), and `schema_version = 2` receipts.
  **Zero TCB expansion**: `con-leche` is an independent auditor (never widening the trusted base);
  exit `1` (`Rejected`) always hard-fails, and exit `2` (`Declined`) under `auto` downgrades
  provenance to `standard` without writing a `con-leche` cache key.
- **Not yet inventoried**: end-to-end confirmation of the engine that executes for each CLI entrypoint
  on a built binary (needs a build; none were run for this docs pass).

## 2. The `LCNF` semantics

- `lean/LeanNative/IR/RealLCNFSemantics.lean` — an operational semantics of real
  `Lean.Compiler.LCNF` declarations (namespace at `RealLCNFSemantics.lean:7`, section header at `:14`,
  ends at `:872`).
- Independence caveat, stated honestly: `lean/LeanNative/IR/RealLCNFBridge.lean:17` calls it the
  "independent `RealLCNFSemantics` evaluator", while `roadmap/HORIZONS.md` ("What the review found")
  records that it imports the lowerer's file and shares layout/type-lowering definitions. Both are
  claims-in-files; whether the semantics is independent of the lowerer is **not yet established** —
  that separation is leaf `H1.1` in the work graph (acceptance: shared definitions separated).

## 3. The `LNIR` semantics

- `lean/LeanNative/Semantics/Eval.lean:561`: `def evalCode (fuel : Nat) : VarEnv → HeapState → LNIRCode
  → Except UBError (Val × HeapState)` — the operational interpreter the proofs and conformance
  harnesses target.
- `LNIRCode` is defined at `lean/LeanNative/IR/AST.lean:92`.
- **Not yet inventoried**: a constructor-level inventory of `Val` and the exact language coverage of
  `evalCode` (closures, big `Nat`, strings) — `roadmap/HORIZONS.md` records the IR lacks them, but an
  exhaustive constructor listing needs a full read of `IR/AST.lean`, which this pass did not do.

## 4. The proved bridge (what the above are used for)

- `theorem lowerRealLCNFDecl_sound`, `lean/LeanNative/Proofs/RealLCNFBridgeProofs.lean:479` — the
  statement `roadmap/HORIZONS.md` cites as the one proved `LCNF → LNIR` path.
- Per-case proof modules: `lean/LeanNative/Proofs/RealLCNFBridge/{CtorIntrinsic,CtorScalarCall,JpTag,LetValue,Scalar}.lean`.
- Static axiom scan (this pass, no build): `grep -c "^axiom"` returns **0** in
  `Proofs/RealLCNFBridgeProofs.lean`, `IR/RealLCNFBridge.lean`, `IR/RealLCNFSemantics.lean`, and
  `lean/TurboLean/ConLeche.lean`; `grep sorry` returns nothing in `RealLCNFBridgeProofs.lean`.
- **Not yet inventoried**: the transitive axiom closure of the proved theorems (`#print axioms
  lowerRealLCNFDecl_sound` and the audit over all theorems). The in-repo mechanism for that audit
  exists — `lean/LeanNative/Proofs/AxiomAudit.lean:831-866` (`AxiomAuditReport`; "fails the build if
  any theorem depends on `sorryAx`, `trustCompiler`, or non-standard axioms") — but running it
  requires a Lean build, which this docs pass did not do.

## 5. The LLVM & GPU printers

- **LLVM production string emitter (unverified, part of the trusted base)**:
  `lean/LeanNative/Backend/LLVM.lean` — **3,716 LOC** (`wc -l`), **397 lines containing `s!`**
  (`grep -c 's!'`), **416 `s!"..."` string-interpolation sites** (417 total `s!` occurrences).
  All production LLVM codegen entrypoints route through `Backend/LLVM.lean`:
  `emitLLVMOptimized` / `emitLLVMBaseline` / `emitLLVMFreestanding?`
  (`Driver/CoreCLI.lean:249-282,315,403`, `Driver/BuildExe.lean:163,207`,
  `Driver/Worker.lean:182-184,402`, `Driver/CostAutotuneCLI.lean:548-581`) and
  `emitDeclLLVMWithMeta` (`Driver/HybridFallback.lean:399`, used to emit `con-leche-native`).
- **LLVM proved typed-AST path (verification & differential gates only, NOT yet wired into
  production executable emission)**: `lean/LeanNative/Backend/LLVMAst/` +
  `Backend/LLVMLower.lean` + `Proofs/LLVMLowerProofs.lean` + `Backend/LLVMEmitVerify.lean`
  (e.g., `theorem ppType_injective` at `LLVMAst/RoundtripProofs.lean:212` and
  `theorem emitDeclLLVMViaAST_matches_lowering` at `LLVMEmitVerify.lean:24`). Exercised by
  `Driver/LLVMDiffCLI.lean` (Alive2 & `lli` differential checks), `Driver/TargetIRFuzzCLI.lean`,
  and `LLVMEmitVerify.verifyLLVMEmitter` (`Driver/CoreCLI.lean:847`); the root `README.md:56`
  records `LLVM.lean` as separate from `LLVMEmitVerify`.
- **PTX, Metal & StableHLO GPU paths (mixed proved-AST per-declaration kernels + string-emitted
  boilerplate/reductions)**:
  - **PTX** (`Backend/MLIRGPU.lean`, `emitPTXModule` at `:499`, called by
    `Driver/CoreCLI.lean:244,465`, `Driver/Worker.lean:185`): per-declaration `mapScaleAdd`,
    `zipAdd`, `zipMul`, `saxpy`, `stencil1D3Pt`, and `customScalar` kernels route through the
    proved AST printer `PTXAst.ppPTXKernel (PTXLower.lowerKind ...)` (`MLIRGPU.lean:491-495`,
    proved in `Proofs/PTXLowerProofs.lean` & `Proofs/PTXDeclProofs.lean`), while module-level
    generic templates and `dotProduct`/`matmul_tiled_u64` remain string emitters.
  - **Metal** (`Backend/Metal.lean`, `emitMetalModule` at `:253`, called by
    `Driver/CoreCLI.lean:245,471`, `Driver/Worker.lean:186`): per-declaration `saxpy`,
    `mapScaleAdd`, `zipAdd`, `zipMul`, `stencil1D3Pt`, and scalar `i64` body kernels route through
    the proved AST printer `MetalAst.ppMSLKernel` / `MetalLower.lowerKind` / `lowerMetalCodeBody`
    (`Metal.lean:224-249`, proved in `Proofs/MetalLowerProofs.lean` & `Proofs/MetalDeclProofs.lean`),
    while module-level templates, `UInt256` helpers, and `dot_product_u64`/`matmul_tiled_u64`
    remain string emitters.
  - **StableHLO** (`Backend/MLIRGPU.lean:633-659`, `emitStableHLOModule` at `:693`, called by
    `Driver/CoreCLI.lean:458`): uses `StableHLOAst.ppBody` / `ppTensorType` (proved in
    `Proofs/StableHLOLowerProofs.lean`) inside string-formatted `func.func` headers;
    `Driver/GPUDiffCLI.lean` and `Driver/TargetIRFuzzCLI.lean` additionally exercise `PTXAst`,
    `MetalAst`, and `StableHLOAst` directly.

## 6. LLVM — trusted, external

- Used as the reference executor for differential checking: `scripts/run_llvm_lli_diff.py` runs the
  emitted module under `lli --force-interpreter` (docstring, `run_llvm_lli_diff.py:2-5`); CI runs its
  self-test at `.github/workflows/ci.yml:36`.
- **Not yet inventoried**: the pinned LLVM version — no version pin was found in the workflows or
  `crates/turbo-lean/Cargo.toml` (no `llvm-sys` dependency), so the exact LLVM the gate runs against
  is whatever the CI image provides.

## 7. The Lean runtime — trusted, upstream

- The runtime that compiled/emitted code links against is the one shipped with the toolchain pinned in
  `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`).
- **H3.1–H3.3 runtime table & fail-closed classifier (`#539`, `#556`, `#558`, `#561`, `#564`, `#565`, `#567`, `#568`)**:
  external `Init` and runtime helpers are explicitly enumerated in `leanRuntimeTable` and classified
  fail-closed by `initClassOf` (`lean/LeanNative/Runtime/InitCalls.lean`, refusing any `@[extern]` or
  `@[implemented_by]` fallback onto a Lean body). C signatures against the pinned `lean.h` are
  mechanically checked by `scripts/h3_runtime_sig_check.py`, while the pinned `libleanrt` / GMP
  implementations, the generated `lean_native_rt.c` forwarding shim, opaque oracles and the H3.2-P1
  `ptrAddrUnsafe` pointer-equality fusion with its `lean_ptr_addr` shim (`T1`–`T6` in
  [`docs/H3_RUNTIME_OBJECTS.md`](./H3_RUNTIME_OBJECTS.md) §7) remain trusted and differentially tested
  rather than proved.
- **H3.2-INT-LOCAL signed-scalar gate (Slice 19), zero TCB added**: `declUsesSignedScalarLocally`
  (`lean/LeanNative/IR/BridgeHelpers/TypesAndSigs.lean`) is a fail-closed pre-filter, not a soundness
  premise. The bridge theorems hold for every admitted declaration. It reads the kernel type and value,
  the declaration's own LCNF code (`codeSignedLocal`) and its direct callees' signatures, and never a
  callee's body. Position completeness and body independence (`codeSignedLocal_mono`,
  `codeSignedLocal_callee_congr`) are proved in `Proofs/H3/SignedGate.lean`.
- **H3.2-INT arbitrary-precision `Int` shims (Slice 20)**: six one-line `lean_native_rt_*` forwarders
  (`lean_nat_to_int`, `lean_int_add`/`_sub`, `lean_int_dec_eq`/`_lt`/`_le`) join the trusted
  `lean_native_rt.c` shim and the pinned `libleanrt` / GMP big-`Int` implementation. Their reference
  semantics (`IntSym.sem`, `Runtime/IntRuntime.lean`) and the representation invariant
  `ValRepresentsInt` (small `Int` as `lean_box((unsigned)i)`, big `Int` as a signed `LeanMPZ` cell) are
  proved in `Proofs/H3/IntSoundness.lean`; the bridge refinement in `Proofs/H3/IntBridge.lean`. The C
  side is trusted and checked by `h3_runtime_sig_check.py`, not proved.
- **H3.4 second-kernel audit (`#575`) & hybrid `con-leche-native -O3` (Slice 42)**: stock
  `con-leche --verified` re-checked all 117 `Proofs/` `.olean`s (244,764 decls) and the Slice 42
  hybrid `-O3` `con-leche-native` binary (`1,179` LNIR native symbols, `0`
  `--allow-multiple-definition`, `nm`-verified) achieved `0`-mismatch `--jobs=8` differential
  parity with stock `con-leche` over all 159 `Proofs/**` `.olean`s (`253,133` decls,
  `benchmarks/h3_con_leche_native_receipt.json`) as an independent auditor; the upstream Lean
  v4.36.0 kernel in §1 remains the primary trusted kernel.
- **H3.5 certified accelerator pass runner (`#571`) — zero TCB added**: untrusted `AccelProposer`
  search is gated per site by the proved `RewriteCert` checker `checkClaim`
  (`runAccelCode_sound` and `runAccelCode_rejected_id` in `lean/LeanNative/Proofs/H3/AccelCertSoundness.lean`,
  audited in `Proofs/AxiomAudit.lean`); 0 accelerator passes are enabled in `defaultPasses`.
- **Not yet inventoried**: the exact linkage of a shipped artifact (which runtime objects the produced
  binaries import) — that needs `ldd`/`nm` on a build product, and no builds were run for this pass.

## 8. Assumptions register (relied on, not proved in-repo)

1. `RealLCNFSemantics` agrees with Lean's own evaluation — differential test not landed (`H1.1`,
   acceptance `mismatch_count == 0`; no such test result exists yet).
2. The H1 theorem statement is not frozen or hash-pinned yet (`H1.F` is an open leaf).
3. The generated coverage matrix is not final (`H1.0` is an open leaf;
   `scripts/lcnf_coverage_results.json` is committed).
4. The `Contract V4 M2`/`M3` theorems are stated over the in-repo `"OLEN"` v1 model — `ConLeche.lean`
   says so in-file (module docstring: "binary `"OLEN"` v1 … shard model format, NOT raw Lean 4
   `.olean`"), as does the root `README.md:42`. Leaf `G1b` adds a real-`.olean` layer in the same
   file (section "Real Lean 4 v4.36.0 `.olean` Header & Root-Bounds Validator"):
   `parseRealOleanHeader` checks the 96-byte v4.36.0 header (magic `"olean"`, version `2`/`3`,
   NUL-padded `"4.36.0"`, githash `611c117b…`, little-endian `base_addr` and root pointer) and that
   the root lands 8-aligned inside the object region; `parseRealOleanHeader_iff`,
   `olen_shard_not_real_olean`, `real_olean_bridge_sound` and `real_olean_checkDecl_sound` are
   kernel-checked with `0 sorryAx` and only `propext`, `Quot.sound`, `Classical.choice`.
   **Trusted, not proved:** the compacted object region is decoded into declarations by Lean's C
   runtime (`lean_compacted_region_read`, called from `readModuleData`). The Lean model takes that
   reader's output as the `decoded` argument of `parseRealOlean`; the theorems say those
   declarations are CIC-valid in the `ConLeche` model once the header passes, not that the reader
   decodes the region faithfully, nor that the `ConLeche` model is Lean's kernel. The header layout
   was checked against all 2,591 `.olean` files of the v4.36.0 toolchain, not proved from Lean's C
   sources. The kernel-backed witness of leaf `A2`
   (`audit-spec --kernel`) reads real `.olean` files through Lean's own kernel replay, but it
   trusts Lake's trace and `.hash` sidecars to bind the `.olean` to its source: an attacker who
   rewrites the `.olean`, its sidecar and its trace consistently is caught only by the kernel
   replay itself, not by the freshness check.

## 9. Release Proof-Accounting & TCB Reduction Ledger (H4.3, aligned with `#608`)

Starting in Phase 4, every `turbo-lean` / `LeanNative` release must report **`proved` (`fully_proved`)**
separately from **`compiled` (`fully_lowered` / linked `native_symbols`)** so lowering coverage is
never conflated with end-to-end semantic proof coverage:

| Metric | Meaning | Current `con-leche@501589f5` Baseline | Evidence |
| :--- | :--- | :--- | :--- |
| **`compiled` (LCNF lowered)** | Non-aux impure LCNF declarations accepted by `ingestLCNFImpureDecl` (includes `lowered_unproved` cross-declaration calls). | `41,431 / 41,578` (`99.6%`); `14,268 / 14,415` (`99.0%`) ex-pin-tables | `benchmarks/h3_con_leche_lowering.json` |
| **`compiled` (source `fully_lowered`)** | Source computational declarations whose attributed LCNF declarations all lowered. | `1,742 / 1,875` (`92.9%`) | `benchmarks/h3_con_leche_lowering.json` |
| **`compiled` (linked native symbols)** | `nm`-verified LNIR symbols linked into `con-leche-native -O3` (`0` `--allow-multiple-definition`). | `1,179` (`590` `native_proved` + `589` `native_lowered`; `6.59%` of non-pin decls) | `benchmarks/h3_con_leche_native_receipt.json` |
| **`proved` (source `fully_proved`, pure-leaf)** | Source declarations whose attributed LCNF decls all satisfy single-decl `lowerRealLCNFDecl_sound_rt` + `recRefinement` (no external/runtime shim or cross-decl call). | `112 / 1,875` (`6.0%`) | `benchmarks/h3_con_leche_lowering.json` |
| **`proved` (source `fully_proved_with_lib`)** | Source declarations whose attributed LCNF decls all satisfy a proved single-decl runtime/lib-closure soundness theorem (no cross-decl `con-leche` call). | `273 / 1,875` (`14.6%`) | `benchmarks/h3_con_leche_lowering.json` |
| **`lowered_unproved` (vacuous cross-decl calls)** | Declarations that lower cleanly to LNIR but call another `con-leche` declaration or outlined JP helper, leaving single-decl `lowerRealLCNFDecl_sound*` vacuous until whole-module `FuncsRel` closes them. | `35,344 / 41,578` LCNF decls (`8,357 / 14,415` ex-pin-tables) | `benchmarks/h3_con_leche_lowering.json` |

### Release TCB Contraction Ratchets
1. **Strict `fully_proved` closure metric (`#608`)**: Distinguish single-decl self-call/runtime-table `proved` buckets from **100% transitively proved closures** (every transitive local callee proved under a shared whole-module `FuncsRel` context), publishing both alongside `compiled` on every release.
2. **Backend emitter contraction (§5)**: Track and monotonically reduce unverified string-interpolation sites in `lean/LeanNative/Backend/LLVM.lean` as production emission migrates onto proved `LLVMAst` pretty-printing.
3. **Zero-string-registry certificate hygiene**: Keep `Proofs/CertChecker.lean` 100% elaboration-checked `Lean.Name` `ConstantInfo.thmInfo` references covered by `Proofs/AxiomAudit.lean` (`0 sorryAx`, `0` dangling references).
4. **Runtime shim accountability (§7)**: Every `lean_native_rt_*` shim added to `lean_native_rt.c` stays explicitly enumerated in `leanRuntimeTable`, signature-checked by `scripts/h3_runtime_sig_check.py`, and accounted for in the release TCB diff.
