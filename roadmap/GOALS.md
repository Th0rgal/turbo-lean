# `turbo-lean` North-Star Technical Goals (`G1`–`G5`)

> [!IMPORTANT]
> **Repository Split & Canonical Roadmap Reconciliation (Base `559cef1`)**:
> - **`LeanNative` is now a standalone repository** at [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) (split landed at `lean-native@9d700f83d463`, cleaned up in `#665`). Sections below referencing `LeanNative`, `LCNF → LNIR`, `LLVM`/`PTX`/`Metal`/`StableHLO`, and `lean-mlir`/`LNSym`/`sail-riscv-lean` are retained as historical north-star context; active native-compiler work lives in `Th0rgal/lean-native`.
> - For standalone `Th0rgal/turbo-lean`, the **canonical** strategic plan, honest Step 0 inventory, subsystem stability tiers, and architecture decisions live in [**`roadmap/ROADMAP.md`**](./ROADMAP.md), [**`roadmap/ARCHITECTURE_DECISIONS.md`**](./ARCHITECTURE_DECISIONS.md), [**`roadmap/OPEN_CHALLENGES.md`**](./OPEN_CHALLENGES.md) (`TL-01`..`TL-20`), and [**`benchmarks/scoreboard.json`**](../benchmarks/scoreboard.json).

> **Scope**: This document defines **what** `turbo-lean` and `LeanNative` must achieve across five orthogonal technical pillars. It contains **zero** agent-orchestration heuristics; execution strategies live exclusively in [`MAXWELL_STRATEGIES.md`](./MAXWELL_STRATEGIES.md), and exact machine-checkable theorem contracts live in [`VALIDATION_CONTRACTS.md`](./VALIDATION_CONTRACTS.md).

---

## Goal G1: Pluggable Kernel Architecture & Receipt Sovereignty (`standard` C++ `Environment.replay` + Optional `con-leche` + `lean4lean`)

### Problem Statement & Ecosystem Reality
Every target Lean 4 project (`Mathlib`, `EthLib`, `eth-act/clifv`, `init-e`, and `turbo-lean` itself) pins a specific upstream `lean-toolchain` (for example `leanprover/lean4:v4.24.0`, `v4.28.0`, or `v4.36.0`), whereas [`leanprover/con-leche`](https://github.com/leanprover/con-leche) (Joachim Breitner / Lean FRO — a ~1,700 LOC pure-Lean typechecker proven sound against `ZFC + universes` at **~0.69× the CPU instructions** of the C++ kernel) tracks a single upstream Lean toolchain/export format at a time and parses `lean4export` streams out of the box. Consequently, `turbo-lean` cannot force a single hardcoded external kernel across every target repository's `lean-toolchain`: kernel verification must be **pluggable, toolchain-compatible, and cryptographically bound into every receipt**.

### Target Architecture
1. **Pluggable Kernel Engine Contract (`--kernel <auto|standard|con-leche|both>` / `[kernel] engine` / `TURBO_LEAN_KERNEL_ENGINE`)**:
   - **`standard` (Default Universal Baseline)**: Every target repository's exact pinned `lean-toolchain` C++ kernel (`Kernel.Environment.replay` + `Inspector.lean` + `StatementHash.lean`), universally compatible across all Lean 4 versions.
   - **`con-leche` & `both` (Strict Opt-In Verified Lean-in-Lean Kernel)**: Runs `leanprover/con-leche` standalone or in dual-auditor lockstep alongside `standard` (`both`) when a compatible `con-leche` backend is registered for the project's `lean-toolchain`. Explicit `--kernel con-leche` and `--kernel both` **fail closed** (exit non-zero, emit no verified verdict or receipt) whenever `con-leche` is unavailable or incompatible with the target `lean-toolchain` — never silently downgrading to `standard`.
   - **`auto` (Toolchain-Aware Selection)**: Selects a registered compatible `con-leche` backend when available for the target `lean-toolchain`, and otherwise transparently resolves to `standard` while recording the exact resolved engine in JSON outputs and receipts.
   - **Precedence & `--base` Policy Isolation**: Explicit CLI `--kernel` overrides `TURBO_LEAN_KERNEL_ENGINE`, which overrides `[kernel] engine` in `turbo-lean.toml`. In `pr-verify` and `ci-verify --base <ref>`, `[kernel] engine` is read strictly from `--base` (an untrusted PR branch edit to `turbo-lean.toml` is ignored); `ci-verify` without `--base` ignores checkout `turbo-lean.toml`.
2. **Cryptographic Receipt Kernel Provenance (`VerificationReceipt`)**:
   - Every newly issued `VerificationReceipt` (`ci-verify`, `pr-verify`; `schema_version = 2`) records and domain-separates `kernel_engine` (`"standard" | "con-leche" | "both"`), `lean_toolchain`, and `con_leche_rev` (`Option<String>`) inside the length-prefixed `compute_receipt_blake3` digest (and therefore inside optional Ed25519 `ed25519-v1` signatures). `verify-receipt` fails closed on tampered provenance, missing/empty `lean_toolchain`, `"standard"` carrying a `con_leche_rev`, or `"con-leche"`/`"both"` missing `con_leche_rev`, while preserving offline verification and `--baseline-receipt` comparison for legacy `schema_version = 1` receipts.
3. **Vendored `con-leche` Backend & Zero-Copy `.olean` Bridge (`lean/TurboLean/Kernel/ConLeche/`)**:
   - Integrate `leanprover/con-leche`'s `RecM` typechecker and `ZFC` soundness proofs (paired with [`digama0/lean4lean`](https://github.com/digama0/lean4lean) corner cases) behind a zero-copy mmap `.olean` / `Lean.ConstantInfo` reader (`LeanSys.Mmap`) and `LeanNative`-compiled `turbo-con-leche` binary (`< 0.65×` C++ kernel instructions on compatible toolchains), unlocking `--kernel con-leche` and `--kernel both`.

---

## Goal G2: Elaboration De-Trusting & Sub-Millisecond CAS Proof Distillation

### Problem Statement
In Lean 4 builds, **85–95% of wall-clock time** is spent in `Lean.Elab` (`MetaM`, typeclass synthesis `synthInstance`, and tactics like `simp`, `omega`, `aesop`, `bv_decide`), while kernel checking takes only 5–15%. Moreover, macros, custom elaborators, and notations can silently alter a theorem's surface statement during elaboration.

### Target Architecture
1. **Surface-Syntax Header Round-Trip Audit (`HeaderPin`)**:
   - Never trust `Lean.Elab` to preserve a human-written theorem statement.
   - After elaborating a top-level theorem/definition header into `ConstantInfo.type`, run a deterministic **Explicit Pretty-Printer & Surface AST Matcher** (`pp.all = true`, `pp.universes = true`, `pp.explicit = true` structural comparison against the parsed `.lean` surface signature) and verify zero shadowed local binders (`shadowed_constants == 0`).
2. **Untrusted Elaboration $\to$ Distilled CAS Kernel Witness (`LNIR_EXPR_V1`)**:
   - Treat `Lean.Elab` strictly as a **cold-path hint generator** for proof bodies.
   - When a declaration is elaborated once, extract and compress its resulting kernel `Expr` proof term (or zero-dependency certificate: `simp only [...]` lemma list, Farkas linear combination witness for `omega`, LRAT witness for `bv_decide`, `MathlibZeroDepCert`) into the content-addressed store (`LeanSys.Store`).
3. **Warm Build & CI Elaboration Bypass**:
   - Whenever a theorem's statement and dependency cone hashes match the CAS, **skip `Lean.Elab` and `MetaM` 100%** and feed the cached `LNIR_EXPR_V1` proof term directly into the `con-leche` kernel checker (`< 1 ms` per module).
4. **Elaboration Hotspot Accelerators (Cold Path)**:
   - Cache `DiscrTree` and `synthInstance` diamond resolutions in memory-mapped `.olean` sidecars so cold `MetaM` elaboration of algebra/analysis modules (`R1`/`R2`) drops by $\ge 2.5\times$.

---

## Goal G3: End-to-End Semantic Sovereignty (Closing the Frontend & Backend Trust Sandwich)

### Historical Baseline & Remaining Trust Gaps
`LeanNative` pairs operational semantics (`evalCode` in `LeanNative/Semantics/Eval.lean`) and machine-checked proofs for middle-end passes, `SymbolicTV`, `RealLCNFBridge`, and typed Target-IR AST subsets (`LLVMAst`, `PTXAst`, `MetalAst`, `StableHLOAst`) with two remaining end-to-end gaps (having historically started from):
1. **Frontend (`LeanNative/IR/Bridge.lean` & `RealLCNFBridge.lean`)**: Historically lowered `Lean.Compiler.LCNF.Code` using string-suffix matching and inline rewrites (since extracted to modular passes with `Bridge.lean` compressed to `< 350` LOC and `RealLCNFBridge` verified on scalars/tuples/Stage-1D ADTs against in-repo `RealLCNFSemantics`), while upstream `lean4lean` `LCNF` semantics and higher-order/recursive `LCNF` coverage remain open.
2. **Backend (`LeanNative/Backend/LLVM.lean`, `MLIRGPU.lean`, `Metal.lean`, `Driver/CoreCLI.lean`)**: Production text emitters still serialize parts of LLVM IR, CUDA PTX, Apple Metal 3.0, and C-ABI SIMD kernels via direct string formatting outside the proved Target-IR AST pretty-printers, and the Target-IR semantics are not yet bridged to upstream `lean-mlir`, `LNSym`, or `sail-riscv-lean`.

### Target Architecture

```
Lean 4 Surface Syntax
   │  (G2: HeaderPin Audit + CAS Proof Distillation)
   ▼
Kernel Expr / ConstantInfo ──► Verified by `con-leche` (G1: ZFC Soundness)
   │
   ▼
Lean.Compiler.LCNF.Code (`lean4lean` LCNF Operational Semantics)
   │  (G3.1: Verified 1-to-1 Syntactic Bridge, 0 inline optimizations)
   ▼
LNIRCode (`LeanNative/Semantics/Eval.lean` + Full-Bitwidth `BitVec 64` Heap/RC Semantics)
   │  (G3.2: Compositional `VerifiedTransformContract` Passes + Total `SymbolicTV`)
   ▼
Typed Target IRs Grounded in Official External Semantics (G3.3):
   ├─► LLVM / MLIR SCF & Arith (`opencompl/lean-mlir`: `BitVec` + `PoisonOr` Alive2 semantics)
   ├─► ARM64 NEON / Crypto (`leanprover/LNSym`: Armv8 AArch64 ISA semantics & `cosim`)
   ├─► RISC-V RV64 (`opencompl/sail-riscv-lean`: Official Sail RISC-V ISA semantics)
   └─► GPU SIMT (`GPUIR` / `Metal 3.0` / `PTX`: Warp/threadgroup barrier & buffer-offset semantics)
```

#### G3.1 — Pure, Verified `LCNF → LNIR` Frontend (`Bridge.lean`)
- **Completed Baseline**: Canonical `Lean.Name` primitive lookup (`Bridge.lean` with `0` `callee.endsWith` occurrences), pass extraction out of `Bridge.lean` (`<= 350 LOC` CI gate), and `RealLCNFBridge` refinement proofs against in-repo `RealLCNFSemantics` for the scalar/tuple/Stage-1D ADT subset.
- **Remaining Upstream Frontend Refinement**: Ground `LCNF.Code` evaluation in upstream `digama0/lean4lean` operational semantics and extend verified lowering to higher-order closures, general recursive `LCNF` declarations, and remaining primitive operations.

#### G3.2 — Full-Bitwidth `LNIR` Semantics & Proof-Carrying Middle-End (`Transform/`)
- **Upgrade `Value` & `HeapState` (`Eval.lean`)**:
  - Replace truncated `Nat` array/tuple elements with exact `BitVec 64`, `BitVec 128` (`GF(2^128)` carryless `clmul`), nested `Value` trees, and explicit IEEE-754 `Float` bits.
  - Unify `Eval.lean`'s `HeapState` with `Spec.lean`'s `RCState` so reference-counting (`incRef`, `decRef`, `isExclusive` in-place mutation) is verified on actual `LNIRCode` programs rather than disconnected 3-line models.
- **Type-Enforced Pass Pipeline (`VerifiedTransformContract`)**:
  - Deprecate string-based `OptimizationCert.theoremRef : String` in `CertChecker.lean`.
  - Every pass registered in `Transform/Pass.lean` must inhabit `VerifiedTransformContract` (`run : LNIRDecl → LNIRDecl` paired with `sound : ∀ d, CodeRefines d.body (run d).body`) or pass the total `SymbolicTV` verifier (`symbolicCodeRefines d.body (run d).body = true` bridged via `symbolicCodeRefines_sound`).

#### G3.3 — Official Mechanized Target Semantics (`lean-mlir`, `LNSym`, `sail-riscv-lean`)
- **LLVM & MLIR (`opencompl/lean-mlir`)**:
  - Replace raw string interpolation in `Backend/LLVM.lean` and `Backend/MLIRGPU.lean` with an AST lowering into `lean-mlir`'s intrinsically-typed `llvm`, `arith`, and `scf` dialects.
  - Prove lowering soundness against `lean-mlir`'s `BitVec` + `PoisonOr` (poison/undef) semantics, ensuring `nuw`/`nsw`/division-by-zero/shift-overflow UB can never be introduced by `LeanNative`.
- **ARM64 NEON / Crypto (`leanprover/LNSym`)**:
  - Verify `LeanNative`'s critical ARM64 kernels (`vmull_p64` carryless multiply, `veorq_u64` / `eor3` `TriNeon` 3-lane accumulator, Radix-4 NTT butterflies, BLAKE3 compression) against `leanprover/LNSym`'s formal Armv8 AArch64 instruction semantics and hardware co-simulation (`cosim`).
- **RISC-V RV64 (`opencompl/sail-riscv-lean`)**:
  - Ground all RISC-V codegen and cycle/tick bounds in `opencompl/sail-riscv-lean` (mechanized Sail RV64 specification).
- **GPU SIMT (`CUDA PTX` & `Apple Metal 3.0`)**:
  - Formalize multi-thread warp/threadgroup execution with shared-memory bank access, barrier synchronization (`syncthreads` / `threadgroup_barrier`), and M3 Metal buffer-offset bounds (`in_byte_off`, `out_byte_off` alignment & disjointness), proving race-freedom and observational equivalence to sequential `LNIRCode.parFor`.

---

## Goal G4: Radical Simplicity & Internal Abstractions (The LOC Compression Ratchet)

### Historical Motivation & Ratchet Baseline
Early feature waves accumulated substantial structural duplication across the repository (subsequently ratcheted down by CI gates `Bridge.lean <= 350 LOC` and `CoreCLI.lean <= 1000 LOC`, with backend string-emitter unification continuing below):
- `lean/LeanNative/Driver/CoreCLI.lean` *(removed from this repository in the `lean-native` split cleanup, `#665`)* had grown to **~7,500 LOC** of embedded C/SIMD/Metal source strings (now gated at `<= 1,000 LOC`).
- `lean/LeanNative/IR/Bridge.lean` *(removed from this repository in the `lean-native` split cleanup, `#665`)* had grown to **~2,000 LOC** of ad-hoc Wave 15–32 AST matchers (now gated at `<= 350 LOC`).
- `lean/LeanNative/Spec.lean` *(now in [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native))* and `lean/TurboLean/Spec.lean` accumulated repetitive 4-field boolean `MetaGateSpec` blocks suitable for higher-order combinator factoring.

### Target Architecture (Compress Maintained LOC by $\ge 50\%$ While Increasing Coverage)
1. **Replace 32 Ad-Hoc Optimization Waves with 3 Compositional Verified Engines**:
   - **Engine 1 — Verified Equality-Saturation / Declarative Peephole Engine (`Transform/EqSat.lean`)**:
     One generic congruence-closure + context-lifting theorem (`applyRewriteTable_sound`) parameterized by a compact table of verified `BitVec` / `GF(2^128)` algebraic rules (subsuming `AlgebraicOpt`, `PeepholeProofs`, `Superopt`, `low_twiddle_zmm_ntt`, `trineon_fold_four`, and lazy 256-bit reduction).
   - **Engine 2 — Structured Polyhedral Loop (`scf`) & Buffer Scheduler (`Transform/LoopSchedule.lean`)**:
     One parameterized affine loop transformer handling loop fusion, strip-mining/tiling, 2-layer Radix-4 NTT butterfly fusion, 2D stencil Halo tiling, and ping-pong buffer rotation under a single induction principle.
   - **Engine 3 — Linear RC Ownership & Alias Abstract Interpreter (`Transform/OwnershipRC.lean`)**:
     One forward/backward abstract interpretation lattice over `LNIRCode` proving borrow inference, `incRef`/`decRef` cancellation, tuple unboxing (`UnboxTupleSROA`), and `isExclusive` in-place array updates (`HoistExclusivity`).
2. **Unify Remaining Direct String Emitters onto Proved Target-IR AST Pretty-Printers**:
   - With `Driver/CoreCLI.lean` already compressed under its `<= 1,000 LOC` CI ratchet (`990 LOC`), route remaining direct string codegen paths in `Backend/LLVM.lean`, `Backend/MLIRGPU.lean`, `Backend/Metal.lean`, `Backend/Hybrid.lean`, and `Driver/CoreCLI.lean` through verified `LNIR → TargetAst → TargetAst.pp` pipelines.
   - **Stage 1 partial progress**: PTX custom-scalar kernels use `PTXLower.lowerKind` and `ppPTXKernel`, with M7/M8 targeting the live lowerer. Covered Metal scalars, device functions and wrappers use AST printers, with M9/M10 targeting `MetalLower`; covered i64 StableHLO map/zip/saxpy/dot bodies use `ppBody`, preserving TPU attributes. An optional LLVM AST-emission entrypoint (`LLVMEmitVerify`) agrees with `LLVMLower`; the production runtime emitter in `LLVM.lean` remains separate. Parsers, general covered roundtrip theorems (`parse ∘ pp = some`), and canonical printer injectivity are proved in kernel across covered scalar PTX operands/addresses/instructions/statements/kernels (`parsePTXKernel_roundtrip`, `ppPTXKernel_injective_on_canonical`), Metal canonical expressions/types/attributes/parameters/statements/blocks/kernels (`parseMSLKernel_roundtrip`, `ppMSLKernel_injective_on_canonical`), and the 22-operation covered StableHLO fragment plus `FuncOp` with SSA `TypeEnv` threading (`parseStableHLOOp_roundtrip`, `ppStableHLOOp_injective_on_canonical`, `parseFuncOp_roundtrip`, `ppFuncOp_injective_on_canonical`), together with lowerer canonicality and roundtrip corollaries (`PTXLowerProofs.lowerKind_canonical`/`lowerKind_roundtrip`, `MetalLowerProofs.lowerKind_canonical`/`lowerKind_roundtrip`, `MLIRGPU.lowerStableHLODeclFunc_canonical`/`lowerStableHLODeclFunc_roundtrip`, and `lowerToStableHLO_canonical`/`lowerToStableHLO_roundtrip`) under explicit lexical identifier-validity premises. The axiom audit contains 835 unique theorems (`830` `LeanNative.*` plus `5` `ConLeche`/`TurboLean.ElabAudit`). Executable kernel roundtrip guards also cover representative live lowerer outputs, including M9/M10 inputs. Uncovered constructors (`StableHLOOp.dynamicSlice`/`reduce`, non-scalar PTX atomic reductions, general LLVM instruction/function parser roundtrips) and remaining direct string emitters in `LLVM.lean`, `MLIRGPU.lean`, `Metal.lean`, `Hybrid.lean`, and `CoreCLI.lean` remain open under `G4`.
   - **CI impact planning implemented**: `scripts/ci_impact_plan.py --self-test` exercises real Git histories, documentation boundaries, deletions, renames, file modes, immutable-tree digests, and forced full runs. Both workflows use impact decisions and digest-keyed build caches. Successful-verification receipt reuse is not implemented.
3. **Parameterized Spec Combinators**:
   - Replace repetitive `MetaGateSpec` boilerplate with higher-order dependent combinators (`Spec.andGate`, `Spec.boundedWindowGate`, `Spec.refinementGate`) that automatically synthesize `sound`, `complete`, `posWitness`, and `negWitness` proofs from declarative domain constraints.

---

## Goal G5: Continuous Non-FV Differential Conformance & Miscompilation Fuzzing

### Target Architecture
Even with machine-checked proofs, specification blind spots (e.g., mismatched FFI calling conventions, unmodeled runtime closures, or ABI alignment edge cases) can only be caught by executing real programs end-to-end.
- Establish the automated **3-Way Differential Conformance Harness** defined in `CONFORMANCE_SUITE.md` *(removed from this repository in the `lean-native` split cleanup, `#665`)*, requiring **100% bitwise output parity and zero RC heap leaks** across:
  1. Stock Lean 4 C compiler (`lean -c`),
  2. Formal `LNIR` operational interpreter (`evalDecl`), and
  3. `LeanNative` compiled native/SIMD/GPU binaries
  on the official Lean 4 run-test suite, real Lake packages (`Batteries`, `SciLean`, `LeanSys`, `ArkLib`), and 10,000+ grammar-fuzzed `LCNF` programs.

---

## Remaining Open Roadmap Items

> **Order of work**: see [`HORIZONS.md`](./HORIZONS.md). It also lists which statements below are stale; this section is replaced by one issue per leaf in the roadmap truth pass (`R0`).

### Priority 0 — Zygote CoW fork pool (landed)

> **R0 note**: this section describes landed behaviour, not remaining work: `lean/TurboLean/ZygoteFork.lean`, `lean/TurboLean/ZygoteWorker.lean` and `crates/turbo-lean/src/zygote_fork_posix.lean` exist on `main` (race-fork jobs env read at `zygote_fork_posix.lean:92`), `closure_pool_digest` is keyed in `crates/turbo-lean/src/zygote.rs:6410,6978`, and prefix-outline `.olean`s are emitted via `ensure_prefix_outline_olean` (called at `crates/turbo-lean/src/check/single_decl.rs:3791`). Kept until the one-issue-per-leaf replacement lands.

- **`ZygoteFork` (`CompactedRegion` + POSIX `fork` CoW Isolation)**: `lean/TurboLean/ZygoteFork.lean` (pure-Lean Lake interface; POSIX runtime in `crates/turbo-lean/src/zygote_fork_posix.lean`) and `lean/TurboLean/ZygoteWorker.lean` compact imported `Environment` headers into mmap-style `CompactedRegion` pages and run parallel `race_candidates` tactics (`min(ncpus, 4)`, bounded by `TURBO_LEAN_RACE_FORK_JOBS`) and opt-in per-shard checks (`TURBO_LEAN_ZYGOTE_FORK_SHARDS=1`) inside quiesced-task-manager POSIX `fork` children (`_exit` without C++ atexit destructors, immediate `SIGKILL` + `waitpid` sibling reaping on first `0 sorryAx` kernel-verified winner, fail-closed worker poisoning on `runtimePanicErr`).
- **Closure-Digest Pool & `LocalZygoteDaemon` Deduplication Across Worktrees**: `ResolvedZygoteContext::closure_pool_digest` and `HttpShardReceiptContext` key `ZYGOTE_POOL` workers, verified-shard memos, and `/check-shard` import contexts by materialized `.olean` closure + declarative Lake input content digests rather than worktree filesystem paths, while stripping caller-worktree `LEAN_PATH` / `TURBO_LEAN_PROJECT_DIR` from auto-spawned `LocalZygoteDaemon` environments.
- **Automatic `.olean` Prefix Outline for Deep `--decl`**: When checking a deep declaration without a prebuilt `<Module>.olean`, `build_prefix_outline_plan_with_split` and `ensure_prefix_outline_olean` emit a content-addressed `_TurboOutline_<hash>.olean` at quantized prefix checkpoints via `ZygoteWorker` (`emit_outline_olean:`, never written to `TheoremProofCAS`), allowing subsequent `--decl` edits in the file tail to import the cached outline `.olean` in milliseconds while still auditing `target_decl` against `0 sorryAx` and pinned kernel statement hashes.

- **`G1` (`con-leche` Zero-Copy Kernel & Compiled-Import `csimp` Attestation)** *(R0 status: `con-leche` is wired today as an external binary — `#448`, `#449`; the `Contract V4 M2` theorems hold over the in-repo `"OLEN"` model, not real `.olean` — `#460`; `auto` is routed by PolicyGates to con-leche when `conLecheSupported` is true, but the current Rust resolver does not probe support for `auto`, so production `auto` currently resolves to standard; the cache-key binding below is open)*: Vendor official `leanprover/con-leche` (+ `lean4lean` corner cases), replace the self-contained `"OLEN"` model with a direct Lean 4 `.olean` / `ConstantInfo` mmap reader for compatible `lean-toolchain`s, and register the compiled `con-leche` backend behind the landed `--kernel <auto|standard|con-leche|both>` selector and `schema_version = 2` provenance receipts. While root-module `@[csimp]` / `local csimp` replacements are audited (`scripts/test_kernel_gate_audit.py`), Stage B follow-up remains open to audit transitive compiled imports for `csimp`, bind `csimp` posture into action/cache keys, and attest it in `VerificationReceipt`.
- **`G2` (`HeaderPin`, CAS Proof Distillation & Layer 4 Spec-Auditor Hardening)**:
  - **Stage A (Landed in `crates/turbo-lean/src/audit_spec.rs`)**: Lexer-aware `let`-inlining and interpolated-string splice scanning (`s!"...{x}..."` vs. plain literals), fail-closed TOML/JSON policy loading (`#[serde(deny_unknown_fields)]`), segment-aware path glob matching (`*` vs. `**`), balanced multiline `@[...]` / modifier scope-violation scanning, diagonal/boundary vacuity probing and honest `heuristic_unverified_*` vs. `eval_refuted_postcondition` witness labels, private `0700` cache directories, permutation-invariant per-target batch policy resolution, and fail-closed `--decl` / `--json` CLI exit codes.
  - **Stage B (Landed in `#451`, `#452`)**: Forward `project_dir` in MCP `turbo_audit_spec` (`mcp.rs`), add native diagonal seeding inside `fast_check.rs`, and add two-sided Lean kernel gate tests for `MetaGateSpec` / `CveSubspec` (`PolicyGates.lean`) alongside `HeaderPin` surface-vs-`ConstantInfo.type` comparison and `TurboStore` `Expr` replay. The `MCP5` persistent MCP session-pool experiment (`origin/h2-mcp-5-sessions`) measured `ci_low = 0.0` (`gate.pass = false`) and was closed DO-NOT-SHIP without a PR.
- **`G3.1` & `G3.2` (Broader `LCNF` Coverage & H3.1–H3.5 Closeout)**: H3.1–H3.5 landed recursive/mutual heap-ADT lowering on stock Lean's expanded path (`#568`, plus `#567`), proved H3.2/H3.3 runtime-table fragments (`#539`, `#556`, `#558`, `#561`, `#564`, `#565`), the H3.4 `con-leche` scalar differential CI gate (`#538`, 3/3 `Scan/Fast.lean` + 7/7 `Kernel/Expr.lean`, 10/10 mutants killed) and 124-module `exe_closure` lowering benchmark + 117-module second-kernel self-check (`#575`, native `con-leche` build still `blocked`), and the H3.5 certified `RewriteCert` accelerator pass runner (`#571`, 6 mutant kills, 0 passes kept after post-pipeline measurement). Remaining open work: wiring H3.2/H3.3 runtime families into `RealLCNFBridge`, upstream `lean4lean` `LCNF` semantics, Slice-2 raw `reset`/`reuse` and atomic RC, closures/higher-order `.fvar` calls in `RealLCNFBridge`, `letrec`, signed `Int*`, and full LLVM heap-op codegen.
- **`G3.3` & `G4` (Upstream Semantics & Unified AST-to-Text Emission)**: Link upstream `opencompl/lean-mlir`, `leanprover/LNSym`, and `opencompl/sail-riscv-lean`, and route production `LLVM`/`PTX`/`Metal`/`StableHLO` text emission directly through the proved Target-IR AST pretty-printers instead of standalone string emitters.
- **`G5` (Ecosystem Differential Fuzzing & Emitter Mutant Universe Hygiene)**: Expand 3-way differential conformance (`--tier C2,C3`) across 250+ upstream `lean4/tests/lean/run` files, real Lake packages (`Batteries`, `LeanSys`, `SciLean`), and 10,000-seed nightly `LCNF` fuzzing. `scripts/emitter_mutants.json`'s `comparison_universe` is now exactly the ten live, applicable mutants `M1`–`M10`: the Stage B follow-up retired the `not_applicable` `M11` from the universe — `bf8ae24` removed the C-ABI scalar emitter functions `M11` mutated (`emitRustScalarExpr`, `emitCScalarExpr`, `emitCAbiBody`), while the `CAbiEmit.lean` file itself remains (1,275 LOC) — and `python3 scripts/emitter_mutants.py --unit-tests` enforces that every universe entry is a live, applicable mutant.

---

## Phase 4 Big-Picture Milestones (`H4.1`–`H4.4`)

To align `G1`–`G5` with measurable release commitments (sequenced in [`HORIZONS.md`](./HORIZONS.md#h4--big-picture-milestones-mcp-lean-native-coverage--speed-tcb-reduction-scope-expansion)), four explicit cross-cutting milestones govern the next release horizon:

1. **Explicit MCP Server Milestone (`H4.1`, `G2`)**:
   - Turn `crates/turbo-lean/src/mcp.rs` into a sub-second agent check/feedback loop (`< 100 ms` warm `turbo_check` / `turbo_agent_step` / `turbo_audit_spec`), grounded in **P4-H1** (`79.6 ms` median warm `check_warm_ir_types` vs `575.5 ms` baseline, `7.23×`, `0` `lake query`/`lean --githash` spawns; `416.7 ms` vs `916.0 ms` on `check_warm_heavy`) and **P4-H3** heavy-cone freshness/shared-memory caching (`shm_cache.rs` + `freshness.rs`). Keep the measured-negative `MCP5` session-pool approach closed DO-NOT-SHIP.
2. **`lean-native` Coverage (>93%) & Certified Optimization Runtime Milestone (`H4.2`, `G3`–`G4`)**:
   - Advance `con-leche` source declaration lowering past **95%** (from the measured `1,742 / 1,875 = 92.9%` baseline in `benchmarks/h3_con_leche_lowering.json`, `147` remaining rejected LCNF decls).
   - Address our honest **H3.5-P1b** finding (`benchmarks/h3_5_code_rewrite.json`: certified `pairCancel` fired on `8` sites / `-197` x86_64 instructions at `-O3`, `0/254,607` mismatches, but `+0.285%` `@1` / `-0.178%` `@8` wall delta stayed inside the `3.072%` A/A noise band with only `1,179` native symbols linked) by clearing the **top-4 native-emission CPU/ABI blockers** (`untagged_scalar_to_ptr_coercion` `1,816`, `abi_param_mismatch` `1,698`, `ctor_scalar_layout_abi` `544`, `lnir_code_size_budget` `117`) and enabling **H2 Bitcode-LTO** across the LNIR/runtime/stock boundary. Exit requires either a statistically significant end-to-end speedup above the A/A noise band or a published, evidence-backed closeout receipt documenting why LLVM `-O3` + stock runtime parity bounds the gain.
3. **TCB Reduction & Release Proof-Accounting Milestone (`H4.3`, `G1`/`G3`/`G4`, aligned with `#608`)**:
   - Report **`proved` (`fully_proved`) vs `compiled` (`fully_lowered` / `native_symbols`)** on every release — distinguishing `100%` kernel-proved closures (`112/1,875` pure-leaf, `273/1,875` runtime-table-parameterized) from `lowered_unproved` cross-declaration calls (`35,344/41,578` LCNF decls) and tracking whole-module transitive proof closure as `FuncsRel` lands — alongside shrinking `Backend/LLVM.lean` string-emitter sites onto proved `LLVMAst` emission (`docs/TRUSTED_BASE.md` §9).
4. **Scope Expansion Milestone (`H4.4`, `G3.3`/`G5`)**:
   - **Multi-arch `LeanNative`**: `arm64`/macOS Apple Silicon and `RISC-V` RV64 compilation and differential conformance (building on the `awsmadi` portability PRs, `verification/lnsym-bridge/`, and `verification/sail-riscv-bridge/`).
   - **Lean Sys**: verified zero-copy systems libraries (`Th0rgal/lean-sys`: `Mmap`, `Store`, `Http`, `Scan`, `Par`) as first-class `LeanNative` build & `C2` conformance targets.
   - **Lean UI**: verified declarative/native UI primitives and cross-platform layout/rendering runtime compiled through `LeanNative` on macOS/arm64, Linux, and mobile/desktop targets with zero-TCB platform backends.
