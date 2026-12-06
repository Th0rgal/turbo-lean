import LeanNative.Backend.LLVM
import LeanNative.IR.BoxedWrapper
import LeanNative.Driver.BuildExeHelpers

/-!
# H3.4 (Slice 41): Closure `m_fun` Function Pointers, Arity `> 16` Wrapper ABI,
# Fail-Closed `calleeParamAbi`, String/Big-Nat/`taggedPtr` LLVM Emission,
# Closed `RuntimeTable` Gate, and Hermetic `-O3` (`BuildExe.lean`)

Mechanized proofs for all six Opus 5.5 Quorum conditions in Slice 41 (C1–C5 & C9):
1. **C1**: `lean_native_rt_alloc_closure` requires a hosted 64-bit target, a statically tracked
   `constU64 funId`, and a matching `closureBoxedSymLLVM funId` wrapper declaration in the module;
   raw-`funId` / missing-wrapper / non-hosted closures fail closed with `some "closure_mfun_not_fnptr"`.
2. **C2**: `closureBoxedSym` wrappers switch to stock `libleanshared`'s `lean_object**`
   (`ptr %arg_arr`) ABI at `arity > 16`, reject non-object signatures fail-closed, and skip
   direct-parameter `lean_native_abi_*` thunk emission.
3. **C3**: `escapeBoxCallArgsPure` and `resolveCalleeParamAbiPure` fail closed on missing
   (Stage-1D or `rawImm`) and wrong-length `calleeParamAbi` metadata (closing Slice 38 N1/N2).
4. **C4**: `allocCtor 249` (string literal) and `allocCtor 250` (big-Nat literal) reject raw/non-constant
   and non-hosted ctors fail-closed, preserve UTF-8 char length vs byte length and canonical limb
   reconstruction, and map `.taggedPtr` uniformly to `ptr` across slot, signature, and ctor-object checks.
5. **C5**: `lookupRuntimeShimAbi?` fails closed on freestanding/ILP32/GPU targets, unknown shims,
   and wrong-arity calls, while admitting exact verified `RuntimeTable` shims on hosted 64-bit targets.
6. **C9**: `checkOptPassOutcome` refuses silent unoptimized fallback when optimization fails, and
   `resolveRuntimeShimPath` / `runtimeShimCandidatePaths` resolve `crates/turbo-lean/runtime/lean_native_rt.c`
   hermetically with zero hardcoded job paths.
-/

namespace LeanNative.Proofs.H3.ClosureMfunLiteralsBridge

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.Backend
open LeanNative.Backend.LLVM
open LeanNative.Runtime

/-! ## C1: Closure `m_fun` real function pointer gate -/

private theorem list_isPrefixOf_append {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (p r : List α), p.isPrefixOf (p ++ r) = true
  | [], _ => rfl
  | a :: ps, r => by
    simp [list_isPrefixOf_append ps r]

/-- C1: every `closureBoxedSymLLVM funId` is recognized by `isClosureBoxedWrapperName`. -/
theorem closureBoxedSymLLVM_isWrapper (funId : Nat) :
    isClosureBoxedWrapperName (closureBoxedSymLLVM funId) = true := by
  unfold isClosureBoxedWrapperName closureBoxedSymLLVM strHasPrefix strHasSuffix
  simp only [String.toList_append, List.append_assoc, List.reverse_append]
  rw [list_isPrefixOf_append]
  rw [list_isPrefixOf_append]
  rfl

/-- C1: `findUnsupportedRcAdtLLVMInCodeAux` admits `lean_native_rt_alloc_closure` on hosted 64-bit
    targets when `funId` is bound via `.constU64` and its boxed wrapper symbol is present. -/
theorem allocClosure_gate_accepts_boxed_fnptr (funId arity numFixed : UInt64) :
    findUnsupportedRcAdtLLVMInCodeAux [] [] .x86_64 [closureBoxedSymLLVM funId.toNat] [] []
      (.letBind 1 .i64 (.scalar (.constU64 funId))
        (.letBind 2 .i64 (.scalar (.constU64 arity))
          (.letBind 3 .i64 (.scalar (.constU64 numFixed))
            (.letBind 4 .objPtr (.call "lean_native_rt_alloc_closure" [1, 2, 3] .objPtr false)
              (.ret 4))))) = none := by
  simp [findUnsupportedRcAdtLLVMInCodeAux, rcAdtLLVMLeafExpr?, rcAdtCtorCallSig?,
    targetSupportsHostedRuntimeTable, TargetArch.isFreestandingEmbedded, TargetArch.isILP32,
    slotLLVMType, List.lookup, LNIRType.containsHeapObject]
  refine ⟨by decide, by decide, ?_⟩
  simp [List.filter, List.lookup]

/-- C1 (killed raw-`funId` mutant): when the boxed wrapper declaration is absent from
    `closureBoxedDecls`, `lean_native_rt_alloc_closure` fails closed with `"closure_mfun_not_fnptr"`. -/
theorem allocClosure_gate_rejects_missing_wrapper (funId arity numFixed : UInt64) :
    findUnsupportedRcAdtLLVMInCodeAux [] [] .x86_64 [] [] []
      (.letBind 1 .i64 (.scalar (.constU64 funId))
        (.letBind 2 .i64 (.scalar (.constU64 arity))
          (.letBind 3 .i64 (.scalar (.constU64 numFixed))
            (.letBind 4 .objPtr (.call "lean_native_rt_alloc_closure" [1, 2, 3] .objPtr false)
              (.ret 4))))) = some "closure_mfun_not_fnptr" := by
  simp [findUnsupportedRcAdtLLVMInCodeAux, rcAdtLLVMLeafExpr?, rcAdtCtorCallSig?,
    targetSupportsHostedRuntimeTable, TargetArch.isFreestandingEmbedded, TargetArch.isILP32,
    slotLLVMType, List.lookup, LNIRType.containsHeapObject]

/-- C1 (killed dynamic-`funId` mutant): a non-constant `funId` parameter fails closed with
    `"closure_mfun_not_fnptr"` even when wrapper declarations exist. -/
theorem allocClosure_gate_rejects_nonconst_funId (cDecls : List String) :
    findUnsupportedRcAdtLLVMInCodeAux [] [(0, .i64), (1, .i64), (2, .i64)] .x86_64 cDecls [] []
      (.letBind 3 .objPtr (.call "lean_native_rt_alloc_closure" [0, 1, 2] .objPtr false) (.ret 3)) =
      some "closure_mfun_not_fnptr" := by
  simp [findUnsupportedRcAdtLLVMInCodeAux, rcAdtCtorCallSig?, targetSupportsHostedRuntimeTable,
    TargetArch.isFreestandingEmbedded, TargetArch.isILP32, slotLLVMType, List.lookup]

/-- C1: freestanding embedded and ILP32 targets reject `lean_native_rt_alloc_closure` fail-closed. -/
theorem allocClosure_gate_rejects_nonhosted (funId arity numFixed : UInt64) :
    findUnsupportedRcAdtLLVMInCodeAux [] [] .thumbv8mMain [closureBoxedSymLLVM funId.toNat] [] []
      (.letBind 1 .i64 (.scalar (.constU64 funId))
        (.letBind 2 .i64 (.scalar (.constU64 arity))
          (.letBind 3 .i64 (.scalar (.constU64 numFixed))
            (.letBind 4 .objPtr (.call "lean_native_rt_alloc_closure" [1, 2, 3] .objPtr false)
              (.ret 4))))) = some "closure_mfun_not_fnptr" ∧
    findUnsupportedRcAdtLLVMInCodeAux [] [] .wasm32 [closureBoxedSymLLVM funId.toNat] [] []
      (.letBind 1 .i64 (.scalar (.constU64 funId))
        (.letBind 2 .i64 (.scalar (.constU64 arity))
          (.letBind 3 .i64 (.scalar (.constU64 numFixed))
            (.letBind 4 .objPtr (.call "lean_native_rt_alloc_closure" [1, 2, 3] .objPtr false)
              (.ret 4))))) = some "closure_mfun_not_fnptr" := by
  constructor <;>
  simp [findUnsupportedRcAdtLLVMInCodeAux, rcAdtLLVMLeafExpr?, rcAdtCtorCallSig?,
    targetSupportsHostedRuntimeTable, TargetArch.isFreestandingEmbedded, TargetArch.isILP32,
    slotLLVMType, LNIRType.containsHeapObject]

/-! ## C2: Arity `> 16` boxed wrapper `lean_object**` ABI -/

/-- C2: exact `arity > 16` threshold shared between `BoxedWrapper.lean` and `LLVM.lean`. -/
theorem boxedWrapperUsesArgArray_threshold :
    boxedWrapperUsesArgArray 16 = false ∧
    boxedWrapperUsesArgArray 17 = true ∧
    boxedWrapperMaxDirectArity = closureWrapperMaxDirectArity := by
  decide

/-- C2: a `closureBoxedSym` wrapper using the `lean_object**` argument-array ABI never emits a
    direct-parameter `lean_native_abi_*` thunk. -/
theorem closureWrapper_gt16_skips_abi_thunk (d : LNIRDecl) (target : TargetArch)
    (h : closureWrapperUsesArgArray d = true) :
    emitLLVMABIWrapperDecl d target = "" := by
  unfold emitLLVMABIWrapperDecl
  simp [h]

/-- C2: a `closureBoxedSym` wrapper with `arity > 16` and a non-object parameter fails closed in
    `findUnsupportedRcAdtLLVMInDecl` with `some "closure_wrapper_gt16_nonptr"`. -/
theorem closureWrapper_gt16_nonptr_rejected :
    let badDecl : LNIRDecl := {
      name := closureBoxedSymLLVM 99
      params := { id := 0, name := "bad", ty := .i64 } ::
        ((List.range 16).map fun i => { id := i + 1, name := s!"p{i}", ty := .objPtr })
      retTy := .objPtr
      body := .ret 1
    }
    findUnsupportedRcAdtLLVMInDecl [] badDecl .x86_64 = some "closure_wrapper_gt16_nonptr" := by
  decide

/-! ## C3: Fail-closed `calleeParamAbi` (closes Slice 38 N1/N2) -/

/-- C3 (N2): `escapeBoxCallArgsPure` fails closed when `abi` is shorter than `vs`. -/
theorem escapeBoxCallArgsPure_rejects_short_abi (ctx : RealBridgeCtx) (st : RealBridgeState)
    (v : VarId) (vs : List VarId) :
    (escapeBoxCallArgsPure ctx st (v :: vs) []).isOk = false := by
  rfl

/-- C3 (N2): `escapeBoxCallArgsPure` fails closed when `abi` is longer than `vs`. -/
theorem escapeBoxCallArgsPure_rejects_excess_abi (ctx : RealBridgeCtx) (st : RealBridgeState)
    (a : Bool × Bool) (as_ : List (Bool × Bool)) :
    (escapeBoxCallArgsPure ctx st [] (a :: as_)).isOk = false := by
  rfl

/-- C3 (N1): `resolveCalleeParamAbiPure` fails closed on a Stage-1D heap call with missing
    `calleeParamAbi` metadata whenever at least one argument is passed. -/
theorem resolveCalleeParamAbiPure_rejects_missing_stage1d (ctx : RealBridgeCtx) (st : RealBridgeState)
    (fnName : Lean.Name) (v : VarId) (vs : List VarId)
    (h1d : ctx.allowStage1DHeap = true)
    (hmiss : ctx.findCalleeParamAbi? fnName = none) :
    (resolveCalleeParamAbiPure ctx st fnName (v :: vs)).isOk = false := by
  unfold resolveCalleeParamAbiPure
  simp [hmiss, h1d, Except.isOk, Except.toBool]

/-- C3 (N1): even when `allowStage1DHeap = false`, a `rawImm` argument with missing
    `calleeParamAbi` metadata fails closed. -/
theorem resolveCalleeParamAbiPure_rejects_missing_rawImm (ctx : RealBridgeCtx) (st : RealBridgeState)
    (fnName : Lean.Name) (v : VarId) (vs : List VarId)
    (hmiss : ctx.findCalleeParamAbi? fnName = none)
    (hraw : (st.getRawImm? v).isSome = true) :
    (resolveCalleeParamAbiPure ctx st fnName (v :: vs)).isOk = false := by
  unfold resolveCalleeParamAbiPure
  simp [hmiss, hraw, Except.isOk, Except.toBool]

/-- C3 (N2): an explicit `calleeParamAbi` entry whose length disagrees with `argVars` fails closed. -/
theorem resolveCalleeParamAbiPure_rejects_len_mismatch (ctx : RealBridgeCtx) (st : RealBridgeState)
    (fnName : Lean.Name) (argVars : List VarId) (abi : List (Bool × Bool))
    (hfind : ctx.findCalleeParamAbi? fnName = some abi)
    (hne : abi.length ≠ argVars.length) :
    (resolveCalleeParamAbiPure ctx st fnName argVars).isOk = false := by
  unfold resolveCalleeParamAbiPure
  rw [hfind]
  have hbeq : (abi.length == argVars.length) = false := by
    cases h : (abi.length == argVars.length) with
    | false => rfl
    | true => exact False.elim (hne (beq_iff_eq.mp h))
  simp [hbeq, Except.isOk, Except.toBool]

/-- C3: exact-length `calleeParamAbi` metadata resolves cleanly without error. -/
theorem resolveCalleeParamAbiPure_exact_ok (ctx : RealBridgeCtx) (st : RealBridgeState)
    (fnName : Lean.Name) (argVars : List VarId) (abi : List (Bool × Bool))
    (hfind : ctx.findCalleeParamAbi? fnName = some abi)
    (heq : abi.length = argVars.length) :
    resolveCalleeParamAbiPure ctx st fnName argVars = .ok abi := by
  unfold resolveCalleeParamAbiPure
  simp [hfind, heq]

/-! ## C4: String, Big-Nat, and `taggedPtr` LLVM emission & raw-ctor rejection -/

/-- C4: canonical little-endian limb reconstruction on a single 64-bit limb. -/
theorem limbsToNatLLVM_single (w : UInt64) :
    limbsToNatLLVM [w] = w.toNat := by
  simp [limbsToNatLLVM]

/-- C4: canonical little-endian limb reconstruction step (`w :: ws`). -/
theorem limbsToNatLLVM_cons (w : UInt64) (ws : List UInt64) :
    limbsToNatLLVM (w :: ws) = limbsToNatLLVM ws * 2 ^ 64 + w.toNat := by
  rfl

/-- C4: multi-byte UTF-8 character count distinguishes 8 UTF-8 bytes from 7 Unicode scalar values
    on `"hi_λ_41"`, and matches byte count on ASCII. -/
theorem utf8CharLenLLVM_utf8_and_ascii :
    utf8CharLenLLVM [104, 105, 95, 206, 187, 95, 52, 49] = 7 ∧
    utf8CharLenLLVM [65, 66, 67] = 3 := by
  decide

/-- C4 (killed tag-249 raw-ctor mutant): `allocCtor 249` without a statically known NUL-terminated
    constant byte tuple fails closed with `some "allocCtor_str_tag249"`. -/
theorem allocCtor_tag249_raw_rejected (target : TargetArch) :
    findUnsupportedRcAdtLLVMInCode [] [(0, .i64)] target
      (.letBind 1 .objPtr (.allocCtor 249 [] [0]) (.ret 1)) = some "allocCtor_str_tag249" := by
  simp [findUnsupportedRcAdtLLVMInCode, findUnsupportedRcAdtLLVMInCodeAux, extractConstStrBytes?,
    List.lookup]

/-- C4 (killed tag-250 raw-ctor mutant): `allocCtor 250` with empty or non-constant limbs fails
    closed with `some "allocCtor_bignat_tag250"`. -/
theorem allocCtor_tag250_raw_rejected (target : TargetArch) :
    findUnsupportedRcAdtLLVMInCode [] [(0, .i64)] target
      (.letBind 1 .objPtr (.allocCtor 250 [] [0]) (.ret 1)) = some "allocCtor_bignat_tag250" ∧
    findUnsupportedRcAdtLLVMInCode [] [] target
      (.letBind 1 .objPtr (.allocCtor 250 [] []) (.ret 1)) = some "allocCtor_bignat_tag250" := by
  constructor <;>
  simp [findUnsupportedRcAdtLLVMInCode, findUnsupportedRcAdtLLVMInCodeAux, extractConstBigNat?,
    List.lookup]

/-- C4: `.taggedPtr` lowers uniformly to LLVM `ptr` and is recognized as a ctor-object pointer
    across every target architecture. -/
theorem taggedPtr_llvm_slot_and_sig (target : TargetArch) :
    slotLLVMType .taggedPtr = "ptr" ∧
    sigLLVMType target .taggedPtr = "ptr" ∧
    isCtorObjType .taggedPtr = true := by
  cases target <;>
  simp [slotLLVMType, sigLLVMType, isCtorObjType]

/-! ## C5: Closed `RuntimeTable` shim gate in `LLVM.lean` -/

/-- C5: `lookupRuntimeShimAbi?` fails closed on freestanding embedded, ILP32, and GPU targets. -/
theorem lookupRuntimeShimAbi_nonhosted_none (shim : String) :
    lookupRuntimeShimAbi? .thumbv8mMain shim = none ∧
    lookupRuntimeShimAbi? .wasm32 shim = none ∧
    lookupRuntimeShimAbi? .nvptx64 shim = none := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

/-- C5 (killed unknown-shim mutant): any `lean_native_rt_*` symbol absent from the verified closed
    `RuntimeTable` fails closed in `findUnsupportedRcAdtLLVMInCode`. -/
theorem runtimeShim_unknown_rejected :
    findUnsupportedRcAdtLLVMInCode [] [(0, .objPtr)] .x86_64
      (.letBind 1 .objPtr (.call "lean_native_rt_no_such_shim" [0] .objPtr false) (.ret 1)) =
      some "lean_native_rt_no_such_shim" := by
  decide

/-- C5 (killed wrong-arity mutant): calling a verified `RuntimeTable` shim with the wrong argument
    count fails closed in `findUnsupportedRcAdtLLVMInCode`. -/
theorem runtimeShim_wrong_arity_rejected :
    findUnsupportedRcAdtLLVMInCode [] [(0, .objPtr)] .x86_64
      (.letBind 1 .i8 (.call "lean_native_rt_ptr_eq" [0] .i8 false) (.ret 1)) =
      some "lean_native_rt_ptr_eq" := by
  decide

/-- C5: calling a verified `RuntimeTable` shim with exact arity and compatible return slot is
    admitted on hosted 64-bit targets. -/
theorem runtimeShim_verified_admitted :
    findUnsupportedRcAdtLLVMInCode [] [(0, .objPtr), (1, .objPtr)] .x86_64
      (.letBind 2 .i8 (.call "lean_native_rt_ptr_eq" [0, 1] .i8 false) (.ret 2)) = none := by
  decide

/-! ## C9: Hermetic `-O3` and runtime shim path resolution in `BuildExe.lean` -/

/-- C9 (killed `opt`-failure mutant): when `opt` fails (or is unavailable) and `clang -x ir -O3`
    fails, `checkOptPassOutcome` fails closed and refuses silent unoptimized fallback. -/
theorem checkOptPassOutcome_fails_closed (hasOpt : Bool) (optCode clangCode : UInt32) (err : String)
    (hOpt : optCode ≠ 0) (hClang : clangCode ≠ 0) :
    (checkOptPassOutcome hasOpt (some optCode) (some clangCode) err).isOk = false := by
  unfold checkOptPassOutcome
  have ho : (some optCode == some (0 : UInt32)) = false := by
    cases h : (some optCode == some (0 : UInt32)) with
    | false => rfl
    | true => exact False.elim (hOpt (Option.some.inj (beq_iff_eq.mp h)))
  have hc : (some clangCode == some (0 : UInt32)) = false := by
    cases h : (some clangCode == some (0 : UInt32)) with
    | false => rfl
    | true => exact False.elim (hClang (Option.some.inj (beq_iff_eq.mp h)))
  simp [ho, hc, Except.isOk, Except.toBool]

/-- C9: `checkOptPassOutcome` succeeds when either `opt` or `clang -x ir -O3` exits with code 0. -/
theorem checkOptPassOutcome_success_paths (err : String) :
    checkOptPassOutcome true (some 0) none err = .ok "opt" ∧
    checkOptPassOutcome false none (some 0) err = .ok "clang-O3" := by
  simp [checkOptPassOutcome]

/-- C9: `resolveRuntimeShimPath` fails closed when no candidate runtime shim exists on disk. -/
theorem resolveRuntimeShimPath_fails_closed (paths : List String) :
    (resolveRuntimeShimPath (paths.map fun p => (p, false))).isOk = false := by
  unfold resolveRuntimeShimPath
  have hnone : (paths.map fun p => (p, false)).find? Prod.snd = none := by
    induction paths with
    | nil => rfl
    | cons _ tl ih =>
      simp [ih]
  rw [hnone]
  rfl

/-- C9: default `runtimeShimCandidatePaths` resolves `crates/turbo-lean/runtime/lean_native_rt.c`
    hermetically with zero hardcoded `/var/lib/spark-admin/jobs/` paths. -/
theorem runtimeShimCandidatePaths_hermetic :
    "crates/turbo-lean/runtime/lean_native_rt.c" ∈ runtimeShimCandidatePaths none ∧
    (runtimeShimCandidatePaths none).all (fun p => !strHasPrefix p "/var/lib/spark-admin/") = true := by
  decide

end LeanNative.Proofs.H3.ClosureMfunLiteralsBridge
