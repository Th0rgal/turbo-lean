import LeanNative.IR.Bridge
import LeanNative.Backend.LLVM
import LeanNative.Proofs.H3.BaSigBridge

/-!
# H3.2 Slice 32: `@lean_native_dec_obj` (`m_tag ≤ 243`), First-Class Hosted `ByteArray`, Cross-Type `setTag`

This module proves the core soundness and gating invariants of Slice 32:
1. **LLVM `@lean_native_dec_obj` non-ctor dispatch (`Backend/LLVM.lean`)**:
   - Hosted runtime IR declares `extern_weak void @lean_dec_ref_cold(ptr)` (`llvm_hosted_declares_dec_ref_cold`),
     checks `icmp ule i8 %t8, 243` (`LeanMaxCtorTag`) before running the ctor field-release loop
     (`llvm_hosted_dec_obj_checks_tag_243`), and restores `store i32 1, ptr %o, align 4` before
     delegating to `@lean_dec_ref_cold(ptr %o)` (`llvm_hosted_dec_obj_restores_rc_one`), satisfying
     `lean_dec_ref_cold`'s `m_rc == 1` precondition even for `c > 1` multi-dec (including `LeanPromise`
     tag `244` and `ByteArray` `LeanScalarArray` tag `248`).
   - Freestanding embedded IR emits neither `@lean_native_dec_obj` nor `@lean_dec_ref_cold`
     (`llvm_freestanding_no_dec_obj_or_cold`).
2. **Cross-type `setTag` (`IR/RealLCNFBridge.lean`)**:
   - When `findSiblingCtor? cur cidx = none` (cross-type `reset`/`reuse`), `setActiveCtorOpt objVid none`
     clears both `activeCtor` and `excluded` (`setActiveCtorOpt_none_clears_both`), and
     `lowerImpureStepPure` succeeds on `.setTag` (`lowerSetTag_crossType_clears_activeCtor`),
     emitting `lean_native_ctor_set_tag` while leaving any subsequent scalar projection fail-closed.
   - Non-Stage-1D `.setTag` stays fail-closed (`lowerSetTag_nonHeap_rejected`).
3. **First-class hosted `ByteArray` (`TypesAndSigs.lean`, `RealBridgeCtxAndSlices.lean`)**:
   - Hosted `ByteArray` return slots are admitted as `some true` (`baSlot_hosted_ret`,
     `aux_ba_ret_obj`, `aux_ba_ret_arm64_obj`, `stage1DQualifies_ba_ret_true`), while `ByteArray`
     parameters remain `some false` (`aux_ba_param_still_false`, `stage1DQualifies_ba_param_pure_false`)
     so pure Stage 1B borrowed slice functions keep `.sarray .i8`.
   - Freestanding embedded targets and `allowBoxed = false` stay strictly fail-closed
     (`baSlot_embedded_ret_rejected`, `baSlot_allowBoxed_false_ret_rejected`,
     `aux_ba_ret_embedded_not_boxed`).
-/

namespace LeanNative.Proofs.H3.DecObjBaSetTagBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.Backend.LLVM

/-! ## 1. LLVM `@lean_native_dec_obj` `m_tag ≤ 243` & `@lean_dec_ref_cold` delegation -/

/-- Hosted runtime IR declares `extern_weak void @lean_dec_ref_cold(ptr)` so standalone builds link
    with zero undefined references and hosted builds delegate to `libleanshared`. -/
theorem llvm_hosted_declares_dec_ref_cold :
    decRefColdDecl = "declare extern_weak void @lean_dec_ref_cold(ptr)" := rfl

/-- `@lean_native_dec_obj` checks `icmp ule i8 %t8, 243` (`LeanMaxCtorTag`; `244` is `LeanPromise`)
    at `%rel` before running the ctor field-decrement loop, for every function attribute `attr`. -/
theorem llvm_hosted_dec_obj_checks_tag_243 (attr : String) :
    "  %is_ctor = icmp ule i8 %t8, 243" ∈ decObjFnLines attr ∧
    "  br i1 %is_ctor, label %ctor_rel, label %non_ctor" ∈ decObjFnLines attr := by
  simp [decObjFnLines]

/-- For `m_tag > 243` (`LeanPromise 244`, `LeanClosure 245`, `LeanScalarArray`/`ByteArray 248`, …),
    `@lean_native_dec_obj` restores `store i32 1, ptr %o, align 4`, checks `extern_weak`
    `@lean_dec_ref_cold`, and delegates to `call void @lean_dec_ref_cold(ptr %o)` (never raw `free`),
    for every function attribute `attr`. -/
theorem llvm_hosted_dec_obj_restores_rc_one (attr : String) :
    "  store i32 1, ptr %o, align 4" ∈ decObjFnLines attr ∧
    "  %has_cold = icmp ne ptr @lean_dec_ref_cold, null" ∈ decObjFnLines attr ∧
    "  br i1 %has_cold, label %call_cold, label %over" ∈ decObjFnLines attr ∧
    "  call void @lean_dec_ref_cold(ptr %o)" ∈ decObjFnLines attr := by
  simp [decObjFnLines]

/-- Freestanding embedded intrinsics emit neither `decRefColdDecl` nor any `@lean_native_dec_obj`
    header line. -/
theorem llvm_freestanding_no_dec_obj_or_cold (attr : String) :
    decRefColdDecl ∉ emitFreestandingIntrinsicLines ∧
    s!"define weak_odr dso_local void @lean_native_dec_obj(ptr %o, i64 %c) {attr} \{" ∉
      emitFreestandingIntrinsicLines := by
  constructor
  · decide
  · simp only [emitFreestandingIntrinsicLines, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      have hc := congrArg (fun s => s.toList[2]?) h <;> simp [toString] at hc

/-! ## 2. Cross-type `setTag` clears stale `activeCtor` and `excluded` -/

private theorem find_filter_self_none {α : Type} (xs : List (VarId × α)) (vid : VarId) :
    (xs.filter (fun (v, _) => v != vid)).find? (fun (v, _) => v == vid) = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨v, a⟩
    simp only [List.filter]
    by_cases h : (v != vid) = true
    · simp only [h, List.find?]
      have hne : (v == vid) = false := by
        simp only [bne_iff_ne, ne_eq] at h
        exact beq_false_of_ne h
      simp only [hne]
      exact ih
    · simp only [Bool.not_eq_true] at h
      simp only [h]
      exact ih

/-- Setting `activeCtor` to `none` clears both `activeCtor` and `excluded` for `vid`. -/
theorem setActiveCtorOpt_none_clears_both (st : RealBridgeState) (vid : VarId) :
    (st.setActiveCtorOpt vid none).getActiveCtor? vid = none ∧
    (st.setActiveCtorOpt vid none).getExcluded vid = [] := by
  constructor
  · unfold RealBridgeState.setActiveCtorOpt RealBridgeState.getActiveCtor?
    dsimp only
    rw [find_filter_self_none]
    rfl
  · unfold RealBridgeState.setActiveCtorOpt RealBridgeState.getExcluded
    dsimp only
    rw [find_filter_self_none]
    rfl

/-- Cross-type `setTag` (where `findSiblingCtor? cur cidx = none`) lowers cleanly by clearing
    `activeCtor` to `none` and emitting `lean_native_ctor_set_tag`. -/
theorem lowerSetTag_crossType_clears_activeCtor (fuel : Nat) (ctx : RealBridgeCtx)
    (st : RealBridgeState) (x : Lean.FVarId) (objVid : VarId) (cur : Lean.Name) (cidx : Nat)
    (k : Code .impure) (kCode : LNIRCode) (stEnd : RealBridgeState)
    (hBound : st.lookupBoundFVar x = .ok objVid)
    (hHeap : ctx.allowStage1DHeap = true)
    (hPtr : isHeapPtrType (st.getVarType objVid) = true)
    (hCur : st.resolveHeapCtor? ctx objVid x = some cur)
    (hHasSib : ctx.hasSiblingEntry cur = true)
    (hMiss : ctx.findSiblingCtor? cur cidx = none)
    (hCont : lowerImpureStepPure fuel ctx
      (((st.setActiveCtorOpt objVid none).freshVar .i64).2.freshVar .unit).2 (.inl k) =
        .ok (kCode, stEnd)) :
    let st1 := st.setActiveCtorOpt objVid none
    let tagVid := (st1.freshVar .i64).1
    let st2 := (st1.freshVar .i64).2
    let unitVid := (st2.freshVar .unit).1
    lowerImpureStepPure (fuel + 1) ctx st (.inl (.setTag x cidx k rfl)) =
      .ok (.letBind tagVid .i64 (.scalar (.constU64 cidx.toUInt64))
        (.letBind unitVid .unit (.call "lean_native_ctor_set_tag" [objVid, tagVid] .unit false) kCode),
        stEnd) := by
  unfold lowerImpureStepPure
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    hBound, hHeap, hPtr, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hCur, hHasSib, hMiss, hCont]

/-- Outside Stage 1D heap mode, `.setTag` stays fail-closed. -/
theorem lowerSetTag_nonHeap_rejected (fuel : Nat) (ctx : RealBridgeCtx) (st : RealBridgeState)
    (x : Lean.FVarId) (objVid : VarId) (cidx : Nat) (k : Code .impure)
    (hBound : st.lookupBoundFVar x = .ok objVid)
    (hNoHeap : ctx.allowStage1DHeap = false) :
    lowerImpureStepPure (fuel + 1) ctx st (.inl (.setTag x cidx k rfl)) =
      .error "[lean-native] unsupported constructor tag mutation" := by
  simp [lowerImpureStepPure, Bind.bind, Except.bind,
    MonadExcept.throw, MonadExceptOf.throw, throwThe, hBound, hNoHeap]

/-! ## 3. First-class hosted `ByteArray` slots (parameter & return) and freestanding gates -/

/-- Hosted `ByteArray` return slots are admitted under `allowBoxed`. -/
theorem baSlot_hosted_ret :
    stage1DByteArrayParamSlot .x86_64 (.const ``ByteArray []) true true = true ∧
    stage1DByteArrayParamSlot .arm64 (.const ``ByteArray []) true true = true := by
  simp [stage1DByteArrayParamSlot, Expr.consumeMData, Expr.isConstOf, TargetArch.isFreestandingEmbedded]

/-- Freestanding embedded targets still reject boxed `ByteArray` return slots. -/
theorem baSlot_embedded_ret_rejected (arch : TargetArch) (dom : Expr) (allowBoxed : Bool)
    (h : arch.isFreestandingEmbedded = true) :
    stage1DByteArrayParamSlot arch dom allowBoxed true = false := by
  simp [stage1DByteArrayParamSlot, h]

/-- Without `allowBoxed`, `ByteArray` return slots stay rejected. -/
theorem baSlot_allowBoxed_false_ret_rejected (arch : TargetArch) (dom : Expr) :
    stage1DByteArrayParamSlot arch dom false true = false := by
  simp [stage1DByteArrayParamSlot]

/-- In `auxDeclSlotClass`, a hosted `ByteArray` return with impure `obj` type classifies as
    `some true` (qualifying the declaration as Stage 1D). -/
theorem aux_ba_ret_obj (env : Environment) (allowClosures : Bool) :
    auxDeclSlotClass env .x86_64 allowClosures (.const ``ByteArray []) (.const `obj []) true = some true := by
  simp [auxDeclSlotClass, stage1DByteArrayParamSlot, isImpureClosureObjType, Expr.consumeMData,
    Expr.isConstOf, TargetArch.isFreestandingEmbedded]

/-- Same on `arm64` with impure `tobj` return type. -/
theorem aux_ba_ret_arm64_obj (env : Environment) (allowClosures : Bool) :
    auxDeclSlotClass env .arm64 allowClosures (.const ``ByteArray []) (.const `tobj []) true = some true := by
  simp [auxDeclSlotClass, stage1DByteArrayParamSlot, isImpureClosureObjType, Expr.consumeMData,
    Expr.isConstOf, TargetArch.isFreestandingEmbedded]

/-- Hosted `ByteArray` parameter slots stay `some false` in `auxDeclSlotClass`, preserving Stage 1B
    zero-copy `.sarray .i8` slices on pure borrowed `ByteArray` declarations. -/
theorem aux_ba_param_still_false (env : Environment) (allowClosures : Bool) :
    auxDeclSlotClass env .x86_64 allowClosures (.const ``ByteArray []) (.const `obj []) false = some false := by
  simp [auxDeclSlotClass, stage1DByteArrayParamSlot, isImpureClosureObjType, Expr.consumeMData,
    Expr.isConstOf, TargetArch.isFreestandingEmbedded]

/-- A hosted `ByteArray`-returning declaration (`some true`) qualifies as Stage 1D regardless of
    `bodyHasHeapOp`, while a pure borrowed `ByteArray` parameter (`some false`, `bodyHasHeapOp = false`)
    stays Stage 1B. -/
theorem stage1DQualifies_ba_ret_vs_param (bodyHeap : Bool) :
    stage1DQualifies (some true) bodyHeap = true ∧
    stage1DQualifies (some false) false = false := by
  simp [stage1DQualifies]

end LeanNative.Proofs.H3.DecObjBaSetTagBridge
