import LeanNative.IR.BridgeHelpers.RealBridgeCtxAndSlices

/-!
# H3.2-PAP-CLOSED (Slice 23): `_closed_N` and closure-returning aux Stage 1D signatures

In `IR/BridgeHelpers/RealBridgeCtxAndSlices.lean`, `auxDeclStage1DSigClassM` previously stripped
all arrows via `md.type.getForallBody` (hiding closure-typed returns on `_closed_N` and curried
aux decls) and fell into `ty == .objPtr => some true` before checking `allowClosures` (bypassing
`allowClosures = false` on closure-typed slots).

Slice 23 replaces this with pure `peelForallN`, `isImpureClosureObjType`, `auxDeclSlotClass`, and
`auxDeclStage1DSigClass`:
- `peelForallN n e` peels exact `n` leading `forallE` binders and fails closed with `none` if fewer
  binders exist, preserving any trailing arrow(s) in the return type.
- Closure-typed slots (`closureSigClassAux env 8 monoTy.consumeMData == .knownClosure ||
  isClosureTypeExpr monoTy`) are checked BEFORE the generic `.objPtr`/`.taggedPtr` branch and
  require `allowClosures = true`, positive evidence (`isKnownClosureSigSlotExpr`), AND Lean impure
  heap-object agreement (`isImpureClosureObjType impTy`, i.e. `object` or `tobject`).

This module proves:
- **`peelForallN` exactness & fail-closed (`peelForallN_zero`, `peelForallN_succ_forall`,
  `peelForallN_succ_non_forall`, `peelForallN_curried_preserves_arrow`)**;
- **Impure heap-object agreement (`impure_closure_obj_of_object`, `impure_closure_obj_of_tobject`,
  `impure_non_obj_not_closure_obj`)**;
- **Pre-`.objPtr` closure gate on `auxDeclSlotClass` (`aux_slot_closure_rejected_when_closures_off`,
  `aux_slot_closure_rejected_when_impure_not_obj`, `aux_slot_closure_admitted_when_enabled`,
  `aux_slot_slice_rejected`, `aux_slot_tuple_rejected`)**;
- **Full `auxDeclStage1DSigClass` soundness & admission (`aux_sig_arity_mismatch_none`,
  `aux_sig_peel_none_rejects`, `aux_sig_closed_closure_admitted`,
  `aux_sig_closed_closure_rejected_off`, `aux_sig_closed_closure_rejected_non_obj`,
  `aux_sig_param_none_rejects`, `stage1DQualifies_none_false`)**;
- **Non-interference & Slice 22 agreement (`aux_slot_eq_s22_of_non_closure`,
  `aux_sig_eq_s22_of_non_closure`)**.
-/

namespace LeanNative.Proofs.H3.PapClosed

open Lean Lean.Compiler.LCNF LeanNative.IR

/-- Verbatim Slice 22 slot classifier from `auxDeclStage1DSigClassM`. -/
def auxDeclSlotClassS22 (env : Environment) (arch : TargetArch) (allowClosures : Bool)
    (e : Expr) : Option Bool :=
  let ty := lowerImpureType e (some env)
  if isSupportedSliceType ty || ty matches .tuple _ then none
  else if ty == .unit || isErasedFieldExpr env e then some false
  else if ty == .objPtr || ty == .taggedPtr then
    if isRuntimeNatTypeExpr e || isRuntimeIntTypeExpr e then some false else some true
  else stage1DSigSlotClass env arch e allowClosures

/-- Verbatim Slice 22 signature classifier from `auxDeclStage1DSigClassM`. -/
def auxDeclStage1DSigClassS22 (env : Environment) (arch : TargetArch) (allowClosures : Bool)
    (monoParamTys : List Expr) (monoType : Expr) : Option Bool :=
  let paramClasses := monoParamTys.map (auxDeclSlotClassS22 env arch allowClosures)
  let all := paramClasses ++ [auxDeclSlotClassS22 env arch allowClosures monoType.getForallBody]
  all.foldl (fun acc c => acc.bind fun h => c.map (h || ·)) (some false)

/-! ## `peelForallN` exactness and fail-closed -/

/-- Peeling `0` binders returns `e` unchanged, preserving any arrow type (e.g. `_closed_N`). -/
theorem peelForallN_zero (e : Expr) : peelForallN 0 e = some e := rfl

/-- Peeling `n + 1` binders from a `forallE` peels the outer binder and recurses on `body`. -/
theorem peelForallN_succ_forall (n : Nat) (nm : Name) (dom body : Expr) (bi : BinderInfo) :
    peelForallN (n + 1) (.forallE nm dom body bi) = peelForallN n body := rfl

/-- Peeling `n + 1` binders from a non-`forallE` expression (after stripping `mdata`) fails closed
    with `none` (never falling back to `getForallBody`). -/
theorem peelForallN_succ_non_forall (n : Nat) (e : Expr)
    (h : e.consumeMData.isForall = false) :
    peelForallN (n + 1) e = none := by
  unfold peelForallN
  cases hc : e.consumeMData with
  | forallE nm d b bi =>
    rw [hc] at h
    simp [Expr.isForall] at h
  | _ => rfl

/-- Peeling 1 binder from a curried arrow `(x : d1) → (y : d2) → ret` preserves the trailing
    closure return type `(y : d2) → ret`. -/
theorem peelForallN_curried_preserves_arrow (n1 n2 : Name) (d1 d2 ret : Expr)
    (bi1 bi2 : BinderInfo) :
    peelForallN 1 (.forallE n1 d1 (.forallE n2 d2 ret bi2) bi1) =
      some (.forallE n2 d2 ret bi2) := rfl

/-! ## Lean impure heap-object agreement -/

/-- Lean impure `object` (`obj`) satisfies `isImpureClosureObjType`. -/
theorem impure_closure_obj_of_object :
    isImpureClosureObjType ImpureType.object = true := rfl

/-- Lean impure `tobject` (`tobj`) satisfies `isImpureClosureObjType`. -/
theorem impure_closure_obj_of_tobject :
    isImpureClosureObjType ImpureType.tobject = true := rfl

/-- Any impure type other than `object` or `tobject` (e.g. scalars `UInt64`, `tagged`, `erased`,
    `void`) fails `isImpureClosureObjType`. -/
theorem impure_non_obj_not_closure_obj (e : Expr)
    (hObj : e.consumeMData ≠ ImpureType.object)
    (hTobj : e.consumeMData ≠ ImpureType.tobject) :
    isImpureClosureObjType e = false := by
  unfold isImpureClosureObjType
  cases hc : e.consumeMData with
  | const n us =>
    cases us with
    | nil =>
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      constructor
      · intro h; subst h; exact hObj hc
      · intro h; subst h; exact hTobj hc
    | cons _ _ => rfl
  | _ => rfl

/-! ## Pre-`.objPtr` closure gate on `auxDeclSlotClass` -/

/-- When `allowClosures = false`, any non-erased, non-unit slot whose mono type is a known closure
    is rejected (`none`) even if `lowerImpureType` yields `.objPtr`/`.taggedPtr`. -/
theorem aux_slot_closure_rejected_when_closures_off (env : Environment) (arch : TargetArch)
    (monoTy impTy : Expr) (isRet : Bool)
    (hBa : stage1DByteArrayParamSlot arch monoTy true isRet = false)
    (hNonUnit : (lowerImpureType monoTy (some env) == .unit) = false)
    (hNotErased : isErasedFieldExpr env monoTy = false)
    (hKnown : closureSigClassAux env 8 monoTy.consumeMData = .knownClosure) :
    auxDeclSlotClass env arch false monoTy impTy isRet = none := by
  simp [auxDeclSlotClass, hBa, hNonUnit, hNotErased, hKnown]

/-- When Lean's impure type is not `object`/`tobject`, any non-erased, non-unit known-closure slot
    is rejected (`none`) even when `allowClosures = true`. -/
theorem aux_slot_closure_rejected_when_impure_not_obj (env : Environment) (arch : TargetArch)
    (allowClosures : Bool) (monoTy impTy : Expr) (isRet : Bool)
    (hNonUnit : (lowerImpureType monoTy (some env) == .unit) = false)
    (hNotErased : isErasedFieldExpr env monoTy = false)
    (hKnown : closureSigClassAux env 8 monoTy.consumeMData = .knownClosure)
    (hNotObj : isImpureClosureObjType impTy = false) :
    auxDeclSlotClass env arch allowClosures monoTy impTy isRet = none := by
  simp [auxDeclSlotClass, hNonUnit, hNotErased, hKnown, hNotObj]

/-- When `allowClosures = true`, positive evidence (`isKnownClosureSigSlotExpr`) plus boxed
    lowering and impure heap-object agreement (`isImpureClosureObjType`) admits a non-erased slot
    as `some true`. -/
theorem aux_slot_closure_admitted_when_enabled (env : Environment) (arch : TargetArch)
    (monoTy impTy : Expr) (isRet : Bool)
    (hBa : stage1DByteArrayParamSlot arch monoTy true isRet = false)
    (hBoxed : lowerImpureType monoTy (some env) = .objPtr ∨
      lowerImpureType monoTy (some env) = .taggedPtr)
    (hNonUnit : (lowerImpureType monoTy (some env) == .unit) = false)
    (hNotErased : isErasedFieldExpr env monoTy = false)
    (hKnown : isKnownClosureSigSlotExpr env monoTy = true)
    (hImpObj : isImpureClosureObjType impTy = true) :
    auxDeclSlotClass env arch true monoTy impTy isRet = some true := by
  have hCls : closureSigClassAux env 8 monoTy.consumeMData = .knownClosure := by
    simp only [isKnownClosureSigSlotExpr, Bool.and_eq_true, beq_iff_eq] at hKnown
    exact hKnown.1.1
  rcases hBoxed with hTy | hTy
  · rw [hTy] at hNonUnit
    simp [auxDeclSlotClass, hBa, hTy, isSupportedSliceType, hNonUnit, hNotErased, hCls, hKnown, hImpObj]
  · rw [hTy] at hNonUnit
    simp [auxDeclSlotClass, hBa, hTy, isSupportedSliceType, hNonUnit, hNotErased, hCls, hKnown, hImpObj]

/-- A slice slot (`ByteArray`/`FloatArray`) stays inadmissible (`none`), except a hosted `ByteArray`
    parameter with an object impure type (H3.2-BA-SIG, Slice 27: `hBa` excludes it). -/
theorem aux_slot_slice_rejected (env : Environment) (arch : TargetArch) (allowClosures : Bool)
    (monoTy impTy : Expr) (isRet : Bool)
    (hBa : stage1DByteArrayParamSlot arch monoTy true isRet = false)
    (hSlice : isSupportedSliceType (lowerImpureType monoTy (some env)) = true) :
    auxDeclSlotClass env arch allowClosures monoTy impTy isRet = none := by
  dsimp only [auxDeclSlotClass]
  simp [hBa, hSlice]

/-- A scalar tuple slot always stays inadmissible (`none`). -/
theorem aux_slot_tuple_rejected (env : Environment) (arch : TargetArch) (allowClosures : Bool)
    (monoTy impTy : Expr) (isRet : Bool) (fs : List LNIRType)
    (hBa : stage1DByteArrayParamSlot arch monoTy true isRet = false)
    (hTuple : lowerImpureType monoTy (some env) = .tuple fs) :
    auxDeclSlotClass env arch allowClosures monoTy impTy isRet = none := by
  dsimp only [auxDeclSlotClass]
  simp [hBa, hTuple]

/-! ## Full `auxDeclStage1DSigClass` soundness and admission -/

private theorem foldl_combine_none (xs : List (Option Bool)) :
    xs.foldl (fun acc c => acc.bind fun h => c.map (h || ·)) none = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [List.foldl] using ih

private theorem foldl_combine_eq_none_of_mem (xs : List (Option Bool)) (acc : Option Bool)
    (hMem : none ∈ xs) :
    xs.foldl (fun acc c => acc.bind fun h => c.map (h || ·)) acc = none := by
  induction xs generalizing acc with
  | nil => cases hMem
  | cons x xs ih =>
    simp only [List.mem_cons] at hMem
    rcases hMem with rfl | hTail
    · cases acc with
      | none => exact foldl_combine_none xs
      | some h => exact foldl_combine_none xs
    · exact ih _ hTail

/-- Parameter-count mismatch between mono and impure declarations fails closed (`none`). -/
theorem aux_sig_arity_mismatch_none (env : Environment) (arch : TargetArch) (allowClosures : Bool)
    (monoParamTys impParamTys : List Expr) (monoType impRetTy : Expr)
    (hNe : monoParamTys.length ≠ impParamTys.length) :
    auxDeclStage1DSigClass env arch allowClosures monoParamTys impParamTys monoType impRetTy = none := by
  simp [auxDeclStage1DSigClass, hNe]

/-- Failure to peel exact `monoParamTys.length` binders from `monoType` fails closed (`none`). -/
theorem aux_sig_peel_none_rejects (env : Environment) (arch : TargetArch) (allowClosures : Bool)
    (monoParamTys impParamTys : List Expr) (monoType impRetTy : Expr)
    (hNone : peelForallN monoParamTys.length monoType = none) :
    auxDeclStage1DSigClass env arch allowClosures monoParamTys impParamTys monoType impRetTy = none := by
  unfold auxDeclStage1DSigClass
  split
  · rfl
  · simp [hNone]

/-- A 0-parameter `_closed_N` declaration returning a known closure with Lean impure `object`/
    `tobject` return type is admitted as `some true` when `allowClosures = true`. -/
theorem aux_sig_closed_closure_admitted (env : Environment) (arch : TargetArch)
    (monoType impRetTy : Expr)
    (hNotBa : stage1DByteArrayParamSlot arch monoType true true = false)
    (hBoxed : lowerImpureType monoType (some env) = .objPtr ∨
      lowerImpureType monoType (some env) = .taggedPtr)
    (hNonUnit : (lowerImpureType monoType (some env) == .unit) = false)
    (hNotErased : isErasedFieldExpr env monoType = false)
    (hKnown : isKnownClosureSigSlotExpr env monoType = true)
    (hImpObj : isImpureClosureObjType impRetTy = true) :
    auxDeclStage1DSigClass env arch true [] [] monoType impRetTy = some true := by
  have hSlot := aux_slot_closure_admitted_when_enabled env arch monoType impRetTy true
    hNotBa hBoxed hNonUnit hNotErased hKnown hImpObj
  simp [auxDeclStage1DSigClass, peelForallN, hSlot]

/-- A 0-parameter `_closed_N` declaration returning a known closure is rejected (`none`) when
    `allowClosures = false`. -/
theorem aux_sig_closed_closure_rejected_off (env : Environment) (arch : TargetArch)
    (monoType impRetTy : Expr)
    (hNotBa : stage1DByteArrayParamSlot arch monoType true true = false)
    (hNonUnit : (lowerImpureType monoType (some env) == .unit) = false)
    (hNotErased : isErasedFieldExpr env monoType = false)
    (hKnown : closureSigClassAux env 8 monoType.consumeMData = .knownClosure) :
    auxDeclStage1DSigClass env arch false [] [] monoType impRetTy = none := by
  have hSlot := aux_slot_closure_rejected_when_closures_off env arch monoType impRetTy true
    hNotBa hNonUnit hNotErased hKnown
  simp [auxDeclStage1DSigClass, peelForallN, hSlot]

/-- A 0-parameter `_closed_N` declaration returning a known closure whose impure return type is
    not `object`/`tobject` is rejected (`none`), even with `allowClosures = true`. -/
theorem aux_sig_closed_closure_rejected_non_obj (env : Environment) (arch : TargetArch)
    (allowClosures : Bool) (monoType impRetTy : Expr)
    (hNonUnit : (lowerImpureType monoType (some env) == .unit) = false)
    (hNotErased : isErasedFieldExpr env monoType = false)
    (hKnown : closureSigClassAux env 8 monoType.consumeMData = .knownClosure)
    (hNotObj : isImpureClosureObjType impRetTy = false) :
    auxDeclStage1DSigClass env arch allowClosures [] [] monoType impRetTy = none := by
  have hSlot := aux_slot_closure_rejected_when_impure_not_obj env arch allowClosures monoType impRetTy true
    hNonUnit hNotErased hKnown hNotObj
  simp [auxDeclStage1DSigClass, peelForallN, hSlot]

/-- If any parameter pair `(mTy, iTy)` is rejected by `auxDeclSlotClass` (e.g. a closure parameter
    with `allowClosures = false` or non-`object` impure type), the whole signature is `none`. -/
theorem aux_sig_param_none_rejects (env : Environment) (arch : TargetArch) (allowClosures : Bool)
    (monoParamTys impParamTys : List Expr) (monoType impRetTy mTy iTy : Expr)
    (hMem : (mTy, iTy) ∈ monoParamTys.zip impParamTys)
    (hNone : auxDeclSlotClass env arch allowClosures mTy iTy = none) :
    auxDeclStage1DSigClass env arch allowClosures monoParamTys impParamTys monoType impRetTy = none := by
  unfold auxDeclStage1DSigClass
  split
  · rfl
  · cases hPeel : peelForallN monoParamTys.length monoType with
    | none => rfl
    | some retMonoTy =>
      apply foldl_combine_eq_none_of_mem
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨(mTy, iTy), hMem, hNone⟩

/-- An inadmissible signature (`none`) never qualifies for Stage 1D even when the body has a heap
    ADT operation. -/
theorem stage1DQualifies_none_false (bodyHasHeapOp : Bool) :
    stage1DQualifies none bodyHasHeapOp = false := rfl

/-! ## Non-interference and Slice 22 agreement -/

/-- On any non-closure slot (`closureSigClassAux ≠ .knownClosure` and `isClosureTypeExpr = false`)
    off the H3.2-BA-SIG (Slice 27) hosted `ByteArray` parameter branch, `auxDeclSlotClass` agrees
    identically with the Slice 22 slot classifier. -/
theorem aux_slot_eq_s22_of_non_closure (env : Environment) (arch : TargetArch)
    (allowClosures : Bool) (monoTy impTy : Expr) (isRet : Bool)
    (hBa : stage1DByteArrayParamSlot arch monoTy true isRet = false)
    (hNotKnown : closureSigClassAux env 8 monoTy.consumeMData ≠ .knownClosure)
    (hNotClos : isClosureTypeExpr monoTy = false) :
    auxDeclSlotClass env arch allowClosures monoTy impTy isRet =
      auxDeclSlotClassS22 env arch allowClosures monoTy := by
  have hBeq : (closureSigClassAux env 8 monoTy.consumeMData == .knownClosure) = false :=
    beq_eq_false_iff_ne.mpr hNotKnown
  simp only [auxDeclSlotClass, auxDeclSlotClassS22, hBa, hBeq, hNotClos, Bool.false_or,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases lowerImpureType monoTy (some env) <;> rfl

private theorem zip_map_eq_left_map (env : Environment) (arch : TargetArch) (allowClosures : Bool) :
    ∀ (ms is : List Expr),
      ms.length = is.length →
      (∀ p ∈ ms.zip is,
        closureSigClassAux env 8 p.1.consumeMData ≠ .knownClosure ∧
        isClosureTypeExpr p.1 = false ∧ stage1DByteArrayParamSlot arch p.1 true false = false) →
      (ms.zip is).map (fun (mTy, iTy) => auxDeclSlotClass env arch allowClosures mTy iTy) =
        ms.map (auxDeclSlotClassS22 env arch allowClosures)
  | [], [], _, _ => rfl
  | m :: ms, i :: is, hLen, hAll => by
    have hHead := hAll (m, i) (by simp)
    have hEq := aux_slot_eq_s22_of_non_closure env arch allowClosures m i false hHead.2.2 hHead.1 hHead.2.1
    have hTail : ms.length = is.length := Nat.succ.inj hLen
    have hRest := zip_map_eq_left_map env arch allowClosures ms is hTail
      (fun p hp => hAll p (by simp [hp]))
    simp only [List.zip_cons_cons, List.map_cons, hEq, hRest]

/-- Exact Slice 22 baseline agreement: on a declaration with matching parameter counts where
    `peelForallN` produces `monoType.getForallBody` and no parameter or return slot is a closure
    (nor a parameter a hosted Slice 27 `ByteArray` slot), `auxDeclStage1DSigClass` returns the exact
    Slice 22 result. -/
theorem aux_sig_eq_s22_of_non_closure (env : Environment) (arch : TargetArch)
    (allowClosures : Bool) (monoParamTys impParamTys : List Expr) (monoType impRetTy : Expr)
    (hLen : monoParamTys.length = impParamTys.length)
    (hPeel : peelForallN monoParamTys.length monoType = some monoType.getForallBody)
    (hParams : ∀ p ∈ monoParamTys.zip impParamTys,
      closureSigClassAux env 8 p.1.consumeMData ≠ .knownClosure ∧
      isClosureTypeExpr p.1 = false ∧ stage1DByteArrayParamSlot arch p.1 true false = false)
    (hRetNotBa : stage1DByteArrayParamSlot arch monoType.getForallBody true true = false)
    (hRetNotKnown : closureSigClassAux env 8 monoType.getForallBody.consumeMData ≠ .knownClosure)
    (hRetNotClos : isClosureTypeExpr monoType.getForallBody = false) :
    auxDeclStage1DSigClass env arch allowClosures monoParamTys impParamTys monoType impRetTy =
      auxDeclStage1DSigClassS22 env arch allowClosures monoParamTys monoType := by
  have hMap := zip_map_eq_left_map env arch allowClosures monoParamTys impParamTys hLen hParams
  have hRet := aux_slot_eq_s22_of_non_closure env arch allowClosures
    monoType.getForallBody impRetTy true hRetNotBa hRetNotKnown hRetNotClos
  unfold auxDeclStage1DSigClass auxDeclStage1DSigClassS22
  rw [hPeel, hLen]
  simp [hMap, hRet]

end LeanNative.Proofs.H3.PapClosed
