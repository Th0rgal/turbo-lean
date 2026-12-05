import LeanNative.IR.BridgeHelpers.TypesAndSigs

/-!
# H3.2-S1D-CLOSURE-SIG (Slice 22): positive-evidence closure-typed Stage 1D signatures

In `IR/BridgeHelpers/TypesAndSigs.lean`, `closureSigClassAux` classifies a signature slot as
`knownClosure` only on positive evidence (a function type with a runtime codomain, a definition or
one-field structure unfolding to one within the fuel, or a bound type former applied `#k X`), and
`isKnownClosureSigSlotExpr` further requires a boxed (`.objPtr`/`.taggedPtr`), unsigned impure
type. `stage1DSigSlotClass` admits such a slot only when both `allowBoxed` and `allowClosures` hold.

This module proves:
- **Non-interference (`slot_class_eq_s21`, `signature_class_eq_s21`, `slot_class_closures_off`,
  `slot_class_boxed_off`, `exported_never_stage1D`)**: with `allowClosures = false` or
  `allowBoxed = false`, slot and signature classes are exactly the Slice 21 ones (for a slot with
  `allowClosures = false` and `allowBoxed`, only on a freestanding embedded target and off the
  proposition parameter branch: on a hosted one H3.2-BA-SIG, Slice 27, also admits a `ByteArray`
  parameter, see `Proofs/H3/BaSigBridge.lean`, and H3.2-PROP-SIG, Slice 28, erases a proposition
  parameter, see `Proofs/H3/PropSigBridge.lean`); an `@[export]` declaration is never Stage 1D.
- **Positive-evidence soundness (`fuel_zero_unknown`, `indexed_not_closure`,
  `multi_or_zero_field_not_closure`, `erased_codomain_not_closure`, `sort_not_known`,
  `opaque_unknown`, `missing_unknown`, `known_slot_boxed`, `known_slot_unsigned`,
  `signed_not_known`, `non_boxed_not_known`)**: missing evidence never admits; an admitted slot is
  a boxed, unsigned pointer.
- **Admission (`forall_known`, `bvar_app_known`, `slot_admits_loose_known`,
  `slot_admits_closed_known`)**: `α → β` and `#k X` are known closures, and with both flags a
  known closure slot is admitted, under binders as a heap slot.
-/

namespace LeanNative.Proofs.H3.ClosureSig

open Lean LeanNative.IR

/-- The Slice 21 slot classifier, before closure-typed signatures (and before Slice 34 `Decidable`). -/
def stage1DSigSlotClassS21 (env : Environment) (arch : TargetArch) (dom : Expr)
    (allowClosures allowBoxed : Bool) : Option Bool :=
  if dom.hasLooseBVars then
    if allowBoxed && isBoxedSigSlotExpr env dom then some true else none
  else if allowClosures && isClosureTypeExpr dom then some true
  else if isSupportedStage1DHeapAdtExpr env arch dom then some true
  else if (!dom.consumeMData.isAppOfArity ``Decidable 1 && isStage1DHeapFieldExpr env arch dom) ||
          isRuntimeNatTypeExpr dom || isRuntimeIntTypeExpr dom then some false
  else if isStage1DOpaqueObjFieldExpr env dom then some true
  else if allowBoxed && isBoxedSigSlotExpr env dom then some true
  else none

/-- The Slice 21 signature classifier, composed from `stage1DSigSlotClassS21`. -/
def stage1DSignatureClassS21 (env : Environment) (arch : TargetArch) (type : Expr)
    (allowClosures allowBoxed : Bool) : Option Bool :=
  let rec go (hasHeap : Bool) (motives : List Nat) (depth : Nat) : Expr → Option Bool
    | .forallE _ dom body bi =>
      let motives := if dom.consumeMData.isForall && isErasedMotiveDomain dom then depth :: motives else motives
      if dom.isSort || bi == .instImplicit || bi == .implicit || isErasedMotiveDomain dom then
        go hasHeap motives (depth + 1) body
      else if allowClosures && isMotiveAltDomain motives depth dom then go true motives (depth + 1) body
      else match stage1DSigSlotClassS21 env arch dom allowClosures allowBoxed with
        | some h => go (hasHeap || h) motives (depth + 1) body
        | none => none
    | retExpr =>
      if allowClosures && isMotiveApp motives depth retExpr then some hasHeap
      else (stage1DSigSlotClassS21 env arch retExpr allowClosures allowBoxed).map (hasHeap || ·)
  go false [] 0 type

/-! ## Non-interference -/

/-- Unless both `allowClosures` and `allowBoxed` hold, the slot class is the Slice 21 one, provided
    the H3.2-BA-SIG (Slice 27) hosted `ByteArray` parameter branch is off (`allowBoxed = false`, or a
    freestanding embedded target) and so is the H3.2-PROP-SIG (Slice 28) proposition parameter
    branch (`stage1DPropParamSlot`, which is off whenever `allowBoxed = false`). -/
theorem slot_class_eq_s21 (env : Environment) (arch : TargetArch) (dom : Expr) (c b isRet : Bool)
    (h : c = false ∨ b = false) (hba : b = false ∨ arch.isFreestandingEmbedded = true)
    (hp : stage1DPropParamSlot env dom b isRet = false)
    (hlsc : stage1DLooseScalarSlot env arch dom b = false)
    (hndec : b = false ∨ dom.consumeMData.isAppOfArity ``Decidable 1 = false) :
    stage1DSigSlotClass env arch dom c b isRet = stage1DSigSlotClassS21 env arch dom c b := by
  have hs : stage1DByteArrayParamSlot arch dom b isRet = false := by
    rcases hba with rfl | he
    · simp [stage1DByteArrayParamSlot]
    · simp [stage1DByteArrayParamSlot, he]
  rcases h with rfl | rfl
  · rcases hndec with rfl | hd <;> simp [stage1DSigSlotClass, stage1DSigSlotClassS21, *]
  · simp [stage1DSigSlotClass, stage1DSigSlotClassS21, hs, hp, hlsc]

/-- `allowClosures = false`: the slot class is the Slice 21 one (off the Slice 27 `ByteArray`,
    Slice 28 proposition parameter, and Slice 34 loose-scalar/`Decidable` branches). -/
theorem slot_class_closures_off (env : Environment) (arch : TargetArch) (dom : Expr) (b isRet : Bool)
    (hba : b = false ∨ arch.isFreestandingEmbedded = true)
    (hp : stage1DPropParamSlot env dom b isRet = false)
    (hlsc : stage1DLooseScalarSlot env arch dom b = false)
    (hndec : b = false ∨ dom.consumeMData.isAppOfArity ``Decidable 1 = false) :
    stage1DSigSlotClass env arch dom false b isRet = stage1DSigSlotClassS21 env arch dom false b :=
  slot_class_eq_s21 env arch dom false b isRet (Or.inl rfl) hba hp hlsc hndec

/-- `allowBoxed = false`: the slot class is the Slice 21 one. -/
theorem slot_class_boxed_off (env : Environment) (arch : TargetArch) (dom : Expr) (c isRet : Bool) :
    stage1DSigSlotClass env arch dom c false isRet = stage1DSigSlotClassS21 env arch dom c false :=
  slot_class_eq_s21 env arch dom c false isRet (Or.inr rfl) (Or.inl rfl)
    (by simp [stage1DPropParamSlot]) (by simp [stage1DLooseScalarSlot]) (Or.inl rfl)

private theorem go_eq_s21 (env : Environment) (arch : TargetArch) (c : Bool) (t : Expr) :
    ∀ (hasHeap : Bool) (motives : List Nat) (depth : Nat),
      stage1DSignatureClass.go env arch c false hasHeap motives depth t =
        stage1DSignatureClassS21.go env arch c false hasHeap motives depth t := by
  induction t with
  | forallE n dom body bi _ ihb =>
    intro hasHeap motives depth
    simp only [stage1DSignatureClass.go, stage1DSignatureClassS21.go, slot_class_boxed_off env arch dom c false, ihb]
    rfl
  | _ =>
    intro hasHeap motives depth
    simp only [stage1DSignatureClass.go, stage1DSignatureClassS21.go, slot_class_boxed_off _ _ _ c true]

/-- Signature composition: with `allowBoxed = false` the signature class is the Slice 21 one.
    (With `allowBoxed` the Slice 27 `ByteArray` and Slice 28 proposition parameter branches may
    admit more; see `Proofs/H3/BaSigBridge.lean` and `Proofs/H3/PropSigBridge.lean`.) -/
theorem signature_class_eq_s21 (env : Environment) (arch : TargetArch) (type : Expr) (c : Bool) :
    stage1DSignatureClass env arch type c false = stage1DSignatureClassS21 env arch type c false := by
  simp only [stage1DSignatureClass, stage1DSignatureClassS21]
  exact go_eq_s21 env arch c type false [] 0

/-- An `@[export]` declaration is never Stage 1D (with or without closures). -/
theorem exported_never_stage1D (env : Environment) (n : Name) (arch : TargetArch) (c : Bool)
    (h : (getExportNameFor? env n).isSome = true) :
    declQualifiesForStage1DHeap env n arch c = false := by
  simp [declQualifiesForStage1DHeap, h]

/-! ## Positive-evidence soundness -/

/-- Out of fuel, nothing is known. -/
theorem fuel_zero_unknown (env : Environment) (e : Expr) :
    closureSigClassAux env 0 e = .unknown := by
  simp [closureSigClassAux]

/-- An admitted slot lowers to a boxed pointer (never a scalar, tuple, slice or `unit`). -/
theorem known_slot_boxed (env : Environment) (dom : Expr)
    (h : isKnownClosureSigSlotExpr env dom = true) :
    [LNIRType.objPtr, .taggedPtr].contains (lowerImpureType dom.consumeMData (some env)) = true := by
  simp only [isKnownClosureSigSlotExpr, Bool.and_eq_true] at h
  exact h.2

/-- An admitted slot is never a signed integer. -/
theorem known_slot_unsigned (env : Environment) (dom : Expr)
    (h : isKnownClosureSigSlotExpr env dom = true) :
    isSignedScalarTypeExpr dom.consumeMData = false := by
  simp only [isKnownClosureSigSlotExpr, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

/-- A signed integer slot is never admitted. -/
theorem signed_not_known (env : Environment) (dom : Expr)
    (h : isSignedScalarTypeExpr dom.consumeMData = true) :
    isKnownClosureSigSlotExpr env dom = false := by
  cases hk : isKnownClosureSigSlotExpr env dom
  · rfl
  · have := known_slot_unsigned env dom hk
    simp [this] at h

/-- A slot lowering to anything but a boxed pointer (`unit`, a slice, a scalar tuple, a scalar) is
    never admitted. -/
theorem non_boxed_not_known (env : Environment) (dom : Expr)
    (h : [LNIRType.objPtr, .taggedPtr].contains (lowerImpureType dom.consumeMData (some env)) = false) :
    isKnownClosureSigSlotExpr env dom = false := by
  cases hk : isKnownClosureSigSlotExpr env dom
  · rfl
  · rw [known_slot_boxed env dom hk] at h
    exact absurd h (by decide)

/-- A sort (`Prop`, `Type u`) is never a known closure. -/
theorem sort_not_known (env : Environment) (fuel : Nat) (u : Level) :
    closureSigClassAux env fuel (.sort u) ≠ .knownClosure := by
  cases fuel <;> simp [closureSigClassAux, Expr.consumeMData, Expr.headBeta, Expr.getAppFn,
    Expr.isHeadBetaTargetFn, Expr.isForall]

/-- A function type whose codomain is erased (a sort or a `Prop`) is not a closure. -/
theorem erased_codomain_not_closure (env : Environment) (fuel : Nat) (e : Expr)
    (n : Name) (d b : Expr) (bi : BinderInfo)
    (he : e.consumeMData.headBeta = .forallE n d b bi)
    (hc : isRelevantClosureCodomain env (.forallE n d b bi) = false) :
    closureSigClassAux env (fuel + 1) e = .notClosure := by
  simp [closureSigClassAux, he, hc, Expr.isForall]

/-- An inductive with indices (`Idx 0`) is never a known closure. -/
theorem indexed_not_closure (env : Environment) (fuel : Nat) (e : Expr) (declName : Name)
    (us : List Level) (ival : InductiveVal)
    (hnf : e.consumeMData.headBeta.isForall = false)
    (hfn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hfind : env.find? declName = some (.inductInfo ival))
    (hidx : ival.numIndices ≠ 0) :
    closureSigClassAux env (fuel + 1) e = .notClosure := by
  simp [closureSigClassAux, hnf, hfn, hfind, hidx]

/-- A single-constructor structure whose constructor does not have exactly one field (a zero-field
    `Z0`, a multi-field record) is never a known closure. -/
theorem multi_or_zero_field_not_closure (env : Environment) (fuel : Nat) (e : Expr)
    (declName ctorName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal)
    (hnf : e.consumeMData.headBeta.isForall = false)
    (hfn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hfind : env.find? declName = some (.inductInfo ival))
    (hctors : ival.ctors = [ctorName])
    (hcfind : env.find? ctorName = some (.ctorInfo cval))
    (hfields : cval.numFields ≠ 1) :
    closureSigClassAux env (fuel + 1) e = .notClosure := by
  simp [closureSigClassAux, hnf, hfn, hfind, hctors, hcfind, hfields]

/-- An opaque, axiom, theorem, quotient, constructor or recursor head gives no evidence. -/
theorem opaque_unknown (env : Environment) (fuel : Nat) (e : Expr) (declName : Name)
    (us : List Level) (ci : ConstantInfo)
    (hnf : e.consumeMData.headBeta.isForall = false)
    (hfn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hfind : env.find? declName = some ci)
    (hdefn : ∀ d, ci ≠ .defnInfo d) (hind : ∀ i, ci ≠ .inductInfo i) :
    closureSigClassAux env (fuel + 1) e = .unknown := by
  simp only [closureSigClassAux, hnf, hfn, hfind, Bool.false_eq_true, ite_false]

/-- A missing constant gives no evidence. -/
theorem missing_unknown (env : Environment) (fuel : Nat) (e : Expr) (declName : Name)
    (us : List Level)
    (hnf : e.consumeMData.headBeta.isForall = false)
    (hfn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hfind : env.find? declName = none) :
    closureSigClassAux env (fuel + 1) e = .unknown := by
  simp [closureSigClassAux, hnf, hfn, hfind]

/-! ## Admission -/

/-- A function type with a runtime codomain (`α → β`) is a known closure. -/
theorem forall_known (env : Environment) (fuel : Nat) (e : Expr)
    (n : Name) (d b : Expr) (bi : BinderInfo)
    (he : e.consumeMData.headBeta = .forallE n d b bi)
    (hc : isRelevantClosureCodomain env (.forallE n d b bi) = true) :
    closureSigClassAux env (fuel + 1) e = .knownClosure := by
  simp [closureSigClassAux, he, hc, Expr.isForall]

/-- An application `#k X` of a bound type former (`m α`) is a known closure. -/
theorem bvar_app_known (env : Environment) (fuel : Nat) (e : Expr) (k : Nat)
    (hnf : e.consumeMData.headBeta.isForall = false)
    (hfn : e.consumeMData.headBeta.getAppFn = .bvar k)
    (hargs : 0 < e.consumeMData.headBeta.getAppNumArgs) :
    closureSigClassAux env (fuel + 1) e = .knownClosure := by
  simp [closureSigClassAux, hnf, hfn, hargs]

/-- With both flags, a known closure slot under binders is a heap slot. -/
theorem slot_admits_loose_known (env : Environment) (arch : TargetArch) (dom : Expr)
    (hl : dom.hasLooseBVars = true) (hk : isKnownClosureSigSlotExpr env dom = true)
    (hp : exprCodomainIsProp (some env) dom = false) :
    stage1DSigSlotClass env arch dom true true = some true := by
  simp [stage1DSigSlotClass, stage1DPropParamSlot, hl, hk, hp]

/-- With both flags, a closed known closure slot is admitted (as a heap slot or by an earlier
    class). -/
theorem slot_admits_closed_known (env : Environment) (arch : TargetArch) (dom : Expr)
    (hk : isKnownClosureSigSlotExpr env dom = true) :
    (stage1DSigSlotClass env arch dom true true).isSome = true := by
  unfold stage1DSigSlotClass
  simp only [hk, Bool.or_true, Bool.and_self, ite_true]
  repeat' split
  all_goals simp

/-- Without `allowClosures`, the known-closure classifier is never consulted: under binders a
    non-proposition slot is admitted exactly by `isBoxedSigSlotExpr`. -/
theorem loose_slot_closures_off (env : Environment) (arch : TargetArch) (dom : Expr) (b : Bool)
    (hl : dom.hasLooseBVars = true) (hp : stage1DPropParamSlot env dom b false = false)
    (hlsc : stage1DLooseScalarSlot env arch dom b = false) :
    stage1DSigSlotClass env arch dom false b =
      (if b && isBoxedSigSlotExpr env dom then some true else none) := by
  simp [stage1DSigSlotClass, hl, hp, hlsc]

/-- Without `allowBoxed`, a slot under binders is never admitted. -/
theorem loose_slot_boxed_off (env : Environment) (arch : TargetArch) (dom : Expr) (c : Bool)
    (hl : dom.hasLooseBVars = true) :
    stage1DSigSlotClass env arch dom c false = none := by
  simp [stage1DSigSlotClass, stage1DPropParamSlot, stage1DLooseScalarSlot, hl]

end LeanNative.Proofs.H3.ClosureSig
