import LeanNative.IR.Bridge
import LeanNative.Proofs.H3.ClosureSig

/-!
# H3.2-PROP-SIG: dependent proposition parameters in Stage 1D signatures

A Stage 1D declaration (`allowBoxed`) may take a proposition parameter, such as a dependent
`hcut : ¬ (x ≤ y)` or `h : (a == b) = true`. Lean erases a proof (impure type `◾`, lowered `.unit`),
so the slot is admissible without requiring Stage 1D: `stage1DPropParamSlot` holds and
`stage1DSigSlotClass` returns `some false`. The check comes first, so it also applies to a slot
with loose bound variables (a dependent proposition), which the Slice 27 classifier rejected.

This module proves:
- **Admission (`propSlot_iff`, `slot_prop_admit`, `slot_prop_never_heap`, `slot_class_loose_prop`)**:
  with `allowBoxed`, on a parameter whose type is a proposition, the slot is `some false` (never
  `some true`), with or without loose bound variables.
- **Exact deviation (`slot_class_eq_s27_or_prop`, `slot_class_eq_s27_of_not_prop`)**: the only change
  from the Slice 27 classifier is that branch.
- **Non-interference (`propSlot_not_allowBoxed`, `propSlot_ret`, `slot_class_boxed_off_s27`,
  `slot_class_ret_s27`, `signature_class_boxed_off_s21`, `declQualifies_eq_s21`,
  `exported_unchanged`)**: `allowBoxed = false`, a return slot, `declQualifiesForStage1DHeap` and an
  `@[export]` declaration are unchanged.
- **No runtime value is erased (`propSlot_sort`, `propSlot_bvar_head`, `propSlot_type_former`,
  `returnsProp_succ`)**: a `Sort _` slot, a slot headed by a bound variable, and an application of a
  constant whose type ends in `Sort (u+1)` (`Decidable`, `Bool`, `Subtype`, `Fin`, …) are not
  erased.
-/

namespace LeanNative.Proofs.H3.PropSigBridge

open Lean
open LeanNative.IR

/-- The Slice 27 slot classifier, before the proposition parameter and Slice 34 `Decidable` branches. -/
def stage1DSigSlotClassS27 (env : Environment) (arch : TargetArch) (dom : Expr)
    (allowClosures allowBoxed isRet : Bool) : Option Bool :=
  if dom.hasLooseBVars then
    if allowBoxed && (isBoxedSigSlotExpr env dom || (allowClosures && isKnownClosureSigSlotExpr env dom))
    then some true else none
  else if allowClosures && isClosureTypeExpr dom then some true
  else if isSupportedStage1DHeapAdtExpr env arch dom then some true
  else if (!dom.consumeMData.isAppOfArity ``Decidable 1 && isStage1DHeapFieldExpr env arch dom) ||
          isRuntimeNatTypeExpr dom || isRuntimeIntTypeExpr dom then some false
  else if isStage1DOpaqueObjFieldExpr env dom then some true
  else if allowBoxed && (isBoxedSigSlotExpr env dom || (allowClosures && isKnownClosureSigSlotExpr env dom))
  then some true
  else if stage1DByteArrayParamSlot arch dom allowBoxed isRet then some isRet
  else none

/-! ### The branch predicate -/

/-- The branch holds exactly with `allowBoxed`, on a parameter, for a proposition. -/
theorem propSlot_iff (env : Environment) (dom : Expr) (b isRet : Bool) :
    stage1DPropParamSlot env dom b isRet = true ↔
      b = true ∧ isRet = false ∧ exprCodomainIsProp (some env) dom = true := by
  simp [stage1DPropParamSlot, and_assoc]

/-- Backward equivalence: without `allowBoxed` the branch never holds. -/
theorem propSlot_not_allowBoxed (env : Environment) (dom : Expr) (isRet : Bool) :
    stage1DPropParamSlot env dom false isRet = false := by
  simp [stage1DPropParamSlot]

/-- A return slot is never erased (a function returning a proof is not a Stage 1D value). -/
theorem propSlot_ret (env : Environment) (dom : Expr) (b : Bool) :
    stage1DPropParamSlot env dom b true = false := by
  simp [stage1DPropParamSlot]

/-! ### Admission -/

/-- With `allowBoxed`, a proposition parameter is admitted as `some false`, whatever the other
    flags, the target and the loose bound variables. -/
theorem slot_prop_admit (env : Environment) (arch : TargetArch) (dom : Expr) (c : Bool)
    (hp : exprCodomainIsProp (some env) dom = true) :
    stage1DSigSlotClass env arch dom c true false = some false := by
  simp [stage1DSigSlotClass, stage1DPropParamSlot, hp]

/-- Whenever the branch fires the slot is `some false`: it never makes a declaration Stage 1D. -/
theorem slot_prop_never_heap (env : Environment) (arch : TargetArch) (dom : Expr) (c b isRet : Bool)
    (h : stage1DPropParamSlot env dom b isRet = true) :
    stage1DSigSlotClass env arch dom c b isRet = some false := by
  simp [stage1DSigSlotClass, h]

/-- Under binders (a dependent slot), off Slice 34's loose-scalar branch, the classifier is the
    Slice 21/27 one except that a proposition parameter is `some false`. -/
theorem slot_class_loose_prop (env : Environment) (arch : TargetArch) (dom : Expr) (c b isRet : Bool)
    (hl : dom.hasLooseBVars = true) (hlsc : stage1DLooseScalarSlot env arch dom b = false) :
    stage1DSigSlotClass env arch dom c b isRet =
      (if stage1DPropParamSlot env dom b isRet then some false
       else if b && (isBoxedSigSlotExpr env dom || (c && isKnownClosureSigSlotExpr env dom)) then some true
       else none) := by
  simp [stage1DSigSlotClass, hl, hlsc]

/-! ### Exact deviation from Slice 27 -/

/-- Off Slice 34's loose-scalar/`Decidable` branches, the slot classifier is the Slice 27 one, with
    the proposition parameter branch first. -/
theorem slot_class_eq_s27_or_prop (env : Environment) (arch : TargetArch) (dom : Expr) (c b isRet : Bool)
    (hlsc : stage1DLooseScalarSlot env arch dom b = false)
    (hndec : b = false ∨ dom.consumeMData.isAppOfArity ``Decidable 1 = false) :
    stage1DSigSlotClass env arch dom c b isRet =
      (if stage1DPropParamSlot env dom b isRet then some false
       else stage1DSigSlotClassS27 env arch dom c b isRet) := by
  rcases hndec with rfl | hd <;> simp [stage1DSigSlotClass, stage1DSigSlotClassS27, *]

/-- Off the proposition and Slice 34 branches, the slot classifier is exactly the Slice 27 one. -/
theorem slot_class_eq_s27_of_not_prop (env : Environment) (arch : TargetArch) (dom : Expr) (c b isRet : Bool)
    (h : stage1DPropParamSlot env dom b isRet = false)
    (hlsc : stage1DLooseScalarSlot env arch dom b = false)
    (hndec : b = false ∨ dom.consumeMData.isAppOfArity ``Decidable 1 = false) :
    stage1DSigSlotClass env arch dom c b isRet = stage1DSigSlotClassS27 env arch dom c b isRet := by
  simp [slot_class_eq_s27_or_prop env arch dom c b isRet hlsc hndec, h]

/-! ### Non-interference -/

/-- `allowBoxed = false`: the slot class is the Slice 27 one. -/
theorem slot_class_boxed_off_s27 (env : Environment) (arch : TargetArch) (dom : Expr) (c isRet : Bool) :
    stage1DSigSlotClass env arch dom c false isRet = stage1DSigSlotClassS27 env arch dom c false isRet :=
  slot_class_eq_s27_of_not_prop env arch dom c false isRet (propSlot_not_allowBoxed env dom isRet)
    (by simp [stage1DLooseScalarSlot]) (Or.inl rfl)

/-- A return slot (off Slice 34's loose-scalar/`Decidable` branches): the slot class is the Slice 27 one. -/
theorem slot_class_ret_s27 (env : Environment) (arch : TargetArch) (dom : Expr) (c b : Bool)
    (hlsc : stage1DLooseScalarSlot env arch dom b = false)
    (hndec : b = false ∨ dom.consumeMData.isAppOfArity ``Decidable 1 = false) :
    stage1DSigSlotClass env arch dom c b true = stage1DSigSlotClassS27 env arch dom c b true :=
  slot_class_eq_s27_of_not_prop env arch dom c b true (propSlot_ret env dom b) hlsc hndec

/-- `allowBoxed = false`: the signature class is the Slice 21 one. -/
theorem signature_class_boxed_off_s21 (env : Environment) (arch : TargetArch) (type : Expr) (c : Bool) :
    stage1DSignatureClass env arch type c false =
      ClosureSig.stage1DSignatureClassS21 env arch type c false :=
  ClosureSig.signature_class_eq_s21 env arch type c

/-- `declQualifiesForStage1DHeap` (which never passes `allowBoxed`) is the Slice 21 one. -/
theorem declQualifies_eq_s21 (env : Environment) (n : Name) (arch : TargetArch) (c : Bool) :
    declQualifiesForStage1DHeap env n arch c =
      (if (getExportNameFor? env n).isSome || LeanNative.Runtime.hasForeignImpl env n then false
       else match env.find? n with
         | none => false
         | some cinfo => ClosureSig.stage1DSignatureClassS21 env arch cinfo.type c false == some true) := by
  simp only [declQualifiesForStage1DHeap, signature_class_boxed_off_s21]
  rfl

/-- An `@[export]` declaration is never Stage 1D. -/
theorem exported_unchanged (env : Environment) (n : Name) (arch : TargetArch) (c : Bool)
    (h : (getExportNameFor? env n).isSome = true) :
    declQualifiesForStage1DHeap env n arch c = false :=
  ClosureSig.exported_never_stage1D env n arch c h

/-! ### No runtime value is erased -/

/-- A `Sort _` slot (a type, `Prop` itself, `Type u`) is not a proposition. -/
theorem propSlot_sort (env : Environment) (u : Level) (b isRet : Bool) :
    stage1DPropParamSlot env (.sort u) b isRet = false := by
  simp [stage1DPropParamSlot, exprCodomainIsProp, Expr.consumeMData, Expr.getAppFn]

/-- A slot headed by a bound variable (`m α`, a motive application) is not erased. -/
theorem propSlot_bvar_head (env : Environment) (dom : Expr) (i : Nat) (b isRet : Bool)
    (h : dom.consumeMData.getAppFn = .bvar i) :
    stage1DPropParamSlot env dom b isRet = false := by
  simp [stage1DPropParamSlot, exprCodomainIsProp, h]

/-- `Sort (u+1)` (`Type u`) is not `Prop`. -/
theorem returnsProp_succ (u : Level) :
    exprCodomainIsProp.returnsProp (.sort (.succ u)) = false := by
  simp [exprCodomainIsProp.returnsProp, Level.isZero]

/-- A slot headed by a constant outside the built-in proposition list whose declared type ends in a
    universe other than `Prop` (`Decidable : Prop → Type`, `Bool : Type`, `Subtype`, `Fin`, …) is
    not erased. -/
theorem propSlot_type_former (env : Environment) (dom : Expr) (n : Name) (us : List Level)
    (cinfo : ConstantInfo) (b isRet : Bool)
    (hfn : dom.consumeMData.getAppFn = .const n us)
    (hbuiltin : n ∉ [``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Eq, ``Ne, ``Dvd.dvd, ``And, ``Or, ``Not,
      ``Iff, ``True, ``False])
    (hfind : env.find? n = some cinfo)
    (hty : exprCodomainIsProp.returnsProp cinfo.type = false) :
    stage1DPropParamSlot env dom b isRet = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hbuiltin
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hbuiltin
  simp [stage1DPropParamSlot, exprCodomainIsProp, hfn, hfind, hty, Option.bind,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

end LeanNative.Proofs.H3.PropSigBridge
