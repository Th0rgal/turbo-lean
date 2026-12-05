import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.PropSigBridge

/-!
# H3.2-PROP-SIG (Slice 28) tests: dependent proposition parameters in Stage 1D signatures

Mutants killed (each by a registered theorem, a `#guard`/`#eval` on the classifiers, or an end-to-end
ingest of a declaration compiled in this file):
- M1 `some true`: a proposition parameter would make a declaration Stage 1D by itself. Killed by
  `slot_prop_never_heap` and by `propOnly` (whose only non-scalar slot is a proposition), which
  stays outside Stage 1D.
- M2 dropping `!isRet`: a proposition return slot is still rejected by the kernel classifier.
- M3 erasing a runtime value: `Decidable p`, `Bool`, `Sort 0`, `Sort (u+1)`, `Subtype`, `Fin` and
  `Nat` slots are not erased; the `[Decidable (x < y)]` instance of `decInst` stays a runtime `u8`
  and an explicit `Decidable p` parameter (`decExplicit`) stays rejected.
- M4 removing the check: `propCut` (`hcut : ¬ (x ≤ y)`) and `propBeq` (`h : (a == b) = true`) are
  ingested as Stage 1D, their proposition parameter lowered to `.unit`.
- M5 checking after `dom.hasLooseBVars`: the dependent slots of `propCut`, `propBeq` and `decInst`
  have loose bound variables in the kernel signature, so they are admitted only if the check comes
  first.
- Non-interference: without `allowBoxed` the classifier and `declQualifiesForStage1DHeap` are
  unchanged; an `@[export]` declaration with a proposition parameter stays rejected.
-/

namespace LeanNative.Tests.H3PropSigTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge

@[noinline] def propCut (x y : Nat) (_hcut : ¬ (x ≤ y)) (o : Option Nat) : Nat :=
  match o with | some n => n + (x - y) | none => 0
@[noinline] def propBeq (a b : Nat) (_h : (a == b) = true) (o : Option Nat) : Nat :=
  match o with | some n => n + a + b | none => 0
@[noinline] def decInst (x y : Nat) (_hcut : ¬ (x ≤ y)) [Decidable (x < y)] (o : Option Nat) : Nat :=
  match o with | some n => if x < y then n else n + 1 | none => 0
@[noinline] def decExplicit (p : Prop) (d : Decidable p) (o : Option Nat) : Nat :=
  match d with | .isTrue _ => (match o with | some n => n | none => 0) | .isFalse _ => 0
@[noinline] def propOnly (x y : Nat) (_h : x ≤ y) : Nat := y - x
@[export lean_native_test_prop_sig_exp] def propExp (x y : Nat) (_h : x ≤ y) (o : Option Nat) : Nat :=
  match o with | some n => n + y - x | none => 0

private def ingestE (n : Name) (arch : TargetArch := .x86_64) :
    CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d #[] arch true true
  catch e => return .error (← e.toMessageData.toString)

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3PropSigTests: {msg}"

private def contains (m s : String) : Bool := (m.splitOn s).length > 1

/-- The `i`-th explicit binder domain of a kernel type (instance/implicit binders included). -/
private partial def binderDom? : Expr → Nat → Option Expr
  | .forallE _ d _ _, 0 => some d
  | .forallE _ _ b _, i + 1 => binderDom? b i
  | _, _ => none

/-! ## Registered theorems -/

#guard [ "propSlot_iff", "propSlot_not_allowBoxed", "propSlot_ret", "slot_prop_admit",
    "slot_prop_never_heap", "slot_class_loose_prop", "slot_class_eq_s27_or_prop",
    "slot_class_eq_s27_of_not_prop", "slot_class_boxed_off_s27", "slot_class_ret_s27",
    "signature_class_boxed_off_s21", "declQualifies_eq_s21", "exported_unchanged", "propSlot_sort",
    "propSlot_bvar_head", "returnsProp_succ", "propSlot_type_former" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.PropSigBridge." ++ n)

/-! ## Classifiers -/

#eval show CoreM Unit from do
  let env ← getEnv
  let nat := mkConst ``Nat
  let le (a b : Expr) := mkApp4 (mkConst ``LE.le [0]) nat (mkConst ``instLENat) a b
  -- Closed and dependent (`#1 ≤ #0`) propositions.
  let closedProp := le (mkNatLit 1) (mkNatLit 2)
  let depProp := mkApp (mkConst ``Not) (le (.bvar 1) (.bvar 0))
  let depEq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (.bvar 0) (mkConst ``Bool.true)
  -- M1/M4/M5: admitted as `some false`, never `some true`, with or without loose bound variables.
  for dom in [closedProp, depProp, depEq] do
    expect (stage1DPropParamSlot env dom true false) s!"prop slot {dom}"
    for c in [false, true] do
      expect (stage1DSigSlotClass env .x86_64 dom c true false == some false) s!"prop slot class {dom}"
  expect depProp.hasLooseBVars "dependent slot has loose bvars (M5 witness)"
  -- M2: the branch never fires on a return slot: a dependent proposition return stays rejected,
  -- and a closed one keeps its Slice 27 class (the class without `allowBoxed`).
  for dom in [closedProp, depProp] do
    expect (!stage1DPropParamSlot env dom true true) s!"prop return {dom}"
  expect (stage1DSigSlotClass env .x86_64 depProp false true true).isNone "dependent prop return"
  expect (stage1DSigSlotClass env .x86_64 closedProp false true true ==
    stage1DSigSlotClass env .x86_64 closedProp false false true) "closed prop return unchanged"
  -- Backward: without `allowBoxed` the branch is off; a dependent slot is still rejected.
  expect (!stage1DPropParamSlot env depProp false false) "prop slot without allowBoxed"
  expect (stage1DSigSlotClass env .x86_64 depProp false false false).isNone
    "dependent prop slot without allowBoxed"
  -- M3: runtime values are never erased.
  let decP := mkApp (mkConst ``Decidable) closedProp
  let subtype := mkApp2 (mkConst ``Subtype [1]) nat (.lam `x nat (le (.bvar 0) (mkNatLit 3)) .default)
  let fin := mkApp (mkConst ``Fin) (mkNatLit 3)
  for dom in [decP, mkApp (mkConst ``Decidable) depProp, mkConst ``Bool, .sort 0, .sort 1,
      .sort (.succ (.param `u)), subtype, fin, nat, .bvar 0, mkApp (.bvar 1) nat] do
    expect (!stage1DPropParamSlot env dom true false) s!"runtime slot erased: {dom}"
    expect (stage1DSigSlotClass env .x86_64 dom false true false != some false ||
      !(exprCodomainIsProp (some env) dom)) s!"runtime slot class: {dom}"

-- Kernel signatures of the test declarations.
#eval show CoreM Unit from do
  let env ← getEnv
  let ty (n : Name) : CoreM Expr := return (← getConstInfo n).type
  -- M5: the proposition binder of `propCut`/`propBeq`/`decInst` is dependent.
  for n in [``propCut, ``propBeq, ``decInst] do
    let some dom := binderDom? (← ty n) 2 | throwError "no binder 2 in {n}"
    expect dom.hasLooseBVars s!"{n}: dependent proposition binder"
    expect (stage1DSigSlotClass env .x86_64 dom false true false == some false) s!"{n}: slot"
  -- M3: the `Decidable (x < y)` instance binder is not a proposition.
  let some inst := binderDom? (← ty ``decInst) 3 | throwError "no decInst binder 3"
  expect (!exprCodomainIsProp (some env) inst) "decInst instance is not a proposition"
  -- M4/M5: signature classes with and without `allowBoxed`.
  for n in [``propCut, ``propBeq, ``decInst] do
    expect (stage1DSignatureClass env .x86_64 (← ty n) false true == some true) s!"{n}: Stage 1D"
    expect (stage1DSignatureClass env .x86_64 (← ty n) false false).isNone s!"{n}: no allowBoxed"
    expect (!declQualifiesForStage1DHeap env n .x86_64) s!"{n}: declQualifies unchanged"
  -- M1: a proposition alone never makes a declaration Stage 1D.
  expect (stage1DSignatureClass env .x86_64 (← ty ``propOnly) false true != some true)
    "propOnly: a proposition is not a heap slot"
  -- M3: an explicit `Decidable p` stays rejected without `allowBoxed`, and under Slice 34 with
  -- `allowBoxed` is admitted as a runtime scalar `u8` (never erased to `.unit`).
  expect (stage1DSignatureClass env .x86_64 (← ty ``decExplicit) false false).isNone
    "decExplicit: Decidable rejected without allowBoxed"
  expect (stage1DSignatureClass env .x86_64 (← ty ``decExplicit) false true == some true)
    "decExplicit: Decidable admitted under Slice 34 allowBoxed"

/-! ## End to end -/

#eval show CoreM Unit from do
  -- M4/M5: dependent proposition parameters ingested as Stage 1D, the proof erased to `.unit`.
  for n in [``propCut, ``propBeq] do
    match ← ingestE n with
    | .ok (d, _) =>
      expect (d.params.map (·.ty) == [.taggedPtr, .taggedPtr, .unit, .taggedPtr])
        s!"{n} params: {repr (d.params.map (·.ty))}"
    | .error m => throwError s!"{n} rejected: {m}"
  -- M3: the `Decidable` instance stays a runtime `u8`.
  match ← ingestE ``decInst with
  | .ok (d, _) =>
    expect (d.params.map (·.ty) == [.taggedPtr, .taggedPtr, .unit, .i8, .taggedPtr])
      s!"decInst params: {repr (d.params.map (·.ty))}"
  | .error m => throwError s!"decInst rejected: {m}"
  match ← ingestE ``decExplicit with
  | .ok (d, _) =>
    expect (d.params.map (·.ty) == [.unit, .i8, .taggedPtr])
      s!"decExplicit params (Decidable stays runtime u8, never erased): {repr (d.params.map (·.ty))}"
  | .error m => throwError s!"decExplicit (Slice 34) rejected: {m}"
  -- M1: `propOnly` (Nat + proposition) is not Stage 1D: its proof parameter is still erased.
  match ← ingestE ``propOnly with
  | .ok (d, _) =>
    expect ((d.params.map (·.ty)).getD 2 .i8 == .unit) s!"propOnly: {repr (d.params.map (·.ty))}"
  | .error _ => pure ()
  -- Non-interference: `@[export]` stays rejected.
  match ← ingestE ``propExp with
  | .ok _ => throwError "propExp must stay rejected"
  | .error m => expect (contains m "exported parameter") s!"propExp: {m}"

end LeanNative.Tests.H3PropSigTests
