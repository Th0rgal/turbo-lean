import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.SigC12Bridge

/-!
# H3.2-SIG-C12 (Slice 34) tests: Signature Classification under Loose BVars & Single-Ctor C1.2 Propagation

Mutants killed & positive end-to-end tests:
- M1 `FloatArray`: stays fail-closed (never classified as boxed slot).
- M2 bare `.bvar _` under 1-relevant-field unwrap: `Subtype` and `Id` stay fail-closed.
- M3 `BEq α`: recurses to closure (`isHiddenClosureTypeExpr = true`), rejected when `allowClosures = false`.
- M4 `Sort u` parameter in generic ctor (`WrapSortParam`): NOT dropped even when instantiated with `True`.
- M5 multi-ctor (`Option`, `List`) and zero-field single-ctor (`ZeroUnit`, `lean_box(0)`):
  `singleCtorBoxedCtorM` returns `none`.
- M6 shifted `.oproj` index with preceding scalar fields (`ShiftedOuter`): `.oproj 0` resolves to
  layout position `1` (`InnerRecA`), `.oproj 1` resolves to layout position `3` (`InnerRecB`).
- M7 unsaturated `.fap` / `.pap`: never seeded by Rule B.
- M8 `@[export]` with `Decidable` & `allowBoxed = false`: stay rejected bit-for-bit.
- Positive end-to-end: `Array #k`, `Decidable p`, `JobsLike ds`, `Sel #k`, single-ctor struct
  scalar projection & mutation, `Array` element read + scalar projection, and Rule C join-point
  propagation.
-/

namespace LeanNative.Tests.H3SigC12Tests

open Lean Lean.Compiler.LCNF
open LeanNative.IR

/-! ## Fixtures -/

structure InnerRecA where
  flag : Bool
  count : UInt64
  tag : String

structure InnerRecB where
  code : UInt32
  label : String

structure ShiftedOuter where
  leadBool : Bool
  recA : InnerRecA
  midWord : UInt64
  recB : InnerRecB
  tailUSize : USize

structure JobsLike (ds : Array Nat) where
  idx : InnerRecA
  hIdx : idx.count = ds.size.toUInt64

structure WrapSortParam.{u} (α : Type) (β : Sort u) where
  arr : Array α
  b : β

structure ZeroUnit where
  h : True

inductive Sel : Type → Type where
  | n : Sel Nat
  | s : Sel String
  | b : Sel Bool

inductive TagKind where
  | kN | kS | kB

def Sel.toKind {α : Type} : Sel α → TagKind
  | .n => .kN
  | .s => .kS
  | .b => .kB

def polyArrSize (α : Type) (a : Array α) : Nat := a.size

def useDecExplicit (p : Prop) (d : Decidable p) (o : Option Nat) : Nat :=
  match d with
  | .isTrue _ => o.getD 1
  | .isFalse _ => o.getD 0

@[export ln_sig_c12_exp_dec]
def expDec (d : Decidable True) : Bool :=
  match d with
  | .isTrue _ => true
  | .isFalse _ => false

def useJobsLike (ds : Array Nat) (j : JobsLike ds) : UInt64 :=
  if j.idx.flag then j.idx.count else 0

def useShiftedOuter (o : ShiftedOuter) : UInt64 :=
  let a := o.recA
  let b := o.recB
  if o.leadBool && a.flag then a.count + b.code.toUInt64 + o.midWord else o.midWord

def mutateSingleCtor (r : InnerRecA) (delta : UInt64) : InnerRecA :=
  { r with flag := !r.flag, count := r.count + delta }

def arrReadSingleCtor (xs : Array InnerRecA) (i : Nat) (h : i < xs.size) : UInt64 :=
  let r := xs[i]'h
  if r.flag then r.count else 0

@[noinline] def mkInnerA (c : UInt64) : InnerRecA :=
  { flag := true, count := c, tag := "ok" }

def fapRetSingleCtor (c : UInt64) (o : Option Nat) : UInt64 :=
  let r := mkInnerA c
  match o with
  | some _ => if r.flag then r.count + 1 else 0
  | none => r.count

def joinPointSeeded (cond : Bool) (r1 r2 : InnerRecA) : UInt64 :=
  let chosen := if cond then r1 else r2
  if chosen.flag then chosen.count + 1 else chosen.count

def useFloatArrBad (f : FloatArray) (o : Option Nat) : Nat :=
  o.getD f.size

private def ingestWith (n : Name) (allowClosures : Bool := true)
    (locals : Array Name := #[]) :
    CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d locals .x86_64 true allowClosures
  catch e => return .error (← e.toMessageData.toString)

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3SigC12Tests: {msg}"

/-! ## Registered theorems -/

#guard [ "hiddenClosure_array_false", "isBoxedSigSlot_array_loose", "isBoxedSigSlot_floatArray_false",
    "isPropTypeFormer_prop_vs_sortParam", "genericErased_sortParam_false",
    "genericErased_propParam_true", "exprMentionsBVarInRange_earlier_field",
    "hiddenClosure_singleField_bvar_rejected",
    "hiddenClosure_singleField_unwrap_recurses", "decidable_i1_not_boxed_and_bareScalar",
    "bareScalarSlot_unit_false", "bareScalarSlot_tuple_false", "looseScalarSlot_boxed_off",
    "slot_loose_decidable_admit", "slot_loose_bareScalar_admit", "slot_boxed_off_unchanged_s34",
    "declQualifies_unchanged_s34", "singleCtorBoxedAdmit_iff",
    "singleCtorBoxedAdmit_zeroField_rejected", "singleCtorBoxedAdmit_multiCtor_rejected",
    "singleCtorBoxedAdmit_guards_rejected", "layoutOprojFieldIndex_shifted",
    "layoutOprojFieldIndex_empty_none", "arrayReadArgIndex_exact" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.SigC12Bridge." ++ n)

/-! ## Part 1 & Part 2 unit + mutant checks -/

#eval show CoreM Unit from do
  let env ← getEnv
  -- 1. Array #0 is boxed, FloatArray stays fail-closed (M1)
  let arrLoose := mkApp (mkConst ``Array [0]) (.bvar 0)
  expect (!isHiddenClosureTypeExpr env arrLoose) "Array #0 not hidden closure"
  expect (isBoxedSigSlotExpr env arrLoose) "Array #0 is boxed sig slot"
  expect (stage1DSigSlotClass env .x86_64 arrLoose false true == some true) "Array #0 stage1D slot"
  expect (stage1DSigSlotClass env .x86_64 arrLoose false false).isNone "Array #0 rejected with allowBoxed=false"
  expect (!isBoxedSigSlotExpr env (mkConst ``FloatArray)) "M1: FloatArray not boxed sig slot"
  expect (stage1DSigSlotClass env .x86_64 (mkConst ``FloatArray) true true).isNone "M1: FloatArray rejected"
  -- 2. M2: Subtype & Id with bare .bvar stay fail-closed
  let subtypeLoose := mkApp2 (mkConst ``Subtype [1]) (.bvar 1) (.bvar 0)
  expect (isHiddenClosureTypeExpr env subtypeLoose) "M2: Subtype #1 #0 stays hidden closure"
  expect (!isBoxedSigSlotExpr env subtypeLoose) "M2: Subtype #1 #0 not boxed sig slot"
  let idLoose := mkApp (mkConst ``Id [0]) (.bvar 0)
  expect (!isBoxedSigSlotExpr env idLoose) "M2: Id #0 not boxed sig slot"
  -- 3. M3: BEq #0 caught as closure (rejected without allowClosures, admitted with allowClosures)
  let beqLoose := mkApp (mkConst ``BEq [0]) (.bvar 0)
  expect (isHiddenClosureTypeExpr env beqLoose) "M3: BEq #0 is hidden closure"
  expect (stage1DSigSlotClass env .x86_64 beqLoose false true).isNone "M3: BEq #0 rejected without allowClosures"
  expect (stage1DSigSlotClass env .x86_64 beqLoose true true == some true) "M3: BEq #0 admitted with allowClosures"
  -- 4. M4: WrapSortParam #0 True (β : Sort u instantiated with True) is NOT unwrapped by singleRelevantCtorFieldUnderBinder?
  let wrapSortLoose := mkApp2 (mkConst ``WrapSortParam [0]) (.bvar 0) (mkConst ``True)
  let some (.inductInfo wspIval) := env.find? ``WrapSortParam | throwError "missing WrapSortParam"
  let some (.ctorInfo wspCval) := env.find? ``WrapSortParam.mk | throwError "missing WrapSortParam.mk"
  expect (singleRelevantCtorFieldUnderBinder? env [0] [.bvar 0, mkConst ``True] wspIval wspCval).isNone
    "M4: WrapSortParam with Sort u param instantiated to True must NOT be unwrapped to 1 field"
  expect (isHiddenClosureTypeExpr env wrapSortLoose) "M4: WrapSortParam #0 True stays fail-closed"
  -- 5. JobsLike #0 unwraps its single relevant field (InnerRecA) cleanly
  let jobsLoose := mkApp (mkConst ``JobsLike) (.bvar 0)
  expect (!isHiddenClosureTypeExpr env jobsLoose) "JobsLike #0 unwraps to InnerRecA (not closure)"
  expect (isBoxedSigSlotExpr env jobsLoose) "JobsLike #0 is boxed sig slot"
  -- 6. Decidable #0 & Sel #0 under binders -> some false under allowBoxed, none under allowBoxed=false
  let decLoose := mkApp (mkConst ``Decidable) (.bvar 0)
  expect (lowerImpureType decLoose (some env) == .i1) "Decidable #0 lowers to .i1"
  expect (!exprCodomainIsProp (some env) decLoose) "Decidable #0 is NOT a Prop"
  expect (stage1DSigSlotClass env .x86_64 decLoose false true == some false) "Decidable #0 admitted as scalar"
  expect (stage1DSigSlotClass env .x86_64 decLoose false false).isNone "Decidable #0 rejected without allowBoxed"
  let selLoose := mkApp (mkConst ``Sel) (.bvar 0)
  expect (lowerImpureType selLoose (some env) == .i8) "Sel #0 lowers to .i8"
  expect (stage1DSigSlotClass env .x86_64 selLoose false true == some false) "Sel #0 admitted as scalar"
  expect (stage1DSigSlotClass env .x86_64 selLoose false false).isNone "Sel #0 rejected without allowBoxed"
  -- 7. Tuple under binders stays excluded by isStage1DBareScalarSlotExpr
  let prodLoose := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt64) (mkConst ``UInt64)
  expect (!isStage1DBareScalarSlotExpr env .x86_64 prodLoose) "Tuple excluded from bare scalar slot"
  -- 8. Part 2 singleCtorBoxedCtorM: positive & M5 negative mutants
  expect ((← singleCtorBoxedCtorM (mkConst ``InnerRecA)) == some ``InnerRecA.mk) "InnerRecA seeded"
  expect ((← singleCtorBoxedCtorM (mkConst ``ShiftedOuter)) == some ``ShiftedOuter.mk) "ShiftedOuter seeded"
  expect ((← singleCtorBoxedCtorM (mkConst ``ZeroUnit)) == none) "M5: ZeroUnit (lean_box(0)) rejected"
  expect ((← singleCtorBoxedCtorM (mkApp (mkConst ``Option [0]) (mkConst ``Nat))) == none) "M5: multi-ctor Option rejected"
  expect ((← singleCtorBoxedCtorM (mkApp (mkConst ``List [0]) (mkConst ``Nat))) == none) "M5: multi-ctor List rejected"
  expect ((← singleCtorBoxedCtorM (mkApp (mkConst ``Array [0]) (mkConst ``Nat))) == none) "M5: builtin Array rejected"
  -- 9. M6: shifted .oproj layout positions on ShiftedOuter
  let lay ← Lean.Compiler.LCNF.getCtorLayout ``ShiftedOuter.mk
  expect (layoutOprojFieldIndex? lay.fieldInfo 0 == some 1) "M6: ShiftedOuter oproj 0 -> field 1 (recA)"
  expect (layoutOprojFieldIndex? lay.fieldInfo 1 == some 3) "M6: ShiftedOuter oproj 1 -> field 3 (recB)"
  expect (ctorFieldTypeAt? env (mkConst ``ShiftedOuter) ``ShiftedOuter.mk 1 == some (mkConst ``InnerRecA))
    "M6: ShiftedOuter field 1 type == InnerRecA"
  expect (ctorFieldTypeAt? env (mkConst ``ShiftedOuter) ``ShiftedOuter.mk 3 == some (mkConst ``InnerRecB))
    "M6: ShiftedOuter field 3 type == InnerRecB"
  -- 10. M7: unsaturated .fap is never seeded by propagateSingleCtorCodeM
  let fvDst : FVarId := ⟨`_m7_unsat⟩
  let unsatCode : Code .impure :=
    .let { fvarId := fvDst, binderName := `u, type := ImpureType.object,
           value := .fap ``mkInnerA #[] rfl } (.return fvDst)
  let (_, okUnsat) ← propagateSingleCtorCodeM env {} {} {} unsatCode
  expect (okUnsat[fvDst]?.isNone) "M7: unsaturated .fap must NOT be seeded"
  -- Rule C unit check: collectFVarCtors propagates seeded param across unanimous jmp
  let pParam : FVarId := ⟨`p⟩
  let jpId : FVarId := ⟨`jp⟩
  let jpParam : FVarId := ⟨`q⟩
  let jpDecl : FunDecl .impure :=
    FunDecl.mk jpId `jp #[{ fvarId := jpParam, binderName := `q, type := ImpureType.object, borrow := false }]
      ImpureType.object (.return jpParam)
  let jpCode : Code .impure := .jp jpDecl (.jmp jpId #[.fvar pParam])
  let seedMap : Std.HashMap FVarId Name := ({} : Std.HashMap FVarId Name).insert pParam ``InnerRecA.mk
  expect ((collectFVarCtors jpCode seedMap)[jpParam]? == some ``InnerRecA.mk) "Rule C: seeded param reaches jp param"
  expect ((collectFVarCtors jpCode)[jpParam]?.isNone) "Rule C: unseeded param stays none"
  -- 11. End-to-end ingestion checks
  let .ok _ ← ingestWith ``polyArrSize | throwError "polyArrSize failed"
  let .ok _ ← ingestWith ``Sel.toKind | throwError "Sel.toKind failed"
  let .ok (dDec, _) ← ingestWith ``useDecExplicit | throwError "useDecExplicit failed"
  expect (dDec.params.map (·.ty) == [.unit, .i8, .taggedPtr]) "useDecExplicit Decidable param is runtime .i8"
  let .error _ ← ingestWith ``expDec | throwError "M8: @[export] expDec must stay rejected"
  let .ok _ ← ingestWith ``useJobsLike | throwError "useJobsLike failed"
  let .ok _ ← ingestWith ``useShiftedOuter | throwError "M6: useShiftedOuter failed"
  let .ok _ ← ingestWith ``mutateSingleCtor | throwError "mutateSingleCtor failed"
  let .ok _ ← ingestWith ``arrReadSingleCtor | throwError "arrReadSingleCtor failed"
  let .ok _ ← ingestWith ``fapRetSingleCtor true #[``mkInnerA] | throwError "fapRetSingleCtor failed"
  let .ok _ ← ingestWith ``joinPointSeeded | throwError "Rule C: joinPointSeeded failed"
  let .error _ ← ingestWith ``useFloatArrBad | throwError "M1: useFloatArrBad must stay rejected"
  IO.println "H3SigC12Tests: all Slice 34 checks and mutants passed"

end LeanNative.Tests.H3SigC12Tests
