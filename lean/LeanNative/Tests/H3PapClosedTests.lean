import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Backend.LLVM
import LeanNative.Proofs.H3.PapClosed

/-!
# H3.2-PAP-CLOSED (Slice 23) tests: `_closed_N` and closure-returning aux Stage 1D signatures

Kills quorum mutants M1–M9 (0 `unsafe def`):
- M1: `allowClosures = false` rejects closure return & closure param slots even when
  `lowerImpureType` yields `.objPtr` (kills omitting the pre-`.objPtr` closure gate).
- M2: `peelForallN` returns `none` when fewer than `n` binders exist (kills `getForallBody`
  fallback).
- M3: Real 0-param `_closed_N : UInt64 → UInt64` (impure return `obj`) is admitted and lowers via
  `ingestImpureDeclViaReal` when `allowClosures = true`, and stays rejected when `false`.
- M4: Param-bearing aux decl `(x : UInt64) → Nat → UInt64` returning a closure is admitted when
  `allowClosures = true` and rejected when `false`.
- M5: Real closure-parameter compiler-generated aux decl (`erasedCloParam._redArg`,
  `polyCloParam._redArg`) is rejected when `allowClosures = false`, admitted only with positive
  evidence + impure `object`/`tobject` when `true`, and rejected on non-object impure param type.
- M6: Scalar / `tagged` / `erased` / `void` impure return type with a closure mono type is rejected
  even when `allowClosures = true` (positive-evidence impure agreement).
- M7: Arity mismatch fails closed (`none`); slices & scalar tuples remain inadmissible (`none`);
  erased arrows (`α → Prop`, `α → Type`) remain `some false`.
- M8: `@[export]` declaration behavior is unchanged (`declQualifiesForStage1DHeapM = false`).
- M9: Non-interference vs Slice 22 on non-closure slots (`UInt64`, `Nat`, `String`, `lcAny`) and
  LLVM fail-closed on lowered closure `_closed_N`.
-/

namespace LeanNative.Tests.H3PapClosedTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.Proofs.H3.PapClosed

/-! ### Fixtures -/

def addOne (x : UInt64) : UInt64 := x + 1

def applyTwice (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f (f x)

/-- Generates compiler-synthesised `useClosedPap._closed_0 : UInt64 → UInt64` (0 params, impure
    return `obj`) whose body is a `.pap` of `addOne`. -/
def useClosedPap (x : UInt64) : UInt64 := applyTwice addOne x

/-- Generates `erasedCloParam._redArg` taking a closure parameter `(f : UInt64 → UInt64)` and
    returning `UInt64`. -/
def erasedCloParam (p : Prop) (_h : p) (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x

/-- Generates `polyCloParam._redArg` taking a polymorphic closure parameter `(f : lcAny → lcAny)`
    and `lcAny`. -/
def polyCloParam (α : Type) (f : α → α) (x : α) : α := f x

/-- Generates `curriedRet._redArg` taking `(k : UInt64)` and returning a closure `UInt64 → UInt64`
    wrapped inside an explicit `Option` / higher-order use or via a non-inlined structure. -/
structure CloCarrier where
  fn : UInt64 → UInt64

def makeCarrierAux (p : Prop) (_h : p) (k : UInt64) : CloCarrier :=
  { fn := fun x => x + k }

/-- Exported twin: `@[export]` declarations must never qualify for Stage 1D. -/
@[export lean_native_h3_pap_closed_exp]
def exportedClo (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3PapClosedTests: {msg}"

private def arrow (a b : Expr) : Expr := .forallE `x a b .default

private def lower (n : Name) (allowRcAdt : Bool) (allowClosures : Bool)
    (locals : Array Name := #[]) : CoreM (Except String LNIRDecl) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try
    pure (.ok (← ingestImpureDeclViaReal d locals .x86_64 allowRcAdt allowClosures))
  catch e => pure (.error (← e.toMessageData.toString))

/-! ## M1: `allowClosures = false` rejects closure return & closure param slots before `.objPtr` -/

#eval show CoreM Unit from do
  let env ← getEnv
  let u64 := mkConst ``UInt64
  let nat := mkConst ``Nat
  let u64Fn := arrow u64 u64
  let natFn := arrow nat u64
  let ioNat := mkApp (mkConst ``IO) nat
  let beqNat := mkApp (mkConst ``BEq [0]) nat
  for (label, e) in [("UInt64 → UInt64", u64Fn), ("Nat → UInt64", natFn),
      ("IO Nat", ioNat), ("BEq Nat", beqNat)] do
    expect (lowerImpureType e (some env) == .objPtr) s!"M1 setup: {label} lowers to .objPtr"
    expect (auxDeclSlotClass env .x86_64 false e ImpureType.object == none)
      s!"M1: {label} with obj must be rejected when allowClosures=false"
    expect (auxDeclSlotClass env .x86_64 false e ImpureType.tobject == none)
      s!"M1: {label} with tobj must be rejected when allowClosures=false"
    -- 0-param closure return rejected when allowClosures=false
    expect (auxDeclStage1DSigClass env .x86_64 false [] [] e ImpureType.object == none)
      s!"M1: 0-param return {label} must be rejected when allowClosures=false"
    -- closure param rejected when allowClosures=false
    expect (auxDeclStage1DSigClass env .x86_64 false [e] [ImpureType.object]
      (arrow e u64) ImpureType.uint64 == none)
      s!"M1: param {label} must be rejected when allowClosures=false"

/-! ## M2: `peelForallN` fails closed with `none` when fewer than `n` binders exist -/

#eval show CoreM Unit from do
  let env ← getEnv
  let u64 := mkConst ``UInt64
  let u64Fn := arrow u64 u64
  expect (peelForallN 0 u64 == some u64) "M2: peelForallN 0 preserves non-arrow"
  expect (peelForallN 0 u64Fn == some u64Fn) "M2: peelForallN 0 preserves arrow"
  expect (peelForallN 1 u64 == none) "M2: peelForallN 1 on UInt64 must be none"
  expect (peelForallN 2 u64Fn == none) "M2: peelForallN 2 on 1-arrow must be none"
  expect (peelForallN 1 (arrow u64 u64Fn) == some u64Fn) "M2: peelForallN 1 preserves trailing arrow"
  expect (auxDeclStage1DSigClass env .x86_64 true [u64] [ImpureType.uint64] u64 ImpureType.uint64 == none)
    "M2: auxDeclStage1DSigClass must fail closed when peelForallN returns none"
  expect (auxDeclStage1DSigClass env .x86_64 true [u64, u64] [ImpureType.uint64, ImpureType.uint64]
    u64Fn ImpureType.uint64 == none)
    "M2: auxDeclStage1DSigClass with 2 params on 1-arrow must return none"

/-! ## M3: Real 0-param `_closed_N : UInt64 → UInt64` admitted & lowers with `allowClosures = true` -/

#eval show CoreM Unit from do
  let env ← getEnv
  let closedName := ``useClosedPap ++ `_closed_0
  expect ((env.find? closedName).isNone) s!"M3 setup: {closedName} is compiler-synthesised"
  let some d ← getLocalImpureDecl? closedName | throwError "M3 setup: missing {closedName}"
  expect (d.params.isEmpty) "M3 setup: _closed_0 has 0 params"
  expect (isImpureClosureObjType d.type) s!"M3 setup: _closed_0 impure ret is obj/tobj, got {d.type}"
  expect ((← auxDeclStage1DSigClassM closedName .x86_64 false (some d)) == none)
    "M3: _closed_0 rejected when allowClosures=false"
  expect ((← auxDeclStage1DSigClassM closedName .x86_64 true (some d)) == some true)
    "M3: _closed_0 admitted as heap closure when allowClosures=true"
  expect (!(← declQualifiesForStage1DHeapM d .x86_64 false true))
    "M3: declQualifiesForStage1DHeapM false without allowClosures"
  expect (← declQualifiesForStage1DHeapM d .x86_64 true true)
    "M3: declQualifiesForStage1DHeapM true with allowClosures"
  match ← lower closedName true false #[``addOne, closedName] with
  | .ok _ => throwError "M3: _closed_0 must stay rejected when allowClosures=false"
  | .error _ => pure ()
  let r ← match ← lower closedName true true #[``addOne, closedName] with
    | .ok r => pure r
    | .error m => throwError "M3: _closed_0 must lower when allowClosures=true: {m}"
  expect (r.retTy == .objPtr || r.retTy == .taggedPtr)
    s!"M3: lowered _closed_0 returns boxed closure ptr, got {reprStr r.retTy}"
  -- M9 LLVM check: backend stays fail-closed on closure decl
  expect (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] r).isSome
    "M9: LLVM stays fail-closed on lowered closure _closed_0"

/-! ## M4: Param-bearing decl `(x : UInt64) → Nat → UInt64` returning a closure -/

#eval show CoreM Unit from do
  let env ← getEnv
  let u64 := mkConst ``UInt64
  let nat := mkConst ``Nat
  let retClo := arrow nat u64
  let fullTy := arrow u64 retClo
  expect (auxDeclStage1DSigClass env .x86_64 true [u64] [ImpureType.uint64] fullTy ImpureType.object == some true)
    "M4: param-bearing closure return admitted when allowClosures=true with obj return"
  expect (auxDeclStage1DSigClass env .x86_64 true [u64] [ImpureType.uint64] fullTy ImpureType.tobject == some true)
    "M4: param-bearing closure return admitted when allowClosures=true with tobj return"
  expect (auxDeclStage1DSigClass env .x86_64 false [u64] [ImpureType.uint64] fullTy ImpureType.object == none)
    "M4: param-bearing closure return rejected when allowClosures=false"
  -- Also verify real compiler-generated `makeCarrierAux._redArg` (returns boxed 1-field CloCarrier,
  -- which Lean unboxes to closure `obj`)
  let redName := ``makeCarrierAux ++ `_redArg
  let some d ← getLocalImpureDecl? redName | throwError "M4 setup: missing {redName}"
  expect ((← auxDeclStage1DSigClassM redName .x86_64 false (some d)) == none)
    "M4: makeCarrierAux._redArg rejected when allowClosures=false"
  expect ((← auxDeclStage1DSigClassM redName .x86_64 true (some d)) == some true)
    "M4: makeCarrierAux._redArg admitted when allowClosures=true"

/-! ## M5: Real closure-parameter aux decl (`erasedCloParam._redArg`, `polyCloParam._redArg`) -/

#eval show CoreM Unit from do
  let env ← getEnv
  for redName in [``erasedCloParam ++ `_redArg, ``polyCloParam ++ `_redArg] do
    expect ((env.find? redName).isNone) s!"M5 setup: {redName} is compiler-synthesised"
    let some d ← getLocalImpureDecl? redName | throwError "M5 setup: missing {redName}"
    expect ((← auxDeclStage1DSigClassM redName .x86_64 false (some d)) == none)
      s!"M5: {redName} must be rejected when allowClosures=false"
    expect (!(← declQualifiesForStage1DHeapM d .x86_64 false true))
      s!"M5: {redName} must not qualify for Stage 1D when allowClosures=false"
    expect ((← auxDeclStage1DSigClassM redName .x86_64 true (some d)) == some true)
      s!"M5: {redName} admitted when allowClosures=true"
    expect (← declQualifiesForStage1DHeapM d .x86_64 true true)
      s!"M5: {redName} qualifies for Stage 1D when allowClosures=true"
  -- Positive-evidence check: closure param with scalar/tagged impure param type MUST be rejected
  let u64 := mkConst ``UInt64
  let u64Fn := arrow u64 u64
  for (label, badImp) in [("UInt64", ImpureType.uint64), ("tagged", ImpureType.tagged),
      ("erased", ImpureType.erased), ("void", ImpureType.void)] do
    expect (auxDeclStage1DSigClass env .x86_64 true [u64Fn, u64] [badImp, ImpureType.uint64]
      (arrow u64Fn (arrow u64 u64)) ImpureType.uint64 == none)
      s!"M5: closure param with impure {label} must be rejected"

/-! ## M6: Scalar / non-`object` impure return with closure mono type is rejected -/

#eval show CoreM Unit from do
  let env ← getEnv
  let u64 := mkConst ``UInt64
  let u64Fn := arrow u64 u64
  let ioNat := mkApp (mkConst ``IO) (mkConst ``Nat)
  for (label, badImp) in [("UInt64", ImpureType.uint64), ("UInt8", ImpureType.uint8),
      ("USize", ImpureType.usize), ("tagged", ImpureType.tagged),
      ("erased", ImpureType.erased), ("void", ImpureType.void)] do
    expect (!isImpureClosureObjType badImp) s!"M6: {label} is not impure closure obj"
    expect (auxDeclSlotClass env .x86_64 true u64Fn badImp == none)
      s!"M6: arrow mono with impure {label} must be rejected"
    expect (auxDeclStage1DSigClass env .x86_64 true [] [] u64Fn badImp == none)
      s!"M6: 0-param arrow return with impure {label} must be rejected"
    expect (auxDeclStage1DSigClass env .x86_64 true [] [] ioNat badImp == none)
      s!"M6: 0-param IO return with impure {label} must be rejected"

/-! ## M7: Arity mismatch, slices, tuples, erased arrows -/

#eval show CoreM Unit from do
  let env ← getEnv
  let u64 := mkConst ``UInt64
  let pair := mkApp2 (mkConst ``Prod [0, 0]) u64 u64
  let ba := mkConst ``ByteArray
  expect (auxDeclStage1DSigClass env .x86_64 true [u64] [] (arrow u64 u64) ImpureType.uint64 == none)
    "M7: arity mismatch (1 vs 0) must return none"
  expect (auxDeclStage1DSigClass env .x86_64 true [] [ImpureType.uint64] u64 ImpureType.uint64 == none)
    "M7: arity mismatch (0 vs 1) must return none"
  -- H3.2-BA-SIG (Slice 27) / Slice 32: hosted `ByteArray` parameter is `some false`, hosted return
  -- is `some true`; a non-object impure type or an embedded target stays inadmissible.
  expect (auxDeclSlotClass env .x86_64 true ba ImpureType.object == some false)
    "M7: hosted ByteArray parameter is boxed heap-free"
  expect (auxDeclSlotClass env .x86_64 true ba ImpureType.object (isRet := true) == some true)
    "M7: hosted ByteArray return is boxed heap"
  expect (auxDeclSlotClass env .thumbv6m true ba ImpureType.object (isRet := true) == none)
    "M7: embedded ByteArray return stays inadmissible"
  expect (auxDeclSlotClass env .x86_64 true ba ImpureType.uint8 == none)
    "M7: ByteArray with a non-object impure type stays inadmissible"
  expect (auxDeclSlotClass env .thumbv6m true ba ImpureType.object == none)
    "M7: embedded ByteArray stays inadmissible"
  expect (auxDeclSlotClass env .x86_64 true pair ImpureType.object == none)
    "M7: scalar tuple stays inadmissible"
  for (label, e) in [("UInt64 → Prop", arrow u64 (mkSort .zero)),
      ("UInt64 → Type", arrow u64 (mkSort (.succ .zero))),
      ("lcErased", mkConst ``lcErased), ("Unit", mkConst ``Unit)] do
    expect (auxDeclSlotClass env .x86_64 false e ImpureType.erased == some false)
      s!"M7: erased {label} stays some false when allowClosures=false"
    expect (auxDeclSlotClass env .x86_64 true e ImpureType.erased == some false)
      s!"M7: erased {label} stays some false when allowClosures=true"

/-! ## M8: `@[export]` declaration behavior is unchanged -/

#eval show CoreM Unit from do
  let some d ← getLocalImpureDecl? ``exportedClo | throwError "M8 setup: missing exportedClo"
  expect (!(← declQualifiesForStage1DHeapM d .x86_64 false true))
    "M8: exported decl never Stage 1D (closures=false)"
  expect (!(← declQualifiesForStage1DHeapM d .x86_64 true true))
    "M8: exported decl never Stage 1D (closures=true)"
  match ← lower ``exportedClo true true #[``exportedClo] with
  | .ok _ => throwError "M8: exportedClo must stay rejected"
  | .error _ => pure ()

/-! ## M9: Exact Slice 22 agreement on non-closure slots -/

#eval show CoreM Unit from do
  let env ← getEnv
  let nonClosures : List (String × Expr × Expr) := [
    ("UInt64", mkConst ``UInt64, ImpureType.uint64),
    ("Nat", mkConst ``Nat, ImpureType.tobject),
    ("Int", mkConst ``Int, ImpureType.tobject),
    ("String", mkConst ``String, ImpureType.object),
    ("Array Nat", mkApp (mkConst ``Array) (mkConst ``Nat), ImpureType.object),
    ("lcAny", mkConst ``lcAny, ImpureType.tobject),
    ("Int64", mkConst ``Int64, ImpureType.uint64)
  ]
  for c in [false, true] do
    for (label, mTy, iTy) in nonClosures do
      expect (auxDeclSlotClass env .x86_64 c mTy iTy == auxDeclSlotClassS22 env .x86_64 c mTy)
        s!"M9: non-closure {label} (allowClosures={c}) must match Slice 22 exactly"
    -- H3.2-BA-SIG (Slice 27) / Slice 32: embedded `ByteArray` (param or return) stays identical to Slice 22.
    let ba := mkConst ``ByteArray
    expect (auxDeclSlotClass env .thumbv6m c ba ImpureType.object (isRet := true) ==
        auxDeclSlotClassS22 env .thumbv6m c ba) s!"M9: embedded ByteArray return (allowClosures={c}) matches Slice 22"
    expect (auxDeclSlotClass env .thumbv6m c ba ImpureType.object ==
        auxDeclSlotClassS22 env .thumbv6m c ba) s!"M9: embedded ByteArray (allowClosures={c}) matches Slice 22"

end LeanNative.Tests.H3PapClosedTests
