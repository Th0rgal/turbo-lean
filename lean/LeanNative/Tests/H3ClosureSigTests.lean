import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Backend.LLVM

/-!
# H3.2-S1D-CLOSURE-SIG (Slice 22) tests: positive-evidence closure-typed Stage 1D signatures

With both `allowBoxed` and `allowClosures`, `stage1DSigSlotClass` admits a signature slot that is
positively a closure (`isKnownClosureSigSlotExpr`), including under binders (`α → β`, `BEq α`,
`m α`). Missing evidence (fuel exhaustion, opaque or indexed types) never admits. Each quorum mutant
M1–M12 is killed below by a check on a declaration or expression of this file (0 `unsafe def`).
-/

namespace LeanNative.Tests.H3ClosureSigTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR

/-! ### Fixtures -/

/-- A closure parameter and return under the bare `Type` binder `α`. -/
def cloPass (α : Type) (f : α → α) (_n : UInt64) : α → α := f

set_option warn.classDefReducibility false in
/-- A `BEq α` dictionary passed explicitly (Lean unboxes the one-field class to its closure). -/
def beqPass (α : Type) (inst : BEq α) : BEq α := inst

/-- A monadic value `m α` with `m` a bound type former. -/
def monPass (m : Type → Type) (α : Type) (x : m α) : m α := x

/-- The exported twin of `cloPass`. -/
@[export lean_native_h3_closure_sig_exp]
def cloExp (α : Type) (f : α → α) : α → α := f

/-- A closure slot next to a `ByteArray` slice: the slice keeps the declaration inadmissible. -/
def cloBytes (α : Type) (_f : α → α) (b : ByteArray) : UInt64 := b.size.toUInt64

/-- W9: a 9-deep wrapper chain whose bottom is the closure `UInt64 → UInt64`; W9u: around `UInt64`. -/
def W0 := UInt64 → UInt64
def W1 := W0
def W2 := W1
def W3 := W2
def W4 := W3
def W5 := W4
def W6 := W5
def W7 := W6
def W8 := W7
def W9 := W8
def W1u := UInt64
def W2u := W1u
def W3u := W2u
def W4u := W3u
def W5u := W4u
def W6u := W5u
def W7u := W6u
def W8u := W7u
def W9u := W8u

/-- P9: the same chain with a loose binder (`P0 α := α → UInt64`). -/
def P0 (α : Type) := α → UInt64
def P1 (α : Type) := P0 α
def P2 (α : Type) := P1 α
def P3 (α : Type) := P2 α
def P4 (α : Type) := P3 α
def P5 (α : Type) := P4 α
def P6 (α : Type) := P5 α
def P7 (α : Type) := P6 α
def P8 (α : Type) := P7 α
def P9 (α : Type) := P8 α

/-- Idx: a single-constructor indexed inductive with one closure field. -/
inductive Idx : Nat → Type where
  | mk (f : Nat → Nat) : Idx 0

/-- Z0: a structure with no field. -/
structure Z0 : Type where

/-- An opaque type: no evidence. -/
opaque OpaqueTy : Type

/-- A known-closure wrapper under a binder (one field, a function type). -/
structure WrapFn (α : Type) where
  run : α → α

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3ClosureSigTests: {msg}"

private def sigClass (n : Name) (allowClosures allowBoxed : Bool) : CoreM (Option Bool) := do
  pure (stage1DSignatureClass (← getEnv) .x86_64 (← getConstInfo n).type allowClosures allowBoxed)

private def lower (n : Name) (allowRcAdt : Bool) (allowClosures := false) :
    CoreM (Except String LNIRDecl) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try
    pure (.ok (← ingestImpureDeclViaReal d #[n, n ++ `_redArg] .x86_64 allowRcAdt allowClosures))
  catch e => pure (.error (← e.toMessageData.toString))

private def slot (e : Expr) (c b : Bool) : CoreM (Option Bool) := do
  pure (stage1DSigSlotClass (← getEnv) .x86_64 e c b)

private def arrow (a b : Expr) : Expr := .forallE `x a b .default

/-! ## M7: loose-bvar closures qualify with both flags -/

#eval show CoreM Unit from do
  let env ← getEnv
  let cloL := arrow (.bvar 0) (.bvar 1)
  let beqL := mkApp (mkConst ``BEq [0]) (.bvar 0)
  let monL := mkApp (.bvar 1) (.bvar 0)
  let wrapL := mkApp (mkConst ``WrapFn) (.bvar 0)
  for (label, e) in [("α → α", cloL), ("BEq α", beqL), ("m α", monL), ("WrapFn α", wrapL)] do
    expect (isKnownClosureSigSlotExpr env e) s!"M7: {label} is a known closure"
    expect ((← slot e true true) == some true) s!"M7: {label} is a heap slot with both flags"
  expect (isKnownClosureSigSlotExpr env (mkApp (mkConst ``IO) (mkConst ``Nat))) "IO Nat is a known closure"
  for n in [``cloPass, ``beqPass, ``monPass] do
    expect ((← sigClass n true true) == some true) s!"M7: {n} qualifies with both flags"
    let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
    expect (← declQualifiesForStage1DHeapM d .x86_64 true true) s!"M7: {n} is Stage 1D with both flags"
  let r ← match ← lower ``cloPass true true with
    | .ok r => pure r
    | .error m => throwError "M7: cloPass rejected with both flags: {m}"
  expect (r.retTy == .objPtr || r.retTy == .taggedPtr) s!"cloPass returns a boxed closure: {reprStr r.retTy}"
  let some d ← getLocalImpureDecl? ``cloPass | throwError "no impure cloPass"
  let impTys := d.params.toList.map fun p => RealLCNFBridge.lowerGroundImpureType p.type
  expect (r.params.map (·.ty) == impTys) s!"cloPass params: {r.params.map (reprStr ·.ty)}"

/-! ## M1: `allowClosures = false` rejects closure slots -/

#eval show CoreM Unit from do
  let cloL := arrow (.bvar 0) (.bvar 1)
  let beqL := mkApp (mkConst ``BEq [0]) (.bvar 0)
  let monL := mkApp (.bvar 1) (.bvar 0)
  for e in [cloL, beqL, monL] do
    expect ((← slot e false true) == none) s!"M1: {e} rejected without allowClosures"
  for n in [``cloPass, ``beqPass, ``monPass] do
    expect ((← sigClass n false true) == none) s!"M1: {n} rejected without allowClosures"
  let .error _ ← lower ``cloPass true false | throwError "M1: cloPass must stay rejected without closures"

/-! ## M2: `allowBoxed = false` rejects -/

#eval show CoreM Unit from do
  let cloL := arrow (.bvar 0) (.bvar 1)
  let beqL := mkApp (mkConst ``BEq [0]) (.bvar 0)
  for e in [cloL, beqL] do
    expect ((← slot e true false) == none) s!"M2: {e} rejected without allowBoxed"
  for n in [``cloPass, ``beqPass, ``monPass] do
    expect ((← sigClass n true false) == none) s!"M2: {n} rejected without allowBoxed"
    expect (!declQualifiesForStage1DHeap (← getEnv) n .x86_64 true) s!"M2: {n} not Stage 1D without allowBoxed"

/-! ## M3: an exported declaration never gets closure slots -/

#eval show CoreM Unit from do
  let env ← getEnv
  expect ((← sigClass ``cloExp true true) == some true) "cloExp's signature alone would qualify"
  let some d ← getLocalImpureDecl? ``cloExp | throwError "no impure cloExp"
  expect (!(← declQualifiesForStage1DHeapM d .x86_64 true true)) "M3: an exported decl is never Stage 1D"
  match ← lower ``cloExp true true with
  | .ok _ => throwError "M3: cloExp must stay rejected: it is exported"
  | .error _ => pure ()
  let r ← try
      checkEnvConstSignatureM env ``cloExp .x86_64 true true true true
      pure false
    catch _ => pure true
  expect r "M3: checkEnvConstSignatureM refuses closure slots on an exported declaration"

/-! ## M4: signed integers are never closures -/

#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``Int8, ``Int16, ``Int32, ``Int64, ``ISize] do
    expect (!isKnownClosureSigSlotExpr env (mkConst n)) s!"M4: {n} is not a closure"
    expect ((← slot (mkConst n) true true) == none) s!"M4: {n} stays inadmissible"

/-! ## M5: slices and scalar tuples keep their class -/

#eval show CoreM Unit from do
  let env ← getEnv
  let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt64) (mkConst ``UInt64)
  for (label, e) in [("ByteArray", mkConst ``ByteArray), ("FloatArray", mkConst ``FloatArray),
      ("UInt64 × UInt64", pair)] do
    expect (!isKnownClosureSigSlotExpr env e) s!"M5: {label} is not a closure"
    expect ((← slot e true true) == (← slot e false true)) s!"M5: {label} class unchanged by closures"
  expect ((← slot pair true true) == some false) "M5: a scalar pair stays heap-free"
  -- H3.2-BA-SIG (Slice 27) / Slice 32: hosted `ByteArray` parameter is `some false`, hosted return
  -- is `some true`; freestanding embedded targets stay inadmissible.
  expect ((← slot (mkConst ``ByteArray) true true) == some false) "M5: hosted ByteArray parameter"
  expect (stage1DSigSlotClass env .x86_64 (mkConst ``ByteArray) true true (isRet := true) == some true)
    "M5: hosted ByteArray return is boxed heap"
  expect (stage1DSigSlotClass env .thumbv6m (mkConst ``ByteArray) true true (isRet := true) == none)
    "M5: embedded ByteArray return stays inadmissible"
  expect (stage1DSigSlotClass env .thumbv6m (mkConst ``ByteArray) true true == none)
    "M5: an embedded ByteArray stays inadmissible"
  expect ((← sigClass ``cloBytes true true) == some true) "M5: cloBytes is heap through its closure"
  expect (stage1DSignatureClass env .thumbv6m (← getConstInfo ``cloBytes).type true true == none)
    "M5: cloBytes stays inadmissible on an embedded target"

/-! ## M6: erased types (Prop, Sort, Unit, lcErased, type formers) are never closures -/

#eval show CoreM Unit from do
  let env ← getEnv
  for (label, e) in [("Prop", mkSort .zero), ("Type", mkSort (.succ .zero)),
      ("Unit", mkConst ``Unit), ("PUnit", mkConst ``PUnit [1]), ("lcErased", mkConst ``lcErased),
      ("α → Prop", arrow (.bvar 0) (mkSort .zero)), ("α → Type", arrow (.bvar 0) (mkSort (.succ .zero))),
      ("∀ x, x = x", arrow (.bvar 0) (mkApp3 (mkConst ``Eq [1]) (.bvar 1) (.bvar 0) (.bvar 0))),
      ("True", mkConst ``True)] do
    expect (!isKnownClosureSigSlotExpr env e) s!"M6: {label} is not a closure"
    expect ((← slot e true true) == (← slot e false true)) s!"M6: {label} class unchanged by closures"

/-! ## M8: the LLVM backend stays fail-closed on the admitted closure declaration -/

#eval show CoreM Unit from do
  let .ok r ← lower ``cloPass true true | throwError "cloPass rejected"
  expect (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] r).isSome
    "M8: LLVM rejects the Stage 1D closure-signature declaration"

/-! ## M9 / M10: fuel exhaustion never admits -/

#eval show CoreM Unit from do
  let env ← getEnv
  let w9 := mkConst ``W9
  expect (closureSigClassAux env 8 w9 == .unknown) "M9: W9 exhausts fuel 8"
  expect (closureSigClassAux env 11 w9 == .knownClosure) "W9 is a closure with enough fuel"
  expect (!isKnownClosureSigSlotExpr env w9) "M9: W9 is not admitted"
  expect ((← slot w9 true true) == (← slot w9 false true)) "M9: W9 class unchanged by closures"
  expect (!isKnownClosureSigSlotExpr env (mkConst ``W9u)) "M9: W9u (around UInt64) is not admitted"
  let p9 := mkApp (mkConst ``P9) (.bvar 0)
  expect (closureSigClassAux env 8 p9 == .unknown) "M10: P9 #0 exhausts fuel 8"
  expect (closureSigClassAux env 11 p9 == .knownClosure) "P9 #0 is a closure with enough fuel"
  expect (!isKnownClosureSigSlotExpr env p9) "M10: P9 #0 is not admitted"
  expect ((← slot p9 true true) == none) "M10: P9 #0 stays inadmissible"
  expect (closureSigClassAux env 0 (arrow (.bvar 0) (.bvar 1)) == .unknown) "fuel 0 is unknown"

/-! ## M11 / M12: indexed and zero-field inductives, opaque types -/

#eval show CoreM Unit from do
  let env ← getEnv
  let idx := mkApp (mkConst ``Idx) (mkNatLit 0)
  expect (closureSigClassAux env 8 idx == .notClosure) "M11: Idx 0 is not a known closure"
  expect (!isKnownClosureSigSlotExpr env idx) "M11: Idx 0 is not admitted"
  expect ((← slot idx true true) == (← slot idx false true)) "M11: Idx 0 class unchanged by closures"
  let z0 := mkConst ``Z0
  expect (closureSigClassAux env 8 z0 == .notClosure) "M12: Z0 is not a known closure"
  expect (!isKnownClosureSigSlotExpr env z0) "M12: Z0 is not admitted"
  expect ((← slot z0 true true) == (← slot z0 false true)) "M12: Z0 class unchanged by closures"
  expect (closureSigClassAux env 8 (mkConst ``OpaqueTy) == .unknown) "an opaque type is unknown"
  expect (!isKnownClosureSigSlotExpr env (mkConst ``OpaqueTy)) "an opaque type is not admitted"

end LeanNative.Tests.H3ClosureSigTests
