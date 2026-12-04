import Lean.Compiler.LCNF.Main
import LeanNative.IR.RealLCNFBridge
import LeanNative.Proofs.H3.SignedGate
import LeanNative.IR.Bridge

/-!
# H3.2-INT-LOCAL (Slice 19) tests: the local signed-scalar gate

`declUsesSignedScalarLocally` reads the declaration's kernel type and value, its own LCNF signature
and code (`codeSignedLocal`), and its direct callees' signatures; it never reads a callee's body.
Kills the quorum mutants:
- M1: the gate is removed (an `Int8` result is admitted).
- M2: the `cases` scan ignores the scrutinee type or result type (`cases` on `Int`, `Int32` result).
- M3: join point / local function parameters are not scanned.
- M4: direct callee signatures are not checked (`g : Int32 → Nat`).
- M5: the kernel value check is removed (a signed type erased from LCNF code).
- M6: `let` binder types are not scanned (`Int32` let).
Positive: a caller of a callee with a clean signature whose body uses `Int` is admitted.
H3.2-INT (Slice 20): the arbitrary-precision `Int` and its six admitted operations (`intLCNFTable`)
pass the gate; `cases`, constructors and projections on `Int`, every other `Int.*` callee and the
fixed-width signed types stay rejected.
-/

namespace LeanNative.Tests.H3SignedGateTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR

private def fv (n : Nat) : FVarId := { name := .num `_sg n }

private def mkParam (id : Nat) (ty : Expr) : Param .impure :=
  { fvarId := fv id, binderName := .num `p id, type := ty, borrow := false }

private def mkLet (id : Nat) (ty : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv id, binderName := .num `x id, type := ty, value := v }

private def intTy : Expr := .const ``Int []
private def int32Ty : Expr := .const ``Int32 []
private def natTy : Expr := .const ``Nat []
private def none? : Name → Bool := fun _ => false

/-! ### Position scans on hand-built code (M2, M3, M6) -/

-- M6: a `let` of type `Int32` is rejected; the same `let` at `Nat` is not.
#guard codeSignedLocal (.let (mkLet 1 int32Ty (.lit (.nat 0))) (.return (fv 1))) none?
#guard !codeSignedLocal (.let (mkLet 1 natTy (.lit (.nat 0))) (.return (fv 1))) none?

-- M2: `cases` on `Int` or `Int32`, or with an `Int32` result type, is rejected.
#guard codeSignedLocal (pu := .impure) (.cases (.mk ``Int natTy (fv 0) #[.default (.return (fv 0))])) none?
#guard codeSignedLocal (pu := .impure) (.cases (.mk ``Int32 natTy (fv 0) #[.default (.return (fv 0))])) none?
#guard codeSignedLocal (pu := .impure) (.cases (.mk ``Nat int32Ty (fv 0) #[.default (.return (fv 0))])) none?
-- H3.2-INT: an `Int`-valued `cases` on a `Nat` is admitted (the result is a tagged `Int`).
#guard !codeSignedLocal (pu := .impure) (.cases (.mk ``Nat intTy (fv 0) #[.default (.return (fv 0))])) none?
#guard !codeSignedLocal (pu := .impure) (.cases (.mk ``Nat natTy (fv 0) #[.default (.return (fv 0))])) none?
-- ... and a signed `let` inside an alternative is reached.
#guard codeSignedLocal (pu := .impure) (.cases (.mk ``Nat natTy (fv 0)
  #[.default (.let (mkLet 1 int32Ty (.lit (.nat 0))) (.return (fv 1)))])) none?

-- M3: a join point with an `Int32` parameter or result type is rejected; `Int` is admitted.
#guard codeSignedLocal (pu := .impure) (.jp (.mk (fv 5) `jp #[mkParam 6 int32Ty] natTy (.return (fv 6)))
  (.return (fv 0))) none?
#guard codeSignedLocal (pu := .impure) (.jp (.mk (fv 5) `jp #[mkParam 6 natTy] int32Ty (.return (fv 6)))
  (.return (fv 0))) none?
#guard !codeSignedLocal (pu := .impure) (.jp (.mk (fv 5) `jp #[mkParam 6 intTy] intTy (.return (fv 6)))
  (.return (fv 0))) none?
#guard !codeSignedLocal (pu := .impure) (.jp (.mk (fv 5) `jp #[mkParam 6 natTy] natTy (.return (fv 6)))
  (.return (fv 0))) none?
-- M3 (pure phase): a local function with an `Int32` parameter is rejected.
private def pureIntParam : Param .pure :=
  { fvarId := fv 6, binderName := `p, type := int32Ty, borrow := false }
#guard codeSignedLocal (.fun (.mk (fv 5) `f #[pureIntParam] natTy (.return (fv 6))) (.return (fv 0))
  rfl) none?

-- M4 (scanner level): a direct callee flagged by the predicate is rejected, others are not.
#guard codeSignedLocal (.let (mkLet 1 natTy (.fap `g #[.fvar (fv 0)])) (.return (fv 1)))
  (· == `g)
#guard !codeSignedLocal (.let (mkLet 1 natTy (.fap `h #[.fvar (fv 0)])) (.return (fv 1)))
  (· == `g)
#guard codeCalleesLocal (.let (mkLet 1 natTy (.fap `g #[.fvar (fv 0)])) (.return (fv 1))) == [`g]

-- H3.2-INT: an `Int` `let` binder is admitted; a projection out of an `Int` is rejected.
#guard !codeSignedLocal (.let (mkLet 1 intTy (.fap ``Int.add #[.fvar (fv 0), .fvar (fv 0)])) (.return (fv 1)))
  none?
private def pureProjInt : LetDecl .pure :=
  { fvarId := fv 1, binderName := `x, type := natTy, value := .proj ``Int 0 (fv 0) }
#guard codeSignedLocal (.let pureProjInt (.return (fv 1))) none?
-- ... and so is a constructor of `Int` (a heap `Int.ofNat` cell).
private def intOfNatCtor : CtorInfo :=
  { name := ``Int.ofNat, cidx := 0, size := 1, usize := 0, ssize := 0 }
#guard codeSignedLocal (.let (mkLet 1 intTy (.ctor intOfNatCtor #[.fvar (fv 0)])) (.return (fv 1))) none?
-- The admitted callee set is closed: `Int.neg`/`Int.mul`/`Int.natAbs` stay rejected.
#guard intCalleeRejected ``Int.neg && intCalleeRejected ``Int.mul && intCalleeRejected ``Int.natAbs
#guard !intCalleeRejected ``Int.ofNat && !intCalleeRejected ``Int.add && !intCalleeRejected ``Int.decLe
#guard !intCalleeRejected ``Int && !intCalleeRejected ``Nat.add
-- M7: the fixed-width signed types stay signed; plain `Int` does not.
#guard exprUsesSignedScalarType int32Ty && exprUsesSignedScalarType (.const ``Int8 []) &&
  exprUsesSignedScalarType (.const ``ISize []) && exprUsesSignedScalarType (.const ``Int64.add [])
#guard !exprUsesSignedScalarType intTy

/-! ### Real declarations (M1, M4, M5, positive) -/

/-- M1: own result type is `Int8`. -/
def int8OfNat (n : Nat) : Int8 := Int8.ofNat n

/-- H3.2-INT: an `Int` result through the admitted `Int.ofNat` passes the gate. -/
def intOfNat (n : Nat) : Int := Int.ofNat n

/-- Callee whose signature is signed. -/
def sigInner (x : Int32) : Nat := x.toNatClampNeg

/-- M4: a caller of `sigInner : Int32 → Nat`, otherwise unsigned. -/
def sigCaller (n : Nat) : Nat := sigInner (Int32.ofNat n) + 1

/-- Callee with a clean signature whose body uses `Int`. -/
def cleanInner (n : Nat) : Nat := (Int.ofNat n * 2).toNat

/-- Positive: only `cleanInner`'s signature is read, so the caller is admitted. -/
def cleanCaller (n : Nat) : Nat := cleanInner n + 1

/-- M5: `Int` appears only in the kernel value (an erased `have` proof), not in LCNF code. -/
def kernelOnly (n : Nat) : Nat :=
  have _h : (n.toInt32 : Int32) = (n.toInt32 : Int32) := rfl
  n + 1

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3SignedGateTests: {msg}"

private def gate (n : Name) : CoreM Bool := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  declUsesSignedScalarLocally d

private def ingestErr? (n : Name) : CoreM (Option String) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try
    discard <| ingestImpureDeclViaReal d #[n, n ++ `_redArg] .x86_64 true false
    return none
  catch e => return some (← e.toMessageData.toString)

#eval show CoreM Unit from do
  expect (← gate ``int8OfNat) "M1: Int8 result is signed"
  let some e ← ingestErr? ``int8OfNat | throwError "H3SignedGateTests: M1: int8OfNat was admitted"
  expect (e.contains "signed integer") "M1: int8OfNat rejected by the signed gate"
  expect (!(← gate ``intOfNat)) "H3.2-INT: Int.ofNat result passes the gate"
  if let some e ← ingestErr? ``intOfNat then
    expect (!e.contains "signed integer") s!"H3.2-INT: intOfNat not rejected as signed: {e}"
  expect (← gate ``sigCaller) "M4: caller of an Int-signature callee is signed"
  expect (← gate ``kernelOnly) "M5: kernel-value Int is signed"
  expect (← gate ``cleanInner) "cleanInner's own body calls Int.mul / Int.toNat"
  expect (!(← gate ``cleanCaller)) "positive: clean-signature callee keeps the caller admitted"
  if let some e ← ingestErr? ``cleanCaller then
    expect (!e.contains "signed integer") s!"positive: cleanCaller not rejected as signed: {e}"

end LeanNative.Tests.H3SignedGateTests
