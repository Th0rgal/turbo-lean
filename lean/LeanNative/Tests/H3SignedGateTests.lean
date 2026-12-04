import Lean.Compiler.LCNF.Main
import LeanNative.IR.RealLCNFBridge
import LeanNative.Proofs.H3.SignedGate
import LeanNative.IR.Bridge

/-!
# H3.2-INT-LOCAL (Slice 19) tests: the local signed-scalar gate

`declUsesSignedScalarLocally` reads the declaration's kernel type and value, its own LCNF signature
and code (`codeSignedLocal`), and its direct callees' signatures; it never reads a callee's body.
Kills the quorum mutants:
- M1: the gate is removed (`Int.ofNat` result is admitted).
- M2: the `cases` scan ignores the scrutinee type or result type (`cases` on `Int`).
- M3: join point / local function parameters are not scanned.
- M4: direct callee signatures are not checked (`g : Int → Nat`).
- M5: the kernel value check is removed (a signed type erased from LCNF code).
- M6: `let` binder types are not scanned (`Int32` let).
Positive: a caller of a callee with a clean signature whose body uses `Int` is admitted.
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

-- M2: `cases` on `Int`, or with an `Int` result type, is rejected.
#guard codeSignedLocal (pu := .impure) (.cases (.mk ``Int natTy (fv 0) #[.default (.return (fv 0))])) none?
#guard codeSignedLocal (pu := .impure) (.cases (.mk ``Nat intTy (fv 0) #[.default (.return (fv 0))])) none?
#guard !codeSignedLocal (pu := .impure) (.cases (.mk ``Nat natTy (fv 0) #[.default (.return (fv 0))])) none?
-- ... and a signed `let` inside an alternative is reached.
#guard codeSignedLocal (pu := .impure) (.cases (.mk ``Nat natTy (fv 0)
  #[.default (.let (mkLet 1 int32Ty (.lit (.nat 0))) (.return (fv 1)))])) none?

-- M3: a join point with an `Int` parameter or result type is rejected.
#guard codeSignedLocal (pu := .impure) (.jp (.mk (fv 5) `jp #[mkParam 6 intTy] natTy (.return (fv 6)))
  (.return (fv 0))) none?
#guard codeSignedLocal (pu := .impure) (.jp (.mk (fv 5) `jp #[mkParam 6 natTy] intTy (.return (fv 6)))
  (.return (fv 0))) none?
#guard !codeSignedLocal (pu := .impure) (.jp (.mk (fv 5) `jp #[mkParam 6 natTy] natTy (.return (fv 6)))
  (.return (fv 0))) none?
-- M3 (pure phase): a local function with an `Int` parameter is rejected.
private def pureIntParam : Param .pure :=
  { fvarId := fv 6, binderName := `p, type := intTy, borrow := false }
#guard codeSignedLocal (.fun (.mk (fv 5) `f #[pureIntParam] natTy (.return (fv 6))) (.return (fv 0))
  rfl) none?

-- M4 (scanner level): a direct callee flagged by the predicate is rejected, others are not.
#guard codeSignedLocal (.let (mkLet 1 natTy (.fap `g #[.fvar (fv 0)])) (.return (fv 1)))
  (· == `g)
#guard !codeSignedLocal (.let (mkLet 1 natTy (.fap `h #[.fvar (fv 0)])) (.return (fv 1)))
  (· == `g)
#guard codeCalleesLocal (.let (mkLet 1 natTy (.fap `g #[.fvar (fv 0)])) (.return (fv 1))) == [`g]

/-! ### Real declarations (M1, M4, M5, positive) -/

/-- M1: own result type is `Int`. -/
def intOfNat (n : Nat) : Int := Int.ofNat n

/-- Callee whose signature is signed. -/
def sigInner (x : Int) : Nat := x.toNat

/-- M4: a caller of `sigInner : Int → Nat`, otherwise unsigned. -/
def sigCaller (n : Nat) : Nat := sigInner (Int.ofNat n) + 1

/-- Callee with a clean signature whose body uses `Int`. -/
def cleanInner (n : Nat) : Nat := (Int.ofNat n * 2).toNat

/-- Positive: only `cleanInner`'s signature is read, so the caller is admitted. -/
def cleanCaller (n : Nat) : Nat := cleanInner n + 1

/-- M5: `Int` appears only in the kernel value (an erased `have` proof), not in LCNF code. -/
def kernelOnly (n : Nat) : Nat :=
  have _h : (n : Int) = (n : Int) := rfl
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
  expect (← gate ``intOfNat) "M1: Int result is signed"
  let some e ← ingestErr? ``intOfNat | throwError "H3SignedGateTests: M1: intOfNat was admitted"
  expect (e.contains "signed integer") "M1: intOfNat rejected by the signed gate"
  expect (← gate ``sigCaller) "M4: caller of an Int-signature callee is signed"
  expect (← gate ``kernelOnly) "M5: kernel-value Int is signed"
  expect (← gate ``cleanInner) "cleanInner's own body uses Int"
  expect (!(← gate ``cleanCaller)) "positive: clean-signature callee keeps the caller admitted"
  if let some e ← ingestErr? ``cleanCaller then
    expect (!e.contains "signed integer") s!"positive: cleanCaller not rejected as signed: {e}"

end LeanNative.Tests.H3SignedGateTests
