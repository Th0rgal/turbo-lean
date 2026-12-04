import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge

/-!
# H3.2-M1 (Slice 11) bridge tests: erased `→ Sort` motive parameters

An explicit parameter whose type is a type former (`α → Sort u`) has no runtime value. The three
signature walks (`stage1DSignatureClass`, `checkEnvConstSignatureM`, `collectEnvExplicitParamTypes`)
erase it, and the last maps it to `.unit` so it stays aligned with the LCNF parameters. Each quorum
mutant M1–M6 is killed below by a check on a declaration compiled in this file (M6 is in
`scripts/h3_con_leche_lowering.py --self-test`).
-/

namespace LeanNative.Tests.H3ErasedMotiveTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR

universe u

/-- A scalar declaration with an explicit motive parameter. -/
def motScalar (_motive : Nat → Sort u) (x : UInt64) : UInt64 := x + 1
/-- The motive sits after a runtime parameter, so a dropped position shifts `y` onto `motive`. -/
def motMid (x : UInt64) (_motive : List Nat → Sort u) (y : UInt64) : UInt64 := x + y
/-- A heap (Stage 1D) parameter after the motive. -/
def motHeap (_motive : Nat → Sort u) (xs : List UInt64) : Bool :=
  match xs with
  | [] => true
  | _ :: _ => false
/-- M2: a real closure parameter (codomain `UInt64`, not a sort). -/
def cloParam (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x
/-- M3: a predicate parameter (`Nat → Prop`). -/
def propParam (_p : Nat → Prop) (x : UInt64) : UInt64 := x
/-- M4: unresolved external calls. `hidden` is not passed as a local callee, so a call to it is
    external; `List.reverse` takes an object. -/
@[noinline] def hidden (x : UInt64) : UInt64 := x * 3
def extCall (x : UInt64) : UInt64 := hidden x
def extObjCall (xs : List UInt64) : List UInt64 := xs.reverse

/-- Lower `n` (no library closure, Stage 1D on), its `_redArg` being a local callee; the error
    message if rejected. -/
private def lower (n : Name) (allowClosures : Bool := false) : CoreM (Except String LNIRDecl) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try
    let r ← ingestImpureDeclViaReal d #[n, n ++ `_redArg] .x86_64 true allowClosures
    pure (.ok r)
  catch e => pure (.error (← e.toMessageData.toString))

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3ErasedMotiveTests: {msg}"

/-! ## The predicate erases exactly `→ Sort` domains (M2, M3) -/

#guard isErasedMotiveDomain (.forallE `n (.const ``Nat []) (.sort (.param `u)) .default)
#guard isErasedMotiveDomain (.forallE `n (.const ``Nat []) (.sort .zero) .default)
#guard !isErasedMotiveDomain (.forallE `n (.const ``Nat []) (.const ``Nat []) .default)
#guard !isErasedMotiveDomain (.const ``Nat [])

/-! ## M1: the erased position is kept as `.unit` -/

#eval show CoreM Unit from do
  let env ← getEnv
  let tys := collectEnvExplicitParamTypes env ``motMid
  expect (tys == [.i64, .unit, .i64]) s!"motMid env params keep the motive slot: {tys.map reprStr}"
  let some d ← getLocalImpureDecl? ``motMid | throwError "no motMid"
  expect (d.params.size == tys.length) "motMid env params align with the LCNF params"
  expect (collectEnvExplicitParamTypes env ``motScalar == [.unit, .i64]) "motScalar keeps the motive slot"

#eval show CoreM Unit from do
  let .ok d ← lower ``motMid | throwError "motMid rejected"
  expect (d.params.map (·.ty) == [.i64, .unit, .i64]) s!"motMid lowers x, motive, y: {d.params.map (·.ty |> reprStr)}"
  expect (d.retTy == .i64) "motMid returns i64"
  let d ← match ← lower ``motScalar with
    | .ok d => pure d
    | .error m => throwError "motScalar rejected: {m}"
  expect (d.params.map (·.ty) == [.unit, .i64]) "motScalar lowers motive as unit"

/-! ## M2: a real closure parameter is not erased -/

#eval show CoreM Unit from do
  let env ← getEnv
  expect (collectEnvExplicitParamTypes env ``cloParam == [.objPtr, .i64]) "closure param stays objPtr"
  let .error msg ← lower ``cloParam | throwError "cloParam must stay rejected without closures"
  expect ((msg.splitOn "(function/closure type)").length == 2) s!"cloParam rejected as a closure: {msg}"
  expect (stage1DSignatureClass env .x86_64 (← getConstInfo ``cloParam).type == none)
    "a closure param is not an admissible Stage 1D slot"

/-! ## M3: a `→ Prop` parameter is erased -/

#eval show CoreM Unit from do
  let env ← getEnv
  expect (collectEnvExplicitParamTypes env ``propParam == [.unit, .i64]) "Prop-valued param is unit"
  let .ok d ← lower ``propParam | throwError "propParam rejected"
  expect (d.retTy == .i64) "propParam returns i64"

/-! ## M4: an unresolved external object call stays fail-closed -/

#eval show CoreM Unit from do
  let .error msg ← lower ``extCall | throwError "extCall must stay rejected"
  expect ((msg.splitOn "external or non-scalar call").length == 2) s!"extCall rejected as external: {msg}"
  let .error msg ← lower ``extObjCall | throwError "extObjCall must stay rejected"
  expect ((msg.splitOn "non-scalar").length == 2) s!"extObjCall rejected as non-scalar: {msg}"

/-! ## M5: the Stage 1D classification and the signature check agree -/

#eval show CoreM Unit from do
  let env ← getEnv
  expect (stage1DSignatureClass env .x86_64 (← getConstInfo ``motHeap).type == some true)
    "motHeap qualifies for Stage 1D despite its motive"
  expect (declQualifiesForStage1DHeap env ``motHeap .x86_64) "motHeap is Stage 1D"
  checkEnvConstSignatureM env ``motHeap .x86_64 false
  let d ← match ← lower ``motHeap with
    | .ok d => pure d
    | .error m => throwError "motHeap rejected: {m}"
  expect (d.params.map (·.ty) == [.unit, .taggedPtr]) s!"motHeap params: {d.params.map (reprStr ·.ty)}"

/-! ## The rejection message names one cause -/

#eval show CoreM Unit from do
  let natTy := Expr.const ``Nat []
  try
    validateSupportedTypeM "parameter `n`" natTy .taggedPtr .x86_64
    throwError "Nat must be rejected without allowNat"
  catch e =>
    let msg ← e.toMessageData.toString
    expect (msg.endsWith "(runtime Nat)") s!"Nat message: {msg}"

end LeanNative.Tests.H3ErasedMotiveTests
