import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Backend.LLVM

/-!
# H3.2-C2 (Slice 12) bridge tests: `match_N.splitter` signatures

A `match` splitter has the kernel type
`(motive : α → Sort u) → (x : α) → ((n : β) → motive (C n)) → … → motive x`. Its motive is erased
(`isErasedMotiveDomain`, Slice 11); each alternative `h_i` is a closure whose codomain is a motive
application (a loose bound variable), and its return is a motive application too. With
`allowClosures`, `stage1DSignatureClass` admits the alternatives as heap closure slots
(`isMotiveAltDomain`) and the motive-typed return (`isMotiveApp`); without it, nothing changes.
Each quorum mutant M1–M6 is killed below by a check on a declaration compiled in this file.
-/

namespace LeanNative.Tests.H3SplitterTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR

inductive E where
  | a (n : UInt64)
  | b (x y : E)

/-- Its `match_1.splitter` has three closure alternatives and a heap discriminant. -/
def sel (e : E) : UInt64 :=
  match e with
  | .a n => n
  | .b (.a n) _ => n + 1
  | _ => 2

inductive Mode where
  | fast | slow | off

/-- Its splitter's discriminant is a scalar enum: only the closure alternatives make it heap. -/
def pick (m : Mode) (x : UInt64) : UInt64 :=
  match m with
  | .fast => x
  | .slow => x + 1
  | .off => 0

/-- Polymorphic in a bare `Type` binder (not a motive): its `α`-typed return stays inadmissible. -/
def polyRet (α : Type) (f : Nat → α) (n : Nat) : α := f n

/-- A plain closure whose codomain is not a motive application. -/
def cloParam (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x

private def splitterName : CoreM Name := do
  let info ← (Lean.Meta.Match.getEquationsFor ``sel.match_1).run'
  pure info.splitterName

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3SplitterTests: {msg}"

private def lower (n : Name) (allowClosures : Bool) : CoreM (Except String LNIRDecl) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try
    pure (.ok (← ingestImpureDeclViaReal d #[n] .x86_64 true allowClosures))
  catch e => pure (.error (← e.toMessageData.toString))

/-! ## The predicates (M2) -/

-- `(n : UInt64) → motive (E.a n)` under one binder (`motive` at level 0, depth 1).
private def altTy : Expr :=
  .forallE `n (.const ``UInt64 []) (.app (.bvar 1) (.app (.const ``E.a []) (.bvar 0))) .default

#guard isMotiveApp [0] 1 (.app (.bvar 0) (.const ``E []))
#guard !isMotiveApp [] 1 (.app (.bvar 0) (.const ``E []))
#guard !isMotiveApp [0] 1 (.const ``E [])
#guard isMotiveAltDomain [0] 1 altTy
-- A motive application that is not under a binder of the alternative is not an alternative.
#guard !isMotiveAltDomain [0] 1 (.app (.bvar 0) (.const ``E []))
-- An alternative whose result is not a motive application is not one.
#guard !isMotiveAltDomain [0] 1 (.forallE `n (.const ``UInt64 []) (.const ``UInt64 []) .default)

/-! ## M4: each `allowClosures` guard on its own

`motive` is level 0 (`bvar` under one more binder per position). `altOnly` has an alternative but
a scalar return; `retOnly` a motive-typed return but no alternative. Neither may be admitted
without `allowClosures`. -/

private def motiveDom : Expr := .forallE `e (.const ``E []) (.sort (.param `u)) .default
private def altOnly : Expr :=
  .forallE `motive motiveDom (.forallE `h altTy (.const ``UInt64 []) .default) .default
private def retOnly : Expr :=
  .forallE `motive motiveDom
    (.forallE `x (.const ``UInt64 []) (.app (.bvar 1) (.app (.const ``E.a []) (.bvar 0))) .default) .default

#eval show CoreM Unit from do
  let env ← getEnv
  expect (stage1DSignatureClass env .x86_64 altOnly == none) "an alternative needs allowClosures"
  expect (stage1DSignatureClass env .x86_64 altOnly true == some true) "an alternative is a heap closure"
  expect (stage1DSignatureClass env .x86_64 retOnly == none) "a motive return needs allowClosures"
  expect (stage1DSignatureClass env .x86_64 retOnly true == some false) "a motive return adds no heap"

/-! ## M1 / M4: the splitter qualifies only with `allowClosures` -/

#eval show CoreM Unit from do
  let sp ← splitterName
  let env ← getEnv
  let ty := (← getConstInfo sp).type
  expect (stage1DSignatureClass env .x86_64 ty true == some true) "splitter qualifies with closures"
  expect (stage1DSignatureClass env .x86_64 ty == none) "splitter unchanged without closures"
  expect (stage1DSignatureClass env .x86_64 ty false == none) "splitter unchanged with allowClosures := false"
  expect (declQualifiesForStage1DHeap env sp .x86_64 true) "splitter is Stage 1D with closures"
  expect (!declQualifiesForStage1DHeap env sp .x86_64) "splitter is not Stage 1D without closures"

/-! ## M3 / M5: the lowered signature: motive erased, alternatives are closure objects -/

#eval show CoreM Unit from do
  let sp ← splitterName
  let some d ← getLocalImpureDecl? sp | throwError "no impure splitter"
  expect (d.params[0]!.type == .const ``lcErased []) "the motive is lcErased in impure LCNF"
  let r ← match ← lower sp true with
    | .ok r => pure r
    | .error m => throwError "splitter rejected with closures: {m}"
  expect (r.params.map (·.ty) == [.unit, .objPtr, .taggedPtr, .taggedPtr, .taggedPtr])
    s!"splitter params: {r.params.map (reprStr ·.ty)}"
  expect (r.retTy == .taggedPtr) s!"splitter returns a boxed object: {reprStr r.retTy}"
  let .error _ ← lower sp false | throwError "splitter must stay rejected without closures"

/-! ## M3: an alternative is a heap slot, so a scalar-discriminant splitter is Stage 1D -/

#eval show CoreM Unit from do
  let sp := (← (Lean.Meta.Match.getEquationsFor ``pick.match_1).run').splitterName
  let env ← getEnv
  expect (stage1DSignatureClass env .x86_64 (← getConstInfo sp).type true == some true)
    "the enum-discriminant splitter is heap through its alternatives"
  let r ← match ← lower sp true with
    | .ok r => pure r
    | .error m => throwError "enum splitter rejected with closures: {m}"
  expect (r.params.map (·.ty) == [.unit, .i8, .taggedPtr, .taggedPtr, .taggedPtr])
    s!"enum splitter params: {r.params.map (reprStr ·.ty)}"

/-! ## A bare `Type` binder is not a motive; a plain closure is unaffected -/

#eval show CoreM Unit from do
  let env ← getEnv
  expect (stage1DSignatureClass env .x86_64 (← getConstInfo ``polyRet).type true == none)
    "an α-typed return under a bare Type binder stays inadmissible"
  expect (stage1DSignatureClass env .x86_64 (← getConstInfo ``cloParam).type == none)
    "a plain closure param is not admissible without closures"

/-! ## M6: the LLVM backend stays fail-closed on closure application -/

#eval show CoreM Unit from do
  let sp ← splitterName
  let .ok r ← lower sp true | throwError "splitter rejected"
  expect (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] r).isSome
    "LLVM rejects the splitter's closure application"

end LeanNative.Tests.H3SplitterTests
