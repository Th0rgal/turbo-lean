import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Backend.LLVM

/-!
# H3.2-S1 (Slice 14) bridge tests: boxed-pointer signature slots

A non-exported Stage 1D declaration may take and return a boxed `lean_object *` whose kernel type
mentions earlier binders (`List α`, `Option α`): with `allowBoxed`, `stage1DSigSlotClass` classifies
such a slot as a heap slot when `isBoxedSigSlotExpr` holds. The slot never admits a closure (visible
or behind a name: `IO α`, `StateM σ α`, `m α`), a signed integer, a tuple or a `ByteArray` slice. The
bridge and `RealLCNFSemantics.bindParams` type every top-level parameter by the same
`RealBridgeCtx.lowerParamType`, so the lowered signature is the impure one.
Each quorum mutant M1–M6 is killed below by a check on a declaration compiled in this file.
-/

namespace LeanNative.Tests.H3BoxedSigTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR

/-- Its parameter and its return are boxed under the bare `Type` binder `α`. -/
def polyId (α : Type) (xs : List α) : List α := match xs with
  | [] => []
  | _ :: t => t

/-- Only its return is a boxed slot under a binder: the parameters are scalars. -/
def polyNil (α : Type) (_n : UInt64) : List α := []

/-- Only a parameter is a boxed slot under a binder: the return is a scalar. -/
def polyLen (α : Type) (xs : List α) : UInt64 := match xs with
  | [] => 0
  | _ => 1

/-- A closure slot under a binder (`α → α`): needs `allowClosures`. -/
def polyApp (α : Type) (f : α → α) (x : List α) : List α := x.map f

/-- A monadic return (`m α` with `m` bound) is a closure for most instances. -/
def polyPure (m : Type → Type) [Pure m] (α : Type) (x : α) : m α := pure x

/-- A scalar pair next to a boxed slot: the pair stays a tuple class, not a boxed slot. -/
def polyPair (α : Type) (xs : List α) (p : UInt64 × UInt64) : UInt64 := p.1 + xs.length.toUInt64

/-- A `ByteArray` slice next to a boxed slot. -/
def polyBytes (α : Type) (xs : List α) (b : ByteArray) : UInt64 := b.size.toUInt64 + xs.length.toUInt64

/-- A closed boxed slot that is admissible only with `allowBoxed` (an opaque `ST.Ref`). -/
def refId (r : IO.Ref Nat) (_n : UInt64) : IO.Ref Nat := r

/-- Only the return is the closed boxed slot. -/
def refRet (r : Option (IO.Ref Nat)) (d : IO.Ref Nat) : IO.Ref Nat := r.getD d

/-- Scalar parameters and a closed boxed return admissible only with `allowBoxed` (`Squash`). -/
def sqRet (n : UInt64) : Squash UInt64 := Squash.mk n

/-- An exported declaration with a boxed slot under a binder. -/
@[export lean_native_h3_boxed_sig_exp]
def polyExp (α : Type) (xs : List α) : List α := xs

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3BoxedSigTests: {msg}"

private def lower (n : Name) (allowRcAdt : Bool) (allowClosures := false) :
    CoreM (Except String LNIRDecl) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try
    pure (.ok (← ingestImpureDeclViaReal d #[n, n ++ `_redArg] .x86_64 allowRcAdt allowClosures))
  catch e => pure (.error (← e.toMessageData.toString))

private def sigClass (n : Name) (allowClosures allowBoxed : Bool) : CoreM (Option Bool) := do
  pure (stage1DSignatureClass (← getEnv) .x86_64 (← getConstInfo n).type allowClosures allowBoxed)

private def listOf (e : Expr) : Expr := mkApp (mkConst ``List [0]) e

/-! ## The predicate: boxed, never closure, scalar, tuple or slice -/

#eval show CoreM Unit from do
  let env ← getEnv
  expect (isBoxedSigSlotExpr env (listOf (.bvar 0))) "List α is a boxed slot"
  expect (isBoxedSigSlotExpr env (mkApp (mkConst ``Option [0]) (.bvar 0))) "Option α is a boxed slot"
  expect (!isBoxedSigSlotExpr env (.forallE `x (.bvar 0) (.bvar 1) .default)) "α → α is a closure"
  expect (!isBoxedSigSlotExpr env (mkApp (.bvar 0) (mkConst ``Nat))) "m Nat (bound m) is a closure"
  expect (!isBoxedSigSlotExpr env (mkApp (mkConst ``IO) (mkConst ``Unit))) "IO Unit is a closure"
  expect (!isBoxedSigSlotExpr env (mkApp2 (mkConst ``StateM) (mkConst ``Nat) (mkConst ``Nat)))
    "StateM Nat Nat is a closure"
  expect (!isBoxedSigSlotExpr env (mkConst ``Int8)) "Int8 is a signed scalar"
  expect (!isBoxedSigSlotExpr env (mkConst ``ByteArray)) "ByteArray is a slice"
  expect (!isBoxedSigSlotExpr env (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt64) (mkConst ``UInt64)))
    "UInt64 × UInt64 is a tuple"
  expect (!isBoxedSigSlotExpr env (mkConst ``UInt64)) "UInt64 is a scalar"

/-! ## M4: off by default; on, a boxed slot under a binder is a heap slot -/

#eval show CoreM Unit from do
  let env ← getEnv
  let l := listOf (.bvar 0)
  expect (stage1DSigSlotClass env .x86_64 l == none) "List α inadmissible without allowBoxed"
  expect (stage1DSigSlotClass env .x86_64 l true == none) "List α inadmissible with closures only"
  expect (stage1DSigSlotClass env .x86_64 l false true == some true) "List α is a heap slot with allowBoxed"
  expect ((← sigClass ``polyId false false) == none) "polyId unchanged without allowBoxed"
  expect ((← sigClass ``polyId false true) == some true) "polyId qualifies with allowBoxed"
  expect (!declQualifiesForStage1DHeap env ``polyId .x86_64) "polyId not Stage 1D by default"

/-! ## M4: the bridge lowers only under Stage 1D (`allowRcAdt`) -/

#eval show CoreM Unit from do
  let .error _ ← lower ``polyId false | throwError "polyId must stay rejected without allowRcAdt"
  let .error _ ← lower ``polyNil false | throwError "polyNil must stay rejected without allowRcAdt"
  let .error _ ← lower ``polyLen false | throwError "polyLen must stay rejected without allowRcAdt"
  let r ← match ← lower ``polyId true with
    | .ok r => pure r
    | .error m => throwError "polyId rejected with allowRcAdt: {m}"
  expect (r.params.all fun p => p.ty == .objPtr || p.ty == .taggedPtr || p.ty == .unit)
    s!"polyId params: {r.params.map (reprStr ·.ty)}"
  expect (r.retTy == .objPtr || r.retTy == .taggedPtr) s!"polyId returns a boxed object: {reprStr r.retTy}"

/-! ## M5: the return slot and a parameter slot each need `allowBoxed` -/

#eval show CoreM Unit from do
  -- `polyNil`: only the return is boxed under a binder.
  expect ((← sigClass ``polyNil false false) == none) "polyNil's return needs allowBoxed"
  expect ((← sigClass ``polyNil false true) == some true) "polyNil's boxed return is a heap slot"
  let .ok r ← lower ``polyNil true | throwError "polyNil rejected with allowRcAdt"
  expect (r.retTy == .objPtr || r.retTy == .taggedPtr) s!"polyNil returns a boxed object: {reprStr r.retTy}"
  -- `polyLen`: only a parameter is boxed under a binder.
  expect ((← sigClass ``polyLen false false) == none) "polyLen's parameter needs allowBoxed"
  expect ((← sigClass ``polyLen false true) == some true) "polyLen's boxed parameter is a heap slot"
  match ← lower ``polyLen true with
  | .ok _ => pure ()
  | .error m => throwError "polyLen rejected with allowRcAdt: {m}"

/-! ## M5: a closed boxed return (`IO.Ref Nat`) is checked by `checkEnvConstSignatureM` too -/

#eval show CoreM Unit from do
  let env ← getEnv
  let ref := mkApp (mkConst ``IO.Ref) (mkConst ``Nat)
  expect (stage1DSigSlotClass env .x86_64 ref == none) "IO.Ref Nat inadmissible without allowBoxed"
  expect (stage1DSigSlotClass env .x86_64 ref false true == some true) "IO.Ref Nat is a boxed slot"
  expect ((← sigClass ``refId false false) == none) "refId unchanged without allowBoxed"
  expect ((← sigClass ``refId false true) == some true) "refId qualifies with allowBoxed"
  checkEnvConstSignatureM env ``refRet .x86_64 false true false true
  let r ← try
      checkEnvConstSignatureM env ``refRet .x86_64 false true false false
      pure false
    catch _ => pure true
  expect r "the IO.Ref slots of refRet need allowBoxed"
  let r ← try
      checkEnvConstSignatureM env ``refRet .x86_64 false false false true
      pure false
    catch _ => pure true
  expect r "the IO.Ref slots of refRet need Stage 1D"
  -- `sqRet`: only the return slot is boxed; scalar parameters pass on their own.
  expect ((← sigClass ``sqRet false false) == none) "sqRet's Squash return needs allowBoxed"
  expect ((← sigClass ``sqRet false true) == some true) "sqRet's Squash return is a heap slot"
  checkEnvConstSignatureM env ``sqRet .x86_64 false true false true
  for (st, b) in [(false, true), (true, false)] do
    let r ← try
        checkEnvConstSignatureM env ``sqRet .x86_64 false st false b
        pure false
      catch _ => pure true
    expect r s!"sqRet's return needs Stage 1D and allowBoxed (stage1D={st}, boxed={b})"
  match ← lower ``refId true with
  | .ok r => expect (r.retTy == .objPtr || r.retTy == .taggedPtr) s!"refId returns a boxed object: {reprStr r.retTy}"
  | .error m => throwError "refId rejected with allowRcAdt: {m}"
  let .error _ ← lower ``refId false | throwError "refId must stay rejected without allowRcAdt"

/-! ## M1: a closure slot is never a boxed slot -/

#eval show CoreM Unit from do
  expect ((← sigClass ``polyApp false true) == none) "an α → α slot needs allowClosures"
  expect ((← sigClass ``polyPure false true) == none) "an m α return is a closure"
  let .error _ ← lower ``polyApp true | throwError "polyApp must stay rejected without closures"
  let .error _ ← lower ``polyPure true | throwError "polyPure must stay rejected"

/-! ## M3: tuples and `ByteArray` slices keep their class -/

#eval show CoreM Unit from do
  let env ← getEnv
  let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt64) (mkConst ``UInt64)
  expect (stage1DSigSlotClass env .x86_64 pair false true == some false) "a scalar pair stays heap-free"
  -- H3.2-BA-SIG (Slice 27) / Slice 32: hosted `ByteArray` parameter is `some false`, hosted return
  -- is `some true`; freestanding embedded targets stay inadmissible.
  expect (stage1DSigSlotClass env .x86_64 (mkConst ``ByteArray) false true == some false)
    "a hosted ByteArray parameter slot"
  expect (stage1DSigSlotClass env .x86_64 (mkConst ``ByteArray) false true (isRet := true) == some true)
    "a hosted ByteArray return slot"
  expect (stage1DSigSlotClass env .riscv32imac (mkConst ``ByteArray) false true (isRet := true) == none)
    "an embedded ByteArray return slot stays inadmissible"
  expect (stage1DSigSlotClass env .riscv32imac (mkConst ``ByteArray) false true == none)
    "an embedded ByteArray slot stays inadmissible"
  expect ((← sigClass ``polyBytes false true) == some true) "polyBytes is heap through its List α"
  expect (stage1DSignatureClass env .riscv32imac (← getConstInfo ``polyBytes).type false true == none)
    "polyBytes stays inadmissible on an embedded target"
  -- Its `ByteArray` is inferred `@&` and only read (`ByteArray.size`): admitted as a boxed object.
  let .ok d ← lower ``polyBytes true | throwError "polyBytes (borrowed ByteArray) must be admitted"
  expect (d.params.getLast?.map (fun p => p.ty == .objPtr || p.ty == .taggedPtr) == some true)
    "polyBytes keeps its ByteArray boxed"
  let .error _ ← lower ``polyBytes false | throwError "polyBytes must stay rejected without allowRcAdt"
  expect ((← sigClass ``polyPair false true) == some true) "polyPair is heap through its List α"

/-! ## M2: an exported declaration never gets boxed slots -/

#eval show CoreM Unit from do
  let env ← getEnv
  -- Its signature alone would qualify: only the export refuses it.
  expect ((← sigClass ``polyExp false true) == some true) "polyExp's signature has boxed slots"
  let some d ← getLocalImpureDecl? ``polyExp | throwError "no impure polyExp"
  expect (!(← declQualifiesForStage1DHeapM d .x86_64 false true)) "an exported decl is never Stage 1D"
  expect (!(← declQualifiesForStage1DHeapM d .x86_64 true true)) "an exported decl is never Stage 1D (closures)"
  let some d ← getLocalImpureDecl? ``polyId | throwError "no impure polyId"
  expect (← declQualifiesForStage1DHeapM d .x86_64 false true) "the non-exported twin is Stage 1D"
  match ← lower ``polyExp true with
  | .ok _ => throwError "polyExp must stay rejected: it is exported"
  | .error m => expect ((m.splitOn "exported parameter").length > 1) s!"polyExp rejected as exported: {m}"
  let r ← try
      checkEnvConstSignatureM env ``polyExp .x86_64 true true false true
      pure false
    catch _ => pure true
  expect r "checkEnvConstSignatureM refuses boxed slots on an exported declaration"
  let r ← try
      checkEnvConstSignatureM env ``polyId .x86_64 false false false true
      pure false
    catch _ => pure true
  expect r "checkEnvConstSignatureM refuses boxed slots outside Stage 1D"
  checkEnvConstSignatureM env ``polyId .x86_64 false true false true

/-! ## M6: the lowered signature is the one `RealLCNFSemantics.bindParams` binds

`bindParams` types a top-level parameter by `RealBridgeCtx.lowerParamType`, which reads the
`paramTypeMap` the bridge built from these very types (`lowerParamType` falls back to
`lowerGroundImpureTypeWith` otherwise). Each lowered boxed slot is the impure parameter's own type. -/

example (ctx : RealLCNFBridge.RealBridgeCtx) (p : Lean.Compiler.LCNF.Param .impure) (ty : LNIRType)
    (h : ctx.paramTypeMap.find? (fun (f, _) => f == p.fvarId) = some (p.fvarId, ty)) :
    ctx.lowerParamType p = ty := by
  simp [RealLCNFBridge.RealBridgeCtx.lowerParamType, h]

#eval show CoreM Unit from do
  for n in [``polyId, ``polyNil, ``polyLen] do
    let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
    let .ok r ← lower n true | throwError "{n} rejected"
    let impTys := d.params.toList.map fun p => RealLCNFBridge.lowerGroundImpureType p.type
    expect (r.params.map (·.ty) == impTys)
      s!"{n}: lowered params {r.params.map (reprStr ·.ty)} ≠ impure {impTys.map reprStr}"
    expect (r.retTy == RealLCNFBridge.lowerGroundImpureType d.type)
      s!"{n}: lowered return {reprStr r.retTy} ≠ impure"

end LeanNative.Tests.H3BoxedSigTests
