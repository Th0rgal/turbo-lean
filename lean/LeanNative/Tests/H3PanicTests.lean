import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.PanicBridge

/-!
# H3.2-PANIC (Slice 26) tests: `panicCore` → `lean_panic_fn_borrowed`

Mutants killed (each by a registered theorem, a `#guard` on the model, or an end-to-end ingest of a
declaration compiled in this file):
- M1 `erasedDropCallees` omitted: the erased `α` reaches the shim (3 arguments) and the model
  rejects it; `localCallArgs` without the drop is the identity.
- M2 ownership: an owned default (`[false, false]`), a borrowed message, or the non-borrowed
  `lean_panic_fn` symbol is not admitted; the model `inc`s the default and `dec`s the message.
- M3 name gate: `panic`, `panicWithPos`, `panicWithPosWithDecl`, `outOfBounds` are not shims.
- M4 scalar `α`: a `panicCore` returning `UInt8`/`UInt64`/`Bool` stays rejected, including when the
  boxed result is stored in a constructor instead of unboxed (`pOptU8`, `pOptBool`).
- M6 default gate: a default that is not a guaranteed `tobj` (a parameter; a boxed scalar stored in
  a constructor) is rejected. Slice 31 (H3.2-PANIC-DEFAULTS): a `cidx = 0` nullary constructor
  (`Option.none` / `List.nil` / `Unit.unit`) is fused to `lean_native_rt_panic_fn_nullary` and an
  `obj` closed constant (`pStr._closed_0`) is admitted (`H3PanicDefaultsTests`).
- M5 `@[export]`: an exported `Nat` parameter is still "Unsupported exported parameter"; an exported
  scalar caller is unchanged.
-/

namespace LeanNative.Tests.H3PanicTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.Semantics LeanNative.Runtime

def pStr (x msg : String) : String := if x == "" then panicCore msg else x
def pNat (x : Nat) (msg : String) : Nat := if x == 0 then panicCore msg else x
def pU8 (x : UInt8) (msg : String) : UInt8 := if x == 0 then panicCore msg else x
def pU64 (x : UInt64) (msg : String) : UInt64 := if x == 0 then panicCore msg else x
def pOptU8 (b : Bool) (msg : String) : Option UInt8 := if b then some (panicCore msg) else none
def pOptBool (b : Bool) (msg : String) : Option Bool := if b then some (panicCore msg) else none
def pOptNat (b : Bool) (msg : String) : Option Nat := if b then panicCore msg else some 1
def pListNat (b : Bool) (msg : String) : List Nat := if b then panicCore msg else [1]
def pUnit (b : Bool) (msg : String) : Unit := if b then panicCore msg else ()
def pParam (d : Option Nat) (msg : String) : Option Nat := @panicCore _ ⟨d⟩ msg

/-- Exported twins: the exported-parameter gate is unchanged by Slice 26. -/
@[export lean_native_h3_panic_exp_nat]
def expNat (n : Nat) : UInt64 := if n == 0 then panicCore "z" else n.toUInt64
@[export lean_native_h3_panic_exp_u64]
def expU64 (x : UInt64) : UInt64 := x + 1

private partial def calls : LNIRCode → List String
  | .letBind _ _ (.call f _ _) k => f :: calls k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => calls k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => calls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => calls t ++ calls e
  | _ => []

private partial def callArgs (shim : String) : LNIRCode → List Nat
  | .letBind _ _ (.call f as _) k => (if f == shim then [as.length] else []) ++ callArgs shim k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => callArgs shim k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => callArgs shim k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => callArgs shim t ++ callArgs shim e
  | _ => []

private def ingestE (n : Name) : CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d #[] .x86_64 true true
  catch e => return .error (← e.toMessageData.toString)

private def ingest (n : Name) : CoreM (Option (LNIRDecl × List LNIRDecl)) :=
  return (← ingestE n).toOption

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3PanicTests: {msg}"

/-! ## Registered theorems -/

#guard [ "funcsRel_panic", "lowerRealLCNFDecl_sound_panic", "funcsRel_rt_panic",
    "lowerRealLCNFDecl_sound_rt_panic", "rtPanicBridgeFuncTable_lib_none", "lowerRealLCNFDecl_sound_lib_rt_panic",
    "panic_localCallArgs_runtime", "panic_localCallArgs_of_not_drop", "panicLCNF_closed", "panicLCNF_shim",
    "panicSig", "panicCallArity_exact", "panic_ownership_mutant_rejected", "panic_symbol_mutant_rejected",
    "panic_admit_exact", "panicRetTy_scalar_rejected", "panicFn_obj_spec", "panicFn_scalar_spec",
    "panicFn_returns_default", "panicFn_inc_default", "panicFn_bad_default_rejected",
    "panicFn_bad_msg_rejected", "panicFn_arity_rejected" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.PanicBridge." ++ n)

/-! ## Tables -/

#guard PanicSym.all.map PanicSym.shim == ["lean_native_rt_panic_fn_borrowed"]
#guard PanicSym.all.all fun r => inInitRuntimeTable r.sym
-- M2: `lean_panic_fn` (owned default) and `lean_panic` are not runtime-table members.
#guard !inInitRuntimeTable "lean_panic_fn" && !inInitRuntimeTable "lean_panic"
-- Disjoint from every earlier family.
#guard PanicSym.all.all fun r =>
  !inRuntimeTable r.sym && !inNatRuntimeTable r.sym && (StrSym.ofSym? r.sym).isNone &&
    (ArrSym.ofSym? r.sym).isNone && (BaSym.ofSym? r.sym).isNone && !inIntRuntimeTable r.sym &&
    !inMixHashRuntimeTable r.sym && !inReprNameRuntimeTable r.sym && !inConvBaEmptyRuntimeTable r.sym
#guard PanicSym.all.all fun r => (CbSym.all.find? (·.shim == r.shim)).isNone &&
  (RnSym.all.find? (·.shim == r.shim)).isNone
#guard PanicSym.panicFnBorrowed.sig == ⟨[.borrowed, .owned], .owned⟩
#guard panicSigBorrows .panicFnBorrowed == [true, false]
-- M3: name gate.
#guard (panicRuntimeCalleeShim? ``panicCore).isSome
#guard [``panic, ``panicWithPos, ``panicWithPosWithDecl, ``outOfBounds, ``Array.get!Internal].all
  fun n => (panicRuntimeCalleeShim? n).isNone && (panicRuntimeArity? n).isNone
-- `libServedByShim`: `panicCore` is never a library copy; `panic` (a `leanBody` wrapper) still can be.
#guard LeanNative.IR.libServedByShim ``panicCore
#guard !LeanNative.IR.libServedByShim ``panic

/-! ## Model -/

private def okEq (r : Except UBError (Val × HeapState)) (p : Val × HeapState) : Bool :=
  match r with
  | .ok (v', st') => v' == p.1 && st' == p.2
  | .error _ => false

/-- A heap with a default object `d` (rc 1) and a message string `m` (rc 1). -/
private def heap : Nat × Nat × HeapState :=
  let (d, st₁) := HeapState.empty.allocStr "default"
  let (m, st₂) := st₁.allocStr "boom"
  (d, m, st₂)

-- M2: the default goes to rc 2 (borrowed, returned with `inc`), the message is freed (owned).
#guard match PanicSym.panicFnBorrowed.sem [.objPtr heap.1, .objPtr heap.2.1] heap.2.2 with
  | .ok (.objPtr r, st) => r == heap.1 && st.getObjRefCount heap.1 == 2 && st.getObjRefCount heap.2.1 == 0
  | _ => false
-- A tagged scalar default (`lean_box(0)`, the `Nat` literal 0): no inc, message freed.
-- (`Name.anonymous` / `Option.none` are `ctor_0`, which the bridge lowers to an untagged `.u64 0`.)
#guard match PanicSym.panicFnBorrowed.sem [.u64 (tagSmallWord 0), .objPtr heap.2.1] heap.2.2 with
  | .ok (.u64 w, st) => w == tagSmallWord 0 && st.getObjRefCount heap.2.1 == 0 && st.getObjRefCount heap.1 == 1
  | _ => false
-- M4/M6: an untagged default (an unboxed scalar, or a nullary `ctor_0` lowered to `0`) is rejected.
#guard (PanicSym.panicFnBorrowed.sem [.u64 0, .objPtr heap.2.1] heap.2.2).toOption.isNone
#guard (PanicSym.panicFnBorrowed.sem [.u64 2, .objPtr heap.2.1] heap.2.2).toOption.isNone
#guard (PanicSym.panicFnBorrowed.sem [.bool true, .objPtr heap.2.1] heap.2.2).toOption.isNone
-- A scalar message is rejected.
#guard (PanicSym.panicFnBorrowed.sem [.objPtr heap.1, .u64 1] heap.2.2).toOption.isNone
-- M1: the erased `α` kept (3 arguments) is rejected.
#guard (PanicSym.panicFnBorrowed.sem [.u64 (tagSmallWord 0), .objPtr heap.1, .objPtr heap.2.1] heap.2.2).toOption.isNone
-- A dead message (rc 0) is a use-after-free.
#guard (PanicSym.panicFnBorrowed.sem [.objPtr heap.1, .objPtr 99] heap.2.2).toOption.isNone
#guard !okEq (PanicSym.panicFnBorrowed.sem [.objPtr heap.1, .objPtr heap.2.1] heap.2.2)
  (.objPtr heap.1, heap.2.2)

/-! ## End to end -/

#eval show CoreM Unit from do
  let env ← getEnv
  expect (initReasonOf env ``panicCore == .runtimeTable "lean_panic_fn_borrowed") "panicCore reason"
  expect (initReasonOf env ``panic == .leanBody) "panic stays leanBody"
  -- The pinned impure signature: erased `α`, `@&inst`, owned `msg`.
  let some sig ← getImpureSignature? ``panicCore | throwError "no panicCore signature"
  expect (sig.params.toList.map (·.borrow) == [false, true, false]) "panicCore borrows"
  expect ((sig.params.toList.filter (!·.type.isErased)).map (·.borrow) == [true, false]) "runtime borrows"
  -- Heap `α` with a `Nat` literal default: admitted, the shim gets exactly two runtime arguments (M1).
  let some (d, _) ← ingest ``pNat | throwError "pNat rejected"
  expect ((calls d.body).contains "lean_native_rt_panic_fn_borrowed") s!"pNat calls the shim: {calls d.body}"
  expect (callArgs "lean_native_rt_panic_fn_borrowed" d.body == [2]) "pNat passes 2 runtime arguments"
  -- M4: scalar `α` stays rejected.
  for n in [``pU8, ``pU64] do
    match ← ingestE n with
    | .ok _ => throwError s!"{n} must stay rejected"
    | .error m => expect ((m.splitOn "scalar `α`").length > 1) s!"{n}: {m}"
  -- M4/M6: boxed scalar defaults stored in a constructor and a parameter default are rejected by
  -- the default gate.
  for n in [``pOptU8, ``pOptBool, ``pParam] do
    match ← ingestE n with
    | .ok _ => throwError s!"{n} must stay rejected"
    | .error m => expect ((m.splitOn "not a guaranteed `tobj`").length > 1) s!"{n}: {m}"
  -- Slice 31: `cidx = 0` nullary-constructor defaults call the derived nullary shim (never the
  -- `lean_inc`ing forwarder), on exactly two runtime arguments.
  for n in [``pOptNat, ``pListNat, ``pUnit] do
    let some (d, _) ← ingest n | throwError s!"{n} rejected"
    expect ((calls d.body).contains "lean_native_rt_panic_fn_nullary") s!"{n} calls the nullary shim"
    expect (!(calls d.body).contains "lean_native_rt_panic_fn_borrowed") s!"{n} avoids the forwarder"
    expect (callArgs "lean_native_rt_panic_fn_nullary" d.body == [2]) s!"{n} passes 2 runtime arguments"
  -- M5: `@[export]` unchanged.
  match ← ingestE ``expNat with
  | .ok _ => throwError "expNat must stay rejected"
  | .error m => expect ((m.splitOn "Unsupported exported parameter").length > 1) s!"expNat: {m}"
  let some (d, _) ← ingest ``expU64 | throwError "expU64 rejected"
  expect (d.retTy == .i64) "expU64 returns uint64_t"

-- `panicCore` is never a library copy.
#eval show CoreM Unit from do
  let env ← getEnv
  expect (!libCalleeAdmit (initReasonOf env ``panicCore)) "panicCore is never a library copy"

end LeanNative.Tests.H3PanicTests
