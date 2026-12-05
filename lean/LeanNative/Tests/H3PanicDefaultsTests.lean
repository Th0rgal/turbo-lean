import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.PanicDefaultsBridge

/-!
# H3.2-PANIC-DEFAULTS (Slice 31) tests: nullary and `obj` `panicCore` defaults

Mutants killed (each by a registered theorem, a `#guard` on the model or the recogniser, or an
end-to-end ingest of a declaration compiled in this file):
- (a) a boxed scalar default (`box (42 : UInt64)` stored in `Option.some`) stays rejected by the
  default gate; the nullary shim rejects any default word other than `0`.
- (b) a `cidx > 0` nullary constructor (`TT2.a`, `TT2.b`) is not fused and stays rejected.
- (c) a `tobj` call result default (`mkDef n`) stays rejected (only `obj` binders use the `obj` gate).
- (d) wrong borrows / wrong symbol for the fused callee are not admitted (registered theorems).
- Admitted: `Option.none` / `TT.a` (`cidx = 0`) via the nullary shim; a constructor with fields, a
  full application of `obj` type and a `String` closed constant via the borrowed forwarder.
-/

namespace LeanNative.Tests.H3PanicDefaultsTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.Semantics LeanNative.Runtime
open LeanNative.IR.PanicNullaryFusion

structure Big where
  a : Nat
  b : String
deriving Inhabited

def mkBig (n : Nat) : Big := ⟨n, "x"⟩

inductive TT | a | b (n : Nat) deriving Inhabited
inductive TT2 | z (n : Nat) | a | b deriving Inhabited

@[noinline] def mkDef (n : Nat) : Option Nat := some n

def pOptNat (b : Bool) (msg : String) : Option Nat := if b then panicCore msg else some 1
def pTTa (b : Bool) (msg : String) : TT := if b then @panicCore _ ⟨TT.a⟩ msg else TT.b 3
def pTT2a (b : Bool) (msg : String) : TT2 := if b then @panicCore _ ⟨TT2.a⟩ msg else TT2.z 3
def pTT2b (b : Bool) (msg : String) : TT2 := if b then @panicCore _ ⟨TT2.b⟩ msg else TT2.z 3
def pOptU64 (b : Bool) (msg : String) : Option UInt64 :=
  if b then some (@panicCore _ ⟨42⟩ msg) else none
def pCall (n : Nat) (msg : String) : Option Nat := @panicCore _ ⟨mkDef n⟩ msg
def pBig (n : Nat) (msg : String) : Big := @panicCore _ ⟨mkBig n⟩ msg
def pCtor (n : Nat) (msg : String) : Option Nat := @panicCore _ ⟨some n⟩ msg
def pStr (x msg : String) : String := if x == "" then panicCore msg else x

private partial def calls : LNIRCode → List String
  | .letBind _ _ (.call f _ _) k => f :: calls k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => calls k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => calls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => calls t ++ calls e
  | _ => []

private def ingestE (n : Name) : CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d #[] .x86_64 true true
  catch e => return .error (← e.toMessageData.toString)

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3PanicDefaultsTests: {msg}"

/-! ## Registered theorems -/

#guard [ "funcsRel_panicNullary", "lowerRealLCNFDecl_sound_panicNullary", "funcsRel_rt_panicNullary",
    "lowerRealLCNFDecl_sound_rt_panicNullary", "lowerRealLCNFDecl_sound_lib_rt_panicNullary",
    "panicNullary_symbol_mutant_rejected", "panicNullary_ownership_mutant_rejected",
    "panicFnNullary_spec", "panicFnNullary_nonzero_rejected", "panicNullaryCtorOk_iff",
    "fusePanicLet?_some", "fusePanicLet?_unrecorded", "panicObjDefault_box_rejected",
    "panicObjDefault_nullary_rejected" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.PanicDefaultsBridge." ++ n)

/-! ## Tables -/

#guard panicNullaryCalleeShim? panicNullaryCallee == some "lean_native_rt_panic_fn_nullary"
-- (d) only the synthetic callee is served; `panicCore` keeps the forwarder.
#guard (panicNullaryCalleeShim? ``panicCore).isNone
#guard panicNullaryBorrows == [true, false]
#guard panicNullaryBorrows != [false, false]
#guard !inInitRuntimeTable "lean_native_rt_panic_fn_nullary"
#guard LeanNative.IR.libServedByShim panicNullaryCallee

/-! ## Model -/

private def heap : Nat × HeapState := HeapState.empty.allocStr "boom"

-- The nullary word `0` is returned unchanged and the message is freed.
#guard match rtPanicFnNullary [.u64 0, .objPtr heap.1] heap.2 with
  | .ok (.u64 w, st) => w == 0 && st.getObjRefCount heap.1 == 0
  | _ => false
-- (a)/(b) any other default word (a `cidx > 0` tag, a boxed scalar) or an object is rejected.
#guard (rtPanicFnNullary [.u64 1, .objPtr heap.1] heap.2).toOption.isNone
#guard (rtPanicFnNullary [.u64 42, .objPtr heap.1] heap.2).toOption.isNone
#guard (rtPanicFnNullary [.objPtr heap.1, .objPtr heap.1] heap.2).toOption.isNone
-- A scalar message, a dead message, and a wrong arity are rejected.
#guard (rtPanicFnNullary [.u64 0, .u64 1] heap.2).toOption.isNone
#guard (rtPanicFnNullary [.u64 0, .objPtr 99] heap.2).toOption.isNone
#guard (rtPanicFnNullary [.u64 0] heap.2).toOption.isNone
#guard (rtPanicFnNullary [.u64 0, .u64 0, .objPtr heap.1] heap.2).toOption.isNone

/-! ## Recogniser on hand-built code -/

private def fv (n : Nat) : FVarId := { name := .num `x n }

private def ctorInfo (cidx size : Nat) : CtorInfo :=
  { name := ``Option.none, cidx := cidx, size := size, usize := 0, ssize := 0 }

private def ctorLet (n cidx : Nat) : LetDecl .impure :=
  { fvarId := fv n, binderName := .num `v n, type := mkConst ``Nat,
    value := .ctor (ctorInfo cidx 0) #[] rfl }

private def panicLet (n d m : Nat) (args : Array (Arg .impure) := #[.erased, .fvar (fv d), .fvar (fv m)]) :
    LetDecl .impure :=
  { fvarId := fv n, binderName := .num `v n, type := mkConst ``Nat, value := .fap ``panicCore args rfl }

private partial def fusedCalls : Code .impure → Nat
  | .let d k => (match d.value with | .fap f _ _ => if f == panicNullaryCallee then 1 else 0 | _ => 0) +
      fusedCalls k
  | .cases cs => cs.alts.foldl (fun acc alt => acc + fusedCalls alt.getCode) 0
  | .jp d k | .fun d k _ => fusedCalls d.value + fusedCalls k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ | .oset _ _ _ k _ | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => fusedCalls k
  | _ => 0

-- Admitted: `cidx = 0` nullary default.
#guard fusedCalls (fusePanicNullaryCode {} (.let (ctorLet 1 0) <| .let (panicLet 3 1 2) (.return (fv 3)))) == 1
-- (b) a `cidx > 0` nullary default is not fused.
#guard fusedCalls (fusePanicNullaryCode {} (.let (ctorLet 1 1) <| .let (panicLet 3 1 2) (.return (fv 3)))) == 0
#guard fusedCalls (fusePanicNullaryCode {} (.let (ctorLet 1 2) <| .let (panicLet 3 1 2) (.return (fv 3)))) == 0
-- A parameter default (not bound by a constructor in scope) is not fused.
#guard fusedCalls (fusePanicNullaryCode {} (.let (panicLet 3 1 2) (.return (fv 3)))) == 0
-- The erased `α` missing, or an extra argument: not the pattern.
#guard fusedCalls (fusePanicNullaryCode {} (.let (ctorLet 1 0) <|
    .let (panicLet 3 1 2 #[.fvar (fv 1), .fvar (fv 2)]) (.return (fv 3)))) == 0
#guard fusedCalls (fusePanicNullaryCode {} (.let (ctorLet 1 0) <|
    .let (panicLet 3 1 2 #[.erased, .fvar (fv 1), .fvar (fv 2), .erased]) (.return (fv 3)))) == 0
-- The nullary constructor with fields (`size > 0`) is not fused.
#guard !isNullaryZeroCtor (.ctor (ctorInfo 0 1) #[] rfl)

/-! ## `obj` default gate -/

#guard panicObjDefaultOk (.fap ``mkBig #[.fvar (fv 1)] rfl)
#guard panicObjDefaultOk (.lit (.str "d"))
#guard panicObjDefaultOk (.ctor (ctorInfo 1 1) #[.fvar (fv 1)] rfl)
-- (a) a nullary constructor, a `box`, or a `Nat` literal is not an `obj`-gate default.
#guard !panicObjDefaultOk (.ctor (ctorInfo 0 0) #[] rfl)
#guard !panicObjDefaultOk (.box (mkConst ``UInt64) (fv 1))

/-! ## End to end -/

#eval show CoreM Unit from do
  -- Admitted through the nullary shim (`cidx = 0`).
  for n in [``pOptNat, ``pTTa] do
    match ← ingestE n with
    | .error m => throwError s!"{n} rejected: {m}"
    | .ok (d, _) =>
      expect ((calls d.body).contains "lean_native_rt_panic_fn_nullary") s!"{n} calls the nullary shim"
      expect (!(calls d.body).contains "lean_native_rt_panic_fn_borrowed") s!"{n} avoids the forwarder"
  -- Admitted through the borrowed forwarder (`obj` defaults, `String` closed constant).
  for n in [``pBig, ``pCtor, ``pStr] do
    match ← ingestE n with
    | .error m => throwError s!"{n} rejected: {m}"
    | .ok (d, _) =>
      expect ((calls d.body).contains "lean_native_rt_panic_fn_borrowed") s!"{n} calls the forwarder"
      expect (!(calls d.body).contains "lean_native_rt_panic_fn_nullary") s!"{n} is not fused"
  -- (a) boxed scalar, (b) `cidx > 0` nullary, (c) `tobj` call result: rejected by the default gate.
  for n in [``pOptU64, ``pTT2a, ``pTT2b, ``pCall] do
    match ← ingestE n with
    | .ok _ => throwError s!"{n} must stay rejected"
    | .error m => expect ((m.splitOn "not a guaranteed `tobj`").length > 1) s!"{n}: {m}"

end LeanNative.Tests.H3PanicDefaultsTests
