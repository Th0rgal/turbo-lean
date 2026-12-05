import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.ExprDataBridge

/-!
# H3.2-EXPRDATA (Slice 29) tests: `Expr.mkData` / `Level.mkData` / `Expr.mkAppData`

Mutants killed (each by a registered theorem, a `#guard` on the model, or an end-to-end ingest of a
declaration compiled in this file):
- M1 ownership: a borrowed `Nat` (`[false, true, …]`) or a non-`runtime_table` reason is not admitted.
- M2 name gate: `Lean.Expr.data` (owned in `lean.h`, `@&` in Lean) and `Expr.mkDataForBinder` are
  not shims; `eDat` stays rejected.
- M3 arity: a call with one argument more or less than the C arity is rejected by the model.
- M4 layout: the packed fields read back (`exprMkData_fields`, `levelMkData_fields`); the approximate
  depth saturates at 255 (`exprMkData` clamps `d ≥ 255`, `mkAppData` clamps `254 + 1`).
- M5 domain: `looseBVarRange ≥ 2^20`, `depth ≥ 2^24`, a big `Nat`, a flag word `2` are rejected
  (the real functions call `lean_internal_panic`).
-/

namespace LeanNative.Tests.H3ExprDataTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.Semantics LeanNative.Runtime

def eMk (h : UInt64) (n : Nat) (d : UInt32) (b : Bool) : Lean.Expr.Data :=
  Lean.Expr.mkData h n d b false true false
def lMk (h : UInt64) (n : Nat) (b : Bool) : Lean.Level.Data := Lean.Level.mkData h n b false
def aMk (f a : Lean.Expr.Data) : Lean.Expr.Data := Lean.Expr.mkAppData f a
def eDat (e : Lean.Expr) : UInt64 := e.data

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

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3ExprDataTests: {msg}"

/-! ## Registered theorems -/

#guard [ "funcsRel_exprdata", "lowerRealLCNFDecl_sound_exprdata", "funcsRel_rt_exprdata",
    "lowerRealLCNFDecl_sound_rt_exprdata", "rtExprDataBridgeFuncTable_lib_none",
    "lowerRealLCNFDecl_sound_lib_rt_exprdata", "exprDataLCNF_closed", "exprDataLCNF_shims", "exprDataSig",
    "exprDataCallArity_exact", "exprData_ownership_mutant_rejected", "exprData_symbol_mutant_rejected",
    "exprData_admit_exact", "exprMkData_spec", "levelMkData_spec", "exprMkAppData_spec", "exprData_pure",
    "exprMkData_fields", "levelMkData_fields", "exprMkAppData_depth", "exprMkData_range_rejected",
    "exprMkData_nonscalar_rejected", "exprMkData_flag_rejected", "levelMkData_range_rejected",
    "levelMkData_nonscalar_rejected", "exprData_arity_rejected" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.ExprDataBridge." ++ n)

/-! ## Tables -/

#guard ExprDataSym.all.map ExprDataSym.shim ==
  ["lean_native_rt_expr_mk_data", "lean_native_rt_level_mk_data", "lean_native_rt_expr_mk_app_data"]
#guard ExprDataSym.all.all fun r => inInitRuntimeTable r.sym
-- M2: `lean_expr_data` and the binder variant are not runtime-table members.
#guard !inExprDataRuntimeTable "lean_expr_data" && !inInitRuntimeTable "lean_expr_mk_data_for_binder"
-- Disjoint from every earlier family.
#guard ExprDataSym.all.all fun r =>
  !inRuntimeTable r.sym && !inNatRuntimeTable r.sym && (StrSym.ofSym? r.sym).isNone &&
    (ArrSym.ofSym? r.sym).isNone && (BaSym.ofSym? r.sym).isNone && !inIntRuntimeTable r.sym &&
    !inMixHashRuntimeTable r.sym && !inReprNameRuntimeTable r.sym && !inConvBaEmptyRuntimeTable r.sym &&
    !inPanicRuntimeTable r.sym
#guard ExprDataSym.all.all fun r => (CbSym.all.find? (·.shim == r.shim)).isNone &&
  (RnSym.all.find? (·.shim == r.shim)).isNone && (PanicSym.all.find? (·.shim == r.shim)).isNone
#guard ExprDataSym.all.map exprDataSigBorrows == [List.replicate 7 false, List.replicate 4 false, [false, false]]
-- M1: ownership / reason mutants.
#guard exprDataCalleeAdmit? ``Lean.Expr.mkData (.runtimeTable "lean_expr_mk_data")
  (some [false, true, false, false, false, false, false]) == none
#guard exprDataCalleeAdmit? ``Lean.Level.mkData (.runtimeTable "lean_expr_mk_data")
  (some [false, false, false, false]) == none
#guard exprDataCalleeAdmit? ``Lean.Level.mkData (.leanBody) (some [false, false, false, false]) == none
#guard exprDataCalleeAdmit? ``Lean.Expr.mkAppData (.runtimeTable "lean_expr_mk_app_data")
  (some [false, false]) == some "lean_native_rt_expr_mk_app_data"
-- M2: name gate.
#guard [``Lean.Expr.data, ``Lean.Expr.mkDataForBinder, ``Lean.Expr.hash, ``Lean.Level.data].all
  fun n => (exprDataRuntimeCalleeShim? n).isNone && (exprDataRuntimeArity? n).isNone
#guard [``Lean.Expr.mkData, ``Lean.Level.mkData, ``Lean.Expr.mkAppData].all LeanNative.IR.libServedByShim
#guard !LeanNative.IR.libServedByShim ``Lean.Expr.mkDataForBinder

/-! ## Model -/

private def ok? (r : Except UBError (Val × HeapState)) : Option UInt64 :=
  match r with
  | .ok (.u64 w, _) => some w
  | _ => none

private def st0 : HeapState := HeapState.empty
private def emk (args : List Val) := ok? (ExprDataSym.exprMkData.sem .x86_64 args st0)
private def lmk (args : List Val) := ok? (ExprDataSym.levelMkData.sem .x86_64 args st0)
private def amk (args : List Val) := ok? (ExprDataSym.exprMkAppData.sem .x86_64 args st0)

-- Live values from the Lean implementation (the compiled `Expr.mkData` in this process).
#guard emk [.u64 0x123456789, .u64 (tagSmallWord 7), .u64 9, .u64 1, .u64 0, .u64 1, .u64 0] ==
  some (Lean.Expr.mkData 0x123456789 7 9 true false true false)
#guard emk [.u64 5, .u64 (tagSmallWord 3), .u64 2, .bool true, .bool false, .bool false, .bool true] ==
  some (Lean.Expr.mkData 5 3 2 true false false true)
#guard lmk [.u64 0xdeadbeefcafe, .u64 (tagSmallWord 12), .u64 1, .u64 1] ==
  some (Lean.Level.mkData 0xdeadbeefcafe 12 true true)
#guard amk [.u64 (Lean.Expr.mkData 1 2 3), .u64 (Lean.Expr.mkData 4 5 6 true)] ==
  some (Lean.Expr.mkAppData (Lean.Expr.mkData 1 2 3) (Lean.Expr.mkData 4 5 6 true))
-- M4: depth clamp at 255 (`d ≥ 255` and `254 + 1`).
#guard emk [.u64 0, .u64 (tagSmallWord 0), .u64 300, .u64 0, .u64 0, .u64 0, .u64 0] ==
  some (Lean.Expr.mkData 0 0 300)
#guard (emk [.u64 0, .u64 (tagSmallWord 0), .u64 300, .u64 0, .u64 0, .u64 0, .u64 0]).map
  (fun (w : UInt64) => (w >>> 32) &&& 255) == some 255
#guard (amk [.u64 (exprMkDataWord 0 0 255 0 0 0 0), .u64 (exprMkDataWord 0 0 255 0 0 0 0)]).map
  (fun (w : UInt64) => (w >>> 32) &&& 255) == some 255
#guard (amk [.u64 (exprMkDataWord 0 0 254 0 0 0 0), .u64 0]).map (fun (w : UInt64) => (w >>> 32) &&& 255) == some 255
#guard (amk [.u64 (exprMkDataWord 0 0 253 0 0 0 0), .u64 0]).map (fun (w : UInt64) => (w >>> 32) &&& 255) == some 254
-- M4: `looseBVarRange` is the max of both arguments, flags are or-ed.
#guard (amk [.u64 (exprMkDataWord 0 9 0 1 0 0 0), .u64 (exprMkDataWord 0 4 0 0 0 0 1)]).map
  (fun (w : UInt64) => (w >>> 44, (w >>> 40) &&& 15)) == some (9, 9)
-- M5: domain.
#guard emk [.u64 0, .u64 (tagSmallWord (2 ^ 20 - 1)), .u64 0, .u64 0, .u64 0, .u64 0, .u64 0] ==
  some (Lean.Expr.mkData 0 (2 ^ 20 - 1) 0)
#guard (emk [.u64 0, .u64 (tagSmallWord (2 ^ 20)), .u64 0, .u64 0, .u64 0, .u64 0, .u64 0]).isNone
#guard (emk [.u64 0, .objPtr 1, .u64 0, .u64 0, .u64 0, .u64 0, .u64 0]).isNone
#guard (emk [.u64 0, .u64 (tagSmallWord 0), .u64 (2 ^ 32), .u64 0, .u64 0, .u64 0, .u64 0]).isNone
#guard (emk [.u64 0, .u64 (tagSmallWord 0), .u64 0, .u64 2, .u64 0, .u64 0, .u64 0]).isNone
#guard (emk [.u64 0, .u64 (tagSmallWord 0), .u64 0, .u64 0, .u64 0, .u64 0, .u64 255]).isNone
#guard (lmk [.u64 0, .u64 (tagSmallWord (2 ^ 24)), .u64 0, .u64 0]).isNone
#guard lmk [.u64 0, .u64 (tagSmallWord (2 ^ 24 - 1)), .u64 0, .u64 0] == some (Lean.Level.mkData 0 (2 ^ 24 - 1))
#guard (lmk [.u64 0, .u64 (tagSmallWord 1), .u64 3, .u64 0]).isNone
-- M3: arity.
#guard (emk [.u64 0, .u64 (tagSmallWord 0), .u64 0, .u64 0, .u64 0, .u64 0]).isNone
#guard (lmk [.u64 0, .u64 (tagSmallWord 0), .u64 0, .u64 0, .u64 0]).isNone
#guard (amk [.u64 0, .u64 0, .u64 0]).isNone && (amk [.u64 0]).isNone

/-! ## End to end -/

#eval show CoreM Unit from do
  let env ← getEnv
  expect (initReasonOf env ``Lean.Expr.mkData == .runtimeTable "lean_expr_mk_data") "mkData reason"
  expect (initReasonOf env ``Lean.Level.mkData == .runtimeTable "lean_level_mk_data") "Level.mkData reason"
  expect (initReasonOf env ``Lean.Expr.mkAppData == .runtimeTable "lean_expr_mk_app_data") "mkAppData reason"
  expect (initReasonOf env ``Lean.Expr.mkDataForBinder != .runtimeTable "lean_expr_mk_data_for_binder")
    "Expr.mkDataForBinder not admitted"
  for (n, k) in [(``Lean.Expr.mkData, 7), (``Lean.Level.mkData, 4), (``Lean.Expr.mkAppData, 2)] do
    let some sig ← getImpureSignature? n | throwError "no signature for {n}"
    expect (sig.params.toList.map (·.borrow) == List.replicate k false) s!"{n} borrows"
  for (n, shim, k) in [(``eMk, "lean_native_rt_expr_mk_data", 7), (``lMk, "lean_native_rt_level_mk_data", 4),
      (``aMk, "lean_native_rt_expr_mk_app_data", 2)] do
    match ← ingestE n with
    | .error m => throwError s!"{n} rejected: {m}"
    | .ok (d, _) =>
      expect ((calls d.body).contains shim) s!"{n} calls {shim}: {calls d.body}"
      expect (callArgs shim d.body == [k]) s!"{n} passes {k} arguments"
      expect (d.retTy == .i64) s!"{n} returns uint64_t"
  -- `Expr.data` is now served by Slice 35 (`H3.2-STR-BASEIO-C12`, derived borrowed shim);
  -- `ExprDataLowering` itself still rejects it (`exprDataRuntimeCalleeShim? ``Lean.Expr.data == none`).
  match ← ingestE ``eDat with
  | .ok (d, _) => expect ((calls d.body).contains "lean_native_rt_expr_data") "eDat calls expr_data shim"
  | .error m => throwError s!"eDat rejected: {m}"

end LeanNative.Tests.H3ExprDataTests
