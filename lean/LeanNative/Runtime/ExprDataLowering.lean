import LeanNative.Runtime.ExprDataRuntime
import LeanNative.Runtime.InitCalls

/-!
# H3.2-EXPRDATA bridge callee table (`docs/H3_RUNTIME_OBJECTS.md` §H3.2-EXPRDATA)

`buildRealBridgeCtxM` records an admitted call as a `localCallees` entry `fn ↦ r.shim`. The lowered
`.call shim … false` is non-extern, so `evalExpr` runs the `FuncTable` entry of `shim`;
`exprDataBridgeFuncTable` maps every shim to `ExprDataSym.sem`.

Admission (`exprDataCalleeAdmit?`) needs all three of: the closed table entry, the `runtime_table`
reason for exactly `r.sym` (`inExprDataRuntimeTable` is part of `inInitRuntimeTable`), and impure
borrow flags equal to `exprDataSigBorrows r` (every argument owned: the `Nat` is consumed, the rest
are unboxed). None of the three has an erased argument, so none is an `erasedDropCallees` entry.
At the call site (`checkImpureLetTypesM`) the call must pass exactly the C arity and its result
must be an unboxed `UInt64` (`.i64`). Every other constant is `none` (fail-closed), in particular
`Lean.Expr.data` (owned in `lean.h`, borrowed in Lean) and `Lean.Expr.mkDataForBinder`.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from LCNF constant names to `ExprDataSym`. -/
def exprDataLCNFTable : List (Lean.Name × ExprDataSym) :=
  [ (``Lean.Expr.mkData,    .exprMkData)
  , (``Lean.Level.mkData,   .levelMkData)
  , (``Lean.Expr.mkAppData, .exprMkAppData)
  ]

/-- Look up the `ExprDataSym` of an LCNF constant (`none` = fail-closed). -/
def exprDataSymOfLCNFName? (n : Lean.Name) : Option ExprDataSym :=
  (exprDataLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted constant (`none` = fail-closed). -/
def exprDataRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (exprDataSymOfLCNFName? n).map ExprDataSym.shim

/-- Reference semantics of an admitted constant. -/
def exprDataRuntimeCalleeSem? (arch : TargetArch) (n : Lean.Name) : Option FnSem :=
  (exprDataSymOfLCNFName? n).map (ExprDataSym.sem arch)

/-- The C arity of an admitted constant (`none` = not admitted). -/
def exprDataRuntimeArity? (n : Lean.Name) : Option Nat :=
  (exprDataSymOfLCNFName? n).map (·.sig.args.length)

/-- Arity gate: an admitted call passes exactly its C arity. -/
def exprDataCallArityOk (n : Lean.Name) (runtimeArgs : Nat) : Bool :=
  match exprDataRuntimeArity? n with
  | some k => runtimeArgs == k
  | none => true

/-- Borrow flags the impure signature must carry (all `false`: nothing is `@&`). -/
def exprDataSigBorrows (r : ExprDataSym) : List Bool :=
  r.sig.args.map fun m => m == .borrowed

/-- Admission from environment facts: table entry, `runtime_table` reason for `r.sym`, exact borrows. -/
def exprDataCalleeAdmit? (n : Lean.Name) (reason : InitReason) (borrows? : Option (List Bool)) :
    Option String :=
  match exprDataSymOfLCNFName? n, borrows? with
  | some r, some bs =>
    if reason == .runtimeTable r.sym && bs == exprDataSigBorrows r then some r.shim else none
  | _, _ => none

/-- LNIR result type of every callee: an unboxed `uint64_t`. -/
def exprDataCalleeRetTy (_ : ExprDataSym) : LNIRType := .i64

/-- LNIR call table of the H3.2-EXPRDATA shims. -/
def exprDataBridgeFuncTable (arch : TargetArch) : String → Option FnSem := fun s =>
  (ExprDataSym.all.find? (·.shim == s)).map (ExprDataSym.sem arch)

#guard exprDataCalleeAdmit? ``Lean.Expr.mkData (.runtimeTable "lean_expr_mk_data")
  (some [false, false, false, false, false, false, false]) == some "lean_native_rt_expr_mk_data"
#guard exprDataCalleeAdmit? ``Lean.Expr.mkData (.externNotInTable "lean_expr_mk_data")
  (some [false, false, false, false, false, false, false]) == none
#guard exprDataCalleeAdmit? ``Lean.Expr.data (.runtimeTable "lean_expr_data") (some [true]) == none
#guard exprDataCallArityOk ``Lean.Expr.mkAppData 2 && !exprDataCallArityOk ``Lean.Expr.mkAppData 3

end LeanNative.Runtime
