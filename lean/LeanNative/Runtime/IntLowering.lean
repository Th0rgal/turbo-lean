import LeanNative.Runtime.IntRuntime

/-!
# H3.2-INT bridge callee table (`docs/H3_RUNTIME_OBJECTS.md` §6.3)

`buildRealBridgeCtxM` records each admitted `Int` call as a `localCallees` entry `fn ↦ shim`. The
lowered `.call shim … false` is non-extern, so `evalExpr` runs the `FuncTable` entry of `shim`;
`intBridgeFuncTable` maps every shim to its reference semantics. None of the six entries has an
erased argument (impure LCNF passes exactly the `lean.h` arity), so none is an `erasedDropCallees`
entry. `Int.neg`, `Int.mul`, `Int.natAbs`, `Int.toNat`, `Int.div`/`mod` and every fixed-width signed
type stay rejected (`intLCNF_closed`).
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init` LCNF constant names to `IntSym`. -/
def intLCNFTable : List (Lean.Name × IntSym) :=
  [ (``Int.ofNat, .natToInt)
  , (``Int.add,   .add)
  , (``Int.sub,   .sub)
  , (``Int.decEq, .decEq)
  , (``Int.decLt, .decLt)
  , (``Int.decLe, .decLe)
  ]

/-- Look up the `IntSym` of an `Init` LCNF constant (`none` = fail-closed). -/
def intSymOfLCNFName? (n : Lean.Name) : Option IntSym :=
  (intLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted `Int` operation (`none` = fail-closed). -/
def intRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (intSymOfLCNFName? n).map IntSym.shim

/-- Reference semantics of an admitted `Int` operation. -/
def intRuntimeCalleeSem? (arch : TargetArch) (n : Lean.Name) : Option FnSem :=
  (intSymOfLCNFName? n).map (IntSym.sem arch)

/-- The `lean.h` arity of an admitted `Int` operation (`none` = not admitted). -/
def intRuntimeArity? (n : Lean.Name) : Option Nat :=
  (intSymOfLCNFName? n).map (·.sig.args.length)

/-- Arity gate: an admitted call passes exactly its `lean.h` arity in runtime arguments. -/
def intCallArityOk (n : Lean.Name) (runtimeArgs : Nat) : Bool :=
  match intRuntimeArity? n with
  | some k => runtimeArgs == k
  | none => true

/-- LNIR call table of the `Int` shims. -/
def intBridgeFuncTable (arch : TargetArch) : String → Option FnSem := fun s =>
  (IntSym.all.find? (·.shim == s)).map (IntSym.sem arch)

end LeanNative.Runtime
