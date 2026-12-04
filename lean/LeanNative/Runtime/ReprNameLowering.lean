import LeanNative.Runtime.ReprNameRuntime
import LeanNative.Runtime.InitCalls

/-!
# H3.2-REPR-NAME bridge callee table (`docs/H3_RUNTIME_OBJECTS.md` §H3.2-REPR-NAME)

`buildRealBridgeCtxM` records an admitted call as a `localCallees` entry `fn ↦ r.shim`. The lowered
`.call shim … false` is non-extern, so `evalExpr` runs the `FuncTable` entry of `shim`;
`reprNameBridgeFuncTable` maps every shim to `RnSym.sem`.

Admission (`reprNameCalleeAdmit?`) needs all three of: the closed table entry, the
`runtime_table` reason for exactly `r.sym`, and impure-signature borrow flags equal to
`reprNameSigBorrows r` (the `lean.h` ownership). None of the five has an erased argument (impure
LCNF of the pinned `Init` passes exactly the `lean.h` arity, including the `Unit` of
`getNumBits`), so none is an `erasedDropCallees` entry. Every other constant is `none`
(fail-closed): `String.toUTF8`, `Nat.gcd`, `Lean.Name.hash`, …
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init` LCNF constant names to `RnSym`. -/
def reprNameLCNFTable : List (Lean.Name × RnSym) :=
  [ (``Nat.pow,                    .natPow)
  , (``String.ofList,              .stringMk)
  , (``USize.repr,                 .stringOfUSize)
  , (``Lean.Name.beq,              .nameEq)
  , (``System.Platform.getNumBits, .platformNBits)
  ]

/-- Look up the `RnSym` of an `Init` LCNF constant (`none` = fail-closed). -/
def reprNameSymOfLCNFName? (n : Lean.Name) : Option RnSym :=
  (reprNameLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted constant (`none` = fail-closed). -/
def reprNameRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (reprNameSymOfLCNFName? n).map RnSym.shim

/-- Reference semantics of an admitted constant. -/
def reprNameRuntimeCalleeSem? (arch : TargetArch) (n : Lean.Name) : Option FnSem :=
  (reprNameSymOfLCNFName? n).map (RnSym.sem arch)

/-- The `lean.h` arity of an admitted constant (`none` = not admitted). -/
def reprNameRuntimeArity? (n : Lean.Name) : Option Nat :=
  (reprNameSymOfLCNFName? n).map (·.sig.args.length)

/-- Arity gate: an admitted call passes exactly its `lean.h` arity in runtime arguments. -/
def reprNameCallArityOk (n : Lean.Name) (runtimeArgs : Nat) : Bool :=
  match reprNameRuntimeArity? n with
  | some k => runtimeArgs == k
  | none => true

/-- Borrow flags the impure signature must carry (`true` = `@&`, as in `lean.h`). -/
def reprNameSigBorrows (r : RnSym) : List Bool :=
  r.sig.args.map fun m => m == .borrowed

/-- Admission from environment facts: table entry, `runtime_table` reason for its own symbol and
    the exact `lean.h` borrow flags. -/
def reprNameCalleeAdmit? (n : Lean.Name) (reason : InitReason) (borrows? : Option (List Bool)) :
    Option String :=
  match reprNameSymOfLCNFName? n, borrows? with
  | some r, some bs =>
    if reason == .runtimeTable r.sym && bs == reprNameSigBorrows r then some r.shim else none
  | _, _ => none

/-- LNIR result type of the callee (`Name.beq` returns `uint8_t`, `Nat.pow`/`getNumBits` a
    `tobj`, the string producers a fresh `obj`). -/
def reprNameCalleeRetTy : RnSym → LNIRType
  | .natPow | .platformNBits => .taggedPtr
  | .stringMk | .stringOfUSize => .objPtr
  | .nameEq => .i8

/-- LNIR call table of the H3.2-REPR-NAME shims. -/
def reprNameBridgeFuncTable (arch : TargetArch) : String → Option FnSem := fun s =>
  (RnSym.all.find? (·.shim == s)).map (RnSym.sem arch)

#guard reprNameCalleeAdmit? ``Nat.pow (.runtimeTable "lean_nat_pow") (some [true, true]) ==
  some "lean_native_rt_nat_pow"
#guard reprNameCalleeAdmit? ``Nat.pow (.runtimeTable "lean_nat_pow") (some [false, true]) == none
#guard reprNameCalleeAdmit? ``String.toUTF8 (.runtimeTable "lean_string_to_utf8") (some [false]) == none
#guard reprNameCallArityOk ``System.Platform.getNumBits 1 && !reprNameCallArityOk ``System.Platform.getNumBits 0

end LeanNative.Runtime
