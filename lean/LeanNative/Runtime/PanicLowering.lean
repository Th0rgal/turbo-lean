import LeanNative.Runtime.PanicRuntime
import LeanNative.Runtime.InitCalls

/-!
# H3.2-PANIC bridge callee table (`docs/H3_RUNTIME_OBJECTS.md` §H3.2-PANIC)

`buildRealBridgeCtxM` records an admitted `panicCore` call as a `localCallees` entry
`panicCore ↦ lean_native_rt_panic_fn_borrowed` **and** an `erasedDropCallees` entry: the lowered
non-extern `.call shim … false` passes only the runtime (`.fvar`) arguments (`localCallArgs`), i.e.
the borrowed default and the owned message, the exact `lean.h` arity of `PanicSym.sem`.
`panicBridgeFuncTable` maps the shim to `PanicSym.sem`.

Admission (`panicCalleeAdmit?`) needs all three of: the closed table entry (the name is exactly
`panicCore`; `panic`, `panicWithPos`, `outOfBounds`, … are `leanBody` constants and stay library
copies or fail closed), the `runtime_table` reason for `lean_panic_fn_borrowed`, and runtime
(non-erased) borrow flags `[true, false]` (`@&inst`, owned `msg`). At the call site
(`checkImpureLetTypesM`) the call must pass exactly two runtime arguments and its result must be a
heap value (`.taggedPtr` / `.objPtr`): a `panicCore` whose result is an unboxed scalar stays
rejected. `checkPanicDefaultsM` additionally requires the default (first runtime argument) to be a
guaranteed `tobj`: only a `Nat` or `String` literal binder (or an alias of one) is admitted, because
the bridge lowers a nullary constructor to an untagged `0` and `box` of a scalar to the identity.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init` LCNF constant names to `PanicSym`. -/
def panicLCNFTable : List (Lean.Name × PanicSym) :=
  [ (``panicCore, .panicFnBorrowed) ]

/-- Look up the `PanicSym` of an `Init` LCNF constant (`none` = fail-closed). -/
def panicSymOfLCNFName? (n : Lean.Name) : Option PanicSym :=
  (panicLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted constant (`none` = fail-closed). -/
def panicRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (panicSymOfLCNFName? n).map PanicSym.shim

/-- Reference semantics of an admitted constant, on its runtime arguments only. -/
def panicRuntimeCalleeSem? (n : Lean.Name) : Option FnSem :=
  (panicSymOfLCNFName? n).map PanicSym.sem

/-- The `lean.h` arity of an admitted constant (`none` = not admitted). -/
def panicRuntimeArity? (n : Lean.Name) : Option Nat :=
  (panicSymOfLCNFName? n).map (·.sig.args.length)

/-- Arity gate: an admitted call passes exactly its `lean.h` arity in runtime arguments (after the
    erased drop). -/
def panicCallArityOk (n : Lean.Name) (runtimeArgs : Nat) : Bool :=
  match panicRuntimeArity? n with
  | some k => runtimeArgs == k
  | none => true

/-- Borrow flags the runtime (non-erased) parameters of the impure signature must carry. -/
def panicSigBorrows (r : PanicSym) : List Bool :=
  r.sig.args.map fun m => m == .borrowed

/-- Admission from environment facts: table entry, the `runtime_table` reason for its own symbol,
    and the exact `lean.h` borrow flags of the runtime parameters. -/
def panicCalleeAdmit? (n : Lean.Name) (reason : InitReason) (borrows? : Option (List Bool)) :
    Option String :=
  match panicSymOfLCNFName? n, borrows? with
  | some r, some bs =>
    if reason == .runtimeTable r.sym && bs == panicSigBorrows r then some r.shim else none
  | _, _ => none

/-- Result gate: only a heap (`tobj` / `obj`) result is admitted; an unboxed scalar `α` is not. -/
def panicRetTyOk : LNIRType → Bool
  | .taggedPtr | .objPtr => true
  | _ => false

/-- LNIR call table of the H3.2-PANIC shims. -/
def panicBridgeFuncTable : String → Option FnSem := fun s =>
  (PanicSym.all.find? (·.shim == s)).map PanicSym.sem

/-! ## H3.2-PANIC-DEFAULTS (Slice 31): the fused nullary-default callee

The trusted pre-pass `PanicNullaryFusion` rewrites `panicCore ◾ d msg`, with `d` bound to a
`cidx = 0` nullary constructor of heap type, to `panicNullaryCallee d msg` (runtime arguments only,
so no erased drop). The callee is a synthetic name (never an LCNF constant) served by the derived
shim `lean_native_rt_panic_fn_nullary` with semantics `rtPanicFnNullary`. -/

/-- Synthetic local-callee name of the fused nullary-default panic (never an LCNF constant). -/
def panicNullaryCallee : Lean.Name := `_lean_native.panic_nullary

/-- Shim of the fused callee (`none` = fail-closed). -/
def panicNullaryCalleeShim? (n : Lean.Name) : Option String :=
  if n == panicNullaryCallee then some panicNullaryShim else none

/-- Reference semantics of the fused callee. -/
def panicNullaryCalleeSem? (n : Lean.Name) : Option FnSem :=
  if n == panicNullaryCallee then some rtPanicFnNullary else none

/-- LNIR call table of the derived shim. -/
def panicNullaryBridgeFuncTable (s : String) : Option FnSem :=
  if s == panicNullaryShim then some rtPanicFnNullary else none

/-- Borrow flags of the derived shim (`b_lean_obj_arg` default, owned message). -/
def panicNullaryBorrows : List Bool := panicNullarySig.args.map fun m => m == .borrowed

/-- Fusion gate on the default constructor: nullary, constructor index `0`, no scalar fields. A
    `cidx > 0` constructor (`Option.some`-free `true`, `List.cons`-free tags) is never fused. -/
def panicNullaryCtorOk (cidx size usize ssize nargs : Nat) : Bool :=
  cidx == 0 && size == 0 && usize == 0 && ssize == 0 && nargs == 0

#guard panicNullaryCalleeShim? panicNullaryCallee == some "lean_native_rt_panic_fn_nullary"
#guard panicNullaryCalleeShim? ``panicCore == none
#guard panicNullaryBorrows == [true, false]
#guard panicNullaryCtorOk 0 0 0 0 0 && !panicNullaryCtorOk 1 0 0 0 0 && !panicNullaryCtorOk 0 0 0 0 1 &&
  !panicNullaryCtorOk 0 0 0 8 0

#guard panicCalleeAdmit? ``panicCore (.runtimeTable "lean_panic_fn_borrowed") (some [true, false]) ==
  some "lean_native_rt_panic_fn_borrowed"
#guard panicCalleeAdmit? ``panicCore (.runtimeTable "lean_panic_fn_borrowed") (some [false, false]) == none
#guard panicCalleeAdmit? ``panicCore (.runtimeTable "lean_panic_fn") (some [true, false]) == none
#guard panicCalleeAdmit? ``panic .leanBody (some [true, false]) == none
#guard panicCallArityOk ``panicCore 2 && !panicCallArityOk ``panicCore 3
#guard panicRetTyOk .taggedPtr && panicRetTyOk .objPtr && !panicRetTyOk .i64 && !panicRetTyOk .i8

end LeanNative.Runtime
