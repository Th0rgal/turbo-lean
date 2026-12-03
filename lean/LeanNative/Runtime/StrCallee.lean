import LeanNative.Runtime.String
import LeanNative.Runtime.InitCalls

/-!
# H3.2-X Slice 10a′: `String` runtime calls as bridge callees

An admitted `String` operation (`strLCNFTable`) is a local callee `fn ↦ r.shim` of the
H3.2-S1 forwarder `lean_native_rt_string_*` (`StrSym.cDef`), called with all of its arguments.
`strCalleeSem` is the reference semantics in the LNIR value encoding of the lowered call:

* `length` / `utf8ByteSize` return `lean_obj_res`, a boxed small `Nat`: the tagged word
  `tagSmallWord n` (`lean_box`), only for `n ≤ maxSmallNat arch` (fail-closed otherwise);
* `decEq` / `decLt` return `uint8_t`: the word `0`/`1` (`i8`);
* `hash` returns `uint64_t` (the opaque oracle `StrOracle.hashStr`);
* `append` (`owned`, `borrowed`) and `push` (`owned`, `uint32_t`) return a fresh owned object.

`StrSym.sem` (the runtime-table model) is unchanged. `strSigBorrows` is the argument
ownership the impure signature of the caller's callee must match (`buildRealBridgeCtxM`).
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init` LCNF constant names to `StrSym`. -/
def strLCNFTable : List (Lean.Name × StrSym) :=
  [ (``String.utf8ByteSize,    .utf8ByteSize)
  , (``String.append,          .append)
  , (``String.Internal.append, .append)
  , (``String.decidableLT,     .decLt)
  , (``String.decEq,           .decEq)
  , (``String.length,          .length)
  , (``String.Internal.length, .length)
  , (``String.hash,            .hash)
  , (``String.push,            .push)
  ]

/-- Look up the `StrSym` of an `Init` LCNF constant (`none` = fail-closed). -/
def strSymOfLCNFName? (n : Lean.Name) : Option StrSym :=
  (strLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- `lean_box` of a `Nat` result as a tagged small word (`ArrayRuntime.boxSize`). -/
def strBoxNat (arch : TargetArch) (n : Nat) : Except UBError Val :=
  if n ≤ maxSmallNat arch then .ok (.u64 (tagSmallWord n))
  else .error (.arithmeticOverflow "string size exceeds small nat")

/-- A `uint8_t` boolean result. -/
def strU8Bool (b : Bool) : Val := .u64 (if b then 1 else 0)

/-- Callee semantics of a `String` operation in the LNIR value encoding. -/
def strCalleeSem (arch : TargetArch) (o : StrOracle) : StrSym → FnSem
  | .length, [a], st => StrSym.withStr st a fun s => (strBoxNat arch (utf8Layout s).length).map (·, st)
  | .utf8ByteSize, [a], st =>
    StrSym.withStr st a fun s => (strBoxNat arch ((utf8Layout s).size - 1)).map (·, st)
  | .decEq, args, st =>
    match StrSym.sem o .decEq args st with
    | .ok (.bool b, st') => .ok (strU8Bool b, st')
    | .ok _ => .error (.typeError "lean_string_dec_eq: bad result")
    | .error e => .error e
  | .decLt, args, st =>
    match StrSym.sem o .decLt args st with
    | .ok (.bool b, st') => .ok (strU8Bool b, st')
    | .ok _ => .error (.typeError "lean_string_dec_lt: bad result")
    | .error e => .error e
  | r, args, st => StrSym.sem o r args st

/-- LNIR result type of the callee (the `lean.h` return in the LNIR encoding). -/
def strCalleeRetTy : StrSym → LNIRType
  | .append | .push => .objPtr
  | .length | .utf8ByteSize => .taggedPtr
  | .decEq | .decLt => .i8
  | .hash => .i64

/-- Borrow flags of the `lean.h` arguments (`b_lean_obj_arg` ↦ `true`). -/
def strSigBorrows (r : StrSym) : List Bool :=
  r.sig.args.map fun m => m == .borrowed

/-- Shim of an admitted `String` operation (`none` = fail-closed). -/
def strRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (strSymOfLCNFName? n).map StrSym.shim

/-- Reference semantics of an admitted `String` operation. -/
def strRuntimeCalleeSem? (arch : TargetArch) (o : StrOracle) (n : Lean.Name) : Option FnSem :=
  (strSymOfLCNFName? n).map (strCalleeSem arch o)

/-- The `lean.h` arity of an admitted `String` operation. -/
def strRuntimeArity? (n : Lean.Name) : Option Nat :=
  (strSymOfLCNFName? n).map (·.sig.args.length)

/-- Arity gate: an admitted call passes exactly its `lean.h` arity; other names are unconstrained. -/
def strCallArityOk (n : Lean.Name) (args : Nat) : Bool :=
  match strRuntimeArity? n with
  | some k => args == k
  | none => true

/-- Admission of a `String` callee from the environment facts: the closed table entry, the
    `runtime_table` reason for its own symbol, and the exact borrow flags of its impure signature. -/
def strCalleeAdmit? (n : Lean.Name) (reason : InitReason) (borrows? : Option (List Bool)) :
    Option String :=
  match strSymOfLCNFName? n, borrows? with
  | some r, some bs =>
    if reason == .runtimeTable r.sym && bs == strSigBorrows r then some r.shim else none
  | _, _ => none

/-- LNIR call table of the `String` shims. -/
def strBridgeFuncTable (arch : TargetArch) (o : StrOracle) : String → Option FnSem := fun s =>
  (StrSym.all.find? (·.shim == s)).map (strCalleeSem arch o)

end LeanNative.Runtime
