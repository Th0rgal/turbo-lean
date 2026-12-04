import LeanNative.Runtime.ConvBaEmptyRuntime
import LeanNative.Runtime.InitCalls

/-!
# H3.2-CONV-BA-EMPTY bridge callee table (`docs/H3_RUNTIME_OBJECTS.md` §H3.2-CONV-BA-EMPTY)

`buildRealBridgeCtxM` records an admitted call as a `localCallees` entry `fn ↦ r.shim`. The lowered
`.call shim … false` is non-extern, so `evalExpr` runs the `FuncTable` entry of `shim`;
`convBaEmptyBridgeFuncTable` maps every shim to `CbSym.sem`.

Admission (`convBaEmptyCalleeAdmit?`) needs all three of: the closed table entry, the
`runtime_table` reason for exactly `r.sym`, and impure-signature borrow flags equal to
`convBaEmptySigBorrows r` (the `lean.h` ownership: the scalar conversions own nothing, the
capacity of `emptyWithCapacity` is `@&`). The derived `ByteArray.empty` entry instead needs the
`leanBody` reason and a parameterless signature. None of the four has an erased argument, so none is an
`erasedDropCallees` entry. Every other constant is `none` (fail-closed): `UInt16.toNat`,
`ByteArray.push`, `ByteArray.mk`, `Array.range`, …

`ByteArray.empty` is a `leanBody` constant (`emptyWithCapacity 0`) that a library copy cannot
serve (a copy may not return a `ByteArray`), so it calls the derived `byte_array_empty` shim.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init` LCNF constant names to `CbSym`. -/
def convBaEmptyLCNFTable : List (Lean.Name × CbSym) :=
  [ (``UInt8.toNat,                 .uint8ToNat)
  , (``UInt32.toNat,                .uint32ToNat)
  , (``ByteArray.emptyWithCapacity, .mkEmptyByteArray)
  , (``ByteArray.empty,             .byteArrayEmpty)
  ]

/-- Look up the `CbSym` of an `Init` LCNF constant (`none` = fail-closed). -/
def convBaEmptySymOfLCNFName? (n : Lean.Name) : Option CbSym :=
  (convBaEmptyLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted constant (`none` = fail-closed). -/
def convBaEmptyRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (convBaEmptySymOfLCNFName? n).map CbSym.shim

/-- Reference semantics of an admitted constant. -/
def convBaEmptyRuntimeCalleeSem? (arch : TargetArch) (n : Lean.Name) : Option FnSem :=
  (convBaEmptySymOfLCNFName? n).map (CbSym.sem arch)

/-- The `lean.h` arity of an admitted constant (`none` = not admitted). -/
def convBaEmptyRuntimeArity? (n : Lean.Name) : Option Nat :=
  (convBaEmptySymOfLCNFName? n).map (·.sig.args.length)

/-- Arity gate: an admitted call passes exactly its `lean.h` arity in runtime arguments. -/
def convBaEmptyCallArityOk (n : Lean.Name) (runtimeArgs : Nat) : Bool :=
  match convBaEmptyRuntimeArity? n with
  | some k => runtimeArgs == k
  | none => true

/-- Borrow flags the impure signature must carry (`true` = `@&`, as in `lean.h`). -/
def convBaEmptySigBorrows (r : CbSym) : List Bool :=
  r.sig.args.map fun m => m == .borrowed

/-- The `initReasonOf` fact an admitted constant must carry: its own `lean.h` symbol, or `leanBody`
    for the derived `ByteArray.empty`. -/
def convBaEmptyReason (r : CbSym) : InitReason :=
  if r.isDerived then .leanBody else .runtimeTable r.sym

/-- Admission from environment facts: table entry, expected reason (`convBaEmptyReason`) and the
    exact `lean.h` borrow flags. -/
def convBaEmptyCalleeAdmit? (n : Lean.Name) (reason : InitReason) (borrows? : Option (List Bool)) :
    Option String :=
  match convBaEmptySymOfLCNFName? n, borrows? with
  | some r, some bs =>
    if reason == convBaEmptyReason r && bs == convBaEmptySigBorrows r then some r.shim else none
  | _, _ => none

/-- LNIR result type of the callee (the `Nat` results are `tagged`/`tobj`, the byte array a fresh
    `obj`). -/
def convBaEmptyCalleeRetTy : CbSym → LNIRType
  | .uint8ToNat | .uint32ToNat => .taggedPtr
  | .mkEmptyByteArray | .byteArrayEmpty => .objPtr

/-- LNIR call table of the H3.2-CONV-BA-EMPTY shims. -/
def convBaEmptyBridgeFuncTable (arch : TargetArch) : String → Option FnSem := fun s =>
  (CbSym.all.find? (·.shim == s)).map (CbSym.sem arch)

#guard convBaEmptyCalleeAdmit? ``UInt8.toNat (.runtimeTable "lean_uint8_to_nat") (some [false]) ==
  some "lean_native_rt_uint8_to_nat"
#guard convBaEmptyCalleeAdmit? ``ByteArray.emptyWithCapacity (.runtimeTable "lean_mk_empty_byte_array")
  (some [false]) == none
#guard convBaEmptyCalleeAdmit? ``UInt16.toNat (.runtimeTable "lean_uint16_to_nat") (some [false]) == none
#guard convBaEmptyCalleeAdmit? ``ByteArray.empty .leanBody (some []) == some "lean_native_rt_byte_array_empty"
#guard convBaEmptyCalleeAdmit? ``ByteArray.empty (.runtimeTable "lean_byte_array_empty") (some []) == none
#guard convBaEmptyCallArityOk ``UInt32.toNat 1 && !convBaEmptyCallArityOk ``UInt32.toNat 2

end LeanNative.Runtime
