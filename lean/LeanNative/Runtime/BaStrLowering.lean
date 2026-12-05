import LeanNative.Runtime.BaStrRuntime
import LeanNative.Runtime.InitCalls

/-!
# H3.2-BA-STR-PTR (Slice 33) bridge callee table (`docs/H3_RUNTIME_OBJECTS.md`)

`buildRealBridgeCtxM` records an admitted hosted `ByteArray` / `String` call as a `localCallees`
entry `fn ↦ r.shim`, and (for the three proof-bearing entries `String.ofByteArray`,
`String.decodeChar`/`String.Pos.Raw.get'`, `String.Pos.next`/`String.Pos.Raw.next'`) also adds
`fn` to `erasedDropCallees` so `localCallArgs` drops the trailing erased proof parameter.

Admission (`baStrCalleeAdmit?`) requires all of:
1. membership in the closed `baStrLCNFTable`,
2. the expected `InitReason` (`baStrReason r`: `.leanBody` for `ByteArray.isEmpty`,
   `.runtimeTable r.sym` for all other 8 entries),
3. exact impure signature shape `(isErased, borrow)` matching `r.sig.args` plus (iff
   `baStrHasTrailingErasedProof r`) exactly one trailing erased proof parameter `h : lcErased`.

For every `ByteArray`-involving entry (`baStrNeedsBoxedBa r = true`), `buildRealBridgeCtxM`
additionally requires `!sliceInScope && !arch.isFreestandingEmbedded` so a `.sarray .i8` slice can
never reach a boxed `lean_object *` forwarder; freestanding / Stage 1B slice `ByteArray.isEmpty`
is handled by the zero-copy slice length comparison (`normalizeSliceByteArrayIsEmpty`).
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init` LCNF constant names to `BaStrSym`.
    `ptrAddrUnsafe`, `String.toList`, and `Array.get!Internal` are intentionally excluded. -/
def baStrLCNFTable : List (Lean.Name × BaStrSym) :=
  [ (``ByteArray.push,         .byteArrayPush)
  , (``String.toUTF8,          .stringToUtf8)
  , (``ByteArray.copySlice,    .byteArrayCopySlice)
  , (``ByteArray.validateUTF8, .stringValidateUtf8)
  , (``String.ofByteArray,     .stringFromUtf8Unchecked)
  , (``ByteArray.set!,         .byteArraySet)
  , (``String.decodeChar,      .stringUtf8GetFast)
  , (``String.Pos.Raw.get',    .stringUtf8GetFast)
  , (``String.Pos.next,        .stringUtf8NextFast)
  , (``String.Pos.Raw.next',   .stringUtf8NextFast)
  , (``ByteArray.isEmpty,      .byteArrayIsEmpty)
  ]

/-- Look up the `BaStrSym` of an `Init` LCNF constant (`none` = fail-closed). -/
def baStrSymOfLCNFName? (n : Lean.Name) : Option BaStrSym :=
  (baStrLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted constant (`none` = fail-closed). -/
def baStrRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (baStrSymOfLCNFName? n).map BaStrSym.shim

/-- Reference semantics of an admitted constant (on its runtime arguments). -/
def baStrRuntimeCalleeSem? (arch : TargetArch) (n : Lean.Name) : Option FnSem :=
  (baStrSymOfLCNFName? n).map (BaStrSym.sem arch)

/-- Runtime C arity of an admitted constant (`none` = not admitted). -/
def baStrRuntimeArity? (n : Lean.Name) : Option Nat :=
  (baStrSymOfLCNFName? n).map (·.sig.args.length)

/-- Whether the LCNF constant carries a trailing erased proof parameter (`h : lcErased`) that
    must be present at the call site and dropped via `erasedDropCallees`. -/
def baStrHasTrailingErasedProof : BaStrSym → Bool
  | .stringFromUtf8Unchecked | .stringUtf8GetFast | .stringUtf8NextFast => true
  | _ => false

/-- Whether the entry consumes or returns a boxed `ByteArray` and must therefore be suppressed
    when `sliceInScope` is true (so `.sarray .i8` slices never reach a boxed forwarder). -/
def baStrNeedsBoxedBa : BaStrSym → Bool
  | .stringUtf8GetFast | .stringUtf8NextFast => false
  | _ => true

/-- Expected `InitReason`: `runtime_table` for the 8 foreign entries, `leanBody` for the derived
    `ByteArray.isEmpty`. -/
def baStrReason (r : BaStrSym) : InitReason :=
  match r.kind with
  | .derivedHeader => .leanBody
  | _ => .runtimeTable r.sym

/-- Expected borrow flags of the runtime parameters (`b_lean_obj_arg` ↦ `true`). -/
def baStrSigBorrows (r : BaStrSym) : List Bool :=
  r.sig.args.map fun m => m == .borrowed

/-- Exact expected `(isErased, borrow)` parameter shape of the impure signature.
    For proof-bearing entries, the trailing erased proof parameter (`isErased = true`) is required;
    its borrow flag is ignored because erased arguments are not passed at runtime. -/
def baStrSigParamsOk (r : BaStrSym) (paramInfo : List (Bool × Bool)) : Bool :=
  let expectedRt := baStrSigBorrows r
  if baStrHasTrailingErasedProof r then
    paramInfo.length == expectedRt.length + 1 &&
      (paramInfo.take expectedRt.length == expectedRt.map (false, ·)) &&
      match paramInfo.getLast? with
      | some (true, _) => true
      | _ => false
  else
    paramInfo == expectedRt.map (false, ·)

/-- Call-site argument gate: checks exact runtime argument count, total argument count, and (for
    proof-bearing entries) that the trailing call argument is erased (not a runtime `.fvar`). -/
def baStrCallArgsOk (n : Lean.Name) (totalArgs runtimeArgs : Nat) (lastArgIsErased : Bool) : Bool :=
  match baStrSymOfLCNFName? n with
  | none => true
  | some r =>
    let k := r.sig.args.length
    if baStrHasTrailingErasedProof r then
      runtimeArgs == k && totalArgs == k + 1 && lastArgIsErased
    else
      runtimeArgs == k && totalArgs == k

/-- Admission from environment facts: closed table entry, exact `baStrReason`, exact impure
    signature `(isErased, borrow)` shape (including trailing erased proof when required). -/
def baStrCalleeAdmit? (n : Lean.Name) (reason : InitReason)
    (paramInfo? : Option (List (Bool × Bool))) : Option String :=
  match baStrSymOfLCNFName? n, paramInfo? with
  | some r, some ps =>
    if reason == baStrReason r && baStrSigParamsOk r ps then some r.shim else none
  | _, _ => none

/-- Exact LNIR result type of each Slice 33 callee (`String.Pos.next` / `String.Pos.Raw.next'`
    return boxed `Nat`, i.e. `.taggedPtr`, never unboxed `.i64`). -/
def baStrCalleeRetTy : BaStrSym → LNIRType
  | .byteArrayPush | .stringToUtf8 | .byteArrayCopySlice | .stringFromUtf8Unchecked | .byteArraySet => .objPtr
  | .stringValidateUtf8 | .byteArrayIsEmpty => .i8
  | .stringUtf8GetFast => .i32
  | .stringUtf8NextFast => .taggedPtr

/-- LNIR call table of the Slice 33 (`H3.2-BA-STR-PTR`) shims. -/
def baStrBridgeFuncTable (arch : TargetArch) : String → Option FnSem := fun s =>
  (BaStrSym.all.find? (·.shim == s)).map (BaStrSym.sem arch)

#guard baStrCalleeAdmit? ``ByteArray.push (.runtimeTable "lean_byte_array_push")
  (some [(false, false), (false, false)]) == some "lean_native_rt_byte_array_push"
#guard baStrCalleeAdmit? ``ByteArray.copySlice (.runtimeTable "lean_byte_array_copy_slice")
  (some [(false, true), (false, false), (false, false), (false, false), (false, false), (false, false)]) ==
  some "lean_native_rt_byte_array_copy_slice"
#guard baStrCalleeAdmit? ``ByteArray.copySlice (.runtimeTable "lean_byte_array_copy_slice")
  (some [(false, false), (false, false), (false, false), (false, false), (false, false), (false, false)]) == none
#guard baStrCalleeAdmit? ``String.ofByteArray (.runtimeTable "lean_string_from_utf8_unchecked")
  (some [(false, false), (true, false)]) == some "lean_native_rt_string_from_utf8_unchecked"
#guard baStrCalleeAdmit? ``String.ofByteArray (.runtimeTable "lean_string_from_utf8_unchecked")
  (some [(false, false)]) == none
#guard baStrCalleeAdmit? ``String.decodeChar (.runtimeTable "lean_string_utf8_get_fast")
  (some [(false, true), (false, true), (true, false)]) == some "lean_native_rt_string_utf8_get_fast"
#guard baStrCalleeAdmit? ``String.Pos.next (.runtimeTable "lean_string_utf8_next_fast")
  (some [(false, true), (false, true), (true, false)]) == some "lean_native_rt_string_utf8_next_fast"
#guard baStrCalleeAdmit? ``ByteArray.isEmpty .leanBody
  (some [(false, true)]) == some "lean_native_rt_byte_array_is_empty"
#guard baStrCalleeAdmit? ``ByteArray.isEmpty (.runtimeTable "lean_byte_array_is_empty")
  (some [(false, true)]) == none
#guard baStrCalleeRetTy .stringUtf8NextFast == .taggedPtr
#guard baStrRuntimeCalleeShim? ``ptrAddrUnsafe == none
#guard baStrRuntimeCalleeShim? ``String.toList == none
#guard baStrRuntimeCalleeShim? ``Array.get!Internal == none

end LeanNative.Runtime
