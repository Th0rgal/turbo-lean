import LeanNative.Runtime.StrExtRuntime
import LeanNative.Runtime.InitCalls

/-!
# H3.2-STR-BASEIO-C12 (Slice 35) bridge callee table (`docs/H3_RUNTIME_OBJECTS.md`)

`buildRealBridgeCtxM` records an admitted Slice 35 call as a `localCallees` entry `fn ↦ r.shim`,
and adds `fn` to `erasedDropCallees` iff `strExtDropsErased r = true` (the 6 entries that carry
erased proof / type / `lcVoid` parameters in impure LCNF: `memcmpStr`, `IO.monoMsNow`,
`IO.monoNanosNow`, `String.getUTF8Byte`, `Array.get!Internal`, `Char.ofNatAux`).

Admission (`strExtCalleeAdmit?`) requires all of:
1. membership in the closed 20-entry `strExtLCNFTable`,
2. exact `InitReason`: `.runtimeTable r.sym`,
3. exact pinned `v4.35.0` impure signature shape `(isErased, borrow, isVoid)` matching
   `strExtSigParamsOk r paramInfo`.

Target/safety gates in `RealBridgeCtxAndSlices.lean`:
- `strExtHostedOnly r = true` (`IO.monoMsNow`, `IO.monoNanosNow`,
  `System.Platform.Internal.getHardwareConcurrency`, `ByteArray.get!`): rejected on freestanding
  embedded targets (`!arch.isFreestandingEmbedded`).
- `strExtNeedsBoxedBa r = true` (`ByteArray.get!`): additionally requires `!sliceInScope` so a
  `.sarray .i8` slice can never reach a boxed `lean_object *` forwarder.
- `strExtChecksPanicDefault r = true` (`Array.get!Internal`): gated by `checkPanicDefaultsM`
  (first runtime argument `def_val` must be a guaranteed `tobj`/`obj`, never an untagged nullary
  constructor or `.box`ed scalar) and `!codeUnboxes` (rejecting scalar-element arrays whose
  result is unboxed).
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init`/`Lean` LCNF constant names to `StrExtSym` (20 entries).
    Deferred Batch-2 symbols (`IO.getStdout`, `IO.getStderr`, `Runtime.markPersistent`,
    `ByteArray.mk`, `ByteArray.data`, `String.toList`, `ptrAddrUnsafe`) stay excluded. -/
def strExtLCNFTable : List (Lean.Name × StrExtSym) :=
  [ (``String.Internal.isEmpty,                         .stringIsEmpty)
  , (``String.Internal.foldl,                           .stringFoldl)
  , (``String.extract,                                  .stringUtf8ExtractFast)
  , (``String.Pos.Raw.extract,                          .stringUtf8Extract)
  , (``String.Pos.Raw.get,                              .stringUtf8Get)
  , (``String.Pos.Raw.next,                             .stringUtf8Next)
  , (``String.Pos.Raw.set,                              .stringUtf8Set)
  , (``String.Slice.Pattern.Internal.memcmpStr,         .stringMemcmp)
  , (``String.compare,                                  .stringCompare)
  , (``Nat.gcd,                                         .natGcd)
  , (``IO.monoMsNow,                                    .ioMonoMsNow)
  , (``IO.monoNanosNow,                                 .ioMonoNanosNow)
  , (``System.Platform.Internal.getHardwareConcurrency, .getHardwareConcurrency)
  , (``String.Pos.Raw.atEnd,                            .stringUtf8AtEnd)
  , (``String.getUTF8Byte,                              .stringGetByteFast)
  , (``Lean.Expr.data,                                  .exprData)
  , (``ByteArray.get!,                                  .byteArrayGet)
  , (``Array.get!Internal,                              .arrayGet)
  , (``Char.ofNatAux,                                   .uint32OfNat)
  , (``UInt32.ofBitVec,                                 .uint32OfNatMk)
  ]

/-- Look up the `StrExtSym` of an LCNF constant (`none` = fail-closed). -/
def strExtSymOfLCNFName? (n : Lean.Name) : Option StrExtSym :=
  (strExtLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted constant (`none` = fail-closed). -/
def strExtRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (strExtSymOfLCNFName? n).map StrExtSym.shim

/-- Reference semantics of an admitted constant (on its runtime arguments). -/
def strExtRuntimeCalleeSem? (arch : TargetArch) (o : StrExtOracle := {}) (n : Lean.Name) :
    Option FnSem :=
  (strExtSymOfLCNFName? n).map (StrExtSym.sem arch o)

/-- Runtime C arity of an admitted constant (`none` = not admitted). -/
def strExtRuntimeArity? (n : Lean.Name) : Option Nat :=
  (strExtSymOfLCNFName? n).map (·.sig.args.length)

/-- Shape of erased / void parameters in impure LCNF. -/
inductive StrExtErasedShape where
  /-- No erased or void parameters: total LCNF arity == C runtime arity. -/
  | none
  /-- One trailing erased proof parameter (`String.getUTF8Byte`, `Char.ofNatAux`). -/
  | trailing1
  /-- Two trailing erased proof parameters (`String.Slice.Pattern.Internal.memcmpStr`). -/
  | trailing2
  /-- One leading erased type parameter (`Array.get!Internal`). -/
  | leading1
  /-- One `lcVoid` world parameter passed as `.erased` at call sites (`IO.monoMsNow`, `IO.monoNanosNow`). -/
  | voidWorld
  deriving Repr, DecidableEq, Inhabited

def strExtErasedShape : StrExtSym → StrExtErasedShape
  | .stringGetByteFast | .uint32OfNat => .trailing1
  | .stringMemcmp                     => .trailing2
  | .arrayGet                         => .leading1
  | .ioMonoMsNow | .ioMonoNanosNow    => .voidWorld
  | _                                 => .none

/-- Whether the callee enters `erasedDropCallees` so `localCallArgs` passes only runtime args. -/
def strExtDropsErased (r : StrExtSym) : Bool :=
  strExtErasedShape r != .none

/-- Whether the callee is hosted-only (`!arch.isFreestandingEmbedded`). -/
def strExtHostedOnly : StrExtSym → Bool
  | .ioMonoMsNow | .ioMonoNanosNow | .getHardwareConcurrency | .byteArrayGet => true
  | _ => false

/-- Whether the callee consumes a boxed `ByteArray` and must be suppressed when `sliceInScope`. -/
def strExtNeedsBoxedBa : StrExtSym → Bool
  | .byteArrayGet => true
  | _ => false

/-- Whether the callee's first runtime argument is a panic default gated by `checkPanicDefaultsM`
    and `!codeUnboxes` (`Array.get!Internal`). -/
def strExtChecksPanicDefault : StrExtSym → Bool
  | .arrayGet => true
  | _ => false

/-- Expected impure-LCNF borrow flags of the runtime parameters.
    Matches `r.sig.args` (`b_lean_obj_arg ↦ true`) everywhere except `String.getUTF8Byte`, where
    pinned `v4.35.0` omits `@&` on the bounded scalar position `p : String.Pos.Raw` (`< rawEndPos`,
    so `p` is guaranteed scalar and `lean_string_get_byte_fast` only unboxes it). -/
def strExtExpectedRtBorrows : StrExtSym → List Bool
  | .stringGetByteFast => [true, false]
  | r => r.sig.args.map fun m => m == .borrowed

/-- Exact expected `(isErased, borrow, isVoid)` parameter shape of the impure signature. -/
def strExtSigParamsOk (r : StrExtSym) (paramInfo : List (Bool × Bool × Bool)) : Bool :=
  let rt := (strExtExpectedRtBorrows r).map fun b => (false, b, false)
  match strExtErasedShape r with
  | .none => paramInfo == rt
  | .trailing1 =>
    paramInfo.length == rt.length + 1 &&
      paramInfo.take rt.length == rt &&
      match paramInfo.getLast? with
      | some (true, _, false) => true
      | _ => false
  | .trailing2 =>
    paramInfo.length == rt.length + 2 &&
      paramInfo.take rt.length == rt &&
      match paramInfo.drop rt.length with
      | [(true, _, false), (true, _, false)] => true
      | _ => false
  | .leading1 =>
    paramInfo.length == rt.length + 1 &&
      paramInfo.drop 1 == rt &&
      match paramInfo.head? with
      | some (true, _, false) => true
      | _ => false
  | .voidWorld =>
    paramInfo == [(false, false, true)]

/-- Call-site argument gate: verifies exact runtime argument count, total argument count, and
    the exact positions of erased arguments (`firstErased`, `lastErased`, `secondLastErased`). -/
def strExtCallArgsOk (n : Lean.Name) (totalArgs runtimeArgs : Nat)
    (firstErased lastErased secondLastErased : Bool) : Bool :=
  match strExtSymOfLCNFName? n with
  | none => true
  | some r =>
    let k := r.sig.args.length
    match strExtErasedShape r with
    | .none      => runtimeArgs == k && totalArgs == k
    | .trailing1 => runtimeArgs == k && totalArgs == k + 1 && lastErased
    | .trailing2 => runtimeArgs == k && totalArgs == k + 2 && lastErased && secondLastErased
    | .leading1  => runtimeArgs == k && totalArgs == k + 1 && firstErased
    | .voidWorld => runtimeArgs == 0 && totalArgs == 1 && lastErased

/-- Admission from environment facts: closed table entry, exact `.runtimeTable r.sym` reason,
    and exact impure signature `(isErased, borrow, isVoid)` shape. -/
def strExtCalleeAdmit? (n : Lean.Name) (reason : InitReason)
    (paramInfo? : Option (List (Bool × Bool × Bool))) : Option String :=
  match strExtSymOfLCNFName? n, paramInfo? with
  | some r, some ps =>
    if reason == .runtimeTable r.sym && strExtSigParamsOk r ps then some r.shim else none
  | _, _ => none

/-- Exact LNIR result type of each Slice 35 callee. -/
def strExtCalleeRetTy : StrExtSym → LNIRType
  | .stringFoldl | .stringUtf8ExtractFast | .stringUtf8Extract | .stringUtf8Set => .objPtr
  | .stringUtf8Next | .natGcd | .ioMonoMsNow | .ioMonoNanosNow | .arrayGet => .taggedPtr
  | .stringIsEmpty | .stringMemcmp | .stringCompare | .stringUtf8AtEnd
  | .stringGetByteFast | .byteArrayGet => .i8
  | .stringUtf8Get | .getHardwareConcurrency | .uint32OfNat | .uint32OfNatMk => .i32
  | .exprData => .i64

/-- LNIR call table of the Slice 35 (`H3.2-STR-BASEIO-C12`) shims. -/
def strExtBridgeFuncTable (arch : TargetArch) (o : StrExtOracle := {}) : String → Option FnSem :=
  fun s => (StrExtSym.all.find? (·.shim == s)).map (StrExtSym.sem arch o)

#guard strExtLCNFTable.length == 20
#guard strExtCalleeAdmit? ``String.Internal.isEmpty (.runtimeTable "lean_string_isempty")
  (some [(false, false, false)]) == some "lean_native_rt_string_isempty"
#guard strExtCalleeAdmit? ``String.Internal.isEmpty (.runtimeTable "lean_string_isempty")
  (some [(false, true, false)]) == none
#guard strExtCalleeAdmit? ``String.Pos.Raw.set (.runtimeTable "lean_string_utf8_set")
  (some [(false, false, false), (false, true, false), (false, false, false)]) ==
  some "lean_native_rt_string_utf8_set"
#guard strExtCalleeAdmit? ``String.Slice.Pattern.Internal.memcmpStr (.runtimeTable "lean_string_memcmp")
  (some [(false, true, false), (false, true, false), (false, true, false),
         (false, true, false), (false, true, false), (true, false, false), (true, false, false)]) ==
  some "lean_native_rt_string_memcmp"
#guard strExtCalleeAdmit? ``IO.monoMsNow (.runtimeTable "lean_io_mono_ms_now")
  (some [(false, false, true)]) == some "lean_native_rt_io_mono_ms_now"
#guard strExtCalleeAdmit? ``IO.monoMsNow (.runtimeTable "lean_io_mono_ms_now")
  (some [(false, false, false)]) == none
#guard strExtCalleeAdmit? ``Array.get!Internal (.runtimeTable "lean_array_get")
  (some [(true, false, false), (false, true, false), (false, true, false), (false, true, false)]) ==
  some "lean_native_rt_array_get"
#guard strExtCalleeAdmit? ``Lean.Expr.data (.runtimeTable "lean_expr_data")
  (some [(false, true, false)]) == some "lean_native_rt_expr_data"
#guard strExtCalleeAdmit? ``Lean.Expr.data (.runtimeTable "lean_expr_data")
  (some [(false, false, false)]) == none
#guard strExtCalleeAdmit? ``UInt32.ofBitVec (.runtimeTable "lean_uint32_of_nat_mk")
  (some [(false, false, false)]) == some "lean_native_rt_uint32_of_nat_mk"
#guard strExtCalleeAdmit? ``UInt32.ofBitVec (.runtimeTable "lean_uint32_of_nat_mk")
  (some [(false, true, false)]) == none
#guard strExtRuntimeCalleeShim? ``IO.getStdout == none
#guard strExtRuntimeCalleeShim? ``IO.getStderr == none
#guard strExtRuntimeCalleeShim? ``String.toList == none
#guard strExtRuntimeCalleeShim? ``ptrAddrUnsafe == none

end LeanNative.Runtime
