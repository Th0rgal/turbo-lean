import LeanNative.Runtime.WaveBContainersRuntime
import LeanNative.Runtime.InitCalls

/-!
# H3.2-WAVE-B-CONTAINERS (Slice 39) bridge callee table (`docs/H3_RUNTIME_OBJECTS.md`)

`buildRealBridgeCtxM` records an admitted Wave B container call as a `localCallees` entry
`fn ↦ r.shim` (none of the 4 entries carry erased or `lcVoid` parameters).

Admission (`waveBCalleeAdmitOnArch?`) enforces ALL of:
1. **Condition 1 (Strictly 4 `ST`-pure shims)**: closed table `waveBLCNFTable` containing ONLY
   `String.toList`, `ByteArray.mk`, `ByteArray.data`, `ByteArray.beq`. Explicitly excludes
   `ByteArray.decEq`, `String.data`, `ST.Prim.*`, `BaseIO.asTask`, `IO.Promise.*`, `IO.wait`,
   `Task.*`, `ptrAddrUnsafe`, `Runtime.markPersistent`.
2. **Condition 5 (Hosted-only)**: `!arch.isFreestandingEmbedded` (entire family fails closed on
   freestanding/embedded targets).
3. **Conditions 3 & 4 (Slice 38 boxed representation)**: `allowStage1DHeap = true` (guarantees
   Slice 38 box-at-escape is active for `List Char` / boxed `Array UInt8` elements), AND
   `!sliceInScope` for `ByteArray.mk`, `ByteArray.data`, `ByteArray.beq` (`waveBNeedsBoxedBa`).
4. Exact `InitReason`: `.runtimeTable r.sym`.
5. Exact pinned `v4.35.0` impure signature `(isErased = false, borrow, isVoid = false)` matching
   `waveBSigParamsOk r paramInfo`.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init` LCNF constant names to `WaveBContainersSym`
    (strictly 4 `ST`-pure entries). -/
def waveBLCNFTable : List (Lean.Name × WaveBContainersSym) :=
  [ (``String.toList,  .stringData)
  , (``ByteArray.mk,   .byteArrayMk)
  , (``ByteArray.data, .byteArrayData)
  , (``ByteArray.beq,  .sarrayDecEq)
  ]

/-- Look up the `WaveBContainersSym` of an LCNF constant (`none` = fail-closed). -/
def waveBSymOfLCNFName? (n : Lean.Name) : Option WaveBContainersSym :=
  (waveBLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted constant (`none` = fail-closed). -/
def waveBRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (waveBSymOfLCNFName? n).map WaveBContainersSym.shim

/-- Reference semantics of an admitted constant. -/
def waveBRuntimeCalleeSem? (n : Lean.Name) : Option FnSem :=
  (waveBSymOfLCNFName? n).map WaveBContainersSym.sem

/-- Runtime C arity of an admitted constant (`none` = not admitted). -/
def waveBRuntimeArity? (n : Lean.Name) : Option Nat :=
  (waveBSymOfLCNFName? n).map (·.sig.args.length)

/-- Condition 4: entries that consume or return a boxed `ByteArray` and must therefore be suppressed
    when `sliceInScope` is true. -/
def waveBNeedsBoxedBa : WaveBContainersSym → Bool
  | .stringData => false
  | .byteArrayMk | .byteArrayData | .sarrayDecEq => true

/-- Condition 5: every Wave B entry requires hosted `libleanshared` (`!arch.isFreestandingEmbedded`). -/
def waveBHostedOnly (_ : WaveBContainersSym) : Bool := true

/-- Exact expected impure-LCNF borrow flags of the runtime parameters (`b_lean_obj_arg` ↦ `true`). -/
def waveBExpectedBorrows (r : WaveBContainersSym) : List Bool :=
  r.sig.args.map fun m => m == .borrowed

/-- Exact expected `(isErased, borrow, isVoid)` parameter shape of the impure signature.
    None of the 4 Wave B entries carry erased or `lcVoid` parameters. -/
def waveBSigParamsOk (r : WaveBContainersSym) (paramInfo : List (Bool × Bool × Bool)) : Bool :=
  paramInfo == (waveBExpectedBorrows r).map fun b => (false, b, false)

/-- Call-site argument gate: exact runtime and total argument count (zero erased arguments). -/
def waveBCallArgsOk (n : Lean.Name) (totalArgs runtimeArgs : Nat) : Bool :=
  match waveBSymOfLCNFName? n with
  | none => true
  | some r =>
    let k := r.sig.args.length
    runtimeArgs == k && totalArgs == k

/-- Admission from environment facts: closed 4-entry table, exact `.runtimeTable r.sym`, and exact
    impure signature `(isErased = false, borrow, isVoid = false)` shape. -/
def waveBCalleeAdmit? (n : Lean.Name) (reason : InitReason)
    (paramInfo? : Option (List (Bool × Bool × Bool))) : Option String :=
  match waveBSymOfLCNFName? n, paramInfo? with
  | some r, some ps =>
    if reason == .runtimeTable r.sym && waveBSigParamsOk r ps then some r.shim else none
  | _, _ => none

/-- Full target + representation admission gate (Conditions 1, 3, 4, 5):
    - fails closed on every freestanding embedded target (`!arch.isFreestandingEmbedded`),
    - requires Stage 1D heap mode (`allowStage1DHeap = true`) so Slice 38 box-at-escape guarantees
      boxed `List Char` / boxed `Array UInt8` elements,
    - requires `!sliceInScope` for `ByteArray.mk`, `ByteArray.data`, `ByteArray.beq`. -/
def waveBCalleeAdmitOnArch? (arch : TargetArch) (allowStage1DHeap sliceInScope : Bool)
    (n : Lean.Name) (reason : InitReason)
    (paramInfo? : Option (List (Bool × Bool × Bool))) : Option String :=
  if arch.isFreestandingEmbedded || !allowStage1DHeap then none
  else
    match waveBSymOfLCNFName? n with
    | none => none
    | some r =>
      if waveBNeedsBoxedBa r && sliceInScope then none
      else waveBCalleeAdmit? n reason paramInfo?

/-- Exact LNIR result type of each Wave B callee (Condition 1).
    - `String.toList` → `.taggedPtr` (`List Char`: `lean_box(0)` or `List.cons`)
    - `ByteArray.mk`, `ByteArray.data` → `.objPtr`
    - `ByteArray.beq` → `.i8` (`uint8_t`) -/
def waveBCalleeRetTy : WaveBContainersSym → LNIRType
  | .stringData => .taggedPtr
  | .byteArrayMk | .byteArrayData => .objPtr
  | .sarrayDecEq => .i8

/-- LNIR call table of the Slice 39 (`H3.2-WAVE-B-CONTAINERS`) shims. -/
def waveBBridgeFuncTable : String → Option FnSem :=
  fun s => (WaveBContainersSym.all.find? (·.shim == s)).map WaveBContainersSym.sem

#guard waveBLCNFTable.length == 4
#guard waveBCalleeAdmitOnArch? .x86_64 true false ``String.toList (.runtimeTable "lean_string_data")
  (some [(false, false, false)]) == some "lean_native_rt_string_data"
#guard waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.mk (.runtimeTable "lean_byte_array_mk")
  (some [(false, false, false)]) == some "lean_native_rt_byte_array_mk"
#guard waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.data (.runtimeTable "lean_byte_array_data")
  (some [(false, false, false)]) == some "lean_native_rt_byte_array_data"
#guard waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.beq (.runtimeTable "lean_sarray_dec_eq")
  (some [(false, true, false), (false, true, false)]) == some "lean_native_rt_sarray_dec_eq"
-- Borrow flip killed:
#guard waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.beq (.runtimeTable "lean_sarray_dec_eq")
  (some [(false, false, false), (false, true, false)]) == none
#guard waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.mk (.runtimeTable "lean_byte_array_mk")
  (some [(false, true, false)]) == none
-- Freestanding embedded rejected (Condition 5):
#guard waveBCalleeAdmitOnArch? .thumbv8mMain true false ``String.toList (.runtimeTable "lean_string_data")
  (some [(false, false, false)]) == none
-- Stage 1B (allowStage1DHeap = false) rejected (Conditions 3 & 4):
#guard waveBCalleeAdmitOnArch? .x86_64 false false ``ByteArray.mk (.runtimeTable "lean_byte_array_mk")
  (some [(false, false, false)]) == none
-- sliceInScope rejected for ByteArray ops, allowed for String.toList:
#guard waveBCalleeAdmitOnArch? .x86_64 true true ``ByteArray.mk (.runtimeTable "lean_byte_array_mk")
  (some [(false, false, false)]) == none
#guard waveBCalleeAdmitOnArch? .x86_64 true true ``ByteArray.data (.runtimeTable "lean_byte_array_data")
  (some [(false, false, false)]) == none
#guard waveBCalleeAdmitOnArch? .x86_64 true true ``ByteArray.beq (.runtimeTable "lean_sarray_dec_eq")
  (some [(false, true, false), (false, true, false)]) == none
#guard waveBCalleeAdmitOnArch? .x86_64 true true ``String.toList (.runtimeTable "lean_string_data")
  (some [(false, false, false)]) == some "lean_native_rt_string_data"
-- Excluded symbols (Condition 1):
#guard waveBRuntimeCalleeShim? ``ByteArray.decEq == none
#guard waveBRuntimeCalleeShim? `String.data == none
#guard waveBRuntimeCalleeShim? `ST.Prim.mkRef == none
#guard waveBRuntimeCalleeShim? `ST.Prim.Ref.get == none
#guard waveBRuntimeCalleeShim? `BaseIO.asTask == none
#guard waveBRuntimeCalleeShim? `IO.Promise.new == none
#guard waveBRuntimeCalleeShim? `IO.wait == none
#guard waveBRuntimeCalleeShim? `Task.get == none
#guard waveBRuntimeCalleeShim? ``ptrAddrUnsafe == none
#guard waveBRuntimeCalleeShim? ``Runtime.markPersistent == none

end LeanNative.Runtime
