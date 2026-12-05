import LeanNative.Runtime.HostedIoFsRuntime
import LeanNative.Runtime.InitCalls

/-!
# H3.2-HOSTED-IO-FS (Slice 37) bridge callee table (`docs/H3_RUNTIME_OBJECTS.md`)

`buildRealBridgeCtxM` records an admitted Wave A Slice 37 call as a `localCallees` entry
`fn ↦ r.shim` and adds `fn` to `erasedDropCallees` (every Wave A entry carries a trailing
`lcVoid` world parameter, and `IO.Process.exit` additionally carries a leading `lcErased` `α`
parameter).

Admission (`hostedIoFsCalleeAdmitOnArch?`) enforces ALL of:
1. **C4 (Hosted-Only)**: `!arch.isFreestandingEmbedded` (entire family fails closed on embedded
   freestanding targets).
2. Membership in the closed 15-entry `hostedIoFsLCNFTable`.
3. Exact `InitReason`: `.runtimeTable r.sym`.
4. Exact pinned `v4.35.0` impure signature `(isErased, borrow, isVoid)` matching
   `hostedIoFsSigParamsOk r paramInfo` (**C2**, including owned `fname` on `IO.FS.realPath`).

Excluded (Batch 2B / standing H3 policy): `String.toList`, `ByteArray.mk`, `ByteArray.data`,
`ptrAddrUnsafe`, `Runtime.markPersistent`, `ST.Prim.*`, `BaseIO.asTask`, `IO.Promise.*`, `IO.wait`.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init`/`Std` LCNF constant names to `HostedIoFsSym` (15 entries). -/
def hostedIoFsLCNFTable : List (Lean.Name × HostedIoFsSym) :=
  [ (``IO.getStdout,             .getStdout)
  , (``IO.getStderr,             .getStderr)
  , (``IO.FS.Handle.mk,          .ioPrimHandleMk)
  , (``IO.FS.Handle.read,        .ioPrimHandleRead)
  , (``IO.FS.realPath,           .ioRealpath)
  , (``System.FilePath.metadata, .ioMetadata)
  , (``IO.Process.exit,          .ioExit)
  , (`Std.BaseMutex.new,         .ioBasemutexNew)
  , (`Std.BaseMutex.lock,        .ioBasemutexLock)
  , (`Std.BaseMutex.tryLock,     .ioBasemutexTryLock)
  , (`Std.BaseMutex.unlock,      .ioBasemutexUnlock)
  , (`Std.Condvar.new,           .ioCondvarNew)
  , (`Std.Condvar.wait,          .ioCondvarWait)
  , (`Std.Condvar.notifyOne,     .ioCondvarNotifyOne)
  , (`Std.Condvar.notifyAll,     .ioCondvarNotifyAll)
  ]

/-- Look up the `HostedIoFsSym` of an LCNF constant (`none` = fail-closed). -/
def hostedIoFsSymOfLCNFName? (n : Lean.Name) : Option HostedIoFsSym :=
  (hostedIoFsLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted constant (`none` = fail-closed). -/
def hostedIoFsRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (hostedIoFsSymOfLCNFName? n).map HostedIoFsSym.shim

/-- Reference semantics of an admitted constant (on its runtime arguments). -/
def hostedIoFsRuntimeCalleeSem? (o : HostedIoFsOracle := {}) (n : Lean.Name) : Option FnSem :=
  (hostedIoFsSymOfLCNFName? n).map (HostedIoFsSym.sem o)

/-- Runtime C arity of an admitted constant (`none` = not admitted). -/
def hostedIoFsRuntimeArity? (n : Lean.Name) : Option Nat :=
  (hostedIoFsSymOfLCNFName? n).map (·.sig.args.length)

/-- Shape of erased / `lcVoid` parameters in impure LCNF for Wave A. -/
inductive HostedIoFsErasedShape where
  /-- `k` runtime parameters followed by one trailing `lcVoid` world parameter. -/
  | trailingVoid
  /-- One leading `lcErased` type parameter (`α`), `k` runtime parameters, and one trailing `lcVoid`. -/
  | leadingErasedTrailingVoid
  deriving Repr, DecidableEq, Inhabited

def hostedIoFsErasedShape : HostedIoFsSym → HostedIoFsErasedShape
  | .ioExit => .leadingErasedTrailingVoid
  | _       => .trailingVoid

/-- Every Wave A callee enters `erasedDropCallees` so `localCallArgs` passes only runtime args. -/
def hostedIoFsDropsErased (_ : HostedIoFsSym) : Bool := true

/-- C4: Every Wave A callee is hosted-only (`!arch.isFreestandingEmbedded`). -/
def hostedIoFsHostedOnly (_ : HostedIoFsSym) : Bool := true

/-- Exact expected impure-LCNF borrow flags of the runtime parameters (matches `r.sig.args`). -/
def hostedIoFsExpectedRtBorrows (r : HostedIoFsSym) : List Bool :=
  r.sig.args.map fun m => m == .borrowed

/-- Exact expected `(isErased, borrow, isVoid)` parameter shape of the impure signature. -/
def hostedIoFsSigParamsOk (r : HostedIoFsSym) (paramInfo : List (Bool × Bool × Bool)) : Bool :=
  let rt := (hostedIoFsExpectedRtBorrows r).map fun b => (false, b, false)
  match hostedIoFsErasedShape r with
  | .trailingVoid =>
    paramInfo == rt ++ [(false, false, true)]
  | .leadingErasedTrailingVoid =>
    paramInfo == (true, false, false) :: (rt ++ [(false, false, true)])

/-- Call-site argument gate: verifies exact runtime argument count, total argument count, and
    the exact positions of erased arguments (`firstErased`, `lastErased`). -/
def hostedIoFsCallArgsOk (n : Lean.Name) (totalArgs runtimeArgs : Nat)
    (firstErased lastErased : Bool) : Bool :=
  match hostedIoFsSymOfLCNFName? n with
  | none => true
  | some r =>
    let k := r.sig.args.length
    match hostedIoFsErasedShape r with
    | .trailingVoid =>
      runtimeArgs == k && totalArgs == k + 1 && lastErased
    | .leadingErasedTrailingVoid =>
      runtimeArgs == k && totalArgs == k + 2 && firstErased && lastErased

/-- Admission from environment facts: closed table entry, exact `.runtimeTable r.sym` reason,
    and exact impure signature `(isErased, borrow, isVoid)` shape. -/
def hostedIoFsCalleeAdmit? (n : Lean.Name) (reason : InitReason)
    (paramInfo? : Option (List (Bool × Bool × Bool))) : Option String :=
  match hostedIoFsSymOfLCNFName? n, paramInfo? with
  | some r, some ps =>
    if reason == .runtimeTable r.sym && hostedIoFsSigParamsOk r ps then some r.shim else none
  | _, _ => none

/-- C4 target-gated admission: fails closed on every freestanding embedded target. -/
def hostedIoFsCalleeAdmitOnArch? (arch : TargetArch) (n : Lean.Name) (reason : InitReason)
    (paramInfo? : Option (List (Bool × Bool × Bool))) : Option String :=
  if arch.isFreestandingEmbedded then none
  else hostedIoFsCalleeAdmit? n reason paramInfo?

/-- Exact LNIR result type of each Wave A callee (C2 & C3).
    - `IO.getStdout`, `IO.getStderr`, `IO.FS.Handle.mk`, `IO.FS.Handle.read`, `IO.FS.realPath`,
      `System.FilePath.metadata`, `IO.Process.exit` return `.objPtr` (`IO.Result` ctor tag 0/1
      for fallible IO ops, stream ctor for `getStdout`/`getStderr`).
    - `Std.BaseMutex.tryLock` returns `.i8` (`uint8_t`).
    - `Std.BaseMutex.{new,lock,unlock}` and `Std.Condvar.{new,wait,notifyOne,notifyAll}` return
      `.taggedPtr` (`tobj` external handle for `new`, tagged unit `lean_box(0) = 1` for the rest). -/
def hostedIoFsCalleeRetTy : HostedIoFsSym → LNIRType
  | .getStdout | .getStderr | .ioPrimHandleMk | .ioPrimHandleRead
  | .ioRealpath | .ioMetadata | .ioExit => .objPtr
  | .ioBasemutexTryLock => .i8
  | .ioBasemutexNew | .ioBasemutexLock | .ioBasemutexUnlock
  | .ioCondvarNew | .ioCondvarWait | .ioCondvarNotifyOne | .ioCondvarNotifyAll => .taggedPtr

/-- LNIR call table of the Slice 37 (`H3.2-HOSTED-IO-FS`) Wave A shims. -/
def hostedIoFsBridgeFuncTable (o : HostedIoFsOracle := {}) : String → Option FnSem :=
  fun s => (HostedIoFsSym.all.find? (·.shim == s)).map (HostedIoFsSym.sem o)

/-- Canonical ordered list of the 15 Wave A hosted IO/FS shim names for Tier-3 `pap` targets. -/
def papHostedIoFsShimTable : List Lean.Name :=
  hostedIoFsLCNFTable.map Prod.fst

#guard hostedIoFsLCNFTable.length == 15
#guard papHostedIoFsShimTable.length == 15
#guard hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.realPath (.runtimeTable "lean_io_realpath")
  (some [(false, false, false), (false, false, true)]) == some "lean_native_rt_io_realpath"
-- Borrow flip on `IO.FS.realPath` (owned fname!) must fail closed:
#guard hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.realPath (.runtimeTable "lean_io_realpath")
  (some [(false, true, false), (false, false, true)]) == none
-- Freestanding embedded must fail closed:
#guard hostedIoFsCalleeAdmitOnArch? .thumbv8mMain ``IO.FS.realPath (.runtimeTable "lean_io_realpath")
  (some [(false, false, false), (false, false, true)]) == none
-- `IO.Process.exit` leading erased `α` + `UInt8` + trailing `lcVoid`:
#guard hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.Process.exit (.runtimeTable "lean_io_exit")
  (some [(true, false, false), (false, false, false), (false, false, true)]) == some "lean_native_rt_io_exit"
-- `IO.FS.Handle.read` borrowed handle + `USize` + trailing `lcVoid`:
#guard hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.Handle.read (.runtimeTable "lean_io_prim_handle_read")
  (some [(false, true, false), (false, false, false), (false, false, true)]) == some "lean_native_rt_io_prim_handle_read"
-- Excluded Batch 2B / standing H3 symbols:
#guard hostedIoFsRuntimeCalleeShim? ``String.toList == none
#guard hostedIoFsRuntimeCalleeShim? ``ByteArray.mk == none
#guard hostedIoFsRuntimeCalleeShim? ``ByteArray.data == none
#guard hostedIoFsRuntimeCalleeShim? ``ptrAddrUnsafe == none
#guard hostedIoFsRuntimeCalleeShim? ``Runtime.markPersistent == none

end LeanNative.Runtime
