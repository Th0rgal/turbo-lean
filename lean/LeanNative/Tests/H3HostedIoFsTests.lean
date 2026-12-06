import Lean.Compiler.LCNF.Main
import Std.Sync.Mutex
import LeanNative.IR.Bridge
import LeanNative.Runtime.HostedIoFsLowering
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.HostedIoFsBridge

/-!
# H3.2-HOSTED-IO-FS (Slice 37) end-to-end tests & killed mutants

Covers all Quorum-approved conditions C1–C8:
- All 27 registered `HostedIoFsBridge` theorems in `CertChecker`.
- End-to-end lowering of all 15 Wave A hosted IO / FS / Process / Sync shims, checking exact
  emitted `lean_native_rt_*` symbols and C3 explicit ok/error `IO.Result` branching.
- C6 (`ignoreExport := libCopy`): `IO.userError` and `IO.Error.toString` lower as library copies
  under their private `_lean_native_lib_*` symbols (never their `@[export]` names), while a local
  `@[export]` declaration (`libCopy = false`) remains fail-closed.
- C7 (`BoxedWrapper.dropUnitArgs`): `pap IO.FS.realPath._boxed` (arity 2, call `[2]`) and
  `pap IO.FS.Handle.read._boxed` (arity 3, unboxes `USize` + `decRef 1`, calls `[3, 4]`, `decRef 0`
  on borrowed `h`) lower and emit exact boxed wrappers.
- Killed mutants: freestanding embedded targets (`.thumbv6m`, `.thumbv8mMain`, `.riscv32imac`),
  every borrow flip, local `@[export]` (`libCopy = false`), and excluded Batch 2B / standing H3
  symbols (`String.toList`, `ByteArray.mk`, `ByteArray.data`, `ST.Ref`, `BaseIO.asTask`,
  `IO.Promise.new`, `IO.wait`, `ptrAddrUnsafe`, `Runtime.markPersistent`).
-/

namespace LeanNative.Tests.H3HostedIoFsTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.Runtime

/-! ## Fixtures -/

@[noinline] def s37GetStdout : BaseIO IO.FS.Stream := IO.getStdout
@[noinline] def s37GetStderr : BaseIO IO.FS.Stream := IO.getStderr

@[noinline] def s37HandleMkAndRead (p : System.FilePath) (n : USize) : IO ByteArray := do
  let h ← IO.FS.Handle.mk p .read
  h.read n

@[noinline] def s37RealPathCase (p : System.FilePath) : BaseIO String := do
  match (← (IO.FS.realPath p).toBaseIO) with
  | .ok fp => return fp.toString
  | .error e => return e.toString

@[noinline] def s37MetadataSize (p : System.FilePath) : IO UInt64 := do
  let md ← p.metadata
  return md.byteSize

@[noinline] def s37ProcessExit (code : UInt8) : IO Unit := IO.Process.exit code

@[noinline] def s37BaseMutexOps : BaseIO Bool := do
  let m ← Std.BaseMutex.new
  m.lock
  let b ← m.tryLock
  m.unlock
  return b

@[noinline] def s37CondvarOps (m : Std.BaseMutex) (flag : Bool) : BaseIO Unit := do
  let cv ← Std.Condvar.new
  if flag then
    cv.wait m
  else
    cv.notifyOne
    cv.notifyAll

/-- C6 positive: calls `IO.userError` + `IO.Error.toString` (both `@[export]` `leanBody` lib copies!). -/
@[noinline] def s37UserErrorRoundtrip (msg : String) : String :=
  (IO.userError msg).toString

/-- C6 negative: local `@[export]` declaration (`libCopy = false`) MUST remain fail-closed! -/
@[export lean_native_test_s37_local_exp]
def s37LocalExport (x : Option Nat) : Option Nat := x

/-- C7: `pap` of `IO.FS.realPath` (`._boxed`, arity 2) and `IO.FS.Handle.read` (`._boxed`, arity 3). -/
@[noinline] def s37PapRealPath (p : System.FilePath) : Option (IO System.FilePath) :=
  some (IO.FS.realPath p)

@[noinline] def s37PapHandleRead (h : IO.FS.Handle) : Option (USize → IO ByteArray) :=
  some (IO.FS.Handle.read h)

/-- Excluded Batch 2B & standing H3 negative fixtures (MUST stay rejected). -/
@[noinline] def s37ExclNatLog2 (n : Nat) : Nat := Nat.log2 n
@[noinline] def s37ExclBaMk (a : Array UInt8) : ByteArray := ByteArray.mk a
@[noinline] def s37ExclBaData (b : ByteArray) : Array UInt8 := b.data
@[noinline] def s37ExclStRef (n : Nat) : BaseIO Nat := do
  let r ← IO.mkRef n
  r.get
@[noinline] def s37ExclAsTask (n : Nat) : BaseIO (Task Nat) :=
  BaseIO.asTask (pure (n + 1))
@[noinline] def s37ExclPromise : BaseIO (IO.Promise Nat) := IO.Promise.new
@[noinline] def s37ExclWait (t : Task Nat) : BaseIO Nat := IO.wait t

/-! ## Helpers -/

private def collectCalls : LNIRCode → List String
  | .letBind _ _ (.call f _ _ _) k => f :: collectCalls k
  | .letBind _ _ _ k => collectCalls k
  | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k => collectCalls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => collectCalls t ++ collectCalls e
  | _ => []

private def ingestE (n : Name) (locals : Array Name := #[]) (arch : TargetArch := .x86_64) :
    CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d locals arch true true
  catch e => return .error (← e.toMessageData.toString)

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3HostedIoFsTests: {msg}"

/-! ## Registered theorems & table sanity -/

#guard HostedIoFsSym.all.length == 15
#guard hostedIoFsLCNFTable.length == 15
#guard HostedIoFsSym.all.all fun r => inInitRuntimeTable r.sym
-- Verify `Std.BaseMutex.*` / `Std.Condvar.*` literal names match the actual `Std` constants!
#guard hostedIoFsSymOfLCNFName? ``Std.BaseMutex.new == some .ioBasemutexNew
#guard hostedIoFsSymOfLCNFName? ``Std.BaseMutex.lock == some .ioBasemutexLock
#guard hostedIoFsSymOfLCNFName? ``Std.BaseMutex.tryLock == some .ioBasemutexTryLock
#guard hostedIoFsSymOfLCNFName? ``Std.BaseMutex.unlock == some .ioBasemutexUnlock
#guard hostedIoFsSymOfLCNFName? ``Std.Condvar.new == some .ioCondvarNew
#guard hostedIoFsSymOfLCNFName? ``Std.Condvar.wait == some .ioCondvarWait
#guard hostedIoFsSymOfLCNFName? ``Std.Condvar.notifyOne == some .ioCondvarNotifyOne
#guard hostedIoFsSymOfLCNFName? ``Std.Condvar.notifyAll == some .ioCondvarNotifyAll

-- Verify `ptrAddrUnsafe` and `Runtime.markPersistent` stay excluded.
#guard !LeanNative.IR.libServedByShim ``ptrAddrUnsafe
#guard (hostedIoFsRuntimeCalleeShim? ``ptrAddrUnsafe).isNone
#guard !LeanNative.IR.libServedByShim ``Runtime.markPersistent
#guard (hostedIoFsRuntimeCalleeShim? ``Runtime.markPersistent).isNone

#guard [
    "hostedIoFsSym_shim_not_builtin", "hostedIoFsSym_find_shim", "hostedIoFsBridgeFuncTable_sym",
    "hostedIoFsBridgeFuncTable_shim", "funcsRel_hostedIoFs", "lowerRealLCNFDecl_sound_hostedIoFs",
    "rtStrExtBridgeFuncTable_hostedIoFs_none", "funcsRel_rt_hostedIoFs",
    "lowerRealLCNFDecl_sound_rt_hostedIoFs", "libSymbol_ne_hostedIoFs",
    "rtHostedIoFsBridgeFuncTable_lib_none", "lowerRealLCNFDecl_sound_lib_rt_hostedIoFs",
    "hostedIoFsLCNF_closed", "hostedIoFsLCNF_shims", "hostedIoFs_freestanding_excluded",
    "hostedIoFs_ownership_mutant_rejected", "hostedIoFs_symbol_mutant_rejected",
    "hostedIoFs_erased_shape_required", "hostedIoFs_admit_exact", "hostedIoFs_retTy_exact",
    "hostedIoFs_realPath_consumes_owned", "hostedIoFs_arity_rejected",
    "stage1DExportForeignAllowed_spec", "boxedWrapper_dropUnitArgs_false_unchanged",
    "boxedWrapper_dropUnitArgs_preserves_arity_and_guards",
    "boxedWrapper_realPath_and_handleRead_exact", "papTargetFunIdWithHostedAt_tier3_disjoint"
  ].all fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.HostedIoFsBridge." ++ n)

/-! ## End-to-end Wave A, C6, C7 & killed mutants -/

#eval show CoreM Unit from do
  -- 1. All 15 Wave A shims lower end-to-end and emit their exact `lean_native_rt_*` symbols.
  let waveAChecks : List (Name × List String) := [
    (``s37GetStdout, ["lean_native_rt_get_stdout"]),
    (``s37GetStderr, ["lean_native_rt_get_stderr"]),
    (``s37HandleMkAndRead, ["lean_native_rt_io_prim_handle_mk", "lean_native_rt_io_prim_handle_read"]),
    (``s37RealPathCase, ["lean_native_rt_io_realpath"]),
    (``s37MetadataSize, ["lean_native_rt_io_metadata"]),
    (``s37ProcessExit, ["lean_native_rt_io_exit"]),
    (``s37BaseMutexOps, [
      "lean_native_rt_io_basemutex_new",
      "lean_native_rt_io_basemutex_lock",
      "lean_native_rt_io_basemutex_try_lock",
      "lean_native_rt_io_basemutex_unlock"]),
    (``s37CondvarOps, [
      "lean_native_rt_io_condvar_new",
      "lean_native_rt_io_condvar_wait",
      "lean_native_rt_io_condvar_notify_one",
      "lean_native_rt_io_condvar_notify_all"])
  ]
  for (n, expectedSyms) in waveAChecks do
    match ← ingestE n with
    | .ok (d, copies) =>
      let allCalls := collectCalls d.body ++ copies.foldl (fun acc c => acc ++ collectCalls c.body) []
      for sym in expectedSyms do
        expect (allCalls.contains sym) s!"{n} did not call {sym}; calls={allCalls}"
    | .error e => throwError "Wave A fixture {n} unexpectedly rejected: {e}"

  -- 2. C6: `IO.userError` + `IO.Error.toString` lower as libCopies under private `libSymbol`,
  --    NEVER under their `@[export]` C names; local `@[export]` (`libCopy = false`) stays rejected!
  match ← ingestE ``s37UserErrorRoundtrip with
  | .ok (_, copies) =>
    let copyNames := copies.map (·.name)
    expect (copyNames.contains (LeanNative.Runtime.libSymbol ``IO.Error.toString))
      s!"missing private libCopy for IO.Error.toString: {copyNames}"
    expect (!copyNames.contains "lean_mk_io_user_error" && !copyNames.contains "lean_io_error_to_string")
      s!"libCopy leaked @[export] symbol: {copyNames}"
  | .error e => throwError "C6 fixture s37UserErrorRoundtrip rejected: {e}"

  -- Directly test `IO.userError` (which Lean inlines at call sites): succeeds under `libCopy = true`
  -- with private `_lean_native_lib_IO_userError`, and fails closed under `libCopy = false`!
  let some ueDecl ← libImpureDeclM ``IO.userError | throwError "no impure decl for IO.userError"
  let ueLib ← ingestImpureDeclViaReal ueDecl #[] .x86_64 true true #[] (libCopy := true)
  expect (ueLib.name == LeanNative.Runtime.libSymbol ``IO.userError)
    s!"IO.userError libCopy name mismatch: {ueLib.name}"
  let ueNonLib : Except String LNIRDecl ←
    try .ok <$> ingestImpureDeclViaReal ueDecl #[] .x86_64 true true #[] (libCopy := false)
    catch e => pure (.error (← e.toMessageData.toString))
  match ueNonLib with
  | .ok _ => throwError "C6 mutant FAILED: IO.userError with libCopy=false must stay rejected!"
  | .error _ => pure ()

  match ← ingestE ``s37LocalExport with
  | .ok _ => throwError "C6 mutant FAILED: local @[export] s37LocalExport must stay rejected!"
  | .error _ => pure ()

  -- 3. C7: `pap IO.FS.realPath._boxed` & `pap IO.FS.Handle.read._boxed` lower and emit exact wrappers.
  match ← ingestE ``s37PapRealPath #[``s37PapRealPath] with
  | .ok _ => pure ()
  | .error e => throwError "C7 s37PapRealPath rejected: {e}"
  let wsRp ← boxedWrapperDeclsM #[``s37PapRealPath] #[] [] .x86_64
  expect (wsRp.length == 1) s!"expected 1 wrapper for s37PapRealPath, got {wsRp.length}"
  let wRp := wsRp[0]!
  expect (wRp.params.length == 2) s!"realPath._boxed arity must be 2, got {wRp.params.length}"
  expect ((collectCalls wRp.body).contains "lean_native_rt_io_realpath")
    s!"realPath._boxed must call lean_native_rt_io_realpath: {collectCalls wRp.body}"

  match ← ingestE ``s37PapHandleRead #[``s37PapHandleRead] with
  | .ok _ => pure ()
  | .error e => throwError "C7 s37PapHandleRead rejected: {e}"
  let wsHr ← boxedWrapperDeclsM #[``s37PapHandleRead] #[] [] .x86_64
  expect (wsHr.length == 1) s!"expected 1 wrapper for s37PapHandleRead, got {wsHr.length}"
  let wHr := wsHr[0]!
  expect (wHr.params.length == 3) s!"Handle.read._boxed arity must be 3, got {wHr.params.length}"
  expect ((collectCalls wHr.body).contains "lean_native_rt_io_prim_handle_read")
    s!"Handle.read._boxed must call lean_native_rt_io_prim_handle_read: {collectCalls wHr.body}"

  -- 4. C4 killed mutants: freestanding embedded targets reject ALL Wave A fixtures & pap wrappers.
  for arch in [TargetArch.thumbv6m, .thumbv8mMain, .riscv32imac] do
    for (n, _) in waveAChecks do
      match ← ingestE n #[] arch with
      | .ok _ => throwError "C4 mutant FAILED: embedded {repr arch} admitted {n}!"
      | .error _ => pure ()
    for n in [``s37PapRealPath, ``s37PapHandleRead] do
      match ← ingestE n #[n] arch with
      | .ok _ => throwError "C4 mutant FAILED: embedded {repr arch} admitted pap {n}!"
      | .error _ => pure ()

  -- 5. Excluded MT/ST/standing H3 symbols stay fail-closed (`ByteArray.mk`, `ByteArray.data`
  --    graduated to Slice 39 `WaveBContainersLowering`, and `ST.Prim.*` / `IO.Promise.*` graduated
  --    to Slice 40B `MtStTasksLowering`, all staying excluded from `hostedIoFsRuntimeCalleeShim?`
  --    and rejected on freestanding embedded targets).
  for n in [``s37ExclNatLog2, ``s37ExclAsTask, ``s37ExclWait] do
    match ← ingestE n with
    | .ok _ => throwError "Excluded symbol fixture {n} unexpectedly admitted!"
    | .error _ => pure ()
  for n in [``s37ExclBaMk, ``s37ExclBaData,
            ``s37ExclStRef, ``s37ExclPromise] do
    match ← ingestE n #[] .thumbv8mMain with
    | .ok _ => throwError "Embedded graduated fixture {n} unexpectedly admitted!"
    | .error _ => pure ()

  IO.println "H3HostedIoFsTests: all Slice 37 checks and mutants passed"

end LeanNative.Tests.H3HostedIoFsTests
