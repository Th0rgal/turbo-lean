import LeanNative.Runtime.StrExtRuntime

/-!
# H3.2-HOSTED-IO-FS (Slice 37) Wave A hosted IO / FS / Process / Sync runtime entries

Fifteen sibling runtime shims — all direct exported `libleanshared.so` forwarders (none have
prototypes in `lean.h`, so `emitShimLinesHostedIoFs` emits explicit `extern` prototypes verified
against `v4.35.0` `libleanshared.so` via `nm -D` and live C ABI probes in
`scripts/h3_runtime_sig_check.py`).

Keeping `StrExtSym`, `BaStrSym`, `IORtSym`, `RtSym`, and all 6 protected files untouched:
- `IO.getStdout`              → `lean_get_stdout(void) → lean_obj_res`
- `IO.getStderr`              → `lean_get_stderr(void) → lean_obj_res`
- `IO.FS.Handle.mk`           → `lean_io_prim_handle_mk(b_lean_obj_arg, uint8_t) → lean_obj_res`
- `IO.FS.Handle.read`         → `lean_io_prim_handle_read(b_lean_obj_arg, size_t) → lean_obj_res`
- `IO.FS.realPath`            → `lean_io_realpath(lean_obj_arg) → lean_obj_res` (**owned `fname`**)
- `System.FilePath.metadata`  → `lean_io_metadata(b_lean_obj_arg) → lean_obj_res`
- `IO.Process.exit`           → `lean_io_exit(uint8_t) → lean_obj_res` (noreturn)
- `Std.BaseMutex.new`         → `lean_io_basemutex_new(void) → lean_obj_res`
- `Std.BaseMutex.lock`        → `lean_io_basemutex_lock(b_lean_obj_arg) → lean_obj_res`
- `Std.BaseMutex.tryLock`     → `lean_io_basemutex_try_lock(b_lean_obj_arg) → uint8_t`
- `Std.BaseMutex.unlock`      → `lean_io_basemutex_unlock(b_lean_obj_arg) → lean_obj_res`
- `Std.Condvar.new`           → `lean_io_condvar_new(void) → lean_obj_res`
- `Std.Condvar.wait`          → `lean_io_condvar_wait(b_lean_obj_arg, b_lean_obj_arg) → lean_obj_res`
- `Std.Condvar.notifyOne`     → `lean_io_condvar_notify_one(b_lean_obj_arg) → lean_obj_res`
- `Std.Condvar.notifyAll`     → `lean_io_condvar_notify_all(b_lean_obj_arg) → lean_obj_res`

Excluded (deferred to Batch 2B / standing H3 policy): `String.toList`, `ByteArray.mk`,
`ByteArray.data`, `ptrAddrUnsafe`, `Runtime.markPersistent`, `ST.Prim.*`, `BaseIO.asTask`,
`IO.Promise.*`, `IO.wait`.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Oracle for OS-dependent Wave A hosted IO / FS / Sync entries -/

private def allocFreshObj (tag : Nat) (st : HeapState) : Val × HeapState :=
  let (id, st') := st.allocHeapCtor tag [] []
  (.objPtr id, st')

/-- Oracle for the 15 Wave A hosted IO / FS / Process / Sync operations. -/
structure HostedIoFsOracle where
  getStdout        : HeapState → Except UBError (Val × HeapState) := fun st => .ok (allocFreshObj 0 st)
  getStderr        : HeapState → Except UBError (Val × HeapState) := fun st => .ok (allocFreshObj 0 st)
  handleMk         : String → UInt8 → HeapState → Except UBError (Val × HeapState) :=
    fun _ _ st => .ok (allocFreshObj 0 st)
  handleRead       : Val → Nat → HeapState → Except UBError (Val × HeapState) :=
    fun _ _ st => .ok (allocFreshObj 0 st)
  realPath         : String → HeapState → Except UBError (Val × HeapState) :=
    fun _ st => .ok (allocFreshObj 0 st)
  metadata         : String → HeapState → Except UBError (Val × HeapState) :=
    fun _ st => .ok (allocFreshObj 0 st)
  ioExit           : UInt8 → HeapState → Except UBError (Val × HeapState) :=
    fun _ _ => .error (.typeError "lean_io_exit: process terminated")
  mutexNew         : HeapState → Except UBError (Val × HeapState) := fun st => .ok (allocFreshObj 254 st)
  mutexLock        : Val → HeapState → Except UBError (Val × HeapState) := fun _ st => .ok (.u64 1, st)
  mutexTryLock     : Val → HeapState → Except UBError (UInt8 × HeapState) := fun _ st => .ok (1, st)
  mutexUnlock      : Val → HeapState → Except UBError (Val × HeapState) := fun _ st => .ok (.u64 1, st)
  condvarNew       : HeapState → Except UBError (Val × HeapState) := fun st => .ok (allocFreshObj 254 st)
  condvarWait      : Val → Val → HeapState → Except UBError (Val × HeapState) :=
    fun _ _ st => .ok (.u64 1, st)
  condvarNotifyOne : Val → HeapState → Except UBError (Val × HeapState) := fun _ st => .ok (.u64 1, st)
  condvarNotifyAll : Val → HeapState → Except UBError (Val × HeapState) := fun _ st => .ok (.u64 1, st)

instance : Inhabited HostedIoFsOracle := ⟨{}⟩

/-! ## Reference semantics -/

def rtHostedGetStdout (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [] => o.getStdout st
  | _ => .error (.typeError "lean_get_stdout expects 0 arguments")

def rtHostedGetStderr (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [] => o.getStderr st
  | _ => .error (.typeError "lean_get_stderr expects 0 arguments")

def rtIoPrimHandleMk (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [fname, mode] =>
    match mode with
    | .u64 m => StrSym.withStr st fname fun path => o.handleMk path m.toUInt8 st
    | _ => .error (.typeError "lean_io_prim_handle_mk expects (String, UInt8)")
  | _ => .error (.typeError "lean_io_prim_handle_mk expects 2 arguments")

def rtIoPrimHandleRead (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [h, n] =>
    match n with
    | .u64 nv => o.handleRead h nv.toNat st
    | _ => .error (.typeError "lean_io_prim_handle_read expects (Handle, USize)")
  | _ => .error (.typeError "lean_io_prim_handle_read expects 2 arguments")

/-- `lean_io_realpath`: **owned** `fname` (`lean_obj_arg`) → `IO.Result String`; consumes `fname`. -/
def rtIoRealpath (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [fname] =>
    StrSym.withStr st fname fun path => do
      let st1 ← decRefVal st fname
      o.realPath path st1
  | _ => .error (.typeError "lean_io_realpath expects 1 argument")

/-- `lean_io_metadata`: **borrowed** `fname` (`b_lean_obj_arg`) → `IO.Result Metadata`. -/
def rtIoMetadata (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [fname] =>
    StrSym.withStr st fname fun path => o.metadata path st
  | _ => .error (.typeError "lean_io_metadata expects 1 argument")

def rtIoExit (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [code] =>
    match code with
    | .u64 c => o.ioExit c.toUInt8 st
    | _ => .error (.typeError "lean_io_exit expects UInt8")
  | _ => .error (.typeError "lean_io_exit expects 1 argument")

def rtIoBasemutexNew (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [] => o.mutexNew st
  | _ => .error (.typeError "lean_io_basemutex_new expects 0 arguments")

def rtIoBasemutexLock (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [m] => o.mutexLock m st
  | _ => .error (.typeError "lean_io_basemutex_lock expects 1 argument")

def rtIoBasemutexTryLock (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [m] => (o.mutexTryLock m st).map fun (b, st') => (.u64 (if b == 0 then 0 else 1), st')
  | _ => .error (.typeError "lean_io_basemutex_try_lock expects 1 argument")

def rtIoBasemutexUnlock (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [m] => o.mutexUnlock m st
  | _ => .error (.typeError "lean_io_basemutex_unlock expects 1 argument")

def rtIoCondvarNew (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [] => o.condvarNew st
  | _ => .error (.typeError "lean_io_condvar_new expects 0 arguments")

def rtIoCondvarWait (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [c, m] => o.condvarWait c m st
  | _ => .error (.typeError "lean_io_condvar_wait expects 2 arguments")

def rtIoCondvarNotifyOne (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [c] => o.condvarNotifyOne c st
  | _ => .error (.typeError "lean_io_condvar_notify_one expects 1 argument")

def rtIoCondvarNotifyAll (o : HostedIoFsOracle) : FnSem := fun args st =>
  match args with
  | [c] => o.condvarNotifyAll c st
  | _ => .error (.typeError "lean_io_condvar_notify_all expects 1 argument")

/-! ## Closed `HostedIoFsSym` enumeration -/

/-- Closed enumeration of the 15 Slice 37 (`H3.2-HOSTED-IO-FS`) Wave A runtime entries. -/
inductive HostedIoFsSym where
  | getStdout
  | getStderr
  | ioPrimHandleMk
  | ioPrimHandleRead
  | ioRealpath
  | ioMetadata
  | ioExit
  | ioBasemutexNew
  | ioBasemutexLock
  | ioBasemutexTryLock
  | ioBasemutexUnlock
  | ioCondvarNew
  | ioCondvarWait
  | ioCondvarNotifyOne
  | ioCondvarNotifyAll
  deriving Repr, DecidableEq, Inhabited

namespace HostedIoFsSym

/-- C name without the `lean_` prefix. -/
def stem : HostedIoFsSym → String
  | .getStdout          => "get_stdout"
  | .getStderr          => "get_stderr"
  | .ioPrimHandleMk     => "io_prim_handle_mk"
  | .ioPrimHandleRead   => "io_prim_handle_read"
  | .ioRealpath         => "io_realpath"
  | .ioMetadata         => "io_metadata"
  | .ioExit             => "io_exit"
  | .ioBasemutexNew     => "io_basemutex_new"
  | .ioBasemutexLock    => "io_basemutex_lock"
  | .ioBasemutexTryLock => "io_basemutex_try_lock"
  | .ioBasemutexUnlock  => "io_basemutex_unlock"
  | .ioCondvarNew       => "io_condvar_new"
  | .ioCondvarWait      => "io_condvar_wait"
  | .ioCondvarNotifyOne => "io_condvar_notify_one"
  | .ioCondvarNotifyAll => "io_condvar_notify_all"

def sym (r : HostedIoFsSym) : String := "lean_" ++ r.stem

def shim (r : HostedIoFsSym) : String := "lean_native_rt_" ++ r.stem

/-- C prototype (pinned `v4.35.0` `libleanshared.so`, all 15 exported-only forwarders). -/
def sig : HostedIoFsSym → AbiSig
  | .getStdout          => ⟨[], .owned⟩
  | .getStderr          => ⟨[], .owned⟩
  | .ioPrimHandleMk     => ⟨[.borrowed, .scalar .u8], .owned⟩
  | .ioPrimHandleRead   => ⟨[.borrowed, .scalar .usize], .owned⟩
  | .ioRealpath         => ⟨[.owned], .owned⟩
  | .ioMetadata         => ⟨[.borrowed], .owned⟩
  | .ioExit             => ⟨[.scalar .u8], .owned⟩
  | .ioBasemutexNew     => ⟨[], .owned⟩
  | .ioBasemutexLock    => ⟨[.borrowed], .owned⟩
  | .ioBasemutexTryLock => ⟨[.borrowed], .scalar .u8⟩
  | .ioBasemutexUnlock  => ⟨[.borrowed], .owned⟩
  | .ioCondvarNew       => ⟨[], .owned⟩
  | .ioCondvarWait      => ⟨[.borrowed, .borrowed], .owned⟩
  | .ioCondvarNotifyOne => ⟨[.borrowed], .owned⟩
  | .ioCondvarNotifyAll => ⟨[.borrowed], .owned⟩

/-- Reference semantics. -/
def sem (o : HostedIoFsOracle := {}) : HostedIoFsSym → FnSem
  | .getStdout          => rtHostedGetStdout o
  | .getStderr          => rtHostedGetStderr o
  | .ioPrimHandleMk     => rtIoPrimHandleMk o
  | .ioPrimHandleRead   => rtIoPrimHandleRead o
  | .ioRealpath         => rtIoRealpath o
  | .ioMetadata         => rtIoMetadata o
  | .ioExit             => rtIoExit o
  | .ioBasemutexNew     => rtIoBasemutexNew o
  | .ioBasemutexLock    => rtIoBasemutexLock o
  | .ioBasemutexTryLock => rtIoBasemutexTryLock o
  | .ioBasemutexUnlock  => rtIoBasemutexUnlock o
  | .ioCondvarNew       => rtIoCondvarNew o
  | .ioCondvarWait      => rtIoCondvarWait o
  | .ioCondvarNotifyOne => rtIoCondvarNotifyOne o
  | .ioCondvarNotifyAll => rtIoCondvarNotifyAll o

def entry (o : HostedIoFsOracle := {}) (r : HostedIoFsSym) : RuntimeEntry :=
  ⟨r.sym, r.shim, r.sig, r.sem o⟩

def all : List HostedIoFsSym :=
  [ .getStdout, .getStderr, .ioPrimHandleMk, .ioPrimHandleRead
  , .ioRealpath, .ioMetadata, .ioExit
  , .ioBasemutexNew, .ioBasemutexLock, .ioBasemutexTryLock, .ioBasemutexUnlock
  , .ioCondvarNew, .ioCondvarWait, .ioCondvarNotifyOne, .ioCondvarNotifyAll ]

theorem mem_all (r : HostedIoFsSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option HostedIoFsSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : HostedIoFsSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines -/

/-- Forward declaration of an exported `libleanshared.so` symbol with no prototype in `lean.h`. -/
def cExternDecl (r : HostedIoFsSym) : String :=
  s!"extern {r.sig.ret.cName} {r.sym}({cParams r.sig.args});"

def cHead (r : HostedIoFsSym) : String :=
  s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : HostedIoFsSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : HostedIoFsSym) : String :=
  s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py` (`exported_forwarders`). -/
def json (r : HostedIoFsSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"

end HostedIoFsSym

/-- The closed Slice 37 (`H3.2-HOSTED-IO-FS`) runtime table. -/
def hostedIoFsRuntimeTable (o : HostedIoFsOracle := {}) : RuntimeTable :=
  fun s => (HostedIoFsSym.ofSym? s).map (·.entry o)

/-- Decidable membership of all 15 Slice 37 Wave A foreign C symbols. -/
def inHostedIoFsRuntimeTable (s : String) : Bool :=
  (HostedIoFsSym.ofSym? s).isSome

/-! ## Drift-checked C shim with Slice 37 (`H3.2-HOSTED-IO-FS`) -/

/-- Lines of `lean_native_rt.c`: everything through Slice 35 (`StrExtSym`), plus `extern` forward
    declarations and forwarding definitions for all 15 Slice 37 Wave A symbols. -/
def emitShimLinesHostedIoFs : List String :=
  shimHeader ++
    (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.cExternDecl ++
    (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.cExternDecl ++
    HostedIoFsSym.all.map HostedIoFsSym.cExternDecl ++ [""] ++
    shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ CbSym.all.map (·.cHead ++ ";") ++
    PanicSym.all.map (·.cHead ++ ";") ++ ExprDataSym.all.map (·.cHead ++ ";") ++
    [panicNullaryCHead ++ ";"] ++ BaStrSym.all.map (·.cHead ++ ";") ++
    StrExtSym.all.map (·.cHead ++ ";") ++ HostedIoFsSym.all.map (·.cHead ++ ";") ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++
    CbSym.all.map CbSym.cDef ++ PanicSym.all.map PanicSym.cDef ++ ExprDataSym.all.map ExprDataSym.cDef ++
    [panicNullaryCDef] ++ BaStrSym.all.map BaStrSym.cDef ++ StrExtSym.all.map StrExtSym.cDef ++
    HostedIoFsSym.all.map HostedIoFsSym.cDef ++
    shimFooter

def emitShimHostedIoFs : String := "\n".intercalate emitShimLinesHostedIoFs ++ "\n"

/-- The `sig` export with every family up to Slice 37 (`H3.2-HOSTED-IO-FS`). -/
def emitTableJsonHostedIoFs : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json ++ (CbSym.all.filter (!·.isDerived)).map CbSym.json ++
      PanicSym.all.map PanicSym.json ++
      (BaStrSym.all.filter (·.kind == .headerForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .headerForwarder)).map StrExtSym.json) ++
    "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json ++
      (CbSym.all.filter (·.isDerived)).map CbSym.json ++ ExprDataSym.all.map ExprDataSym.json ++
      [panicNullaryJson] ++
      (BaStrSym.all.filter (·.kind == .derivedHeader)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .derivedBorrowHeader)).map StrExtSym.json) ++
    "\n], \"exported_forwarders\": [\n  " ++
    ",\n  ".intercalate (
      (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.json ++
      HostedIoFsSym.all.map HostedIoFsSym.json) ++
    "\n]}\n"

/-- Every Slice 37 shim definition is emitted. -/
theorem emitShimHostedIoFs_defs (r : HostedIoFsSym) : r.cDef ∈ emitShimLinesHostedIoFs := by
  cases r <;> simp [emitShimLinesHostedIoFs, HostedIoFsSym.all]

/-- Every Slice 37 exported-only forwarder has its `extern` prototype emitted. -/
theorem emitShimHostedIoFs_extern_decls (r : HostedIoFsSym) :
    r.cExternDecl ∈ emitShimLinesHostedIoFs := by
  cases r <;> simp [emitShimLinesHostedIoFs, HostedIoFsSym.all]

/-- Earlier Slice 35 (`StrExtSym`) definitions remain emitted. -/
theorem emitShimHostedIoFs_strExt_defs (r : StrExtSym) : r.cDef ∈ emitShimLinesHostedIoFs := by
  cases r <;> simp [emitShimLinesHostedIoFs, StrExtSym.all]

#guard HostedIoFsSym.all.length == 15
#guard HostedIoFsSym.all.all fun r => inHostedIoFsRuntimeTable r.sym
#guard !inHostedIoFsRuntimeTable "lean_string_data" && !inHostedIoFsRuntimeTable "lean_byte_array_mk"
#guard !inHostedIoFsRuntimeTable "lean_byte_array_data" && !inHostedIoFsRuntimeTable "lean_ptr_addr"
#guard !inHostedIoFsRuntimeTable "lean_mark_persistent" && !inHostedIoFsRuntimeTable "lean_st_mk_ref"
#guard !inHostedIoFsRuntimeTable "lean_io_as_task" && !inHostedIoFsRuntimeTable "lean_io_promise_new"
#guard HostedIoFsSym.cDef .ioRealpath ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_io_realpath(lean_obj_arg a0) { return lean_io_realpath(a0); }"
#guard HostedIoFsSym.cDef .ioPrimHandleRead ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_io_prim_handle_read(b_lean_obj_arg a0, size_t a1) { return lean_io_prim_handle_read(a0, a1); }"
#guard HostedIoFsSym.cDef .ioBasemutexTryLock ==
  "LEAN_EXPORT uint8_t lean_native_rt_io_basemutex_try_lock(b_lean_obj_arg a0) { return lean_io_basemutex_try_lock(a0); }"

end LeanNative.Runtime
