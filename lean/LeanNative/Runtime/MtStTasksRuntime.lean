import LeanNative.Runtime.WaveBContainersRuntime

/-!
# H3.2-MT-ST-TASKS (Slice 40B) hosted 64-bit `ST.Ref` & `IO.Promise` runtime entries

Eight sibling hosted 64-bit MT runtime shims unlocked by Slice 40A's MT refcount (`m_rc < 0`)
support — with **0 protected files touched**:

| Lean name            | C symbol                     | Shim symbol                         | Kind       | C signature (pinned `v4.35.0`) |
|----------------------|------------------------------|-------------------------------------|------------|--------------------------------|
| `ST.Prim.mkRef`      | `lean_st_mk_ref`             | `lean_native_rt_st_mk_ref`          | `lean.h`   | `lean_obj_res (lean_obj_arg)` |
| `ST.Prim.Ref.get`    | `lean_st_ref_get`            | `lean_native_rt_st_ref_get`         | `lean.h`   | `lean_obj_res (b_lean_obj_arg)` |
| `ST.Prim.Ref.put`    | `lean_st_ref_put`            | `lean_native_rt_st_ref_put`         | `lean.h`   | `lean_obj_res (b_lean_obj_arg, lean_obj_arg)` |
| `ST.Prim.Ref.take`   | `lean_st_ref_take`           | `lean_native_rt_st_ref_take`        | `lean.h`   | `lean_obj_res (b_lean_obj_arg)` |
| `ST.Prim.Ref.swap`   | `lean_st_ref_swap`           | `lean_native_rt_st_ref_swap`        | `lean.h`   | `lean_obj_res (b_lean_obj_arg, lean_obj_arg)` |
| `IO.Promise.new`     | `lean_io_promise_new`        | `lean_native_rt_io_promise_new`     | `exported` | `lean_obj_res (void)` |
| `IO.Promise.resolve` | `lean_io_promise_resolve`    | `lean_native_rt_io_promise_resolve` | `exported` | `lean_obj_res (lean_obj_arg, b_lean_obj_arg)` |
| `IO.Promise.result?` | `lean_io_promise_result_opt` | `lean_native_rt_io_promise_result_opt` | `exported` | `lean_obj_res (b_lean_obj_arg)` |

**Opus 5.5 C3 gate**: `BaseIO.asTask` (`lean_io_as_task`) and `IO.wait` (`lean_io_wait`) remain
fail-closed because `lowerPapPure` currently stores a numeric `funId : i64` rather than a C function
pointer `&closureBoxedSym` in `m_fun` and `Backend/LLVM.lean` stays fail-closed on closure shims.

**Standing exclusions**: `ptrAddrUnsafe`, `Runtime.markPersistent`, `ST.Prim.Ref.ptrEq`,
`Task.{pure,get,map,bind}`, `BaseIO.{asTask,mapTask,bindTask}`, `IO.wait`, `IO.getNumHeartbeats`.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Opaque oracle for hosted 64-bit MT `ST.Ref` & `IO.Promise` operations -/

private def allocFreshMtObj (tag : Nat) (st : HeapState) : Val × HeapState :=
  let (id, st') := st.allocHeapCtor tag [] []
  (.objPtr id, st')

/-- Opaque oracle for the 8 Slice 40B hosted 64-bit `ST.Ref` & `IO.Promise` operations. -/
structure MtStTasksOracle where
  stMkRef          : Val → HeapState → Except UBError (Val × HeapState) :=
    fun _ st => .ok (allocFreshMtObj 254 st)
  stRefGet         : Val → HeapState → Except UBError (Val × HeapState) :=
    fun _ st => .ok (.u64 1, st)
  stRefPut         : Val → Val → HeapState → Except UBError (Val × HeapState) :=
    fun _ _ st => .ok (.u64 1, st)
  stRefTake        : Val → HeapState → Except UBError (Val × HeapState) :=
    fun _ st => .ok (.u64 1, st)
  stRefSwap        : Val → Val → HeapState → Except UBError (Val × HeapState) :=
    fun _ _ st => .ok (.u64 1, st)
  ioPromiseNew     : HeapState → Except UBError (Val × HeapState) :=
    fun st => .ok (allocFreshMtObj 244 st)
  ioPromiseResolve : Val → Val → HeapState → Except UBError (Val × HeapState) :=
    fun _ _ st => .ok (.u64 1, st)
  ioPromiseResult  : Val → HeapState → Except UBError (Val × HeapState) :=
    fun _ st => .ok (allocFreshMtObj 252 st)

instance : Inhabited MtStTasksOracle := ⟨{}⟩

/-! ## Reference semantics -/

def rtStMkRef (o : MtStTasksOracle) : FnSem := fun args st =>
  match args with
  | [v] => o.stMkRef v st
  | _ => .error (.typeError "lean_st_mk_ref expects 1 argument")

def rtStRefGet (o : MtStTasksOracle) : FnSem := fun args st =>
  match args with
  | [r] => o.stRefGet r st
  | _ => .error (.typeError "lean_st_ref_get expects 1 argument")

def rtStRefPut (o : MtStTasksOracle) : FnSem := fun args st =>
  match args with
  | [r, v] => o.stRefPut r v st
  | _ => .error (.typeError "lean_st_ref_put expects 2 arguments")

def rtStRefTake (o : MtStTasksOracle) : FnSem := fun args st =>
  match args with
  | [r] => o.stRefTake r st
  | _ => .error (.typeError "lean_st_ref_take expects 1 argument")

def rtStRefSwap (o : MtStTasksOracle) : FnSem := fun args st =>
  match args with
  | [r, v] => o.stRefSwap r v st
  | _ => .error (.typeError "lean_st_ref_swap expects 2 arguments")

def rtIoPromiseNew (o : MtStTasksOracle) : FnSem := fun args st =>
  match args with
  | [] => o.ioPromiseNew st
  | _ => .error (.typeError "lean_io_promise_new expects 0 arguments")

def rtIoPromiseResolve (o : MtStTasksOracle) : FnSem := fun args st =>
  match args with
  | [v, p] => o.ioPromiseResolve v p st
  | _ => .error (.typeError "lean_io_promise_resolve expects 2 arguments")

def rtIoPromiseResultOpt (o : MtStTasksOracle) : FnSem := fun args st =>
  match args with
  | [p] => o.ioPromiseResult p st
  | _ => .error (.typeError "lean_io_promise_result_opt expects 1 argument")

/-! ## Closed `MtStTasksSym` enumeration -/

/-- Closed enumeration of the 8 Slice 40B (`H3.2-MT-ST-TASKS`) hosted 64-bit runtime entries. -/
inductive MtStTasksSym where
  | stMkRef
  | stRefGet
  | stRefPut
  | stRefTake
  | stRefSwap
  | ioPromiseNew
  | ioPromiseResolve
  | ioPromiseResultOpt
  deriving Repr, DecidableEq, Inhabited

/-- How a `MtStTasksSym` shim is backed in `lean_native_rt.c` and checked by
    `scripts/h3_runtime_sig_check.py`. -/
inductive MtStTasksKind where
  /-- Forwarder of a `lean.h` `LEAN_EXPORT` prototype (`ST.Prim.*`), checked via `entries`. -/
  | headerForwarder
  /-- Direct exported `libleanshared.so` forwarder (`IO.Promise.*`, no `lean.h` prototype),
      emitting an explicit `extern` prototype and checked via `exported_forwarders` (`nm -D`). -/
  | exportedForwarder
  deriving Repr, DecidableEq, Inhabited

namespace MtStTasksSym

/-- C name without the `lean_` prefix. -/
def stem : MtStTasksSym → String
  | .stMkRef            => "st_mk_ref"
  | .stRefGet           => "st_ref_get"
  | .stRefPut           => "st_ref_put"
  | .stRefTake          => "st_ref_take"
  | .stRefSwap          => "st_ref_swap"
  | .ioPromiseNew       => "io_promise_new"
  | .ioPromiseResolve   => "io_promise_resolve"
  | .ioPromiseResultOpt => "io_promise_result_opt"

def sym (r : MtStTasksSym) : String := "lean_" ++ r.stem

def shim (r : MtStTasksSym) : String := "lean_native_rt_" ++ r.stem

def kind : MtStTasksSym → MtStTasksKind
  | .stMkRef | .stRefGet | .stRefPut | .stRefTake | .stRefSwap => .headerForwarder
  | .ioPromiseNew | .ioPromiseResolve | .ioPromiseResultOpt => .exportedForwarder

/-- Exact C prototype (pinned `v4.35.0` `lean.h:3229-3233` & `libleanshared.so`). -/
def sig : MtStTasksSym → AbiSig
  | .stMkRef            => ⟨[.owned], .owned⟩
  | .stRefGet           => ⟨[.borrowed], .owned⟩
  | .stRefPut           => ⟨[.borrowed, .owned], .owned⟩
  | .stRefTake          => ⟨[.borrowed], .owned⟩
  | .stRefSwap          => ⟨[.borrowed, .owned], .owned⟩
  | .ioPromiseNew       => ⟨[], .owned⟩
  | .ioPromiseResolve   => ⟨[.owned, .borrowed], .owned⟩
  | .ioPromiseResultOpt => ⟨[.borrowed], .owned⟩

/-- Reference semantics (under opaque `MtStTasksOracle`). -/
def sem (o : MtStTasksOracle := {}) : MtStTasksSym → FnSem
  | .stMkRef            => rtStMkRef o
  | .stRefGet           => rtStRefGet o
  | .stRefPut           => rtStRefPut o
  | .stRefTake          => rtStRefTake o
  | .stRefSwap          => rtStRefSwap o
  | .ioPromiseNew       => rtIoPromiseNew o
  | .ioPromiseResolve   => rtIoPromiseResolve o
  | .ioPromiseResultOpt => rtIoPromiseResultOpt o

def entry (o : MtStTasksOracle := {}) (r : MtStTasksSym) : RuntimeEntry :=
  ⟨r.sym, r.shim, r.sig, r.sem o⟩

def all : List MtStTasksSym :=
  [ .stMkRef, .stRefGet, .stRefPut, .stRefTake, .stRefSwap
  , .ioPromiseNew, .ioPromiseResolve, .ioPromiseResultOpt ]

theorem mem_all (r : MtStTasksSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option MtStTasksSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : MtStTasksSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines -/

/-- Forward declaration for `.exportedForwarder` symbols with no prototype in `lean.h`. -/
def cExternDecl (r : MtStTasksSym) : String :=
  s!"extern {r.sig.ret.cName} {r.sym}({cParams r.sig.args});"

def cHead (r : MtStTasksSym) : String :=
  s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : MtStTasksSym) : String :=
  s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : MtStTasksSym) : String :=
  s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py`:
    - `.headerForwarder`   → `entries` record (`sym`, `shim`, `args`, `ret`)
    - `.exportedForwarder` → `exported_forwarders` record (`sym`, `shim`, `args`, `ret`) -/
def json (r : MtStTasksSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"

end MtStTasksSym

/-- The closed Slice 40B (`H3.2-MT-ST-TASKS`) runtime table. -/
def mtStTasksRuntimeTable (o : MtStTasksOracle := {}) : RuntimeTable :=
  fun s => (MtStTasksSym.ofSym? s).map (·.entry o)

/-- Decidable membership of all 8 Slice 40B foreign C symbols. -/
def inMtStTasksRuntimeTable (s : String) : Bool :=
  (MtStTasksSym.ofSym? s).isSome

/-! ## Drift-checked C shim with Slice 40B (`H3.2-MT-ST-TASKS`) -/

/-- Lines of `lean_native_rt.c`: everything through Slice 39 (`WaveBContainersSym`), plus
    `extern` prototypes for `IO.Promise.*` and forwarding definitions for all 8 Slice 40B symbols. -/
def emitShimLinesMtStTasks : List String :=
  shimHeader ++
    (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.cExternDecl ++
    (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.cExternDecl ++
    HostedIoFsSym.all.map HostedIoFsSym.cExternDecl ++
    (MtStTasksSym.all.filter (·.kind == .exportedForwarder)).map MtStTasksSym.cExternDecl ++ [""] ++
    shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ CbSym.all.map (·.cHead ++ ";") ++
    PanicSym.all.map (·.cHead ++ ";") ++ ExprDataSym.all.map (·.cHead ++ ";") ++
    [panicNullaryCHead ++ ";"] ++ BaStrSym.all.map (·.cHead ++ ";") ++
    StrExtSym.all.map (·.cHead ++ ";") ++ HostedIoFsSym.all.map (·.cHead ++ ";") ++
    WaveBContainersSym.all.map (·.cHead ++ ";") ++ MtStTasksSym.all.map (·.cHead ++ ";") ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++
    CbSym.all.map CbSym.cDef ++ PanicSym.all.map PanicSym.cDef ++ ExprDataSym.all.map ExprDataSym.cDef ++
    [panicNullaryCDef] ++ BaStrSym.all.map BaStrSym.cDef ++ StrExtSym.all.map StrExtSym.cDef ++
    HostedIoFsSym.all.map HostedIoFsSym.cDef ++ WaveBContainersSym.all.map WaveBContainersSym.cDef ++
    MtStTasksSym.all.map MtStTasksSym.cDef ++
    shimFooter

def emitShimMtStTasks : String := "\n".intercalate emitShimLinesMtStTasks ++ "\n"

/-- The `sig` export with every family up to Slice 40B (`H3.2-MT-ST-TASKS`):
    the 5 `ST.Prim.*` entries enter `entries` (verified against `lean.h:3229-3233`);
    the 3 `IO.Promise.*` entries enter `exported_forwarders` (verified against `libleanshared.so`). -/
def emitTableJsonMtStTasks : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json ++ (CbSym.all.filter (!·.isDerived)).map CbSym.json ++
      PanicSym.all.map PanicSym.json ++
      (BaStrSym.all.filter (·.kind == .headerForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .headerForwarder)).map StrExtSym.json ++
      (WaveBContainersSym.all.filter (·.kind == .headerForwarder)).map WaveBContainersSym.json ++
      (MtStTasksSym.all.filter (·.kind == .headerForwarder)).map MtStTasksSym.json) ++
    "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json ++
      (CbSym.all.filter (·.isDerived)).map CbSym.json ++ ExprDataSym.all.map ExprDataSym.json ++
      [panicNullaryJson] ++
      (BaStrSym.all.filter (·.kind == .derivedHeader)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .derivedBorrowHeader)).map StrExtSym.json ++
      (WaveBContainersSym.all.filter (·.kind == .derivedHeader)).map WaveBContainersSym.json) ++
    "\n], \"exported_forwarders\": [\n  " ++
    ",\n  ".intercalate (
      (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.json ++
      HostedIoFsSym.all.map HostedIoFsSym.json ++
      (MtStTasksSym.all.filter (·.kind == .exportedForwarder)).map MtStTasksSym.json) ++
    "\n]}\n"

/-- Every Slice 40B shim definition is emitted. -/
theorem emitShimMtStTasks_defs (r : MtStTasksSym) :
    r.cDef ∈ emitShimLinesMtStTasks := by
  cases r <;> simp [emitShimLinesMtStTasks, MtStTasksSym.all]

/-- Earlier Slice 39 (`WaveBContainersSym`) definitions remain emitted. -/
theorem emitShimMtStTasks_waveB_defs (r : WaveBContainersSym) :
    r.cDef ∈ emitShimLinesMtStTasks := by
  cases r <;> simp [emitShimLinesMtStTasks, WaveBContainersSym.all]

end LeanNative.Runtime
