import LeanNative.Runtime.MtStTasksRuntime
import LeanNative.Runtime.InitCalls

/-!
# H3.2-MT-ST-TASKS (Slice 40B) bridge callee table (`docs/H3_RUNTIME_OBJECTS.md`)

`buildRealBridgeCtxM` records an admitted Slice 40B call as a `localCallees` entry `fn ↦ r.shim`
and adds `fn` to `erasedDropCallees` (every admitted entry carries leading `lcErased` parameters,
and 7 of the 8 additionally carry a trailing `lcVoid` world parameter; `IO.Promise.result?` has
NO trailing `lcVoid` parameter, verified against pinned `v4.35.0` `getImpureSignature?` per C8).

Admission (`mtStTasksCalleeAdmitOnArch?`) enforces ALL of Opus 5.5 Conditions C1–C8:
1. **C1 (Hosted 64-bit + Stage-1D)**: `!arch.isFreestandingEmbedded && !arch.isILP32 && allowStage1DHeap`.
2. **C3 (Closure `m_fun` gate)**: `BaseIO.asTask` and `IO.wait` fail closed because `lowerPapPure`
   emits a numeric `funId : i64` rather than a C function pointer `&closureBoxedSym` in `m_fun`.
3. **C8 (Exact `v4.35.0` signatures)**: closed 8-entry table `mtStTasksLCNFTable`, exact
   `.runtimeTable r.sym`, exact `(isErased, borrow, isVoid)` signature via `mtStTasksSigParamsOk`,
   and exact call-site `(totalArgs, runtimeArgs, firstErased, secondErased, lastErased)` via
   `mtStTasksCallArgsOk`.
4. **T6 (Exact LNIR return types)**: `.taggedPtr` for `ST.Prim.{mkRef,Ref.get,Ref.put,Ref.take,Ref.swap}`,
   `IO.Promise.new`, and `IO.Promise.resolve`; `.objPtr` for `IO.Promise.result?`.
5. **Standing exclusions**: `ptrAddrUnsafe`, `Runtime.markPersistent`, `ST.Prim.Ref.ptrEq`,
   `Task.{pure,get,map,bind}`, `BaseIO.{asTask,mapTask,bindTask}`, `IO.wait`, `IO.getNumHeartbeats`.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Closed classification table from `Init` LCNF constant names to `MtStTasksSym` (8 entries). -/
def mtStTasksLCNFTable : List (Lean.Name × MtStTasksSym) :=
  [ (``ST.Prim.mkRef,      .stMkRef)
  , (``ST.Prim.Ref.get,    .stRefGet)
  , (``ST.Prim.Ref.put,    .stRefPut)
  , (``ST.Prim.Ref.take,   .stRefTake)
  , (``ST.Prim.Ref.swap,   .stRefSwap)
  , (``IO.Promise.new,     .ioPromiseNew)
  , (``IO.Promise.resolve, .ioPromiseResolve)
  , (``IO.Promise.result?, .ioPromiseResultOpt)
  ]

/-- Look up the `MtStTasksSym` of an LCNF constant (`none` = fail-closed). -/
def mtStTasksSymOfLCNFName? (n : Lean.Name) : Option MtStTasksSym :=
  (mtStTasksLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted constant (`none` = fail-closed). -/
def mtStTasksRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (mtStTasksSymOfLCNFName? n).map MtStTasksSym.shim

/-- Reference semantics of an admitted constant (under opaque `MtStTasksOracle`). -/
def mtStTasksRuntimeCalleeSem? (o : MtStTasksOracle := {}) (n : Lean.Name) : Option FnSem :=
  (mtStTasksSymOfLCNFName? n).map (MtStTasksSym.sem o)

/-- Runtime C arity of an admitted constant (`none` = not admitted). -/
def mtStTasksRuntimeArity? (n : Lean.Name) : Option Nat :=
  (mtStTasksSymOfLCNFName? n).map (·.sig.args.length)

/-- Exact erased / `lcVoid` parameter shape of each Slice 40B entry in pinned `v4.35.0` impure LCNF (C8). -/
inductive MtStTasksErasedShape where
  /-- Two leading `lcErased` parameters (`σ, α` or `α, inst`), `k` runtime parameters, one trailing `lcVoid`. -/
  | twoLeadingErasedTrailingVoid
  /-- One leading `lcErased` parameter (`α`), `k` runtime parameters, one trailing `lcVoid`. -/
  | oneLeadingErasedTrailingVoid
  /-- One leading `lcErased` parameter (`α`), `k` runtime parameters, NO trailing `lcVoid` (`IO.Promise.result?`). -/
  | oneLeadingErasedNoVoid
  deriving Repr, DecidableEq, Inhabited

def mtStTasksErasedShape : MtStTasksSym → MtStTasksErasedShape
  | .stMkRef | .stRefGet | .stRefPut | .stRefTake | .stRefSwap | .ioPromiseNew =>
    .twoLeadingErasedTrailingVoid
  | .ioPromiseResolve => .oneLeadingErasedTrailingVoid
  | .ioPromiseResultOpt => .oneLeadingErasedNoVoid

/-- Every Slice 40B callee enters `erasedDropCallees` so `localCallArgs` passes only runtime args. -/
def mtStTasksDropsErased (_ : MtStTasksSym) : Bool := true

/-- Exact expected impure-LCNF borrow flags of the runtime parameters (`b_lean_obj_arg` ↦ `true`). -/
def mtStTasksExpectedRtBorrows (r : MtStTasksSym) : List Bool :=
  r.sig.args.map fun m => m == .borrowed

/-- Exact expected `(isErased, borrow, isVoid)` parameter shape of the impure signature (C1 & C8). -/
def mtStTasksSigParamsOk (r : MtStTasksSym) (paramInfo : List (Bool × Bool × Bool)) : Bool :=
  let rt := (mtStTasksExpectedRtBorrows r).map fun b => (false, b, false)
  match mtStTasksErasedShape r with
  | .twoLeadingErasedTrailingVoid =>
    paramInfo == (true, false, false) :: (true, false, false) :: (rt ++ [(false, false, true)])
  | .oneLeadingErasedTrailingVoid =>
    paramInfo == (true, false, false) :: (rt ++ [(false, false, true)])
  | .oneLeadingErasedNoVoid =>
    paramInfo == (true, false, false) :: rt

/-- Call-site argument gate: verifies exact total & runtime argument counts and erased positions. -/
def mtStTasksCallArgsOk (n : Lean.Name) (totalArgs runtimeArgs : Nat)
    (firstErased secondErased lastErased : Bool) : Bool :=
  match mtStTasksSymOfLCNFName? n with
  | none => true
  | some r =>
    let k := r.sig.args.length
    match mtStTasksErasedShape r with
    | .twoLeadingErasedTrailingVoid =>
      runtimeArgs == k && totalArgs == k + 3 && firstErased && secondErased && lastErased
    | .oneLeadingErasedTrailingVoid =>
      runtimeArgs == k && totalArgs == k + 2 && firstErased && lastErased
    | .oneLeadingErasedNoVoid =>
      runtimeArgs == k && totalArgs == k + 1 && firstErased && !lastErased

/-- Admission from environment facts: closed 8-entry table, exact `.runtimeTable r.sym`, and exact
    impure signature `(isErased, borrow, isVoid)` shape. -/
def mtStTasksCalleeAdmit? (n : Lean.Name) (reason : InitReason)
    (paramInfo? : Option (List (Bool × Bool × Bool))) : Option String :=
  match mtStTasksSymOfLCNFName? n, paramInfo? with
  | some r, some ps =>
    if reason == .runtimeTable r.sym && mtStTasksSigParamsOk r ps then some r.shim else none
  | _, _ => none

/-- Full target + representation admission gate (C1):
    requires hosted 64-bit (`!arch.isFreestandingEmbedded && !arch.isILP32`) and Stage-1D
    Box-at-Escape (`allowStage1DHeap = true`). -/
def mtStTasksCalleeAdmitOnArch? (arch : TargetArch) (allowStage1DHeap : Bool)
    (n : Lean.Name) (reason : InitReason)
    (paramInfo? : Option (List (Bool × Bool × Bool))) : Option String :=
  if arch.isFreestandingEmbedded || arch.isILP32 || !allowStage1DHeap then none
  else mtStTasksCalleeAdmit? n reason paramInfo?

/-- Exact LNIR result type of each Slice 40B callee (T6):
    - `ST.Prim.{mkRef, Ref.get, Ref.put, Ref.take, Ref.swap}`, `IO.Promise.new`, `IO.Promise.resolve`
      → `.taggedPtr` (`tobj` or tagged unit `lean_box(0) = 1`; never `.objPtr` on polymorphic values!).
    - `IO.Promise.result?` → `.objPtr` (`Task (Option α)`). -/
def mtStTasksCalleeRetTy : MtStTasksSym → LNIRType
  | .ioPromiseResultOpt => .objPtr
  | .stMkRef | .stRefGet | .stRefPut | .stRefTake | .stRefSwap
  | .ioPromiseNew | .ioPromiseResolve => .taggedPtr

/-- LNIR call table of the Slice 40B (`H3.2-MT-ST-TASKS`) shims. -/
def mtStTasksBridgeFuncTable (o : MtStTasksOracle := {}) : String → Option FnSem :=
  fun s => (MtStTasksSym.all.find? (·.shim == s)).map (MtStTasksSym.sem o)

#guard mtStTasksLCNFTable.length == 8
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``ST.Prim.mkRef (.runtimeTable "lean_st_mk_ref")
  (some [(true, false, false), (true, false, false), (false, false, false), (false, false, true)])
  == some "lean_native_rt_st_mk_ref"
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``ST.Prim.Ref.get (.runtimeTable "lean_st_ref_get")
  (some [(true, false, false), (true, false, false), (false, true, false), (false, false, true)])
  == some "lean_native_rt_st_ref_get"
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``ST.Prim.Ref.put (.runtimeTable "lean_st_ref_put")
  (some [(true, false, false), (true, false, false), (false, true, false), (false, false, false), (false, false, true)])
  == some "lean_native_rt_st_ref_put"
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``ST.Prim.Ref.take (.runtimeTable "lean_st_ref_take")
  (some [(true, false, false), (true, false, false), (false, true, false), (false, false, true)])
  == some "lean_native_rt_st_ref_take"
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``ST.Prim.Ref.swap (.runtimeTable "lean_st_ref_swap")
  (some [(true, false, false), (true, false, false), (false, true, false), (false, false, false), (false, false, true)])
  == some "lean_native_rt_st_ref_swap"
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``IO.Promise.new (.runtimeTable "lean_io_promise_new")
  (some [(true, false, false), (true, false, false), (false, false, true)])
  == some "lean_native_rt_io_promise_new"
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``IO.Promise.resolve (.runtimeTable "lean_io_promise_resolve")
  (some [(true, false, false), (false, false, false), (false, true, false), (false, false, true)])
  == some "lean_native_rt_io_promise_resolve"
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``IO.Promise.result? (.runtimeTable "lean_io_promise_result_opt")
  (some [(true, false, false), (false, true, false)])
  == some "lean_native_rt_io_promise_result_opt"
-- C8 `lcVoid` mutant on `IO.Promise.result?` (spurious trailing `lcVoid`) fails closed:
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``IO.Promise.result? (.runtimeTable "lean_io_promise_result_opt")
  (some [(true, false, false), (false, true, false), (false, false, true)]) == none
-- Borrow-flip mutants fail closed:
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``ST.Prim.Ref.put (.runtimeTable "lean_st_ref_put")
  (some [(true, false, false), (true, false, false), (false, false, false), (false, false, false), (false, false, true)]) == none
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``IO.Promise.resolve (.runtimeTable "lean_io_promise_resolve")
  (some [(true, false, false), (false, true, false), (false, true, false), (false, false, true)]) == none
-- C1 target & representation gates fail closed:
#guard mtStTasksCalleeAdmitOnArch? .thumbv8mMain true ``ST.Prim.mkRef (.runtimeTable "lean_st_mk_ref")
  (some [(true, false, false), (true, false, false), (false, false, false), (false, false, true)]) == none
#guard mtStTasksCalleeAdmitOnArch? .wasm32 true ``ST.Prim.mkRef (.runtimeTable "lean_st_mk_ref")
  (some [(true, false, false), (true, false, false), (false, false, false), (false, false, true)]) == none
#guard mtStTasksCalleeAdmitOnArch? .x86_64 false ``ST.Prim.mkRef (.runtimeTable "lean_st_mk_ref")
  (some [(true, false, false), (true, false, false), (false, false, false), (false, false, true)]) == none
-- C3 & standing exclusions fail closed:
#guard mtStTasksRuntimeCalleeShim? ``BaseIO.asTask == none
#guard mtStTasksRuntimeCalleeShim? ``IO.wait == none
#guard mtStTasksRuntimeCalleeShim? `ST.Prim.Ref.ptrEq == none
#guard mtStTasksRuntimeCalleeShim? ``Task.pure == none
#guard mtStTasksRuntimeCalleeShim? ``Task.get == none
#guard mtStTasksRuntimeCalleeShim? ``Task.map == none
#guard mtStTasksRuntimeCalleeShim? ``Task.bind == none
#guard mtStTasksRuntimeCalleeShim? ``BaseIO.mapTask == none
#guard mtStTasksRuntimeCalleeShim? ``BaseIO.bindTask == none
#guard mtStTasksRuntimeCalleeShim? ``IO.getNumHeartbeats == none
#guard mtStTasksRuntimeCalleeShim? ``ptrAddrUnsafe == none
#guard mtStTasksRuntimeCalleeShim? ``Runtime.markPersistent == none

end LeanNative.Runtime
