import LeanNative.Proofs.H3.WaveBContainersBridge
import LeanNative.Runtime.MtStTasksLowering

/-!
# H3.2-MT-ST-TASKS (Slice 40B): 8 Hosted 64-Bit `ST.Ref` & `IO.Promise` Shims (0 Protected Files)

Proves the Slice 40B invariants (Opus 5.5 Conditions C1–C8, 0 protected files):
1. **Runtime bridge refinement under opaque `MtStTasksOracle`**:
   - Closed 8-entry `MtStTasksSym` / `mtStTasksLCNFTable` (`ST.Prim.{mkRef,Ref.get,Ref.put,Ref.take,Ref.swap}`,
     `IO.Promise.{new,resolve,result?}`), disjoint from `builtinCallNames`, all earlier runtime shim
     families (`rtWaveB`), and `libSymbol`, yielding `lowerRealLCNFDecl_sound_mtStTasks`,
     `lowerRealLCNFDecl_sound_rt_mtStTasks`, and `lowerRealLCNFDecl_sound_lib_rt_mtStTasks`.
2. **C1 / C3 / C5 / C8 / T6 admission & exclusion invariants**:
   - C3 fail-closed exclusions (`BaseIO.asTask`, `IO.wait`) + standing exclusions (`ptrAddrUnsafe`,
     `Runtime.markPersistent`, `ST.Prim.Ref.ptrEq`, `Task.{pure,get,map,bind}`,
     `BaseIO.{mapTask,bindTask}`, `IO.getNumHeartbeats`).
   - C1 hosted 64-bit + Stage-1D gates (`!isFreestandingEmbedded && !isILP32 && allowStage1DHeap`).
   - C5 / C8 signature-mutant rejection (borrow flip, spurious/missing `lcVoid`, wrong `InitReason`,
     call-site arity/erased-position mismatch).
   - T6 return types (`.taggedPtr` on all 5 `ST.Prim.*`, `IO.Promise.new`, `IO.Promise.resolve`;
     `.objPtr` on `IO.Promise.result?`).
3. **C2 concrete non-vacuity WF witnesses**:
   - Real `RealBridgeCtx` containing all 8 Slice 40B callees and borrowed `calleeParamAbi` entries
     satisfies `MtStTasksCalleesWF` and `FuncsRel`, and a concrete `ST.Prim.Ref.put` declaration
     lowers and simulates end-to-end via `lowerRealLCNFDecl_sound_mtStTasks`.
-/

namespace LeanNative.Proofs.H3.MtStTasksBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs (FuncsRel FnRefines lowerRealLCNFDecl_sound_with)
open LeanNative.Proofs.H3.NatBridge LeanNative.Proofs.H3.ArrayBridge LeanNative.Proofs.H3.ClosureBridge
open LeanNative.Proofs.H3.StrBridge LeanNative.Proofs.H3.LibClosure LeanNative.Proofs.H3.PtrEqBridge
open LeanNative.Proofs.H3.ByteArrayBridge LeanNative.Proofs.H3.IntBridge LeanNative.Proofs.H3.ReprNameBridge
open LeanNative.Proofs.H3.ConvBaEmptyBridge LeanNative.Proofs.H3.PanicBridge
open LeanNative.Proofs.H3.ExprDataBridge LeanNative.Proofs.H3.PanicDefaultsBridge
open LeanNative.Proofs.H3.BaStrBridge LeanNative.Proofs.H3.StrExtBridge
open LeanNative.Proofs.H3.HostedIoFsBridge LeanNative.Proofs.H3.WaveBContainersBridge

/-! ### 1. The Slice 40B table alone -/

/-- The context maps every admitted Slice 40B constant it calls to that name's shim. -/
def MtStTasksCalleesWF (ctx : RealBridgeCtx) (mo : MtStTasksOracle := {}) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (mtStTasksRuntimeCalleeSem? mo fn).isSome →
    mtStTasksRuntimeCalleeShim? fn = some sym

theorem mtStTasksSym_shim_not_builtin (r : MtStTasksSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [MtStTasksSym.shim, MtStTasksSym.stem, builtinCallNames]

theorem mtStTasksSym_find_shim (r : MtStTasksSym) :
    MtStTasksSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem mtStTasksBridgeFuncTable_sym (mo : MtStTasksOracle) (r : MtStTasksSym) :
    mtStTasksBridgeFuncTable mo r.shim = some (r.sem mo) := by
  simp only [mtStTasksBridgeFuncTable, mtStTasksSym_find_shim, Option.map_some]

theorem mtStTasksBridgeFuncTable_shim {mo : MtStTasksOracle} {s : String}
    (h : (mtStTasksBridgeFuncTable mo s).isSome) :
    ∃ r : MtStTasksSym, s = r.shim := by
  unfold mtStTasksBridgeFuncTable at h
  cases hf : MtStTasksSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `mtStTasksBridgeFuncTable mo` refines `mtStTasksRuntimeCalleeSem? mo` at every local callee. -/
theorem funcsRel_mtStTasks (ctx : RealBridgeCtx) (mo : MtStTasksOracle)
    (hwf : MtStTasksCalleesWF ctx mo) :
    FuncsRel ctx (mtStTasksRuntimeCalleeSem? mo) (mtStTasksBridgeFuncTable mo) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold mtStTasksRuntimeCalleeSem? at hsf
  unfold mtStTasksRuntimeCalleeShim? at hshim
  cases hr : mtStTasksSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf
    injection hshim with hs
    subst hf
    subst hs
    exact ⟨mtStTasksSym_shim_not_builtin r, _, mtStTasksBridgeFuncTable_sym mo r, fun _ _ _ h => h⟩

/-- Slice 40B declaration soundness under its own tables (opaque `MtStTasksOracle`). -/
theorem lowerRealLCNFDecl_sound_mtStTasks (fuel : Nat) (ctx : RealBridgeCtx) (mo : MtStTasksOracle)
    (hwf : MtStTasksCalleesWF ctx mo) (decl : Decl .impure)
    (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (mtStTasksRuntimeCalleeSem? mo) = .ok (v, hst')) :
    evalDeclWith fuel (mtStTasksBridgeFuncTable mo) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_mtStTasks ctx mo hwf) h_lower h_eval

/-! ### 2. Composition with every earlier runtime shim family and library copies -/

/-- No earlier runtime shim symbol (through Slice 39 `rtWaveB`) is a Slice 40B shim. -/
theorem rtWaveBBridgeFuncTable_mtStTasks_none (arch : TargetArch) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (r : MtStTasksSym) :
    rtWaveBBridgeFuncTable arch cfuel fns o eo io r.shim = none := by
  have h0 : notOldShim r.shim := by cases r <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have h5 : StrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h6 : (r.shim == mixHashShim) = false := by cases r <;> decide
  have h7 : (r.shim == ptrEqShim) = false := by cases r <;> decide
  have h8 : BaSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h9 : IntSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h10 : RnSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h11 : CbSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h12 : PanicSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h13 : ExprDataSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h14 : (r.shim == panicNullaryShim) = false := by cases r <;> decide
  have h15 : BaStrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h16 : StrExtSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h17 : HostedIoFsSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h18 : WaveBContainersSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  simp only [rtWaveBBridgeFuncTable, rtHostedIoFsBridgeFuncTable, rtStrExtBridgeFuncTable,
    rtBaStrBridgeFuncTable, rtPanicNullaryBridgeFuncTable, rtExprDataBridgeFuncTable,
    rtPanicBridgeFuncTable, rtCbBridgeFuncTable, rtRnBridgeFuncTable, rtIntBridgeFuncTable,
    rtBaBridgeFuncTable, rtPtrBridgeFuncTable, rtBridgeFuncTable,
    natArrClosureBridgeFuncTable_none_of arch cfuel fns h0,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable,
    baBridgeFuncTable, intBridgeFuncTable, reprNameBridgeFuncTable, convBaEmptyBridgeFuncTable,
    panicBridgeFuncTable, exprDataBridgeFuncTable, panicNullaryBridgeFuncTable,
    baStrBridgeFuncTable, strExtBridgeFuncTable, hostedIoFsBridgeFuncTable, waveBBridgeFuncTable,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every earlier runtime callee plus Slice 40B (`H3.2-MT-ST-TASKS`). -/
def rtMtStTasksCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (eo : StrExtOracle) (io : HostedIoFsOracle) (mo : MtStTasksOracle) (fn : Name) : Option FnSem :=
  (rtWaveBCalleeSem? arch cfuel fns o eo io fn).or (mtStTasksRuntimeCalleeSem? mo fn)

/-- LNIR table: every earlier runtime shim plus Slice 40B shims (disjoint symbols). -/
def rtMtStTasksBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle) (mo : MtStTasksOracle)
    (s : String) : Option FnSem :=
  (rtWaveBBridgeFuncTable arch cfuel fns o eo io s).or (mtStTasksBridgeFuncTable mo s)

theorem funcsRel_rt_mtStTasks (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle) (mo : MtStTasksOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) (hio : HostedIoFsCalleesWF ctx io) (hwb : WaveBCalleesWF ctx)
    (hmt : MtStTasksCalleesWF ctx mo) :
    FuncsRel ctx (rtMtStTasksCalleeSem? ctx.arch cfuel fns o eo io mo)
      (rtMtStTasksBridgeFuncTable ctx.arch cfuel fns o eo io mo) :=
  MixHashBridge.funcsRel_or
    (funcsRel_rt_waveB ctx cfuel fns o eo io hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs hse hio hwb)
    (funcsRel_mtStTasks ctx mo hmt)
    fun _ h₁ h₂ => by
      obtain ⟨r, rfl⟩ := mtStTasksBridgeFuncTable_shim h₂
      rw [rtWaveBBridgeFuncTable_mtStTasks_none] at h₁
      exact nomatch h₁

/-- Slice 40B declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_mtStTasks (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (mo : MtStTasksOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) (hio : HostedIoFsCalleesWF ctx io) (hwb : WaveBCalleesWF ctx)
    (hmt : MtStTasksCalleesWF ctx mo)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl)
    (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (rtMtStTasksCalleeSem? ctx.arch cfuel fns o eo io mo) = .ok (v, hst')) :
    evalDeclWith fuel (rtMtStTasksBridgeFuncTable ctx.arch cfuel fns o eo io mo) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_mtStTasks ctx cfuel fns o eo io mo hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs
      hse hio hwb hmt)
    h_lower h_eval

/-- A library copy symbol (`_lean_native_lib_…`) is never a Slice 40B shim (`lean_native_rt_…`). -/
theorem libSymbol_ne_mtStTasks (n : Name) (r : MtStTasksSym) : libSymbol n ≠ r.shim := by
  intro he
  have := congrArg (fun s => s.toList.head?) he
  rw [libSymbol_head] at this
  cases r <;> simp [MtStTasksSym.shim, MtStTasksSym.stem] at this

/-- No runtime shim symbol, Slice 40B included, is a library copy symbol. -/
theorem rtMtStTasksBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (mo : MtStTasksOracle) (n : Name) :
    rtMtStTasksBridgeFuncTable arch cfuel fns o eo io mo (libSymbol n) = none := by
  have h : MtStTasksSym.all.find? (·.shim == libSymbol n) = none := by
    rw [List.find?_eq_none]
    intro r _ he
    exact libSymbol_ne_mtStTasks n r (beq_iff_eq.mp he).symm
  simp only [rtMtStTasksBridgeFuncTable, rtWaveBBridgeFuncTable_lib_none,
    mtStTasksBridgeFuncTable, h, Option.map_none, Option.none_or]

/-- Slice 40B + library closure: a caller of copied library constants and of every runtime shim
    family is reproduced at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_mtStTasks (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (mo : MtStTasksOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) (hio : HostedIoFsCalleesWF ctx io) (hwb : WaveBCalleesWF ctx)
    (hmt : MtStTasksCalleesWF ctx mo)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState)
    (v : Val) (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtMtStTasksCalleeSem? ctx.arch cfuel fns o eo io mo) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtMtStTasksBridgeFuncTable ctx.arch cfuel fns o eo io mo) ds k)
      d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_mtStTasks ctx cfuel fns o eo io mo hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs
      hse hio hwb hmt)
    hwf hmod (rtMtStTasksBridgeFuncTable_lib_none ctx.arch cfuel fns o eo io mo) k decl mangled d args
    hst hst' v hd h_eval

/-! ### 3. C1, C3, C5, C8, T6: Closed table, exclusions, target/signature/arity gates -/

/-- C3 & standing exclusions: `BaseIO.asTask`, `IO.wait`, `ST.Prim.Ref.ptrEq`, `Task.*`,
    `BaseIO.{mapTask,bindTask}`, `IO.getNumHeartbeats`, `ptrAddrUnsafe`, and `Runtime.markPersistent`
    are strictly excluded from Slice 40B. -/
theorem mtStTasksLCNF_closed_exclusions :
    mtStTasksRuntimeCalleeShim? ``BaseIO.asTask = none ∧
    mtStTasksRuntimeCalleeShim? ``IO.wait = none ∧
    mtStTasksRuntimeCalleeShim? `ST.Prim.Ref.ptrEq = none ∧
    mtStTasksRuntimeCalleeShim? ``Task.pure = none ∧
    mtStTasksRuntimeCalleeShim? ``Task.get = none ∧
    mtStTasksRuntimeCalleeShim? ``Task.map = none ∧
    mtStTasksRuntimeCalleeShim? ``Task.bind = none ∧
    mtStTasksRuntimeCalleeShim? ``BaseIO.mapTask = none ∧
    mtStTasksRuntimeCalleeShim? ``BaseIO.bindTask = none ∧
    mtStTasksRuntimeCalleeShim? ``IO.getNumHeartbeats = none ∧
    mtStTasksRuntimeCalleeShim? ``ptrAddrUnsafe = none ∧
    mtStTasksRuntimeCalleeShim? ``Runtime.markPersistent = none ∧
    inMtStTasksRuntimeTable "lean_io_as_task" = false ∧
    inMtStTasksRuntimeTable "lean_io_wait" = false ∧
    inMtStTasksRuntimeTable "lean_st_ref_ptr_eq" = false ∧
    inMtStTasksRuntimeTable "lean_ptr_addr" = false ∧
    inMtStTasksRuntimeTable "lean_mark_persistent" = false := by
  decide

/-- Exact shims and T6 return types (`.taggedPtr` on all 5 `ST.Prim.*`, `IO.Promise.new`, and
    `IO.Promise.resolve`; `.objPtr` on `IO.Promise.result?`). -/
theorem mtStTasksLCNF_shims_and_retTys :
    mtStTasksRuntimeCalleeShim? ``ST.Prim.mkRef = some "lean_native_rt_st_mk_ref" ∧
    mtStTasksRuntimeCalleeShim? ``ST.Prim.Ref.get = some "lean_native_rt_st_ref_get" ∧
    mtStTasksRuntimeCalleeShim? ``ST.Prim.Ref.put = some "lean_native_rt_st_ref_put" ∧
    mtStTasksRuntimeCalleeShim? ``ST.Prim.Ref.take = some "lean_native_rt_st_ref_take" ∧
    mtStTasksRuntimeCalleeShim? ``ST.Prim.Ref.swap = some "lean_native_rt_st_ref_swap" ∧
    mtStTasksRuntimeCalleeShim? ``IO.Promise.new = some "lean_native_rt_io_promise_new" ∧
    mtStTasksRuntimeCalleeShim? ``IO.Promise.resolve = some "lean_native_rt_io_promise_resolve" ∧
    mtStTasksRuntimeCalleeShim? ``IO.Promise.result? = some "lean_native_rt_io_promise_result_opt" ∧
    mtStTasksCalleeRetTy .stMkRef = .taggedPtr ∧
    mtStTasksCalleeRetTy .stRefGet = .taggedPtr ∧
    mtStTasksCalleeRetTy .stRefPut = .taggedPtr ∧
    mtStTasksCalleeRetTy .stRefTake = .taggedPtr ∧
    mtStTasksCalleeRetTy .stRefSwap = .taggedPtr ∧
    mtStTasksCalleeRetTy .ioPromiseNew = .taggedPtr ∧
    mtStTasksCalleeRetTy .ioPromiseResolve = .taggedPtr ∧
    mtStTasksCalleeRetTy .ioPromiseResultOpt = .objPtr :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- C1: Every Slice 40B callee fails closed on freestanding embedded targets. -/
theorem mtStTasks_freestanding_excluded (arch : TargetArch) (allowStage1DHeap : Bool)
    (n : Name) (reason : InitReason) (ps? : Option (List (Bool × Bool × Bool)))
    (hFs : arch.isFreestandingEmbedded = true) :
    mtStTasksCalleeAdmitOnArch? arch allowStage1DHeap n reason ps? = none := by
  simp [mtStTasksCalleeAdmitOnArch?, hFs]

/-- C1: Every Slice 40B callee fails closed on ILP32 targets (`wasm32`, etc.). -/
theorem mtStTasks_ilp32_excluded (arch : TargetArch) (allowStage1DHeap : Bool)
    (n : Name) (reason : InitReason) (ps? : Option (List (Bool × Bool × Bool)))
    (h32 : arch.isILP32 = true) :
    mtStTasksCalleeAdmitOnArch? arch allowStage1DHeap n reason ps? = none := by
  simp [mtStTasksCalleeAdmitOnArch?, h32]

/-- C1: Every Slice 40B callee fails closed in Stage 1B (`allowStage1DHeap = false`). -/
theorem mtStTasks_stage1B_rejected (arch : TargetArch) (n : Name) (reason : InitReason)
    (ps? : Option (List (Bool × Bool × Bool))) :
    mtStTasksCalleeAdmitOnArch? arch false n reason ps? = none := by
  simp [mtStTasksCalleeAdmitOnArch?]

/-- C5: Flipping borrow flags on `ST.Prim.Ref.put` or `IO.Promise.resolve` fails closed. -/
theorem mtStTasks_borrow_mutant_rejected (arch : TargetArch) (allowStage1DHeap : Bool)
    (reason : InitReason) :
    mtStTasksCalleeAdmitOnArch? arch allowStage1DHeap ``ST.Prim.Ref.put reason
      (some [(true, false, false), (true, false, false), (false, false, false), (false, false, false), (false, false, true)]) = none ∧
    mtStTasksCalleeAdmitOnArch? arch allowStage1DHeap ``IO.Promise.resolve reason
      (some [(true, false, false), (false, true, false), (false, true, false), (false, false, true)]) = none := by
  cases arch <;> cases allowStage1DHeap <;>
    simp [mtStTasksCalleeAdmitOnArch?, mtStTasksCalleeAdmit?, mtStTasksSymOfLCNFName?,
      mtStTasksLCNFTable, mtStTasksSigParamsOk, mtStTasksExpectedRtBorrows,
      mtStTasksErasedShape, MtStTasksSym.sig]

/-- C8: Spurious trailing `lcVoid` on `IO.Promise.result?` or missing trailing `lcVoid` on
    `ST.Prim.mkRef` fails closed. -/
theorem mtStTasks_void_mutant_rejected (arch : TargetArch) (allowStage1DHeap : Bool)
    (reason : InitReason) :
    mtStTasksCalleeAdmitOnArch? arch allowStage1DHeap ``IO.Promise.result? reason
      (some [(true, false, false), (false, true, false), (false, false, true)]) = none ∧
    mtStTasksCalleeAdmitOnArch? arch allowStage1DHeap ``ST.Prim.mkRef reason
      (some [(true, false, false), (true, false, false), (false, false, false)]) = none := by
  cases arch <;> cases allowStage1DHeap <;>
    simp [mtStTasksCalleeAdmitOnArch?, mtStTasksCalleeAdmit?, mtStTasksSymOfLCNFName?,
      mtStTasksLCNFTable, mtStTasksSigParamsOk, mtStTasksExpectedRtBorrows,
      mtStTasksErasedShape, MtStTasksSym.sig]

/-- Mismatched `InitReason` fails closed for every Slice 40B callee. -/
theorem mtStTasks_symbol_mutant_rejected (n : Name) (r : MtStTasksSym) (reason : InitReason)
    (ps? : Option (List (Bool × Bool × Bool)))
    (hlook : mtStTasksSymOfLCNFName? n = some r) (hne : reason ≠ .runtimeTable r.sym) :
    mtStTasksCalleeAdmit? n reason ps? = none := by
  unfold mtStTasksCalleeAdmit?
  rw [hlook]
  cases ps? with
  | none => rfl
  | some ps =>
    cases reason with
    | runtimeTable s =>
      have hns : s ≠ r.sym := fun h => hne (congrArg InitReason.runtimeTable h)
      have hbeq : (InitReason.runtimeTable s == InitReason.runtimeTable r.sym) = false := by
        show (s == r.sym) = false
        exact beq_false_of_ne hns
      simp [hbeq]
    | _ => rfl

/-- Call-site arity & erased-position mismatches fail closed (`mtStTasksCallArgsOk`). -/
theorem mtStTasks_arity_rejected (n : Name) (r : MtStTasksSym) (totalArgs runtimeArgs : Nat)
    (firstErased secondErased lastErased : Bool)
    (hlook : mtStTasksSymOfLCNFName? n = some r) (hne : runtimeArgs ≠ r.sig.args.length) :
    mtStTasksCallArgsOk n totalArgs runtimeArgs firstErased secondErased lastErased = false := by
  unfold mtStTasksCallArgsOk
  rw [hlook]
  have hbeq : (runtimeArgs == r.sig.args.length) = false := beq_false_of_ne hne
  cases hsh : mtStTasksErasedShape r <;> simp [hsh, hbeq]

/-! ### 4. C2: Concrete non-vacuity WF & end-to-end simulation witnesses -/

/-- C2 non-vacuity witness: a concrete hosted 64-bit `RealBridgeCtx` with all 8 Slice 40B callees,
    `erasedDropCallees`, and borrowed `calleeParamAbi` entries (`hasBorrowedPtrAbi = true`)
    satisfies `MtStTasksCalleesWF` and `FuncsRel` for every `MtStTasksOracle`. -/
theorem mtStTasksCalleesWF_nonvacuous_witness (mo : MtStTasksOracle) :
    let ctx : RealBridgeCtx := {
      arch := .x86_64
      allowStage1DHeap := true
      localCallees := mtStTasksLCNFTable.map fun (n, r) => (n, r.shim)
      erasedDropCallees := mtStTasksLCNFTable.map Prod.fst
      calleeParamAbi := [
        (``ST.Prim.mkRef,      [(true, false)]),
        (``ST.Prim.Ref.get,    [(true, true)]),
        (``ST.Prim.Ref.put,    [(true, true), (true, false)]),
        (``ST.Prim.Ref.take,   [(true, true)]),
        (``ST.Prim.Ref.swap,   [(true, true), (true, false)]),
        (``IO.Promise.new,     []),
        (``IO.Promise.resolve, [(true, false), (true, true)]),
        (``IO.Promise.result?, [(true, true)])
      ]
    }
    ctx.hasBorrowedPtrAbi = true ∧
    MtStTasksCalleesWF ctx mo ∧
    FuncsRel ctx (mtStTasksRuntimeCalleeSem? mo) (mtStTasksBridgeFuncTable mo) := by
  intro ctx
  have hwf : MtStTasksCalleesWF ctx mo := by
    intro fn sym hloc _
    unfold RealBridgeCtx.findLocalCallee? at hloc
    cases hfind : ctx.localCallees.find? (fun (n, _) => n == fn) with
    | none => rw [hfind] at hloc; exact nomatch hloc
    | some p =>
      rw [hfind] at hloc
      injection hloc with hsym
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [ctx, mtStTasksLCNFTable, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
        have hfn := (beq_iff_eq.mp hpred).symm
        subst hfn
        subst hsym
        decide)
  exact ⟨by decide, hwf, funcsRel_mtStTasks ctx mo hwf⟩

/-- C2 end-to-end non-vacuity witness: a real impure `Decl` calling `ST.Prim.Ref.put` with borrowed
    ref + owned value (`hasBorrowedPtrAbi = true`) lowers via `lowerRealLCNFDecl` and instantiates
    `lowerRealLCNFDecl_sound_mtStTasks` directly for every `MtStTasksOracle`. -/
theorem lowerRealLCNFDecl_sound_mtStTasks_nonvacuous_refPut (mo : MtStTasksOracle) :
    let fv1 : FVarId := { name := .num `s40b 1 }
    let fv2 : FVarId := { name := .num `s40b 2 }
    let fv3 : FVarId := { name := .num `s40b 3 }
    let ctx : RealBridgeCtx := {
      arch := .x86_64
      allowStage1DHeap := true
      paramTypeMap := [(fv1, .taggedPtr), (fv2, .taggedPtr)]
      localCallees := [(``ST.Prim.Ref.put, "lean_native_rt_st_ref_put")]
      erasedDropCallees := [``ST.Prim.Ref.put]
      calleeParamAbi := [(``ST.Prim.Ref.put, [(true, true), (true, false)])]
    }
    let decl : Decl .impure := {
      name := `s40b_ref_put_witness
      levelParams := []
      type := ImpureType.tagged
      params := #[
        { fvarId := fv1, binderName := `r, type := ImpureType.tobject, borrow := true },
        { fvarId := fv2, binderName := `a, type := ImpureType.tobject, borrow := false }
      ]
      value := .code (.let {
          fvarId := fv3, binderName := `u, type := ImpureType.tagged
          value := .fap ``ST.Prim.Ref.put #[.erased, .erased, .fvar fv1, .fvar fv2, .erased] rfl
        } (.return fv3))
      inlineAttr? := none
    }
    ctx.hasBorrowedPtrAbi = true ∧
    ∃ d, lowerRealLCNFDecl 16 ctx decl "s40b_ref_put_witness" = .ok d ∧
      ∀ (args : List Val) (hst hst' : HeapState) (v : Val),
        evalRealLCNFDecl 16 ctx decl args hst (mtStTasksRuntimeCalleeSem? mo) = .ok (v, hst') →
          evalDeclWith 16 (mtStTasksBridgeFuncTable mo) d args hst = .ok (v, hst') := by
  intro fv1 fv2 fv3 ctx decl
  have hwf : MtStTasksCalleesWF ctx mo := by
    intro fn sym hloc _
    dsimp only [ctx, RealBridgeCtx.findLocalCallee?, List.find?] at hloc
    split at hloc
    · rename_i heq
      have hfn := (beq_iff_eq.mp heq).symm
      subst hfn
      simp at hloc
      subst hloc
      decide
    · simp at hloc
  refine ⟨by decide, ?_⟩
  cases hl : lowerRealLCNFDecl 16 ctx decl "s40b_ref_put_witness" with
  | error e =>
    have hok : (lowerRealLCNFDecl 16 ctx decl "s40b_ref_put_witness").isOk = true := by decide
    rw [hl] at hok
    exact nomatch hok
  | ok d =>
    exact ⟨d, rfl, fun args hst hst' v h_eval =>
      lowerRealLCNFDecl_sound_mtStTasks 16 ctx mo hwf decl args hst hst' v d
        "s40b_ref_put_witness" hl h_eval⟩

end LeanNative.Proofs.H3.MtStTasksBridge
