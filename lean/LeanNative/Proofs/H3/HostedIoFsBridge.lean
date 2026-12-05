import LeanNative.Proofs.H3.StrExtBridge
import LeanNative.Runtime.HostedIoFsLowering
import LeanNative.IR.BridgeHelpers.RealBridgeCtxAndSlices

/-!
# H3.2-HOSTED-IO-FS (Slice 37): Wave A Hosted IO / FS / Process / Sync Shims + C6/C7

Proves the Slice 37 invariants (all C1–C8 conditions, 0 protected files):
1. **Wave A runtime bridge refinement**: closed 15-entry `HostedIoFsSym` / `hostedIoFsLCNFTable`,
   disjointness from `builtinCallNames`, all earlier runtime shim families (`rtStrExt`), and
   `libSymbol`, yielding `lowerRealLCNFDecl_sound_hostedIoFs`, `lowerRealLCNFDecl_sound_rt_hostedIoFs`,
   and `lowerRealLCNFDecl_sound_lib_rt_hostedIoFs`.
2. **C2 / C3 / C4 admission & semantics**: hosted-only (`arch.isFreestandingEmbedded = true`
   rejected), exact borrows (including owned `fname` on `IO.FS.realPath` and its refcount
   consumption), exact `erasedDrop` / `lcVoid` shapes, exact LNIR return types, and Batch 2B
   exclusion (`String.toList`, `ByteArray.mk`, `ByteArray.data`, `ptrAddrUnsafe`,
   `Runtime.markPersistent`, `ST.Prim.*`, `BaseIO.asTask`, `IO.Promise.*`, `IO.wait`).
3. **C6 (`ignoreExport := libCopy`)**: `stage1DExportForeignAllowed` rejects local `@[export]`
   declarations (`ignoreExport = false`), keeps `hasForeign` unconditional, and admits `@[export]`
   library copies (`ignoreExport = true, hasForeign = false`) under private `libSymbol`.
4. **C7 (`BoxedWrapper.dropUnitArgs`)**: `dropUnitArgs = false` is unchanged; `dropUnitArgs = true`
   keeps full wrapper arity (`2` for `realPath._boxed`, `3` for `Handle.read._boxed`), filters only
   `.unit` call arguments while preserving original `n + i` variable IDs and `wrapBorrowDec`
   indices, rejects `.unit` parameters with `decAfter = true`, and assigns disjoint Tier-3 `funId`s
   without moving Tiers 0–2.
-/

namespace LeanNative.Proofs.H3.HostedIoFsBridge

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

/-! ### 1. The Slice 37 table alone -/

/-- The context maps every admitted Slice 37 Wave A constant it calls to that name's shim. -/
def HostedIoFsCalleesWF (ctx : RealBridgeCtx) (o : HostedIoFsOracle) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (hostedIoFsRuntimeCalleeSem? o fn).isSome →
    hostedIoFsRuntimeCalleeShim? fn = some sym

theorem hostedIoFsSym_shim_not_builtin (r : HostedIoFsSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [HostedIoFsSym.shim, HostedIoFsSym.stem, builtinCallNames]

theorem hostedIoFsSym_find_shim (r : HostedIoFsSym) :
    HostedIoFsSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem hostedIoFsBridgeFuncTable_sym (o : HostedIoFsOracle) (r : HostedIoFsSym) :
    hostedIoFsBridgeFuncTable o r.shim = some (r.sem o) := by
  simp only [hostedIoFsBridgeFuncTable, hostedIoFsSym_find_shim, Option.map_some]

theorem hostedIoFsBridgeFuncTable_shim {o : HostedIoFsOracle} {s : String}
    (h : (hostedIoFsBridgeFuncTable o s).isSome) : ∃ r : HostedIoFsSym, s = r.shim := by
  unfold hostedIoFsBridgeFuncTable at h
  cases hf : HostedIoFsSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `hostedIoFsBridgeFuncTable` refines `hostedIoFsRuntimeCalleeSem?` at every local callee. -/
theorem funcsRel_hostedIoFs (ctx : RealBridgeCtx) (o : HostedIoFsOracle)
    (hwf : HostedIoFsCalleesWF ctx o) :
    FuncsRel ctx (hostedIoFsRuntimeCalleeSem? o) (hostedIoFsBridgeFuncTable o) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold hostedIoFsRuntimeCalleeSem? at hsf
  unfold hostedIoFsRuntimeCalleeShim? at hshim
  cases hr : hostedIoFsSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨hostedIoFsSym_shim_not_builtin r, _, hostedIoFsBridgeFuncTable_sym o r, fun _ _ _ h => h⟩

/-- Slice 37 declaration theorem under its own tables. -/
theorem lowerRealLCNFDecl_sound_hostedIoFs (fuel : Nat) (ctx : RealBridgeCtx)
    (o : HostedIoFsOracle) (hwf : HostedIoFsCalleesWF ctx o) (decl : Decl .impure)
    (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (hostedIoFsRuntimeCalleeSem? o) = .ok (v, hst')) :
    evalDeclWith fuel (hostedIoFsBridgeFuncTable o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_hostedIoFs ctx o hwf) h_lower h_eval

/-! ### 2. With every earlier runtime shim family and library copies -/

/-- No earlier runtime shim symbol (through Slice 35 `rtStrExt`) is a Slice 37 shim. -/
theorem rtStrExtBridgeFuncTable_hostedIoFs_none (arch : TargetArch) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (r : HostedIoFsSym) :
    rtStrExtBridgeFuncTable arch cfuel fns o eo r.shim = none := by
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
  simp only [rtStrExtBridgeFuncTable, rtBaStrBridgeFuncTable, rtPanicNullaryBridgeFuncTable,
    rtExprDataBridgeFuncTable, rtPanicBridgeFuncTable, rtCbBridgeFuncTable, rtRnBridgeFuncTable,
    rtIntBridgeFuncTable, rtBaBridgeFuncTable, rtPtrBridgeFuncTable, rtBridgeFuncTable,
    natArrClosureBridgeFuncTable_none_of arch cfuel fns h0,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable,
    baBridgeFuncTable, intBridgeFuncTable, reprNameBridgeFuncTable, convBaEmptyBridgeFuncTable,
    panicBridgeFuncTable, exprDataBridgeFuncTable, panicNullaryBridgeFuncTable,
    baStrBridgeFuncTable, strExtBridgeFuncTable,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every earlier runtime callee plus Slice 37 (`H3.2-HOSTED-IO-FS`). -/
def rtHostedIoFsCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (eo : StrExtOracle) (io : HostedIoFsOracle) (fn : Name) : Option FnSem :=
  (rtStrExtCalleeSem? arch cfuel fns o eo fn).or (hostedIoFsRuntimeCalleeSem? io fn)

/-- LNIR table: every earlier runtime shim plus Slice 37 shims (disjoint symbols). -/
def rtHostedIoFsBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle) (s : String) : Option FnSem :=
  (rtStrExtBridgeFuncTable arch cfuel fns o eo s).or (hostedIoFsBridgeFuncTable io s)

theorem funcsRel_rt_hostedIoFs (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) (hio : HostedIoFsCalleesWF ctx io) :
    FuncsRel ctx (rtHostedIoFsCalleeSem? ctx.arch cfuel fns o eo io)
      (rtHostedIoFsBridgeFuncTable ctx.arch cfuel fns o eo io) :=
  MixHashBridge.funcsRel_or
    (funcsRel_rt_strext ctx cfuel fns o eo hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs hse)
    (funcsRel_hostedIoFs ctx io hio)
    fun _ h₁ h₂ => by
      obtain ⟨r, rfl⟩ := hostedIoFsBridgeFuncTable_shim h₂
      rw [rtStrExtBridgeFuncTable_hostedIoFs_none] at h₁
      exact nomatch h₁

/-- Slice 37 declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_hostedIoFs (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) (hio : HostedIoFsCalleesWF ctx io)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl)
    (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (rtHostedIoFsCalleeSem? ctx.arch cfuel fns o eo io) = .ok (v, hst')) :
    evalDeclWith fuel (rtHostedIoFsBridgeFuncTable ctx.arch cfuel fns o eo io) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_hostedIoFs ctx cfuel fns o eo io hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs hse hio)
    h_lower h_eval

/-- A library copy symbol (`_lean_native_lib_…`) is never a Slice 37 shim (`lean_native_rt_…`). -/
theorem libSymbol_ne_hostedIoFs (n : Name) (r : HostedIoFsSym) : libSymbol n ≠ r.shim := by
  intro he
  have := congrArg (fun s => s.toList.head?) he
  rw [libSymbol_head] at this
  cases r <;> simp [HostedIoFsSym.shim, HostedIoFsSym.stem] at this

/-- No runtime shim symbol, Slice 37 included, is a library copy symbol. -/
theorem rtHostedIoFsBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle) (n : Name) :
    rtHostedIoFsBridgeFuncTable arch cfuel fns o eo io (libSymbol n) = none := by
  have h : HostedIoFsSym.all.find? (·.shim == libSymbol n) = none := by
    rw [List.find?_eq_none]
    intro r _ he
    exact libSymbol_ne_hostedIoFs n r (beq_iff_eq.mp he).symm
  simp only [rtHostedIoFsBridgeFuncTable, rtStrExtBridgeFuncTable_lib_none,
    hostedIoFsBridgeFuncTable, h, Option.map_none, Option.none_or]

/-- Slice 37 + library closure: a caller of copied library constants and of every runtime shim
    family is reproduced at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_hostedIoFs (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) (hio : HostedIoFsCalleesWF ctx io)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState)
    (v : Val) (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtHostedIoFsCalleeSem? ctx.arch cfuel fns o eo io) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtHostedIoFsBridgeFuncTable ctx.arch cfuel fns o eo io) ds k)
      d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_hostedIoFs ctx cfuel fns o eo io hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs hse hio)
    hwf hmod (rtHostedIoFsBridgeFuncTable_lib_none ctx.arch cfuel fns o eo io) k decl mangled d args
    hst hst' v hd h_eval

/-! ### 3. Closed table, C2/C3/C4 admission, and mutant rejection -/

/-- Closed LCNF & C table: Batch 2B / standing H3 excluded symbols stay rejected. -/
theorem hostedIoFsLCNF_closed :
    hostedIoFsRuntimeCalleeShim? ``String.toList = none ∧
      hostedIoFsRuntimeCalleeShim? ``ByteArray.mk = none ∧
      hostedIoFsRuntimeCalleeShim? ``ByteArray.data = none ∧
      hostedIoFsRuntimeCalleeShim? ``ptrAddrUnsafe = none ∧
      hostedIoFsRuntimeCalleeShim? ``Runtime.markPersistent = none ∧
      hostedIoFsRuntimeCalleeShim? `ST.Prim.mkRef = none ∧
      hostedIoFsRuntimeCalleeShim? `BaseIO.asTask = none ∧
      hostedIoFsRuntimeCalleeShim? `IO.Promise.new = none ∧
      hostedIoFsRuntimeCalleeShim? `IO.wait = none ∧
      inHostedIoFsRuntimeTable "lean_string_data" = false ∧
      inHostedIoFsRuntimeTable "lean_byte_array_mk" = false ∧
      inHostedIoFsRuntimeTable "lean_byte_array_data" = false ∧
      inHostedIoFsRuntimeTable "lean_ptr_addr" = false ∧
      inHostedIoFsRuntimeTable "lean_mark_persistent" = false ∧
      inHostedIoFsRuntimeTable "lean_st_mk_ref" = false := by
  decide

/-- Exact shim names of all 15 admitted Wave A constants. -/
theorem hostedIoFsLCNF_shims :
    hostedIoFsRuntimeCalleeShim? ``IO.getStdout = some "lean_native_rt_get_stdout" ∧
      hostedIoFsRuntimeCalleeShim? ``IO.getStderr = some "lean_native_rt_get_stderr" ∧
      hostedIoFsRuntimeCalleeShim? ``IO.FS.Handle.mk = some "lean_native_rt_io_prim_handle_mk" ∧
      hostedIoFsRuntimeCalleeShim? ``IO.FS.Handle.read = some "lean_native_rt_io_prim_handle_read" ∧
      hostedIoFsRuntimeCalleeShim? ``IO.FS.realPath = some "lean_native_rt_io_realpath" ∧
      hostedIoFsRuntimeCalleeShim? ``System.FilePath.metadata = some "lean_native_rt_io_metadata" ∧
      hostedIoFsRuntimeCalleeShim? ``IO.Process.exit = some "lean_native_rt_io_exit" ∧
      hostedIoFsRuntimeCalleeShim? `Std.BaseMutex.new = some "lean_native_rt_io_basemutex_new" ∧
      hostedIoFsRuntimeCalleeShim? `Std.BaseMutex.lock = some "lean_native_rt_io_basemutex_lock" ∧
      hostedIoFsRuntimeCalleeShim? `Std.BaseMutex.tryLock = some "lean_native_rt_io_basemutex_try_lock" ∧
      hostedIoFsRuntimeCalleeShim? `Std.BaseMutex.unlock = some "lean_native_rt_io_basemutex_unlock" ∧
      hostedIoFsRuntimeCalleeShim? `Std.Condvar.new = some "lean_native_rt_io_condvar_new" ∧
      hostedIoFsRuntimeCalleeShim? `Std.Condvar.wait = some "lean_native_rt_io_condvar_wait" ∧
      hostedIoFsRuntimeCalleeShim? `Std.Condvar.notifyOne = some "lean_native_rt_io_condvar_notify_one" ∧
      hostedIoFsRuntimeCalleeShim? `Std.Condvar.notifyAll = some "lean_native_rt_io_condvar_notify_all" := by
  decide

/-- C4 (Hosted-Only): every freestanding embedded target rejects every Wave A shim. -/
theorem hostedIoFs_freestanding_excluded (arch : TargetArch)
    (hEmb : arch.isFreestandingEmbedded = true) (n : Name) (reason : InitReason)
    (ps? : Option (List (Bool × Bool × Bool))) :
    hostedIoFsCalleeAdmitOnArch? arch n reason ps? = none := by
  simp [hostedIoFsCalleeAdmitOnArch?, hEmb]

/-- C2 ownership mutant rejection: flipping borrow on any runtime arg is rejected. -/
theorem hostedIoFs_ownership_mutant_rejected :
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.realPath (.runtimeTable "lean_io_realpath")
      (some [(false, true, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.Handle.mk (.runtimeTable "lean_io_prim_handle_mk")
      (some [(false, false, false), (false, false, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.Handle.read (.runtimeTable "lean_io_prim_handle_read")
      (some [(false, false, false), (false, false, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``System.FilePath.metadata (.runtimeTable "lean_io_metadata")
      (some [(false, false, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.BaseMutex.lock (.runtimeTable "lean_io_basemutex_lock")
      (some [(false, false, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.BaseMutex.tryLock (.runtimeTable "lean_io_basemutex_try_lock")
      (some [(false, false, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.BaseMutex.unlock (.runtimeTable "lean_io_basemutex_unlock")
      (some [(false, false, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.Condvar.wait (.runtimeTable "lean_io_condvar_wait")
      (some [(false, false, false), (false, true, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.Condvar.wait (.runtimeTable "lean_io_condvar_wait")
      (some [(false, true, false), (false, false, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.Condvar.notifyOne (.runtimeTable "lean_io_condvar_notify_one")
      (some [(false, false, false), (false, false, true)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.Condvar.notifyAll (.runtimeTable "lean_io_condvar_notify_all")
      (some [(false, false, false), (false, false, true)]) = none := by
  decide

/-- Symbol mutant rejection: any mismatched `InitReason` is rejected. -/
theorem hostedIoFs_symbol_mutant_rejected (n : Name) (r : HostedIoFsSym)
    (hn : hostedIoFsSymOfLCNFName? n = some r) (reason : InitReason)
    (hbad : reason ≠ .runtimeTable r.sym) (ps? : Option (List (Bool × Bool × Bool))) :
    hostedIoFsCalleeAdmit? n reason ps? = none := by
  unfold hostedIoFsCalleeAdmit?
  rw [hn]
  cases ps? with
  | none => rfl
  | some ps =>
    cases reason with
    | runtimeTable s =>
      have hne : s ≠ r.sym := fun h => hbad (congrArg InitReason.runtimeTable h)
      have hb : (InitReason.runtimeTable s == InitReason.runtimeTable r.sym) = false := by
        show (s == r.sym) = false
        exact beq_false_of_ne hne
      simp [hb]
    | _ => rfl

/-- Every Wave A shim enters `erasedDropCallees`, and missing `lcVoid`/`lcErased` is rejected. -/
theorem hostedIoFs_erased_shape_required :
    (∀ r : HostedIoFsSym, hostedIoFsDropsErased r = true) ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.getStdout (.runtimeTable "lean_get_stdout") (some []) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.realPath (.runtimeTable "lean_io_realpath")
      (some [(false, false, false)]) = none ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.Process.exit (.runtimeTable "lean_io_exit")
      (some [(false, false, false), (false, false, true)]) = none ∧
    hostedIoFsCallArgsOk ``IO.Process.exit 3 1 true true = true ∧
    hostedIoFsCallArgsOk ``IO.Process.exit 3 1 false true = false ∧
    hostedIoFsCallArgsOk ``IO.FS.realPath 2 1 false true = true ∧
    hostedIoFsCallArgsOk ``IO.FS.realPath 2 1 false false = false := by
  refine ⟨fun _ => rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact C2 admission on hosted `.x86_64` for all 15 Wave A entries. -/
theorem hostedIoFs_admit_exact :
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.getStdout (.runtimeTable "lean_get_stdout")
      (some [(false, false, true)]) = some "lean_native_rt_get_stdout" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.getStderr (.runtimeTable "lean_get_stderr")
      (some [(false, false, true)]) = some "lean_native_rt_get_stderr" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.Handle.mk (.runtimeTable "lean_io_prim_handle_mk")
      (some [(false, true, false), (false, false, false), (false, false, true)]) =
      some "lean_native_rt_io_prim_handle_mk" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.Handle.read (.runtimeTable "lean_io_prim_handle_read")
      (some [(false, true, false), (false, false, false), (false, false, true)]) =
      some "lean_native_rt_io_prim_handle_read" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.FS.realPath (.runtimeTable "lean_io_realpath")
      (some [(false, false, false), (false, false, true)]) = some "lean_native_rt_io_realpath" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``System.FilePath.metadata (.runtimeTable "lean_io_metadata")
      (some [(false, true, false), (false, false, true)]) = some "lean_native_rt_io_metadata" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 ``IO.Process.exit (.runtimeTable "lean_io_exit")
      (some [(true, false, false), (false, false, false), (false, false, true)]) =
      some "lean_native_rt_io_exit" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.BaseMutex.new (.runtimeTable "lean_io_basemutex_new")
      (some [(false, false, true)]) = some "lean_native_rt_io_basemutex_new" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.BaseMutex.lock (.runtimeTable "lean_io_basemutex_lock")
      (some [(false, true, false), (false, false, true)]) = some "lean_native_rt_io_basemutex_lock" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.BaseMutex.tryLock (.runtimeTable "lean_io_basemutex_try_lock")
      (some [(false, true, false), (false, false, true)]) = some "lean_native_rt_io_basemutex_try_lock" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.BaseMutex.unlock (.runtimeTable "lean_io_basemutex_unlock")
      (some [(false, true, false), (false, false, true)]) = some "lean_native_rt_io_basemutex_unlock" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.Condvar.new (.runtimeTable "lean_io_condvar_new")
      (some [(false, false, true)]) = some "lean_native_rt_io_condvar_new" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.Condvar.wait (.runtimeTable "lean_io_condvar_wait")
      (some [(false, true, false), (false, true, false), (false, false, true)]) =
      some "lean_native_rt_io_condvar_wait" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.Condvar.notifyOne (.runtimeTable "lean_io_condvar_notify_one")
      (some [(false, true, false), (false, false, true)]) = some "lean_native_rt_io_condvar_notify_one" ∧
    hostedIoFsCalleeAdmitOnArch? .x86_64 `Std.Condvar.notifyAll (.runtimeTable "lean_io_condvar_notify_all")
      (some [(false, true, false), (false, false, true)]) = some "lean_native_rt_io_condvar_notify_all" := by
  decide

/-- C2 / C3 exact LNIR return types across all 15 Wave A shims. -/
theorem hostedIoFs_retTy_exact :
    hostedIoFsCalleeRetTy .getStdout = .objPtr ∧
    hostedIoFsCalleeRetTy .getStderr = .objPtr ∧
    hostedIoFsCalleeRetTy .ioPrimHandleMk = .objPtr ∧
    hostedIoFsCalleeRetTy .ioPrimHandleRead = .objPtr ∧
    hostedIoFsCalleeRetTy .ioRealpath = .objPtr ∧
    hostedIoFsCalleeRetTy .ioMetadata = .objPtr ∧
    hostedIoFsCalleeRetTy .ioExit = .objPtr ∧
    hostedIoFsCalleeRetTy .ioBasemutexTryLock = .i8 ∧
    hostedIoFsCalleeRetTy .ioBasemutexNew = .taggedPtr ∧
    hostedIoFsCalleeRetTy .ioBasemutexLock = .taggedPtr ∧
    hostedIoFsCalleeRetTy .ioBasemutexUnlock = .taggedPtr ∧
    hostedIoFsCalleeRetTy .ioCondvarNew = .taggedPtr ∧
    hostedIoFsCalleeRetTy .ioCondvarWait = .taggedPtr ∧
    hostedIoFsCalleeRetTy .ioCondvarNotifyOne = .taggedPtr ∧
    hostedIoFsCalleeRetTy .ioCondvarNotifyAll = .taggedPtr := by
  simp [hostedIoFsCalleeRetTy]

/-- C2 ownership semantics: `rtIoRealpath` decrements its owned `fname` before invoking the oracle. -/
theorem hostedIoFs_realPath_consumes_owned (o : HostedIoFsOracle) (st0 : HeapState)
    (v : Val) (s : String) (hs : strArg st0 v = .ok s) :
    rtIoRealpath o [v] st0 =
      ((decRefVal st0 v).bind fun st1 => o.realPath s st1) := by
  simp [rtIoRealpath, StrSym.withStr, hs, bind, Except.bind]

/-- Bad arity fails closed on every Wave A shim. -/
theorem hostedIoFs_arity_rejected (o : HostedIoFsOracle) (r : HostedIoFsSym)
    (args : List Val) (hlen : args.length ≠ r.sig.args.length) :
    ∃ e, r.sem o args HeapState.empty = .error e := by
  cases r <;> (
    simp only [HostedIoFsSym.sig, List.length_cons, List.length_nil] at hlen
    cases args with
    | nil =>
      first
      | exact absurd rfl hlen
      | exact ⟨_, rfl⟩
    | cons a rest =>
      cases rest with
      | nil =>
        first
        | exact absurd rfl hlen
        | exact ⟨_, rfl⟩
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          first
          | exact absurd rfl hlen
          | exact ⟨_, rfl⟩
        | cons c rest3 =>
          exact ⟨_, rfl⟩)

/-! ### 4. C6 (`ignoreExport := libCopy`) -/

/-- C6: `stage1DExportForeignAllowed` keeps local `@[export]` (`ignoreExport = false`) and any
    `hasForeign = true` strictly rejected, while allowing `@[export]` library copies
    (`ignoreExport = true`, `hasForeign = false`) emitted under their private `libSymbol`. -/
theorem stage1DExportForeignAllowed_spec :
    stage1DExportForeignAllowed false true false = false ∧
    (∀ ie he, stage1DExportForeignAllowed ie he true = false) ∧
    stage1DExportForeignAllowed true true false = true ∧
    stage1DExportForeignAllowed false false false = true := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro ie he
  cases ie <;> cases he <;> rfl

/-! ### 5. C7 (`BoxedWrapper.dropUnitArgs` & Tier-3 `funId` disjointness) -/

/-- C7: with `dropUnitArgs = false` (the default), `boxedWrapperCallArgs` is bit-for-bit unchanged. -/
theorem boxedWrapper_dropUnitArgs_false_unchanged (ps : List WParam) :
    boxedWrapperCallArgs ps false = (List.range ps.length).map (ps.length + ·) := rfl

/-- C7: `dropUnitArgs = true` preserves full wrapper arity (`params.length = ps.length`), drops
    ONLY `.unit` arguments from the call while preserving original `n + i` variable IDs, and
    `mkBoxedWrapperDecl?` rejects any `.unit` parameter with `decAfter = true` (`borrow = true`). -/
theorem boxedWrapper_dropUnitArgs_preserves_arity_and_guards (funId : Nat) (fSym : String)
    (ps : List WParam) (retTy : LNIRType) :
    (mkBoxedWrapperDecl funId fSym ps retTy true).params.length = ps.length ∧
    (∀ v ∈ boxedWrapperCallArgs ps true, ps.length ≤ v ∧ v < 2 * ps.length) ∧
    (∀ p ∈ ps, p.ty = .unit → p.borrow = true →
      mkBoxedWrapperDecl? funId fSym ps retTy true = none) := by
  refine ⟨by simp [mkBoxedWrapperDecl], ?_, ?_⟩
  · intro v hv
    simp only [boxedWrapperCallArgs, ↓reduceIte, List.mem_filterMap] at hv
    obtain ⟨⟨i, p⟩, hmem, hres⟩ := hv
    have hi : i ∈ List.range ps.length := (List.of_mem_zip hmem).1
    rw [List.mem_range] at hi
    split at hres
    · cases hres
    · injection hres with hvEq
      have h1 : ps.length ≤ ps.length + i := Nat.le_add_right _ _
      have h2 : ps.length + i < 2 * ps.length := by omega
      exact hvEq ▸ ⟨h1, h2⟩
  · intro p hp hty hbor
    simp only [mkBoxedWrapperDecl?, Bool.not_true, Bool.false_or, ite_eq_right_iff,
      reduceCtorEq, imp_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, not_and]
    intro _ _ h
    have ht := h p hp
    simp only [hty, WParam.decAfter, WParam.cls, boxClsOf, hbor] at ht
    exact absurd ht (by decide)

/-- C7 concrete verification of `IO.FS.realPath._boxed` (arity 2, call `[2]`, no `decRef`) and
    `IO.FS.Handle.read._boxed` (arity 3, unboxes `USize` at arg 1 with `decRef 1`, calls `[3, 4]`,
    and decrements borrowed `h` at arg 0 after the call). -/
theorem boxedWrapper_realPath_and_handleRead_exact :
    let rpPs : List WParam := [⟨.objPtr, false⟩, ⟨.unit, false⟩]
    let hrPs : List WParam := [⟨.taggedPtr, true⟩, ⟨.usize, false⟩, ⟨.unit, false⟩]
    (mkBoxedWrapperDecl? 100 "lean_native_rt_io_realpath" rpPs .objPtr true).map (·.params.length) = some 2 ∧
    boxedWrapperCallArgs rpPs true = [2] ∧
    (mkBoxedWrapperDecl? 101 "lean_native_rt_io_prim_handle_read" hrPs .objPtr true).map (·.params.length) = some 3 ∧
    boxedWrapperCallArgs hrPs true = [3, 4] ∧
    (hrPs.getD 0 default).decAfter = true ∧
    (hrPs.getD 1 default).decBox = true ∧
    (hrPs.getD 2 default).decAfter = false ∧
    boxedWrapperBody "lean_native_rt_io_prim_handle_read" hrPs .objPtr true =
      .letBind 3 .taggedPtr (.scalar (.var 0))
        (.letBind 4 .usize (.unboxScalar 1 .usize)
          (.decRef 1 1
            (.letBind 5 .unit (.scalar (.var 2))
              (.letBind 6 .objPtr (.call "lean_native_rt_io_prim_handle_read" [3, 4] .objPtr false)
                (.decRef 0 1
                  (.letBind 7 .objPtr (.scalar (.var 6)) (.ret 7))))))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Tier-3 `hostedIoFsShim` `funId`s preserve Tiers 0–2 bit-for-bit and land strictly above
    `localBase + shimNames.length + libNames.length` (disjoint from Tiers 0, 1, 2). -/
theorem papTargetFunIdWithHostedAt_tier3_disjoint (localBase : Nat)
    (localNames libNames shimNames hostedShimNames : List Name) (fn base : Name) (fid : Nat)
    (h : papTargetFunIdWithHostedAt? localBase localNames libNames shimNames hostedShimNames fn =
      some (.hostedIoFsShim, base, fid)) :
    papTargetFunIdAt? localBase localNames libNames shimNames fn = none ∧
    localBase + shimNames.length + libNames.length ≤ fid ∧
    fid < localBase + shimNames.length + libNames.length + hostedShimNames.length := by
  unfold papTargetFunIdWithHostedAt? at h
  cases h3 : papTargetFunIdAt? localBase localNames libNames shimNames fn with
  | some p =>
    rcases p with ⟨t, b, id⟩
    cases t <;> simp [h3] at h
  | none =>
    rw [h3] at h
    cases hb : papTargetBase? hostedShimNames fn with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h
      have hmem : b ∈ hostedShimNames := by
        unfold papTargetBase? at hb
        split at hb
        · split at hb
          · injection hb with hb'; subst hb'; exact List.contains_iff_mem.mp ‹_›
          · split at hb
            · injection hb with hb'; subst hb'; exact List.contains_iff_mem.mp ‹_›
            · cases hb
        · split at hb
          · injection hb with hb'; subst hb'; exact List.contains_iff_mem.mp ‹_›
          · cases hb
      have hlt : hostedShimNames.idxOf b < hostedShimNames.length := List.idxOf_lt_length_of_mem hmem
      exact ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hlt _⟩

end LeanNative.Proofs.H3.HostedIoFsBridge
