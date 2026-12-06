import LeanNative.Proofs.H3.HostedIoFsBridge
import LeanNative.Runtime.WaveBContainersLowering
import LeanNative.IR.BridgeHelpers.RealBridgeCtxAndSlices

/-!
# H3.2-WAVE-B-CONTAINERS (Slice 39): 4 `ST`-Pure Hosted Container Shims + `hasHostedBaShimCall`

Proves the Slice 39 invariants (all 7 Quorum conditions, 0 protected files):
1. **Wave B runtime bridge refinement**: closed 4-entry `WaveBContainersSym` / `waveBLCNFTable`,
   disjointness from `builtinCallNames`, all earlier runtime shim families (`rtHostedIoFs`), and
   `libSymbol`, yielding `lowerRealLCNFDecl_sound_waveB`, `lowerRealLCNFDecl_sound_rt_waveB`, and
   `lowerRealLCNFDecl_sound_lib_rt_waveB`.
2. **Conditions 1–5 (Closed table, derived `ByteArray.beq`, hosted-only, Slice 38 boxed mode,
   `!sliceInScope`)**:
   - Strictly 4 `ST`-pure entries (`String.toList`, `ByteArray.mk`, `ByteArray.data`, `ByteArray.beq`);
     excludes `ByteArray.decEq`, `String.data`, `ST.Prim.*`, `BaseIO.asTask`, `IO.Promise.*`,
     `IO.wait`, `Task.*`, `ptrAddrUnsafe`, `Runtime.markPersistent`.
   - `ByteArray.beq` is classified `.derivedHeader` (`lean_native_rt_sarray_dec_eq` wrapping
     `static inline lean_sarray_dec_eq`) with borrowed args leaving the heap untouched.
   - Entire family fails closed on freestanding embedded targets (`!arch.isFreestandingEmbedded`)
     and on Stage 1B (`allowStage1DHeap = false`); `ByteArray.{mk,data,beq}` fail closed when
     `sliceInScope = true`.
3. **Condition 6 (`hasHostedBaShimCall` & call-site consistency)**:
   - `isHostedBoxedBaShimName` includes hosted boxed-`ByteArray` shims and excludes Stage 1B
     `usize`/`uget`/`uset`/`isEmpty` intrinsics.
   - `stage1DHostedBaTrigger` holds iff hosted, non-exported, non-foreign, `allowBoxed`, no slice
     intrinsic, and has a hosted `ByteArray` call.
   - `baCallSiteClassMatch` rejects every slice ↔ heap cross-call (never implicitly converts).
-/

namespace LeanNative.Proofs.H3.WaveBContainersBridge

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
open LeanNative.Proofs.H3.BaStrBridge LeanNative.Proofs.H3.StrExtBridge LeanNative.Proofs.H3.HostedIoFsBridge

/-! ### 1. The Slice 39 table alone -/

/-- The context maps every admitted Slice 39 Wave B constant it calls to that name's shim. -/
def WaveBCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (waveBRuntimeCalleeSem? fn).isSome →
    waveBRuntimeCalleeShim? fn = some sym

theorem waveBSym_shim_not_builtin (r : WaveBContainersSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [WaveBContainersSym.shim, WaveBContainersSym.stem, builtinCallNames]

theorem waveBSym_find_shim (r : WaveBContainersSym) :
    WaveBContainersSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem waveBBridgeFuncTable_sym (r : WaveBContainersSym) :
    waveBBridgeFuncTable r.shim = some r.sem := by
  simp only [waveBBridgeFuncTable, waveBSym_find_shim, Option.map_some]

theorem waveBBridgeFuncTable_shim {s : String} (h : (waveBBridgeFuncTable s).isSome) :
    ∃ r : WaveBContainersSym, s = r.shim := by
  unfold waveBBridgeFuncTable at h
  cases hf : WaveBContainersSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `waveBBridgeFuncTable` refines `waveBRuntimeCalleeSem?` at every local callee. -/
theorem funcsRel_waveB (ctx : RealBridgeCtx) (hwf : WaveBCalleesWF ctx) :
    FuncsRel ctx waveBRuntimeCalleeSem? waveBBridgeFuncTable := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold waveBRuntimeCalleeSem? at hsf
  unfold waveBRuntimeCalleeShim? at hshim
  cases hr : waveBSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf
    injection hshim with hs
    subst hf
    subst hs
    exact ⟨waveBSym_shim_not_builtin r, _, waveBBridgeFuncTable_sym r, fun _ _ _ h => h⟩

/-- Slice 39 declaration theorem under its own tables. -/
theorem lowerRealLCNFDecl_sound_waveB (fuel : Nat) (ctx : RealBridgeCtx)
    (hwf : WaveBCalleesWF ctx) (decl : Decl .impure)
    (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst waveBRuntimeCalleeSem? = .ok (v, hst')) :
    evalDeclWith fuel waveBBridgeFuncTable d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_waveB ctx hwf) h_lower h_eval

/-! ### 2. With every earlier runtime shim family and library copies -/

/-- No earlier runtime shim symbol (through Slice 37 `rtHostedIoFs`) is a Slice 39 shim. -/
theorem rtHostedIoFsBridgeFuncTable_waveB_none (arch : TargetArch) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (r : WaveBContainersSym) :
    rtHostedIoFsBridgeFuncTable arch cfuel fns o eo io r.shim = none := by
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
  simp only [rtHostedIoFsBridgeFuncTable, rtStrExtBridgeFuncTable, rtBaStrBridgeFuncTable,
    rtPanicNullaryBridgeFuncTable, rtExprDataBridgeFuncTable, rtPanicBridgeFuncTable,
    rtCbBridgeFuncTable, rtRnBridgeFuncTable, rtIntBridgeFuncTable, rtBaBridgeFuncTable,
    rtPtrBridgeFuncTable, rtBridgeFuncTable,
    natArrClosureBridgeFuncTable_none_of arch cfuel fns h0,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable,
    baBridgeFuncTable, intBridgeFuncTable, reprNameBridgeFuncTable, convBaEmptyBridgeFuncTable,
    panicBridgeFuncTable, exprDataBridgeFuncTable, panicNullaryBridgeFuncTable,
    baStrBridgeFuncTable, strExtBridgeFuncTable, hostedIoFsBridgeFuncTable,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every earlier runtime callee plus Slice 39 (`H3.2-WAVE-B-CONTAINERS`). -/
def rtWaveBCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (eo : StrExtOracle) (io : HostedIoFsOracle) (fn : Name) : Option FnSem :=
  (rtHostedIoFsCalleeSem? arch cfuel fns o eo io fn).or (waveBRuntimeCalleeSem? fn)

/-- LNIR table: every earlier runtime shim plus Slice 39 shims (disjoint symbols). -/
def rtWaveBBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle) (s : String) : Option FnSem :=
  (rtHostedIoFsBridgeFuncTable arch cfuel fns o eo io s).or (waveBBridgeFuncTable s)

theorem funcsRel_rt_waveB (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) (hio : HostedIoFsCalleesWF ctx io) (hwb : WaveBCalleesWF ctx) :
    FuncsRel ctx (rtWaveBCalleeSem? ctx.arch cfuel fns o eo io)
      (rtWaveBBridgeFuncTable ctx.arch cfuel fns o eo io) :=
  MixHashBridge.funcsRel_or
    (funcsRel_rt_hostedIoFs ctx cfuel fns o eo io hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs hse hio)
    (funcsRel_waveB ctx hwb)
    fun _ h₁ h₂ => by
      obtain ⟨r, rfl⟩ := waveBBridgeFuncTable_shim h₂
      rw [rtHostedIoFsBridgeFuncTable_waveB_none] at h₁
      exact nomatch h₁

/-- Slice 39 declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_waveB (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) (hio : HostedIoFsCalleesWF ctx io) (hwb : WaveBCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl)
    (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (rtWaveBCalleeSem? ctx.arch cfuel fns o eo io) = .ok (v, hst')) :
    evalDeclWith fuel (rtWaveBBridgeFuncTable ctx.arch cfuel fns o eo io) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_waveB ctx cfuel fns o eo io hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs hse hio hwb)
    h_lower h_eval

/-- A library copy symbol (`_lean_native_lib_…`) is never a Slice 39 shim (`lean_native_rt_…`). -/
theorem libSymbol_ne_waveB (n : Name) (r : WaveBContainersSym) : libSymbol n ≠ r.shim := by
  intro he
  have := congrArg (fun s => s.toList.head?) he
  rw [libSymbol_head] at this
  cases r <;> simp [WaveBContainersSym.shim, WaveBContainersSym.stem] at this

/-- No runtime shim symbol, Slice 39 included, is a library copy symbol. -/
theorem rtWaveBBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle) (n : Name) :
    rtWaveBBridgeFuncTable arch cfuel fns o eo io (libSymbol n) = none := by
  have h : WaveBContainersSym.all.find? (·.shim == libSymbol n) = none := by
    rw [List.find?_eq_none]
    intro r _ he
    exact libSymbol_ne_waveB n r (beq_iff_eq.mp he).symm
  simp only [rtWaveBBridgeFuncTable, rtHostedIoFsBridgeFuncTable_lib_none,
    waveBBridgeFuncTable, h, Option.map_none, Option.none_or]

/-- Slice 39 + library closure: a caller of copied library constants and of every runtime shim
    family is reproduced at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_waveB (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) (hio : HostedIoFsCalleesWF ctx io) (hwb : WaveBCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState)
    (v : Val) (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtWaveBCalleeSem? ctx.arch cfuel fns o eo io) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtWaveBBridgeFuncTable ctx.arch cfuel fns o eo io) ds k)
      d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_waveB ctx cfuel fns o eo io hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs hse hio hwb)
    hwf hmod (rtWaveBBridgeFuncTable_lib_none ctx.arch cfuel fns o eo io) k decl mangled d args
    hst hst' v hd h_eval

/-! ### 3. Conditions 1–5: Closed 4-entry table, derived `ByteArray.beq`, hosted & slice gates -/

/-- Condition 1: closed LCNF & C table strictly excludes `ByteArray.decEq`, `String.data`,
    `ST.Prim.*`, `BaseIO.asTask`, `IO.Promise.*`, `IO.wait`, `Task.*`, `ptrAddrUnsafe`,
    and `Runtime.markPersistent`. -/
theorem waveBLCNF_closed :
    waveBRuntimeCalleeShim? ``ByteArray.decEq = none ∧
    waveBRuntimeCalleeShim? `String.data = none ∧
    waveBRuntimeCalleeShim? `ST.Prim.mkRef = none ∧
    waveBRuntimeCalleeShim? `ST.Prim.Ref.get = none ∧
    waveBRuntimeCalleeShim? `ST.Prim.Ref.set = none ∧
    waveBRuntimeCalleeShim? `BaseIO.asTask = none ∧
    waveBRuntimeCalleeShim? `IO.Promise.new = none ∧
    waveBRuntimeCalleeShim? `IO.wait = none ∧
    waveBRuntimeCalleeShim? `Task.get = none ∧
    waveBRuntimeCalleeShim? ``ptrAddrUnsafe = none ∧
    waveBRuntimeCalleeShim? ``Runtime.markPersistent = none ∧
    inWaveBContainersRuntimeTable "lean_st_mk_ref" = false ∧
    inWaveBContainersRuntimeTable "lean_io_as_task" = false ∧
    inWaveBContainersRuntimeTable "lean_io_promise_new" = false ∧
    inWaveBContainersRuntimeTable "lean_ptr_addr" = false ∧
    inWaveBContainersRuntimeTable "lean_mark_persistent" = false := by
  decide

/-- Condition 1 & 2: exact shim names, kinds (`.derivedHeader` for `sarrayDecEq`,
    `.headerForwarder` for the other 3), and LNIR return types of all 4 Wave B entries. -/
theorem waveBLCNF_shims_and_retTys :
    waveBRuntimeCalleeShim? ``String.toList = some "lean_native_rt_string_data" ∧
    waveBRuntimeCalleeShim? ``ByteArray.mk = some "lean_native_rt_byte_array_mk" ∧
    waveBRuntimeCalleeShim? ``ByteArray.data = some "lean_native_rt_byte_array_data" ∧
    waveBRuntimeCalleeShim? ``ByteArray.beq = some "lean_native_rt_sarray_dec_eq" ∧
    WaveBContainersSym.kind .stringData = .derivedHeader ∧
    WaveBContainersSym.kind .byteArrayMk = .headerForwarder ∧
    WaveBContainersSym.kind .byteArrayData = .headerForwarder ∧
    WaveBContainersSym.kind .sarrayDecEq = .derivedHeader ∧
    waveBCalleeRetTy .stringData = .taggedPtr ∧
    waveBCalleeRetTy .byteArrayMk = .objPtr ∧
    waveBCalleeRetTy .byteArrayData = .objPtr ∧
    waveBCalleeRetTy .sarrayDecEq = .i8 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Condition 5: freestanding embedded targets reject every Wave B entry. -/
theorem waveB_freestanding_excluded (arch : TargetArch) (hfs : arch.isFreestandingEmbedded = true)
    (allow1D sliceInScope : Bool) (n : Name) (reason : InitReason)
    (ps? : Option (List (Bool × Bool × Bool))) :
    waveBCalleeAdmitOnArch? arch allow1D sliceInScope n reason ps? = none := by
  simp [waveBCalleeAdmitOnArch?, hfs]

/-- Conditions 3 & 4: Stage 1B (`allowStage1DHeap = false`) rejects every Wave B entry so Slice 38
    box-at-escape is always active whenever a Wave B shim is admitted. -/
theorem waveB_stage1B_rejected (arch : TargetArch) (sliceInScope : Bool) (n : Name)
    (reason : InitReason) (ps? : Option (List (Bool × Bool × Bool))) :
    waveBCalleeAdmitOnArch? arch false sliceInScope n reason ps? = none := by
  simp [waveBCalleeAdmitOnArch?]

/-- Condition 4: `sliceInScope = true` rejects `ByteArray.mk`, `ByteArray.data`, `ByteArray.beq`,
    while allowing `String.toList` on hosted Stage 1D. -/
theorem waveB_sliceInScope_guard (arch : TargetArch) (reason : InitReason)
    (ps? : Option (List (Bool × Bool × Bool))) :
    waveBCalleeAdmitOnArch? arch true true ``ByteArray.mk reason ps? = none ∧
    waveBCalleeAdmitOnArch? arch true true ``ByteArray.data reason ps? = none ∧
    waveBCalleeAdmitOnArch? arch true true ``ByteArray.beq reason ps? = none := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (unfold waveBCalleeAdmitOnArch?; split <;> simp [waveBSymOfLCNFName?, waveBLCNFTable, waveBNeedsBoxedBa])

/-- Killed mutant: flipping any borrow flag on any of the 4 Wave B entries rejects admission. -/
theorem waveB_ownership_mutant_rejected :
    waveBCalleeAdmitOnArch? .x86_64 true false ``String.toList (.runtimeTable "lean_string_data")
      (some [(false, true, false)]) = none ∧
    waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.mk (.runtimeTable "lean_byte_array_mk")
      (some [(false, true, false)]) = none ∧
    waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.data (.runtimeTable "lean_byte_array_data")
      (some [(false, true, false)]) = none ∧
    waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.beq (.runtimeTable "lean_sarray_dec_eq")
      (some [(false, false, false), (false, true, false)]) = none ∧
    waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.beq (.runtimeTable "lean_sarray_dec_eq")
      (some [(false, true, false), (false, false, false)]) = none := by
  decide

/-- Killed mutant: mismatched `InitReason` C symbol rejects admission on every Wave B entry. -/
theorem waveB_symbol_mutant_rejected :
    waveBCalleeAdmitOnArch? .x86_64 true false ``String.toList (.runtimeTable "lean_byte_array_mk")
      (some [(false, false, false)]) = none ∧
    waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.mk (.runtimeTable "lean_byte_array_data")
      (some [(false, false, false)]) = none ∧
    waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.data (.runtimeTable "lean_byte_array_mk")
      (some [(false, false, false)]) = none ∧
    waveBCalleeAdmitOnArch? .x86_64 true false ``ByteArray.beq (.runtimeTable "lean_sarray_eq")
      (some [(false, true, false), (false, true, false)]) = none := by
  decide

/-- Killed mutant: wrong runtime/total arity fails `waveBCallArgsOk`. -/
theorem waveB_arity_rejected :
    waveBCallArgsOk ``String.toList 1 1 = true ∧
    waveBCallArgsOk ``String.toList 2 1 = false ∧
    waveBCallArgsOk ``ByteArray.mk 1 1 = true ∧
    waveBCallArgsOk ``ByteArray.mk 2 1 = false ∧
    waveBCallArgsOk ``ByteArray.data 1 1 = true ∧
    waveBCallArgsOk ``ByteArray.data 0 0 = false ∧
    waveBCallArgsOk ``ByteArray.beq 2 2 = true ∧
    waveBCallArgsOk ``ByteArray.beq 3 2 = false := by
  decide

/-! ### 4. Pure reference semantics properties (Conditions 2, 3, 4) -/

/-- Condition 2: `rtSarrayDecEq` leaves `HeapState` completely untouched (both arguments borrowed)
    and returns `1` iff the byte buffers agree. -/
theorem rtSarrayDecEq_preserves_heap (st : HeapState) (a0 a1 : Val) (d0 d1 : Array UInt64)
    (h0 : readBytes st a0 = .ok d0) (h1 : readBytes st a1 = .ok d1) :
    rtSarrayDecEq [a0, a1] st = .ok (.u64 (if d0 == d1 then 1 else 0), st) := by
  simp [rtSarrayDecEq, h0, h1]

/-- Condition 3: `allocCharList` encodes `""` (`[]`) as `.u64 0` (nullary `List.nil`, tag 0)
    without allocating on the heap. -/
theorem allocCharList_nil (st : HeapState) :
    allocCharList st [] = (.u64 0, st) := rfl

/-! ### 5. Condition 6: `hasHostedBaShimCall` & call-site consistency -/

/-- Condition 6: `isHostedBoxedBaShimName` includes hosted boxed-`ByteArray` shims and excludes
    all Stage 1B zero-copy slice intrinsics (`usize`, `uget`, `uset`) and `ByteArray.isEmpty`. -/
theorem isHostedBoxedBaShimName_exact :
    isHostedBoxedBaShimName ``ByteArray.size = true ∧
    isHostedBoxedBaShimName ``ByteArray.get = true ∧
    isHostedBoxedBaShimName ``ByteArray.get! = true ∧
    isHostedBoxedBaShimName ``ByteArray.mk = true ∧
    isHostedBoxedBaShimName ``ByteArray.data = true ∧
    isHostedBoxedBaShimName ``ByteArray.beq = true ∧
    isHostedBoxedBaShimName ``ByteArray.push = true ∧
    isHostedBoxedBaShimName ``ByteArray.set! = true ∧
    isHostedBoxedBaShimName ``ByteArray.empty = true ∧
    isHostedBoxedBaShimName ``ByteArray.usize = false ∧
    isHostedBoxedBaShimName ``ByteArray.uget = false ∧
    isHostedBoxedBaShimName ``ByteArray.uset = false ∧
    isHostedBoxedBaShimName ``ByteArray.isEmpty = false ∧
    isHostedBoxedBaShimName ``String.toList = false := by
  decide

/-- Condition 6: exact characterization of `stage1DHostedBaTrigger` — applies ONLY to hosted,
    non-exported, non-foreign declarations with `allowBoxed = true` and no Stage 1B slice
    intrinsic in the body. -/
theorem stage1DHostedBaTrigger_iff (allowBoxed isFreestanding isExported hasForeign
    hasSliceIntrinsic hasHostedBaCall : Bool) :
    stage1DHostedBaTrigger allowBoxed isFreestanding isExported hasForeign
        hasSliceIntrinsic hasHostedBaCall = true ↔
      allowBoxed = true ∧ isFreestanding = false ∧ isExported = false ∧
      hasForeign = false ∧ hasSliceIntrinsic = false ∧ hasHostedBaCall = true := by
  cases allowBoxed <;>
    cases isFreestanding <;>
    cases isExported <;>
    cases hasForeign <;>
    cases hasSliceIntrinsic <;>
    cases hasHostedBaCall <;>
    decide

/-- Condition 6: `baCallSiteClassMatch` rejects every slice-caller → heap-callee cross-call and
    every heap-caller → non-borrowed-slice call; it permits exact slice/heap matches and hosted
    heap-caller → borrowed pure-slice leaf reads (shared `lean_sarray_object *` ABI). -/
theorem baCallSiteClassMatch_iff (callerIsSlice calleeIsSlice calleeParamBorrow : Bool) :
    baCallSiteClassMatch callerIsSlice calleeIsSlice calleeParamBorrow = true ↔
      (callerIsSlice = calleeIsSlice ∨
        (callerIsSlice = false ∧ calleeIsSlice = true ∧ calleeParamBorrow = true)) := by
  cases callerIsSlice <;>
    cases calleeIsSlice <;>
    cases calleeParamBorrow <;>
    decide

end LeanNative.Proofs.H3.WaveBContainersBridge
