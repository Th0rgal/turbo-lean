import LeanNative.Proofs.H3.BaStrBridge
import LeanNative.Runtime.StrExtLowering
import LeanNative.IR.BridgeHelpers.HeapAndConstructors

/-!
# H3.2-STR-BASEIO-C12 (Slice 35): extended String / BaseIO / Nat / Array / Expr shims + C1.2

An admitted constant (`strExtLCNFTable`, 20 entries) is a local callee `fn ↦ r.shim`
(`buildRealBridgeCtxM`, behind `strExtCalleeAdmit?`: exact `.runtimeTable r.sym` and exact pinned
`v4.35.0` impure `(isErased, borrow, isVoid)` shape, plus `!arch.isFreestandingEmbedded` for the
four hosted-only entries and `!sliceInScope` for `ByteArray.get!`). The six entries carrying erased
or `lcVoid` parameters (`memcmpStr`, `IO.monoMsNow`, `IO.monoNanosNow`, `String.getUTF8Byte`,
`Array.get!Internal`, `Char.ofNatAux`) also enter `erasedDropCallees` so `localCallArgs` passes
only the exact runtime arguments. `Array.get!Internal` additionally reuses `checkPanicDefaultsM`
and `!codeUnboxes` so untagged nullary or `.box`-ed scalar defaults never reach `lean_inc`.

The source table `strExtRuntimeCalleeSem? arch o` and the LNIR table `strExtBridgeFuncTable arch o`
give each admitted name and its shim the same `FnSem` (`StrExtSym.sem`), so the refinement is
reflexive. The declaration theorems derive from `lowerRealLCNFDecl_sound_with`: alone, on top of
every earlier runtime family (`rtBaStr`), and with library copies (`lowerRealLCNFDecl_sound_lib_rt_strext`).
-/

namespace LeanNative.Proofs.H3.StrExtBridge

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
open LeanNative.Proofs.H3.BaStrBridge

/-! ### The Slice 35 table alone -/

/-- The context maps every admitted Slice 35 constant it calls to that name's shim. -/
def StrExtCalleesWF (ctx : RealBridgeCtx) (o : StrExtOracle) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (strExtRuntimeCalleeSem? ctx.arch o fn).isSome →
    strExtRuntimeCalleeShim? fn = some sym

theorem strExtSym_shim_not_builtin (r : StrExtSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [StrExtSym.shim, StrExtSym.stem, builtinCallNames]

theorem strExtSym_find_shim (r : StrExtSym) : StrExtSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem strExtBridgeFuncTable_sym (arch : TargetArch) (o : StrExtOracle) (r : StrExtSym) :
    strExtBridgeFuncTable arch o r.shim = some (r.sem arch o) := by
  simp only [strExtBridgeFuncTable, strExtSym_find_shim, Option.map_some]

theorem strExtBridgeFuncTable_shim {arch : TargetArch} {o : StrExtOracle} {s : String}
    (h : (strExtBridgeFuncTable arch o s).isSome) : ∃ r : StrExtSym, s = r.shim := by
  unfold strExtBridgeFuncTable at h
  cases hf : StrExtSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `strExtBridgeFuncTable` refines `strExtRuntimeCalleeSem?` (equal semantics) at every local callee. -/
theorem funcsRel_strext (ctx : RealBridgeCtx) (o : StrExtOracle) (hwf : StrExtCalleesWF ctx o) :
    FuncsRel ctx (strExtRuntimeCalleeSem? ctx.arch o) (strExtBridgeFuncTable ctx.arch o) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold strExtRuntimeCalleeSem? at hsf
  unfold strExtRuntimeCalleeShim? at hshim
  cases hr : strExtSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨strExtSym_shim_not_builtin r, _, strExtBridgeFuncTable_sym ctx.arch o r, fun _ _ _ h => h⟩

/-- Slice 35 declaration theorem under its own tables. -/
theorem lowerRealLCNFDecl_sound_strext (fuel : Nat) (ctx : RealBridgeCtx) (o : StrExtOracle)
    (hwf : StrExtCalleesWF ctx o) (decl : Decl .impure) (args : List Val) (hst hst' : HeapState)
    (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (strExtRuntimeCalleeSem? ctx.arch o) = .ok (v, hst')) :
    evalDeclWith fuel (strExtBridgeFuncTable ctx.arch o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_strext ctx o hwf) h_lower h_eval

/-! ### With every earlier runtime shim family and library copies -/

/-- No earlier runtime shim symbol is a Slice 35 shim. -/
theorem rtBaStrBridgeFuncTable_strext_none (arch : TargetArch) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (r : StrExtSym) :
    rtBaStrBridgeFuncTable arch cfuel fns o r.shim = none := by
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
  simp only [rtBaStrBridgeFuncTable, rtPanicNullaryBridgeFuncTable, rtExprDataBridgeFuncTable,
    rtPanicBridgeFuncTable, rtCbBridgeFuncTable, rtRnBridgeFuncTable, rtIntBridgeFuncTable,
    rtBaBridgeFuncTable, rtPtrBridgeFuncTable, rtBridgeFuncTable,
    natArrClosureBridgeFuncTable_none_of arch cfuel fns h0,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable,
    baBridgeFuncTable, intBridgeFuncTable, reprNameBridgeFuncTable, convBaEmptyBridgeFuncTable,
    panicBridgeFuncTable, exprDataBridgeFuncTable, panicNullaryBridgeFuncTable,
    baStrBridgeFuncTable, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every earlier runtime callee plus Slice 35 (`H3.2-STR-BASEIO-C12`). -/
def rtStrExtCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (eo : StrExtOracle) (fn : Name) : Option FnSem :=
  (rtBaStrCalleeSem? arch cfuel fns o fn).or (strExtRuntimeCalleeSem? arch eo fn)

/-- LNIR table: every earlier runtime shim plus Slice 35 shims (disjoint symbols). -/
def rtStrExtBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (eo : StrExtOracle) (s : String) : Option FnSem :=
  (rtBaStrBridgeFuncTable arch cfuel fns o s).or (strExtBridgeFuncTable arch eo s)

theorem funcsRel_rt_strext (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (eo : StrExtOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo) :
    FuncsRel ctx (rtStrExtCalleeSem? ctx.arch cfuel fns o eo)
      (rtStrExtBridgeFuncTable ctx.arch cfuel fns o eo) :=
  MixHashBridge.funcsRel_or
    (funcsRel_rt_bastr ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs)
    (funcsRel_strext ctx eo hse)
    fun _ h₁ h₂ => by
      obtain ⟨r, rfl⟩ := strExtBridgeFuncTable_shim h₂
      rw [rtBaStrBridgeFuncTable_strext_none] at h₁
      exact nomatch h₁

/-- Slice 35 declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_strext (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl)
    (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (rtStrExtCalleeSem? ctx.arch cfuel fns o eo) = .ok (v, hst')) :
    evalDeclWith fuel (rtStrExtBridgeFuncTable ctx.arch cfuel fns o eo) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_strext ctx cfuel fns o eo hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs hse)
    h_lower h_eval

/-- A library copy symbol (`_lean_native_lib_…`) is never a Slice 35 shim (`lean_native_rt_…`). -/
theorem libSymbol_ne_strExt (n : Name) (r : StrExtSym) : libSymbol n ≠ r.shim := by
  intro he
  have := congrArg (fun s => s.toList.head?) he
  rw [libSymbol_head] at this
  cases r <;> simp [StrExtSym.shim, StrExtSym.stem] at this

/-- No runtime shim symbol, Slice 35 included, is a library copy symbol. -/
theorem rtStrExtBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (eo : StrExtOracle) (n : Name) :
    rtStrExtBridgeFuncTable arch cfuel fns o eo (libSymbol n) = none := by
  have h : StrExtSym.all.find? (·.shim == libSymbol n) = none := by
    rw [List.find?_eq_none]
    intro r _ he
    exact libSymbol_ne_strExt n r (beq_iff_eq.mp he).symm
  simp only [rtStrExtBridgeFuncTable, rtBaStrBridgeFuncTable_lib_none, strExtBridgeFuncTable, h,
    Option.map_none, Option.none_or]

/-- Slice 35 + library closure: a caller of copied library constants and of every runtime shim
    family is reproduced at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_strext (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (hse : StrExtCalleesWF ctx eo)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState)
    (v : Val) (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtStrExtCalleeSem? ctx.arch cfuel fns o eo) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtStrExtBridgeFuncTable ctx.arch cfuel fns o eo) ds k)
      d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_strext ctx cfuel fns o eo hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs hse)
    hwf hmod (rtStrExtBridgeFuncTable_lib_none ctx.arch cfuel fns o eo) k decl mangled d args
    hst hst' v hd h_eval

/-! ### Closed table, admission, and mutant rejection -/

/-- Closed LCNF table: Batch-2 deferred symbols (`IO.getStdout`, `IO.getStderr`,
    `Runtime.markPersistent`, `ByteArray.mk`, `ByteArray.data`, `String.toList`, `ptrAddrUnsafe`)
    stay rejected (`none`). -/
theorem strExtLCNF_closed :
    strExtRuntimeCalleeShim? ``IO.getStdout = none ∧
      strExtRuntimeCalleeShim? ``IO.getStderr = none ∧
      strExtRuntimeCalleeShim? ``Runtime.markPersistent = none ∧
      strExtRuntimeCalleeShim? ``ByteArray.mk = none ∧
      strExtRuntimeCalleeShim? ``ByteArray.data = none ∧
      strExtRuntimeCalleeShim? ``String.toList = none ∧
      strExtRuntimeCalleeShim? ``ptrAddrUnsafe = none ∧
      inStrExtRuntimeTable "lean_get_stdout" = false ∧
      inStrExtRuntimeTable "lean_mark_persistent" = false ∧
      inStrExtRuntimeTable "lean_ptr_addr" = false := by
  decide

/-- Exact shim names of all 20 admitted LCNF constants. -/
theorem strExtLCNF_shims :
    strExtRuntimeCalleeShim? ``String.Internal.isEmpty = some "lean_native_rt_string_isempty" ∧
      strExtRuntimeCalleeShim? ``String.Internal.foldl = some "lean_native_rt_string_foldl" ∧
      strExtRuntimeCalleeShim? ``String.extract = some "lean_native_rt_string_utf8_extract_fast" ∧
      strExtRuntimeCalleeShim? ``String.Pos.Raw.extract = some "lean_native_rt_string_utf8_extract" ∧
      strExtRuntimeCalleeShim? ``String.Pos.Raw.get = some "lean_native_rt_string_utf8_get" ∧
      strExtRuntimeCalleeShim? ``String.Pos.Raw.next = some "lean_native_rt_string_utf8_next" ∧
      strExtRuntimeCalleeShim? ``String.Pos.Raw.set = some "lean_native_rt_string_utf8_set" ∧
      strExtRuntimeCalleeShim? ``String.Slice.Pattern.Internal.memcmpStr = some "lean_native_rt_string_memcmp" ∧
      strExtRuntimeCalleeShim? ``String.compare = some "lean_native_rt_string_compare" ∧
      strExtRuntimeCalleeShim? ``Nat.gcd = some "lean_native_rt_nat_gcd" ∧
      strExtRuntimeCalleeShim? ``IO.monoMsNow = some "lean_native_rt_io_mono_ms_now" ∧
      strExtRuntimeCalleeShim? ``IO.monoNanosNow = some "lean_native_rt_io_mono_nanos_now" ∧
      strExtRuntimeCalleeShim? ``System.Platform.Internal.getHardwareConcurrency =
        some "lean_native_rt_internal_get_hardware_concurrency" ∧
      strExtRuntimeCalleeShim? ``String.Pos.Raw.atEnd = some "lean_native_rt_string_utf8_at_end" ∧
      strExtRuntimeCalleeShim? ``String.getUTF8Byte = some "lean_native_rt_string_get_byte_fast" ∧
      strExtRuntimeCalleeShim? ``Lean.Expr.data = some "lean_native_rt_expr_data" ∧
      strExtRuntimeCalleeShim? ``ByteArray.get! = some "lean_native_rt_byte_array_get" ∧
      strExtRuntimeCalleeShim? ``Array.get!Internal = some "lean_native_rt_array_get" ∧
      strExtRuntimeCalleeShim? ``Char.ofNatAux = some "lean_native_rt_uint32_of_nat" ∧
      strExtRuntimeCalleeShim? ``UInt32.ofBitVec = some "lean_native_rt_uint32_of_nat_mk" := by
  decide

/-- Ownership mutants (flipped borrow flags) are rejected across the family. -/
theorem strExt_ownership_mutant_rejected :
    strExtCalleeAdmit? ``String.Internal.isEmpty (.runtimeTable "lean_string_isempty")
        (some [(false, true, false)]) = none ∧
      strExtCalleeAdmit? ``String.Internal.foldl (.runtimeTable "lean_string_foldl")
        (some [(false, true, false), (false, false, false), (false, false, false)]) = none ∧
      strExtCalleeAdmit? ``String.Pos.Raw.set (.runtimeTable "lean_string_utf8_set")
        (some [(false, true, false), (false, true, false), (false, false, false)]) = none ∧
      strExtCalleeAdmit? ``Lean.Expr.data (.runtimeTable "lean_expr_data")
        (some [(false, false, false)]) = none ∧
      strExtCalleeAdmit? ``UInt32.ofBitVec (.runtimeTable "lean_uint32_of_nat_mk")
        (some [(false, true, false)]) = none ∧
      strExtCalleeAdmit? ``Char.ofNatAux (.runtimeTable "lean_uint32_of_nat")
        (some [(false, false, false), (true, false, false)]) = none := by
  decide

/-- Wrong symbol or non-`runtimeTable` reason is rejected. -/
theorem strExt_symbol_mutant_rejected :
    strExtCalleeAdmit? ``Nat.gcd (.runtimeTable "lean_nat_pow")
        (some [(false, true, false), (false, true, false)]) = none ∧
      strExtCalleeAdmit? ``Nat.gcd .leanBody
        (some [(false, true, false), (false, true, false)]) = none ∧
      strExtCalleeAdmit? ``String.compare (.externNotInTable "lean_string_compare")
        (some [(false, true, false), (false, true, false)]) = none ∧
      strExtCalleeAdmit? ``Lean.Expr.data (.runtimeTable "lean_expr_mk_data")
        (some [(false, true, false)]) = none := by
  decide

/-- Erased / `lcVoid` parameter shapes are enforced both at signature admission and call sites. -/
theorem strExt_erased_shape_required :
    strExtCalleeAdmit? ``String.Slice.Pattern.Internal.memcmpStr (.runtimeTable "lean_string_memcmp")
        (some [(false, true, false), (false, true, false), (false, true, false),
               (false, true, false), (false, true, false), (true, false, false)]) = none ∧
      strExtCalleeAdmit? ``IO.monoMsNow (.runtimeTable "lean_io_mono_ms_now")
        (some [(false, false, false)]) = none ∧
      strExtCalleeAdmit? ``Array.get!Internal (.runtimeTable "lean_array_get")
        (some [(false, true, false), (false, true, false), (false, true, false)]) = none ∧
      strExtCallArgsOk ``String.Slice.Pattern.Internal.memcmpStr 7 5 false true true = true ∧
      strExtCallArgsOk ``String.Slice.Pattern.Internal.memcmpStr 7 5 false true false = false ∧
      strExtCallArgsOk ``Array.get!Internal 4 3 true false false = true ∧
      strExtCallArgsOk ``Array.get!Internal 4 3 false false false = false ∧
      strExtCallArgsOk ``IO.monoMsNow 1 0 true true false = true ∧
      strExtCallArgsOk ``IO.monoMsNow 1 1 false false false = false := by
  decide

/-- Exact admission equivalence for `strExtCalleeAdmit?`. -/
theorem strExt_admit_exact (n : Name) (reason : InitReason)
    (ps? : Option (List (Bool × Bool × Bool))) (sym : String) :
    strExtCalleeAdmit? n reason ps? = some sym ↔
      ∃ r ps, strExtSymOfLCNFName? n = some r ∧ ps? = some ps ∧
        (reason == .runtimeTable r.sym) = true ∧ strExtSigParamsOk r ps = true ∧ sym = r.shim := by
  unfold strExtCalleeAdmit?
  cases h1 : strExtSymOfLCNFName? n with
  | none => simp
  | some r =>
    cases ps? with
    | none => simp
    | some ps =>
      simp only [Option.some.injEq, exists_and_left, exists_eq_left']
      by_cases hcond : (reason == .runtimeTable r.sym && strExtSigParamsOk r ps) = true
      · have hpair : (reason == .runtimeTable r.sym) = true ∧ strExtSigParamsOk r ps = true := by
          simpa [Bool.and_eq_true] using hcond
        simp only [hcond, ↓reduceIte, Option.some.injEq]
        exact ⟨fun h => ⟨hpair.1, hpair.2, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hr, hp, _⟩
        exact hcond (by simp [hr, hp])

/-- Hosted-only, boxed-`ByteArray` slice, and panic-default guards match the spec. -/
theorem strExt_hosted_and_slice_guards :
    strExtHostedOnly .ioMonoMsNow = true ∧
      strExtHostedOnly .ioMonoNanosNow = true ∧
      strExtHostedOnly .getHardwareConcurrency = true ∧
      strExtHostedOnly .byteArrayGet = true ∧
      strExtHostedOnly .natGcd = false ∧
      strExtNeedsBoxedBa .byteArrayGet = true ∧
      strExtNeedsBoxedBa .stringCompare = false ∧
      strExtChecksPanicDefault .arrayGet = true ∧
      strExtChecksPanicDefault .byteArrayGet = false := by
  decide

/-- Exact LNIR return types for tagged-Nat, `UInt64`, `UInt32`, and `UInt8` entries. -/
theorem strExt_retTy_exact :
    strExtCalleeRetTy .stringUtf8Next = .taggedPtr ∧
      strExtCalleeRetTy .natGcd = .taggedPtr ∧
      strExtCalleeRetTy .ioMonoMsNow = .taggedPtr ∧
      strExtCalleeRetTy .ioMonoNanosNow = .taggedPtr ∧
      strExtCalleeRetTy .arrayGet = .taggedPtr ∧
      strExtCalleeRetTy .exprData = .i64 ∧
      strExtCalleeRetTy .stringCompare = .i8 ∧
      strExtCalleeRetTy .uint32OfNat = .i32 ∧
      strExtCalleeRetTy .uint32OfNatMk = .i32 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure read-only Slice 35 operations never mutate the heap state. -/
theorem strExt_readOnly_pure (arch : TargetArch) (r : StrExtSym)
    (hr : r = .stringCompare ∨ r = .stringUtf8AtEnd ∨ r = .stringGetByteFast ∨
      r = .exprData ∨ r = .byteArrayGet ∨ r = .uint32OfNat)
    (args : List Val) (st st' : HeapState) (v : Val)
    (h : r.sem arch {} args st = .ok (v, st')) : st' = st := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- stringCompare
    simp only [StrExtSym.sem, rtStringCompare] at h
    rcases args with _ | ⟨s1, _ | ⟨s2, _ | _⟩⟩ <;> simp_all [StrSym.withStr]
    cases hs1 : strArg st s1 <;> simp_all
    cases hs2 : strArg st s2 <;> simp_all
  · -- stringUtf8AtEnd
    simp only [StrExtSym.sem, rtStringUtf8AtEnd] at h
    rcases args with _ | ⟨s, _ | ⟨i, _ | _⟩⟩ <;> simp_all [StrSym.withStr]
    cases hs : strArg st s <;> simp_all
  · -- stringGetByteFast
    simp only [StrExtSym.sem, rtStringGetByteFast] at h
    rcases args with _ | ⟨s, _ | ⟨i, _ | _⟩⟩ <;> simp_all [StrSym.withStr]
    cases hs : strArg st s <;> simp_all
    cases hi : idxOf arch i <;> simp_all
    split at h <;> simp_all
  · -- exprData
    simp only [StrExtSym.sem, rtExprData] at h
    rcases args with _ | ⟨a, _ | ⟨b, tl⟩⟩
    · cases h
    · cases a <;> (dsimp only at h; try cases h)
      rename_i id
      cases hf : st.findHeapObj id with
      | none => rw [hf] at h; cases h
      | some o =>
        rw [hf] at h; dsimp only at h
        cases hsf : o.scalarFields with
        | nil => rw [hsf] at h; cases h
        | cons hd tl =>
          rw [hsf] at h; try dsimp only at h
          cases hd <;> (try dsimp only at h; try cases h)
          rfl
    · simp at h
  · -- byteArrayGet
    simp only [StrExtSym.sem, rtByteArrayGet] at h
    rcases args with _ | ⟨a, _ | ⟨i, _ | _⟩⟩ <;> simp_all [Except.map]
    cases ha : readBytes st a <;> simp_all
    cases hi : idxOf arch i <;> simp_all
    split at h <;> simp_all
  · -- uint32OfNat
    simp only [StrExtSym.sem, rtUInt32OfNat] at h
    rcases args with _ | ⟨a, _ | _⟩ <;> simp_all [Except.map]
    cases ha : decodeNat arch st a <;> simp_all

/-- `lean_byte_array_get` returns `0` on out-of-bounds scalar index and leaves `st` unchanged. -/
theorem strExt_byteArrayGet_oob_zero (arch : TargetArch) (st : HeapState) (a i : Val)
    (d : Array UInt64) (idx : Nat)
    (ha : readBytes st a = .ok d) (hi : idxOf arch i = some idx) (hoob : ¬ idx < d.size) :
    rtByteArrayGet arch [a, i] st = .ok (.u64 0, st) := by
  simp [rtByteArrayGet, ha, hi, hoob, Except.map]

/-- `lean_array_get` rejects an untagged non-`tobj` default (e.g. untagged nullary `0`) on OOB. -/
theorem strExt_arrayGet_bad_default_rejected (arch : TargetArch) (st : HeapState) (aid : Nat)
    (es : List Val) (c : UInt64) (i : Val) (idx : Nat)
    (ha : st.readArr aid = .ok (es, c)) (hi : idxOf arch i = some idx) (hoob : ¬ idx < es.length) :
    ∃ msg, rtArrayGet arch [.u64 0, .objPtr aid, i] st = .error (.typeError msg) := by
  refine ⟨"lean_array_get: panic default is not a tobj", ?_⟩
  simp [rtArrayGet, withArr, ha, hi, hoob, panicDefaultOk]

/-- Part 3: `ctorFieldTypeAt?` fails closed (`none`) whenever `xTy` contains loose bvars. -/
theorem strExt_ctorFieldTypeAt_rejects_loose (env : Lean.Environment) (xTy : Lean.Expr)
    (ctorName : Lean.Name) (fieldPos : Nat) (hl : xTy.hasLooseBVars = true) :
    ctorFieldTypeAt? env xTy ctorName fieldPos = none := by
  simp [ctorFieldTypeAt?, hl]

/-- Part 3 + Slice 35: `arrayReadArgIndex?` tracks `Array.get!Internal` at arg index 2. -/
theorem strExt_arrayReadArgIndex_arrayGet :
    arrayReadArgIndex? ``Array.get!Internal = some 2 ∧
      arrayReadArgIndex? ``Array.get!InternalBorrowed = some 2 := by
  decide

/-- Arity mismatches fail closed with `.typeError`. -/
theorem strExt_arity_rejected (arch : TargetArch) (st : HeapState) :
    (∃ m, rtStringIsEmpty [] st = .error (.typeError m)) ∧
      (∃ m, rtStringCompare [] st = .error (.typeError m)) ∧
      (∃ m, rtNatGcd arch [] st = .error (.typeError m)) ∧
      (∃ m, rtExprData [] st = .error (.typeError m)) ∧
      (∃ m, rtArrayGet arch [] st = .error (.typeError m)) ∧
      (∃ m, rtUInt32OfNatMk arch [] st = .error (.typeError m)) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

end LeanNative.Proofs.H3.StrExtBridge
