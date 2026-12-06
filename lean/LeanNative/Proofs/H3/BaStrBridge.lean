import LeanNative.Proofs.H3.PanicDefaultsBridge
import LeanNative.Runtime.BaStrLowering

/-!
# H3.2-BA-STR-PTR (Slice 33): hosted `ByteArray` / `String` runtime shims

An admitted constant (`baStrLCNFTable`) is a local callee `fn ↦ r.shim` (`buildRealBridgeCtxM`,
behind `baStrCalleeAdmit?`: exact `baStrReason r` and exact impure `(isErased, borrow)` parameter
shape, plus `!arch.isFreestandingEmbedded` and `!sliceInScope` for every `ByteArray`-involving
entry). The three proof-bearing entries (`String.ofByteArray`, `String.decodeChar` /
`String.Pos.Raw.get'`, `String.Pos.next` / `String.Pos.Raw.next'`) also enter `erasedDropCallees`
so `localCallArgs` drops their trailing erased proof parameter.

The source table `baStrRuntimeCalleeSem? arch` and the LNIR table `baStrBridgeFuncTable arch` give
each admitted name and its shim the same `FnSem` (`BaStrSym.sem`), so the refinement is reflexive.
The declaration theorems derive from `lowerRealLCNFDecl_sound_with`: alone, on top of every earlier
runtime family (`rtPanicNullary`), and with library copies (`lowerRealLCNFDecl_sound_lib_rt_bastr`).
-/

namespace LeanNative.Proofs.H3.BaStrBridge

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

/-! ### The Slice 33 table alone -/

/-- The context maps every admitted Slice 33 constant it calls to that name's shim. -/
def BaStrCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (baStrRuntimeCalleeSem? ctx.arch fn).isSome →
    baStrRuntimeCalleeShim? fn = some sym

theorem baStrSym_shim_not_builtin (r : BaStrSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [BaStrSym.shim, BaStrSym.stem, builtinCallNames]

theorem baStrSym_find_shim (r : BaStrSym) : BaStrSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem baStrBridgeFuncTable_sym (arch : TargetArch) (r : BaStrSym) :
    baStrBridgeFuncTable arch r.shim = some (r.sem arch) := by
  simp only [baStrBridgeFuncTable, baStrSym_find_shim, Option.map_some]

theorem baStrBridgeFuncTable_shim {arch : TargetArch} {s : String}
    (h : (baStrBridgeFuncTable arch s).isSome) : ∃ r : BaStrSym, s = r.shim := by
  unfold baStrBridgeFuncTable at h
  cases hf : BaStrSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `baStrBridgeFuncTable` refines `baStrRuntimeCalleeSem?` (equal semantics) at every local callee. -/
theorem funcsRel_bastr (ctx : RealBridgeCtx) (hwf : BaStrCalleesWF ctx) :
    FuncsRel ctx (baStrRuntimeCalleeSem? ctx.arch) (baStrBridgeFuncTable ctx.arch) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold baStrRuntimeCalleeSem? at hsf
  unfold baStrRuntimeCalleeShim? at hshim
  cases hr : baStrSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨baStrSym_shim_not_builtin r, _, baStrBridgeFuncTable_sym ctx.arch r, fun _ _ _ h => h⟩

/-- Slice 33 declaration theorem under its own tables. -/
theorem lowerRealLCNFDecl_sound_bastr (fuel : Nat) (ctx : RealBridgeCtx) (hwf : BaStrCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (baStrRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (baStrBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_bastr ctx hwf)
    h_lower h_eval

/-! ### With every earlier runtime shim family and library copies -/

/-- No earlier runtime shim symbol is a Slice 33 shim. -/
theorem rtPanicNullaryBridgeFuncTable_bastr_none (arch : TargetArch) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (r : BaStrSym) :
    rtPanicNullaryBridgeFuncTable arch cfuel fns o r.shim = none := by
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
  simp only [rtPanicNullaryBridgeFuncTable, rtExprDataBridgeFuncTable, rtPanicBridgeFuncTable,
    rtCbBridgeFuncTable, rtRnBridgeFuncTable, rtIntBridgeFuncTable, rtBaBridgeFuncTable,
    rtPtrBridgeFuncTable, rtBridgeFuncTable, natArrClosureBridgeFuncTable_none_of arch cfuel fns h0,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable,
    baBridgeFuncTable, intBridgeFuncTable, reprNameBridgeFuncTable, convBaEmptyBridgeFuncTable,
    panicBridgeFuncTable, exprDataBridgeFuncTable, panicNullaryBridgeFuncTable,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every earlier runtime callee plus Slice 33 (`H3.2-BA-STR-PTR`). -/
def rtBaStrCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (fn : Name) : Option FnSem :=
  (rtPanicNullaryCalleeSem? arch cfuel fns o fn).or (baStrRuntimeCalleeSem? arch fn)

/-- LNIR table: every earlier runtime shim plus Slice 33 shims (disjoint symbols). -/
def rtBaStrBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (s : String) : Option FnSem :=
  (rtPanicNullaryBridgeFuncTable arch cfuel fns o s).or (baStrBridgeFuncTable arch s)

theorem funcsRel_rt_bastr (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx) :
    FuncsRel ctx (rtBaStrCalleeSem? ctx.arch cfuel fns o)
      (rtBaStrBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or
    (funcsRel_rt_panicNullary ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa hed hpn)
    (funcsRel_bastr ctx hbs)
    fun _ h₁ h₂ => by
      obtain ⟨r, rfl⟩ := baStrBridgeFuncTable_shim h₂
      rw [rtPanicNullaryBridgeFuncTable_bastr_none] at h₁
      exact nomatch h₁

/-- Slice 33 declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_bastr (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx)
    (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx) (hed : ExprDataCalleesWF ctx)
    (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtBaStrCalleeSem? ctx.arch cfuel fns o) =
      .ok (v, hst')) :
    evalDeclWith fuel (rtBaStrBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_bastr ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs) h_lower h_eval

/-- A library copy symbol (`_lean_native_lib_…`) is never a Slice 33 shim (`lean_native_rt_…`). -/
theorem libSymbol_ne_baStr (n : Name) (r : BaStrSym) : libSymbol n ≠ r.shim := by
  intro he
  have := congrArg (fun s => s.toList.head?) he
  rw [libSymbol_head] at this
  cases r <;> simp [BaStrSym.shim, BaStrSym.stem] at this

/-- No runtime shim symbol, Slice 33 included, is a library copy symbol. -/
theorem rtBaStrBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (n : Name) : rtBaStrBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h : BaStrSym.all.find? (·.shim == libSymbol n) = none := by
    rw [List.find?_eq_none]
    intro r _ he
    exact libSymbol_ne_baStr n r (beq_iff_eq.mp he).symm
  simp only [rtBaStrBridgeFuncTable, rtPanicNullaryBridgeFuncTable_lib_none, baStrBridgeFuncTable, h,
    Option.map_none, Option.none_or]

/-- Slice 33 + library closure: a caller of copied library constants (such as `ByteArray.extract`,
    `String.validateUTF8`, `String.fromUTF8!`) and of every runtime shim family is reproduced,
    at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_bastr (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx)
    (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx) (hed : ExprDataCalleesWF ctx)
    (hpn : PanicNullaryCalleesWF ctx) (hbs : BaStrCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtBaStrCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtBaStrBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_bastr ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa hed hpn hbs)
    hwf hmod (rtBaStrBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd
    h_eval

/-! ### Closed table, admission, and mutant rejection -/

/-- Closed LCNF table: excluded constants (`ptrAddrUnsafe`, `String.toList`, `Array.get!Internal`,
    `ByteArray.get!`) stay rejected (`none`). -/
theorem baStrLCNF_closed :
    baStrRuntimeCalleeShim? ``ptrAddrUnsafe = none ∧
      baStrRuntimeCalleeShim? ``String.toList = none ∧
      baStrRuntimeCalleeShim? ``Array.get!Internal = none ∧
      baStrRuntimeCalleeShim? ``ByteArray.get! = none ∧
      inBaStrRuntimeTable "lean_ptr_addr" = false ∧
      inBaStrRuntimeTable "lean_byte_array_is_empty" = false := by
  decide

/-- Exact shim names of all 11 admitted LCNF constants. -/
theorem baStrLCNF_shims :
    baStrRuntimeCalleeShim? ``ByteArray.push = some "lean_native_rt_byte_array_push" ∧
      baStrRuntimeCalleeShim? ``String.toUTF8 = some "lean_native_rt_string_to_utf8" ∧
      baStrRuntimeCalleeShim? ``ByteArray.copySlice = some "lean_native_rt_byte_array_copy_slice" ∧
      baStrRuntimeCalleeShim? ``ByteArray.validateUTF8 = some "lean_native_rt_string_validate_utf8" ∧
      baStrRuntimeCalleeShim? ``String.ofByteArray = some "lean_native_rt_string_from_utf8_unchecked" ∧
      baStrRuntimeCalleeShim? ``ByteArray.set! = some "lean_native_rt_byte_array_set" ∧
      baStrRuntimeCalleeShim? ``String.decodeChar = some "lean_native_rt_string_utf8_get_fast" ∧
      baStrRuntimeCalleeShim? ``String.Pos.Raw.get' = some "lean_native_rt_string_utf8_get_fast" ∧
      baStrRuntimeCalleeShim? ``String.Pos.next = some "lean_native_rt_string_utf8_next_fast" ∧
      baStrRuntimeCalleeShim? ``String.Pos.Raw.next' = some "lean_native_rt_string_utf8_next_fast" ∧
      baStrRuntimeCalleeShim? ``ByteArray.isEmpty = some "lean_native_rt_byte_array_is_empty" := by
  decide

/-- Exact borrow vector for `ByteArray.copySlice` (`[true, false, false, false, false, false]`):
    flipping borrowed `src` or owned `dest` is rejected. -/
theorem baStr_copySlice_borrows_exact :
    baStrSigBorrows .byteArrayCopySlice = [true, false, false, false, false, false] ∧
      baStrCalleeAdmit? ``ByteArray.copySlice (.runtimeTable "lean_byte_array_copy_slice")
        (some [(false, false), (false, false), (false, false), (false, false), (false, false), (false, false)]) = none ∧
      baStrCalleeAdmit? ``ByteArray.copySlice (.runtimeTable "lean_byte_array_copy_slice")
        (some [(false, true), (false, false), (false, true), (false, false), (false, false), (false, false)]) = none := by
  decide

/-- Ownership mutants (flipped borrow flags) are rejected across the family. -/
theorem baStr_ownership_mutant_rejected :
    baStrCalleeAdmit? ``ByteArray.push (.runtimeTable "lean_byte_array_push")
      (some [(false, true), (false, false)]) = none ∧
      baStrCalleeAdmit? ``String.toUTF8 (.runtimeTable "lean_string_to_utf8")
        (some [(false, true)]) = none ∧
      baStrCalleeAdmit? ``ByteArray.validateUTF8 (.runtimeTable "lean_string_validate_utf8")
        (some [(false, false)]) = none ∧
      baStrCalleeAdmit? ``ByteArray.set! (.runtimeTable "lean_byte_array_set")
        (some [(false, false), (false, false), (false, false)]) = none ∧
      baStrCalleeAdmit? ``ByteArray.isEmpty .leanBody
        (some [(false, false)]) = none := by
  decide

/-- Symbol / reason mutants are rejected (`ByteArray.isEmpty` requires `.leanBody`; foreign entries
    require `.runtimeTable r.sym`). -/
theorem baStr_symbol_mutant_rejected :
    baStrCalleeAdmit? ``ByteArray.push (.externNotInTable "lean_byte_array_push")
      (some [(false, false), (false, false)]) = none ∧
      baStrCalleeAdmit? ``String.toUTF8 (.runtimeTable "lean_string_validate_utf8")
        (some [(false, false)]) = none ∧
      baStrCalleeAdmit? ``ByteArray.isEmpty (.runtimeTable "lean_byte_array_is_empty")
        (some [(false, true)]) = none ∧
      baStrCalleeAdmit? ``String.ofByteArray .leanBody
        (some [(false, false), (true, false)]) = none := by
  decide

/-- Proof-bearing entries (`ofByteArray`, `decodeChar`/`Pos.Raw.get'`, `Pos.next`/`Pos.Raw.next'`)
    require the trailing erased proof in both signature admission and call-site arity checks. -/
theorem baStr_trailing_proof_required :
    baStrCalleeAdmit? ``String.ofByteArray (.runtimeTable "lean_string_from_utf8_unchecked")
      (some [(false, false)]) = none ∧
      baStrCalleeAdmit? ``String.decodeChar (.runtimeTable "lean_string_utf8_get_fast")
        (some [(false, true), (false, true)]) = none ∧
      baStrCalleeAdmit? ``String.Pos.next (.runtimeTable "lean_string_utf8_next_fast")
        (some [(false, true), (false, true)]) = none ∧
      baStrCallArgsOk ``String.ofByteArray 1 1 false = false ∧
      baStrCallArgsOk ``String.ofByteArray 2 1 false = false ∧
      baStrCallArgsOk ``String.ofByteArray 2 1 true = true ∧
      baStrCallArgsOk ``String.decodeChar 2 2 false = false ∧
      baStrCallArgsOk ``String.decodeChar 3 2 false = false ∧
      baStrCallArgsOk ``String.decodeChar 3 2 true = true ∧
      baStrCallArgsOk ``String.Pos.next 3 2 true = true := by
  decide

/-- Exact admission for every Slice 33 LCNF constant under its real signature facts. -/
theorem baStr_admit_exact :
    baStrCalleeAdmit? ``ByteArray.push (.runtimeTable "lean_byte_array_push")
      (some [(false, false), (false, false)]) = some "lean_native_rt_byte_array_push" ∧
      baStrCalleeAdmit? ``String.toUTF8 (.runtimeTable "lean_string_to_utf8")
        (some [(false, false)]) = some "lean_native_rt_string_to_utf8" ∧
      baStrCalleeAdmit? ``ByteArray.copySlice (.runtimeTable "lean_byte_array_copy_slice")
        (some [(false, true), (false, false), (false, false), (false, false), (false, false), (false, false)]) =
        some "lean_native_rt_byte_array_copy_slice" ∧
      baStrCalleeAdmit? ``ByteArray.validateUTF8 (.runtimeTable "lean_string_validate_utf8")
        (some [(false, true)]) = some "lean_native_rt_string_validate_utf8" ∧
      baStrCalleeAdmit? ``String.ofByteArray (.runtimeTable "lean_string_from_utf8_unchecked")
        (some [(false, false), (true, false)]) = some "lean_native_rt_string_from_utf8_unchecked" ∧
      baStrCalleeAdmit? ``ByteArray.set! (.runtimeTable "lean_byte_array_set")
        (some [(false, false), (false, true), (false, false)]) = some "lean_native_rt_byte_array_set" ∧
      baStrCalleeAdmit? ``String.decodeChar (.runtimeTable "lean_string_utf8_get_fast")
        (some [(false, true), (false, true), (true, false)]) = some "lean_native_rt_string_utf8_get_fast" ∧
      baStrCalleeAdmit? ``String.Pos.next (.runtimeTable "lean_string_utf8_next_fast")
        (some [(false, true), (false, true), (true, false)]) = some "lean_native_rt_string_utf8_next_fast" ∧
      baStrCalleeAdmit? ``ByteArray.isEmpty .leanBody
        (some [(false, true)]) = some "lean_native_rt_byte_array_is_empty" := by
  decide

/-- `String.Pos.next` / `String.Pos.Raw.next'` return a boxed `Nat` (`.taggedPtr`), never `.i64`. -/
theorem baStr_posNext_retTy_tagged :
    baStrCalleeRetTy .stringUtf8NextFast = .taggedPtr ∧
      baStrCalleeRetTy .stringUtf8GetFast = .i32 ∧
      baStrCalleeRetTy .byteArrayIsEmpty = .i8 ∧
      baStrCalleeRetTy .stringValidateUtf8 = .i8 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `sliceInScope` guard: every `ByteArray`-involving op (including `ByteArray.isEmpty`) requires
    boxed `ByteArray` (`baStrNeedsBoxedBa = true`); only pure `String` ops do not. -/
theorem baStr_sliceGuard_needsBoxedBa :
    baStrNeedsBoxedBa .byteArrayPush = true ∧
      baStrNeedsBoxedBa .stringToUtf8 = true ∧
      baStrNeedsBoxedBa .byteArrayCopySlice = true ∧
      baStrNeedsBoxedBa .stringValidateUtf8 = true ∧
      baStrNeedsBoxedBa .stringFromUtf8Unchecked = true ∧
      baStrNeedsBoxedBa .byteArraySet = true ∧
      baStrNeedsBoxedBa .byteArrayIsEmpty = true ∧
      baStrNeedsBoxedBa .stringUtf8GetFast = false ∧
      baStrNeedsBoxedBa .stringUtf8NextFast = false := by
  decide

/-! ### Reference semantics properties -/

/-- Read-only entries (`validateUTF8`, `decodeChar`, `Pos.next`, `isEmpty`) never mutate the heap. -/
theorem baStr_readOnly_pure (arch : TargetArch) (r : BaStrSym)
    (hro : r = .stringValidateUtf8 ∨ r = .stringUtf8GetFast ∨ r = .stringUtf8NextFast ∨ r = .byteArrayIsEmpty)
    (args : List Val) (st st' : HeapState) (v : Val)
    (h : r.sem arch args st = .ok (v, st')) : st' = st := by
  rcases hro with rfl | rfl | rfl | rfl
  · cases args with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [BaStrSym.sem, rtStringValidateUtf8] at h
        cases hr : readBytes st a with
        | error e => rw [hr] at h; exact nomatch h
        | ok d => rw [hr] at h; injection h with h'; exact (Prod.mk.inj h').2.symm
      | cons _ _ => exact nomatch h
    | nil => exact nomatch h
  · cases args with
    | cons s rest =>
      cases rest with
      | cons i rest2 =>
        cases rest2 with
        | nil =>
          simp only [BaStrSym.sem, rtStringUtf8GetFast, StrSym.withStr] at h
          cases hs : strArg st s with
          | error e => rw [hs] at h; exact nomatch h
          | ok str =>
            rw [hs] at h; dsimp only at h
            cases hi : idxOf arch i with
            | none => rw [hi] at h; exact nomatch h
            | some idx =>
              rw [hi] at h; dsimp only at h
              split at h
              · injection h with h'; exact (Prod.mk.inj h').2.symm
              · exact nomatch h
        | cons _ _ => exact nomatch h
      | nil => exact nomatch h
    | nil => exact nomatch h
  · cases args with
    | cons s rest =>
      cases rest with
      | cons i rest2 =>
        cases rest2 with
        | nil =>
          simp only [BaStrSym.sem, rtStringUtf8NextFast, StrSym.withStr] at h
          cases hs : strArg st s with
          | error e => rw [hs] at h; exact nomatch h
          | ok str =>
            rw [hs] at h; dsimp only at h
            cases hi : idxOf arch i with
            | none => rw [hi] at h; exact nomatch h
            | some idx =>
              rw [hi] at h; dsimp only at h
              split at h
              · cases hb : boxSize arch (String.Pos.Raw.next str ⟨idx⟩).byteIdx with
                | error e => rw [hb] at h; exact nomatch h
                | ok bv => rw [hb] at h; injection h with h'; exact (Prod.mk.inj h').2.symm
              · exact nomatch h
        | cons _ _ => exact nomatch h
      | nil => exact nomatch h
    | nil => exact nomatch h
  · cases args with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [BaStrSym.sem, rtByteArrayIsEmpty] at h
        cases hr : readBytes st a with
        | error e => rw [hr] at h; exact nomatch h
        | ok d => rw [hr] at h; injection h with h'; exact (Prod.mk.inj h').2.symm
      | cons _ _ => exact nomatch h
    | nil => exact nomatch h

/-- Hosted `ByteArray.isEmpty` returns `1` iff the byte array has length `0` and leaves the heap unchanged. -/
theorem baStr_byteArrayIsEmpty_spec (st : HeapState) (b : Nat) (buf : ArrayBuffer)
    (hf : st.findBuffer b = some buf) (hwf : byteBufWF buf = true) :
    rtByteArrayIsEmpty [.sarrayId b] st = .ok (.u64 (if buf.data.size == 0 then 1 else 0), st) := by
  simp [rtByteArrayIsEmpty, readBytes, hf, hwf, Except.map]

/-- Out-of-bounds `ByteArray.set!` returns the buffer handle and heap unchanged. -/
theorem baStr_byteArraySet_oob_unchanged (arch : TargetArch) (st : HeapState) (b : Nat)
    (buf : ArrayBuffer) (i : Val) (idx : Nat) (bv : UInt64)
    (hf : st.findBuffer b = some buf) (hwf : byteBufWF buf = true)
    (hi : idxOf arch i = some idx) (hoob : ¬ idx < buf.data.size) (hb : bv < 256) :
    rtByteArraySet arch [.sarrayId b, i, .u64 bv] st = .ok (.sarrayId b, st) := by
  simp [rtByteArraySet, readOwnedBytes, baU8Arg?, hf, hwf, hi, hoob, hb]

/-- `String.ofByteArray` fails closed when the byte buffer is not valid UTF-8. -/
theorem baStr_stringFromUtf8Unchecked_invalid_rejected (st : HeapState) (b : Nat)
    (buf : ArrayBuffer) (hf : st.findBuffer b = some buf) (hwf : byteBufWF buf = true)
    (hinv : String.fromUTF8? (wordsToByteArray buf.data) = none) :
    ∃ e, rtStringFromUtf8Unchecked [.sarrayId b] st = .error e :=
  ⟨.typeError "lean_string_from_utf8_unchecked: invalid UTF-8 bytes",
    by simp [rtStringFromUtf8Unchecked, readOwnedBytes, hf, hwf, hinv]⟩

/-- `String.Pos.next` / `String.Pos.Raw.next'` return a tagged small `Nat` (`tagSmallWord`). -/
theorem baStr_stringUtf8NextFast_tagged (arch : TargetArch) (st : HeapState) (id : Nat)
    (str : String) (i : Val) (idx : Nat)
    (hs : st.readStr id = .ok str) (hi : idxOf arch i = some idx)
    (hlt : idx < str.utf8ByteSize)
    (hsmall : (String.Pos.Raw.next str ⟨idx⟩).byteIdx ≤ maxSmallNat arch) :
    rtStringUtf8NextFast arch [.objPtr id, i] st =
      .ok (.u64 (tagSmallWord (String.Pos.Raw.next str ⟨idx⟩).byteIdx), st) := by
  simp [rtStringUtf8NextFast, StrSym.withStr, strArg, hs, hi, hlt, boxSize, hsmall, Except.map]

/-- Wrong argument count is rejected by every `BaStrSym.sem`. -/
theorem baStr_arity_rejected (arch : TargetArch) (r : BaStrSym) (st : HeapState) :
    ∃ e, r.sem arch [] st = .error e := by
  cases r <;> exact ⟨_, rfl⟩

end LeanNative.Proofs.H3.BaStrBridge
