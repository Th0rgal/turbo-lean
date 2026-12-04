import LeanNative.Proofs.H3.ReprNameBridge
import LeanNative.Runtime.ConvBaEmptyLowering

/-!
# H3.2-CONV-BA-EMPTY: `UInt8.toNat`, `UInt32.toNat`, `ByteArray.emptyWithCapacity`, `ByteArray.empty`

An admitted constant (`convBaEmptyLCNFTable`) is a local callee `fn ↦ r.shim` (`buildRealBridgeCtxM`,
behind `convBaEmptyCalleeAdmit?`: the expected reason `convBaEmptyReason r` and the exact `lean.h`
borrow flags). The source table `convBaEmptyRuntimeCalleeSem? arch` and the LNIR table
`convBaEmptyBridgeFuncTable arch` give each admitted name and its shim the same `FnSem`
(`CbSym.sem`), so the refinement is reflexive. The declaration theorems derive from
`lowerRealLCNFDecl_sound_with`: alone, on top of every runtime family including H3.2-REPR-NAME
(`rtRn`), and with library copies (`lowerRealLCNFDecl_sound_lib_rt_cb`).

About `CbSym.sem`: the conversions box the zero-extended value (`uintToNat_small`, never a big
`Nat` on LP64 for `uint32`), leave the heap unchanged, and reject an out-of-range word;
`emptyWithCapacity` returns a fresh exclusive empty buffer for a scalar capacity (`mkEmpty_spec`)
and fails closed on a non-scalar capacity, where `lean.h` panics (`mkEmpty_nonscalar_rejected`);
`ByteArray.empty` is `emptyWithCapacity` of `lean_box(0)` (`byteArrayEmpty_eq`).
-/

namespace LeanNative.Proofs.H3.ConvBaEmptyBridge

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

/-! ### The H3.2-CONV-BA-EMPTY table alone -/

/-- The context maps every admitted constant it calls to that name's shim. -/
def CbCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (convBaEmptyRuntimeCalleeSem? ctx.arch fn).isSome →
    convBaEmptyRuntimeCalleeShim? fn = some sym

theorem cbSym_shim_not_builtin (r : CbSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [CbSym.shim, CbSym.stem, builtinCallNames]

theorem cbSym_find_shim (r : CbSym) : CbSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem cbBridgeFuncTable_sym (arch : TargetArch) (r : CbSym) :
    convBaEmptyBridgeFuncTable arch r.shim = some (r.sem arch) := by
  simp only [convBaEmptyBridgeFuncTable, cbSym_find_shim, Option.map_some]

theorem cbBridgeFuncTable_shim {arch : TargetArch} {s : String}
    (h : (convBaEmptyBridgeFuncTable arch s).isSome) : ∃ r : CbSym, s = r.shim := by
  unfold convBaEmptyBridgeFuncTable at h
  cases hf : CbSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `convBaEmptyBridgeFuncTable` refines `convBaEmptyRuntimeCalleeSem?` (equal semantics) at every
    local callee. -/
theorem funcsRel_cb (ctx : RealBridgeCtx) (hwf : CbCalleesWF ctx) :
    FuncsRel ctx (convBaEmptyRuntimeCalleeSem? ctx.arch) (convBaEmptyBridgeFuncTable ctx.arch) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold convBaEmptyRuntimeCalleeSem? at hsf
  unfold convBaEmptyRuntimeCalleeShim? at hshim
  cases hr : convBaEmptySymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨cbSym_shim_not_builtin r, _, cbBridgeFuncTable_sym ctx.arch r, fun _ _ _ h => h⟩

/-- H3.2-CONV-BA-EMPTY declaration theorem under its own tables. -/
theorem lowerRealLCNFDecl_sound_cb (fuel : Nat) (ctx : RealBridgeCtx) (hwf : CbCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (convBaEmptyRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (convBaEmptyBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_cb ctx hwf) h_lower h_eval

/-! ### With every runtime shim family (H3.2-REPR-NAME included) and library copies -/

/-- No other runtime shim symbol is an H3.2-CONV-BA-EMPTY shim. -/
theorem rtRnBridgeFuncTable_cb_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (r : CbSym) : rtRnBridgeFuncTable arch cfuel fns o r.shim = none := by
  have h0 : notOldShim r.shim := by cases r <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have h5 : StrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h6 : (r.shim == mixHashShim) = false := by cases r <;> decide
  have h7 : (r.shim == ptrEqShim) = false := by cases r <;> decide
  have h8 : BaSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h9 : IntSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h10 : RnSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  simp only [rtRnBridgeFuncTable, rtIntBridgeFuncTable, rtBaBridgeFuncTable, rtPtrBridgeFuncTable,
    rtBridgeFuncTable, natArrClosureBridgeFuncTable_none_of arch cfuel fns h0, strMixBridgeFuncTable,
    strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable, baBridgeFuncTable, intBridgeFuncTable,
    reprNameBridgeFuncTable, h5, h6, h7, h8, h9, h10,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every runtime callee, H3.2-REPR-NAME and H3.2-CONV-BA-EMPTY. -/
def rtCbCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (fn : Name) :
    Option FnSem :=
  (rtRnCalleeSem? arch cfuel fns o fn).or (convBaEmptyRuntimeCalleeSem? arch fn)

/-- LNIR table: every runtime shim and the H3.2-CONV-BA-EMPTY shims (disjoint symbols). -/
def rtCbBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (s : String) :
    Option FnSem :=
  (rtRnBridgeFuncTable arch cfuel fns o s).or (convBaEmptyBridgeFuncTable arch s)

theorem funcsRel_rt_cb (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) :
    FuncsRel ctx (rtCbCalleeSem? ctx.arch cfuel fns o) (rtCbBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or (funcsRel_rt_rn ctx cfuel fns o hn ha hc hs hm hp hb hi hr) (funcsRel_cb ctx hcb)
    fun s h₁ h₂ => by
      obtain ⟨r, rfl⟩ := cbBridgeFuncTable_shim h₂
      rw [rtRnBridgeFuncTable_cb_none] at h₁; exact nomatch h₁

/-- H3.2-CONV-BA-EMPTY declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_cb (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx)
    (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtCbCalleeSem? ctx.arch cfuel fns o) = .ok (v, hst')) :
    evalDeclWith fuel (rtCbBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_cb ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb) h_lower h_eval

/-- No runtime shim symbol, H3.2-CONV-BA-EMPTY included, is a library copy symbol. -/
theorem rtCbBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (n : Name) : rtCbBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h := shim_find_none CbSym.shim CbSym.all (fun _ _ => rtPrefix_head _) n
  simp only [rtCbBridgeFuncTable, rtRnBridgeFuncTable_lib_none, convBaEmptyBridgeFuncTable, h,
    Option.map_none, Option.none_or]

/-- H3.2-CONV-BA-EMPTY + library closure: a caller of copied library constants and of every runtime
    shim family is reproduced, at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_cb (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx)
    (hcb : CbCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtCbCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtCbBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_cb ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb)
    hwf hmod (rtCbBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd h_eval

/-! ### The closed LCNF table and admission -/

/-- Neighbouring constants stay unadmitted (fail-closed). -/
theorem cbLCNF_closed :
    convBaEmptyRuntimeCalleeShim? ``UInt16.toNat = none ∧ convBaEmptyRuntimeCalleeShim? ``UInt64.toNat = none ∧
      convBaEmptyRuntimeCalleeShim? ``USize.toNat = none ∧ convBaEmptyRuntimeCalleeShim? ``ByteArray.push = none ∧
      convBaEmptyRuntimeCalleeShim? ``Array.range = none := by
  decide

/-- The four admitted names map to their own shims. -/
theorem cbLCNF_shims :
    convBaEmptyRuntimeCalleeShim? ``UInt8.toNat = some "lean_native_rt_uint8_to_nat" ∧
      convBaEmptyRuntimeCalleeShim? ``UInt32.toNat = some "lean_native_rt_uint32_to_nat" ∧
      convBaEmptyRuntimeCalleeShim? ``ByteArray.emptyWithCapacity = some "lean_native_rt_mk_empty_byte_array" ∧
      convBaEmptyRuntimeCalleeShim? ``ByteArray.empty = some "lean_native_rt_byte_array_empty" := by
  decide

/-- The arity gate admits exactly the `lean.h` arity. -/
theorem cbCallArity_exact :
    convBaEmptyCallArityOk ``UInt8.toNat 1 = true ∧ convBaEmptyCallArityOk ``UInt8.toNat 0 = false ∧
      convBaEmptyCallArityOk ``UInt32.toNat 2 = false ∧
      convBaEmptyCallArityOk ``ByteArray.emptyWithCapacity 1 = true ∧
      convBaEmptyCallArityOk ``ByteArray.empty 0 = true ∧ convBaEmptyCallArityOk ``ByteArray.empty 1 = false := by
  decide

/-- Ownership mutant: an owned capacity, or a borrowed scalar, is not admitted. -/
theorem cb_ownership_mutant_rejected :
    convBaEmptyCalleeAdmit? ``ByteArray.emptyWithCapacity (.runtimeTable "lean_mk_empty_byte_array")
        (some [false]) = none ∧
      convBaEmptyCalleeAdmit? ``UInt8.toNat (.runtimeTable "lean_uint8_to_nat") (some [true]) = none ∧
      convBaEmptyCalleeAdmit? ``UInt32.toNat (.runtimeTable "lean_uint32_to_nat") (some [false, false]) = none ∧
      convBaEmptyCalleeAdmit? ``ByteArray.empty .leanBody (some [false]) = none := by
  decide

/-- Symbol mutant: a reason for another symbol (or `leanBody` for an extern) is not admitted. -/
theorem cb_symbol_mutant_rejected :
    convBaEmptyCalleeAdmit? ``UInt8.toNat (.runtimeTable "lean_uint32_to_nat") (some [false]) = none ∧
      convBaEmptyCalleeAdmit? ``UInt32.toNat .leanBody (some [false]) = none ∧
      convBaEmptyCalleeAdmit? ``ByteArray.empty (.runtimeTable "lean_mk_empty_byte_array") (some []) = none ∧
      convBaEmptyCalleeAdmit? ``UInt16.toNat (.runtimeTable "lean_uint16_to_nat") (some [false]) = none := by
  decide

theorem cb_admit_exact :
    convBaEmptyCalleeAdmit? ``UInt8.toNat (.runtimeTable "lean_uint8_to_nat") (some [false]) =
      some "lean_native_rt_uint8_to_nat" ∧
    convBaEmptyCalleeAdmit? ``UInt32.toNat (.runtimeTable "lean_uint32_to_nat") (some [false]) =
      some "lean_native_rt_uint32_to_nat" ∧
    convBaEmptyCalleeAdmit? ``ByteArray.emptyWithCapacity (.runtimeTable "lean_mk_empty_byte_array")
      (some [true]) = some "lean_native_rt_mk_empty_byte_array" ∧
    convBaEmptyCalleeAdmit? ``ByteArray.empty .leanBody (some []) = some "lean_native_rt_byte_array_empty" := by
  decide

/-! ### `CbSym.sem` against `lean.h` -/

/-- `lean_uint<bits>_to_nat` of an in-range word is the encoded `Nat`. -/
theorem uintToNat_spec (arch : TargetArch) (bits : Nat) (name : String) (st : HeapState) (w : UInt64)
    (h : w.toNat < 2 ^ bits) : rtUIntToNat arch bits name [.u64 w] st = .ok (encodeNat arch st w.toNat) := by
  simp [rtUIntToNat, h]

/-- A small result is the tagged word with the heap unchanged. -/
theorem uintToNat_small (arch : TargetArch) (bits : Nat) (name : String) (st : HeapState) (w : UInt64)
    (h : w.toNat < 2 ^ bits) (hs : w.toNat ≤ maxSmallNat arch) :
    rtUIntToNat arch bits name [.u64 w] st = .ok (.u64 (tagSmallWord w.toNat), st) := by
  rw [uintToNat_spec arch bits name st w h]
  simp [encodeNat, hs]

/-- An out-of-range word (a `uint8_t` above 255) is rejected. -/
theorem uintToNat_range_rejected (arch : TargetArch) (bits : Nat) (name : String) (st : HeapState) (w : UInt64)
    (h : 2 ^ bits ≤ w.toNat) : ∃ e, rtUIntToNat arch bits name [.u64 w] st = .error e := by
  have h' : ¬ w.toNat < 2 ^ bits := Nat.not_lt.mpr h
  simp [rtUIntToNat, h']

/-- `UInt8.toNat` boundaries: `0 ↦ lean_box(0)`, `255 ↦ lean_box(255)`. -/
theorem uint8ToNat_bounds (arch : TargetArch) (st : HeapState) (hs : 255 ≤ maxSmallNat arch) :
    CbSym.uint8ToNat.sem arch [.u64 0] st = .ok (.u64 (tagSmallWord 0), st) ∧
      CbSym.uint8ToNat.sem arch [.u64 255] st = .ok (.u64 (tagSmallWord 255), st) := by
  refine ⟨?_, ?_⟩
  · exact uintToNat_small arch 8 _ st 0 (by decide) (Nat.zero_le _)
  · exact uintToNat_small arch 8 _ st 255 (by decide) hs

/-- `UInt32.toNat (2^32-1)` is `encodeNat` of `2^32-1`. -/
theorem uint32ToNat_max (arch : TargetArch) (st : HeapState) :
    CbSym.uint32ToNat.sem arch [.u64 0xFFFFFFFF] st = .ok (encodeNat arch st 4294967295) :=
  uintToNat_spec arch 32 _ st 0xFFFFFFFF (by decide)

/-- The conversions never change the heap on a small result. -/
theorem uintToNat_pure (arch : TargetArch) (bits : Nat) (name : String) (args : List Val) (st st' : HeapState)
    (w : UInt64) (h : rtUIntToNat arch bits name args st = .ok (.u64 w, st')) : st' = st := by
  unfold rtUIntToNat at h
  split at h
  · rename_i w₀
    split at h
    · unfold encodeNat at h
      split at h
      · injection h with h; injection h with _ h; exact h.symm
      · injection h with h; injection h with h; exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- `lean_mk_empty_byte_array` of a scalar capacity is a fresh empty byte array. -/
theorem mkEmpty_spec (arch : TargetArch) (st : HeapState) (c : Val) (n : Nat) (h : idxOf arch c = some n) :
    CbSym.mkEmptyByteArray.sem arch [c] st =
      .ok (.sarrayId (allocEmptySArray st).1, (allocEmptySArray st).2) := by
  simp [CbSym.sem, rtMkEmptyByteArray, h]

/-- The fresh buffer is the head of the heap, exclusive and empty. -/
theorem allocEmptySArray_buffer (st : HeapState) :
    (allocEmptySArray st).2.buffers.head? =
      some { id := (allocEmptySArray st).1, exclusive := true, data := #[] } := by
  simp [allocEmptySArray]

/-- Where `lean_mk_empty_byte_array` panics (non-scalar capacity) the model fails closed. -/
theorem mkEmpty_nonscalar_rejected (arch : TargetArch) (st : HeapState) (c : Val) (h : idxOf arch c = none) :
    CbSym.mkEmptyByteArray.sem arch [c] st =
      .error (.typeError "lean_mk_empty_byte_array: non-scalar capacity") := by
  simp [CbSym.sem, rtMkEmptyByteArray, h]

/-- `ByteArray.empty` is `emptyWithCapacity` of `lean_box(0)` (its pinned `Init` body). -/
theorem byteArrayEmpty_eq (arch : TargetArch) (st : HeapState) :
    CbSym.byteArrayEmpty.sem arch [] st = CbSym.mkEmptyByteArray.sem arch [.u64 (tagSmallWord 0)] st := by
  simp [CbSym.sem, rtByteArrayEmpty]

/-- `ByteArray.empty` is a fresh empty byte array (size 0). -/
theorem byteArrayEmpty_spec (arch : TargetArch) (st : HeapState) :
    CbSym.byteArrayEmpty.sem arch [] st =
      .ok (.sarrayId (allocEmptySArray st).1, (allocEmptySArray st).2) := by
  rw [byteArrayEmpty_eq]
  apply mkEmpty_spec arch st _ 0
  cases arch <;> decide

end LeanNative.Proofs.H3.ConvBaEmptyBridge
