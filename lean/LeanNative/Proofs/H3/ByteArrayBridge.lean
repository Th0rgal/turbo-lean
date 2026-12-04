import LeanNative.Proofs.H3.PtrEqBridge
import LeanNative.Runtime.ByteArrayRuntime

/-!
# H3.2-BA: `ByteArray` reads in the real LCNF bridge

An admitted `ByteArray` read (`baLCNFTable`: `size`, `get`, `uget`, `usize`) is a local callee
`fn ↦ shim` that also sits in `erasedDropCallees` (`buildRealBridgeCtxM`), exactly like an `Array`
operation. The source table `baRuntimeCalleeSem? arch` and the LNIR table `baBridgeFuncTable arch`
give each admitted name and its shim the same `FnSem` (`BaSym.sem`), so the refinement is
reflexive. The declaration theorems are derived from `lowerRealLCNFDecl_sound_with`, alone, with
the `Nat` + `Array` tables, with every runtime shim family and with library copies.

The bridge registers no `ByteArray` shim when a `.sarray` slice type is in scope (I2), so the
zero-copy `.sarrayLen`/`.sarrayGet` intrinsics keep precedence where they apply; that choice is
made by the context builder and is covered here only through `BaCalleesWF`.

About `BaSym.sem` itself: every entry leaves the heap unchanged (`ba_pure`, borrowed arguments),
reads only a live byte buffer (`readBytes_byte`), boxes `size` as a small `Nat` (`baSize_spec`)
and reads `get` at an arch-validated small index (`baGet_spec`), never at a big `Nat`
(`baGet_bigNat_rejected`).
-/

namespace LeanNative.Proofs.H3.ByteArrayBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs (FuncsRel FnRefines lowerRealLCNFDecl_sound_with)
open LeanNative.Proofs.H3.NatBridge LeanNative.Proofs.H3.ArrayBridge LeanNative.Proofs.H3.ClosureBridge
open LeanNative.Proofs.H3.StrBridge LeanNative.Proofs.H3.LibClosure LeanNative.Proofs.H3.PtrEqBridge

/-! ### The `ByteArray` table alone -/

/-- The context maps every admitted `ByteArray` read it calls to that name's shim. -/
def BaCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (baRuntimeCalleeSem? ctx.arch fn).isSome →
    baRuntimeCalleeShim? fn = some sym

theorem baSym_shim_not_builtin (r : BaSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [BaSym.shim, BaSym.stem, builtinCallNames]

theorem baSym_find_shim (r : BaSym) : BaSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem baBridgeFuncTable_sym (arch : TargetArch) (r : BaSym) :
    baBridgeFuncTable arch r.shim = some (r.sem arch) := by
  simp only [baBridgeFuncTable, baSym_find_shim, Option.map_some]

theorem baBridgeFuncTable_shim {arch : TargetArch} {s : String} (h : (baBridgeFuncTable arch s).isSome) :
    ∃ r : BaSym, s = r.shim := by
  unfold baBridgeFuncTable at h
  cases hf : BaSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `baBridgeFuncTable` refines `baRuntimeCalleeSem?` (with equal semantics) at every local callee. -/
theorem funcsRel_ba (ctx : RealBridgeCtx) (hwf : BaCalleesWF ctx) :
    FuncsRel ctx (baRuntimeCalleeSem? ctx.arch) (baBridgeFuncTable ctx.arch) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold baRuntimeCalleeSem? at hsf
  unfold baRuntimeCalleeShim? at hshim
  cases hr : baSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨baSym_shim_not_builtin r, _, baBridgeFuncTable_sym ctx.arch r, fun _ _ _ h => h⟩

/-- H3.2-BA declaration theorem under the `ByteArray` tables. -/
theorem lowerRealLCNFDecl_sound_ba (fuel : Nat) (ctx : RealBridgeCtx) (hwf : BaCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (baRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (baBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_ba ctx hwf) h_lower h_eval

/-! ### With the `Nat` and `Array` tables -/

/-- No `ByteArray` shim is a `Nat` or `Array` shim (a decidable fact about three symbol tables). -/
theorem natArrBridgeFuncTable_ba_none (arch : TargetArch) (r : BaSym) :
    natArrBridgeFuncTable arch r.shim = none := by
  have h1 : NatRtSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h2 : NatConvSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h3 : ArrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  simp only [natArrBridgeFuncTable, natBridgeFuncTable, arrBridgeFuncTable, h1, h2, h3, Option.map_none,
    Option.none_or]

/-- Source table of the admitted `Nat`, `Array` and `ByteArray` runtime callees. -/
def natArrBaCalleeSem? (arch : TargetArch) (fn : Name) : Option FnSem :=
  (natArrCalleeSem? arch fn).or (baRuntimeCalleeSem? arch fn)

/-- LNIR call table of the `Nat`, `Array` and `ByteArray` shims (disjoint symbols). -/
def natArrBaBridgeFuncTable (arch : TargetArch) (s : String) : Option FnSem :=
  (natArrBridgeFuncTable arch s).or (baBridgeFuncTable arch s)

theorem funcsRel_nat_arr_ba (ctx : RealBridgeCtx) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hb : BaCalleesWF ctx) :
    FuncsRel ctx (natArrBaCalleeSem? ctx.arch) (natArrBaBridgeFuncTable ctx.arch) :=
  MixHashBridge.funcsRel_or (funcsRel_nat_arr ctx hn ha) (funcsRel_ba ctx hb) fun s h₁ h₂ => by
    obtain ⟨r, rfl⟩ := baBridgeFuncTable_shim h₂
    rw [natArrBridgeFuncTable_ba_none] at h₁; exact nomatch h₁

/-- H3.2-N1 + A1 + BA declaration theorem: admitted `Nat`, `Array` and `ByteArray` calls together. -/
theorem lowerRealLCNFDecl_sound_nat_arr_ba (fuel : Nat) (ctx : RealBridgeCtx)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hb : BaCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natArrBaCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (natArrBaBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_nat_arr_ba ctx hn ha hb) h_lower h_eval

/-! ### With every runtime shim family, `ptrEq` and library copies -/

/-- No other runtime shim symbol (closures, `String`, `mixHash` and `ptrEq` included) is a
    `ByteArray` shim. -/
theorem rtPtrBridgeFuncTable_ba_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (r : BaSym) : rtPtrBridgeFuncTable arch cfuel fns o r.shim = none := by
  have h0 : notOldShim r.shim := by cases r <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have h5 : StrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h6 : (r.shim == mixHashShim) = false := by cases r <;> decide
  have h7 : (r.shim == ptrEqShim) = false := by cases r <;> decide
  simp only [rtPtrBridgeFuncTable, rtBridgeFuncTable, natArrClosureBridgeFuncTable_none_of arch cfuel fns h0,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable, h5, h6, h7,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every runtime callee, the fused `ptrEq` and the `ByteArray` reads. -/
def rtBaCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (fn : Name) :
    Option FnSem :=
  (rtPtrCalleeSem? arch cfuel fns o fn).or (baRuntimeCalleeSem? arch fn)

/-- LNIR table: every runtime shim, `ptrEq` and the `ByteArray` shims (disjoint symbols). -/
def rtBaBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (s : String) :
    Option FnSem :=
  (rtPtrBridgeFuncTable arch cfuel fns o s).or (baBridgeFuncTable arch s)

theorem funcsRel_rt_ba (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) :
    FuncsRel ctx (rtBaCalleeSem? ctx.arch cfuel fns o) (rtBaBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or (funcsRel_rt_ptrEq ctx cfuel fns o hn ha hc hs hm hp) (funcsRel_ba ctx hb)
    fun s h₁ h₂ => by
      obtain ⟨r, rfl⟩ := baBridgeFuncTable_shim h₂
      rw [rtPtrBridgeFuncTable_ba_none] at h₁; exact nomatch h₁

/-- H3.2-BA declaration theorem over every runtime shim family, the fused `ptrEq` and `ByteArray`. -/
theorem lowerRealLCNFDecl_sound_rt_ba (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx)
    (hb : BaCalleesWF ctx) (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtBaCalleeSem? ctx.arch cfuel fns o) = .ok (v, hst')) :
    evalDeclWith fuel (rtBaBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_ba ctx cfuel fns o hn ha hc hs hm hp hb) h_lower h_eval

/-- No runtime shim symbol, `ByteArray` included, is a library copy symbol. -/
theorem rtBaBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (n : Name) : rtBaBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h := shim_find_none BaSym.shim BaSym.all (fun _ _ => rtPrefix_head _) n
  simp only [rtBaBridgeFuncTable, rtPtrBridgeFuncTable_lib_none, baBridgeFuncTable, h, Option.map_none,
    Option.none_or]

/-- H3.2-BA + library closure: a caller of copied library constants, of every runtime shim family,
    of the fused `ptrEq` and of the `ByteArray` reads is reproduced, at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_ba (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtBaCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtBaBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _ (funcsRel_rt_ba ctx cfuel fns o hn ha hc hs hm hp hb)
    hwf hmod (rtBaBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd h_eval

/-! ### `BaSym.sem` against `lean.h` -/

/-- I3: every entry leaves the heap unchanged (borrowed arguments: no `inc`, `dec` or allocation). -/
theorem ba_pure (arch : TargetArch) (r : BaSym) (args : List Val) (st st' : HeapState) (v : Val)
    (h : r.sem arch args st = .ok (v, st')) : st' = st := by
  unfold BaSym.sem at h
  cases hv : r.value arch (readBytes st) args with
  | error _ => rw [hv] at h; exact nomatch h
  | ok w =>
    rw [hv] at h
    injection h with h
    injection h with _ h
    exact h.symm

/-- I4: a buffer is read only when it is live and every element is a byte. -/
theorem readBytes_byte {st : HeapState} {a : Val} {d : Array UInt64} (h : readBytes st a = .ok d) :
    ∃ b buf, a = .sarrayId b ∧ st.findBuffer b = some buf ∧ buf.data = d ∧ ∀ x ∈ d.toList, x < 256 := by
  cases a with
  | sarrayId b =>
    simp only [readBytes] at h
    cases hb : st.findBuffer b with
    | none => rw [hb] at h; exact nomatch h
    | some buf =>
      rw [hb] at h
      dsimp only at h
      split at h
      · rename_i hwf
        injection h with h
        subst h
        refine ⟨b, buf, rfl, hb, rfl, fun x hx => ?_⟩
        have := (Array.all_eq_true_iff_forall_mem.mp hwf) x (Array.mem_toList_iff.mp hx)
        exact of_decide_eq_true this
      · exact nomatch h
  | _ => simp [readBytes] at h

/-- A freed buffer is a use after free. -/
theorem readBytes_freed (st : HeapState) (b : Nat) (h : st.findBuffer b = none) :
    readBytes st (.sarrayId b) = .error (.useAfterFree b) := by
  simp [readBytes, h]

/-- `size` is `lean_box(m_size)`: the tagged small `Nat` (M1: never the raw size). -/
theorem baSize_spec (arch : TargetArch) (st : HeapState) (a : Val) (d : Array UInt64)
    (hd : readBytes st a = .ok d) (hs : d.size ≤ maxSmallNat arch) :
    BaSym.size.sem arch [a] st = .ok (.u64 (tagSmallWord d.size), st) := by
  simp [BaSym.sem, BaSym.value, hd, boxSize, hs, Except.bind, Except.map]

/-- `usize` is the raw `size_t` `m_size`. -/
theorem baUsize_spec (arch : TargetArch) (st : HeapState) (a : Val) (d : Array UInt64)
    (hd : readBytes st a = .ok d) (hs : d.size < sizeMod arch) :
    BaSym.usize.sem arch [a] st = .ok (.u64 d.size.toUInt64, st) := by
  simp [BaSym.sem, BaSym.value, hd, rawSize, hs, Except.bind, Except.map]

/-- `get` (`lean_byte_array_fget`) reads the byte at the unboxed in-bounds index. -/
theorem baGet_spec (arch : TargetArch) (st : HeapState) (a i : Val) (d : Array UInt64) (n : Nat)
    (hd : readBytes st a = .ok d) (hi : idxOf arch i = some n) (hn : n < d.size) :
    BaSym.fget.sem arch [a, i] st = .ok (.u64 d[n], st) := by
  simp [BaSym.sem, BaSym.value, hd, hi, hn, Except.bind, Except.map]

/-- M2: an out-of-bounds `get` is an error (never a default `0` as in `get!`). -/
theorem baGet_oob (arch : TargetArch) (st : HeapState) (a i : Val) (d : Array UInt64) (n : Nat)
    (hd : readBytes st a = .ok d) (hi : idxOf arch i = some n) (hn : ¬ n < d.size) :
    BaSym.fget.sem arch [a, i] st = .error (.outOfBounds n d.size) := by
  simp [BaSym.sem, BaSym.value, hd, hi, hn, Except.bind, Except.map]

/-- M5: a big `Nat` index (a heap object) is rejected. -/
theorem baGet_bigNat_rejected (arch : TargetArch) (st : HeapState) (a : Val) (k : Nat) :
    ∃ e, BaSym.fget.sem arch [a, .objPtr k] st = .error e := by
  cases hd : readBytes st a with
  | error e => exact ⟨e, by simp [BaSym.sem, BaSym.value, hd, Except.bind, Except.map]⟩
  | ok _ => exact ⟨_, by simp [BaSym.sem, BaSym.value, hd, idxOf, Except.bind, Except.map]; rfl⟩

/-- `uget` (`lean_byte_array_uget`) reads the byte at the raw in-bounds index. -/
theorem baUget_spec (arch : TargetArch) (st : HeapState) (a : Val) (d : Array UInt64) (w : UInt64)
    (hd : readBytes st a = .ok d) (hn : w.toNat < d.size) :
    BaSym.uget.sem arch [a, .u64 w] st = .ok (.u64 d[w.toNat], st) := by
  simp [BaSym.sem, BaSym.value, hd, rawIdx, hn, Except.bind, Except.map]

/-- M3: the forwarded symbols are the proof-indexed `lean.h` helpers (`get` is `fget`, not `get!`). -/
theorem baSym_syms :
    BaSym.size.sym = "lean_byte_array_size" ∧ BaSym.fget.sym = "lean_byte_array_fget" ∧
      BaSym.uget.sym = "lean_byte_array_uget" ∧ BaSym.usize.sym = "lean_sarray_size" := by
  decide

/-- M3: every object argument is borrowed (`b_lean_obj_arg`). -/
theorem baSym_sigs :
    BaSym.size.sig = ⟨[.borrowed], .owned⟩ ∧ BaSym.fget.sig = ⟨[.borrowed, .borrowed], .scalar .u8⟩ ∧
      BaSym.uget.sig = ⟨[.borrowed, .scalar .usize], .scalar .u8⟩ ∧
      BaSym.usize.sig = ⟨[.borrowed], .scalar .usize⟩ := by
  decide

/-- The closed LCNF table: `get!` and the writes are not admitted. -/
theorem baLCNF_closed :
    baRuntimeCalleeShim? ``ByteArray.get! = none ∧ baRuntimeCalleeShim? ``ByteArray.set! = none ∧
      baRuntimeCalleeShim? ``ByteArray.push = none := by
  decide

/-- The proof argument is dropped: an un-dropped erased argument fails the arity gate. -/
theorem baCallArity_erased_rejected :
    baCallArityOk ``ByteArray.get 3 = false ∧ baCallArityOk ``ByteArray.uget 3 = false ∧
      baCallArityOk ``ByteArray.get 2 = true := by
  decide

end LeanNative.Proofs.H3.ByteArrayBridge
