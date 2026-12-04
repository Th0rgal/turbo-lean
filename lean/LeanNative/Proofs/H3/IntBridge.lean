import LeanNative.Proofs.H3.ByteArrayBridge
import LeanNative.Proofs.H3.IntSoundness

/-!
# H3.2-INT: `Int` operations in the real LCNF bridge

An admitted `Int` operation (`intLCNFTable`: `ofNat`, `add`, `sub`, `decEq`, `decLt`, `decLe`) is a
local callee `fn ↦ shim` (`buildRealBridgeCtxM`); no argument is erased, so none is an
`erasedDropCallees` entry. The source table `intRuntimeCalleeSem? arch` and the LNIR table
`intBridgeFuncTable arch` give each admitted name and its shim the same `FnSem` (`IntSym.sem`), so
the refinement is reflexive. The declaration theorems are derived from `lowerRealLCNFDecl_sound_with`
alone, with the `Nat` + `Array` + `ByteArray` tables, with every runtime shim family and with library
copies. `IntSoundness` relates `IntSym.sem` to `lean.h`.
-/

namespace LeanNative.Proofs.H3.IntBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs (FuncsRel FnRefines lowerRealLCNFDecl_sound_with)
open LeanNative.Proofs.H3.NatBridge LeanNative.Proofs.H3.ArrayBridge LeanNative.Proofs.H3.ClosureBridge
open LeanNative.Proofs.H3.StrBridge LeanNative.Proofs.H3.LibClosure LeanNative.Proofs.H3.PtrEqBridge
open LeanNative.Proofs.H3.ByteArrayBridge

/-! ### The `Int` table alone -/

/-- The context maps every admitted `Int` operation it calls to that name's shim. -/
def IntCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (intRuntimeCalleeSem? ctx.arch fn).isSome →
    intRuntimeCalleeShim? fn = some sym

theorem intSym_shim_not_builtin (r : IntSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [IntSym.shim, IntSym.stem, builtinCallNames]

theorem intSym_find_shim (r : IntSym) : IntSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem intBridgeFuncTable_sym (arch : TargetArch) (r : IntSym) :
    intBridgeFuncTable arch r.shim = some (r.sem arch) := by
  simp only [intBridgeFuncTable, intSym_find_shim, Option.map_some]

theorem intBridgeFuncTable_shim {arch : TargetArch} {s : String} (h : (intBridgeFuncTable arch s).isSome) :
    ∃ r : IntSym, s = r.shim := by
  unfold intBridgeFuncTable at h
  cases hf : IntSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `intBridgeFuncTable` refines `intRuntimeCalleeSem?` (with equal semantics) at every local callee. -/
theorem funcsRel_int (ctx : RealBridgeCtx) (hwf : IntCalleesWF ctx) :
    FuncsRel ctx (intRuntimeCalleeSem? ctx.arch) (intBridgeFuncTable ctx.arch) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold intRuntimeCalleeSem? at hsf
  unfold intRuntimeCalleeShim? at hshim
  cases hr : intSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨intSym_shim_not_builtin r, _, intBridgeFuncTable_sym ctx.arch r, fun _ _ _ h => h⟩

/-- H3.2-INT declaration theorem under the `Int` tables. -/
theorem lowerRealLCNFDecl_sound_int (fuel : Nat) (ctx : RealBridgeCtx) (hwf : IntCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (intRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (intBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_int ctx hwf) h_lower h_eval

/-! ### With the `Nat`, `Array` and `ByteArray` tables -/

/-- No `Int` shim is a `Nat`, `Array` or `ByteArray` shim (a decidable fact about four symbol tables). -/
theorem natArrBaBridgeFuncTable_int_none (arch : TargetArch) (r : IntSym) :
    natArrBaBridgeFuncTable arch r.shim = none := by
  have h1 : NatRtSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h2 : NatConvSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h3 : ArrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h4 : BaSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  simp only [natArrBaBridgeFuncTable, natArrBridgeFuncTable, natBridgeFuncTable, arrBridgeFuncTable,
    baBridgeFuncTable, h1, h2, h3, h4, Option.map_none, Option.none_or]

/-- Source table of the admitted `Nat`, `Array`, `ByteArray` and `Int` runtime callees. -/
def natArrBaIntCalleeSem? (arch : TargetArch) (fn : Name) : Option FnSem :=
  (natArrBaCalleeSem? arch fn).or (intRuntimeCalleeSem? arch fn)

/-- LNIR call table of the `Nat`, `Array`, `ByteArray` and `Int` shims (disjoint symbols). -/
def natArrBaIntBridgeFuncTable (arch : TargetArch) (s : String) : Option FnSem :=
  (natArrBaBridgeFuncTable arch s).or (intBridgeFuncTable arch s)

theorem funcsRel_nat_arr_ba_int (ctx : RealBridgeCtx) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) :
    FuncsRel ctx (natArrBaIntCalleeSem? ctx.arch) (natArrBaIntBridgeFuncTable ctx.arch) :=
  MixHashBridge.funcsRel_or (funcsRel_nat_arr_ba ctx hn ha hb) (funcsRel_int ctx hi) fun s h₁ h₂ => by
    obtain ⟨r, rfl⟩ := intBridgeFuncTable_shim h₂
    rw [natArrBaBridgeFuncTable_int_none] at h₁; exact nomatch h₁

/-- H3.2-N1 + A1 + BA + INT declaration theorem: admitted `Nat`, `Array`, `ByteArray` and `Int` calls. -/
theorem lowerRealLCNFDecl_sound_nat_arr_ba_int (fuel : Nat) (ctx : RealBridgeCtx)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natArrBaIntCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (natArrBaIntBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_nat_arr_ba_int ctx hn ha hb hi) h_lower h_eval

/-! ### With every runtime shim family, `ptrEq`, `ByteArray` and library copies -/

/-- No other runtime shim symbol (closures, `String`, `mixHash`, `ptrEq` and `ByteArray` included)
    is an `Int` shim. -/
theorem rtBaBridgeFuncTable_int_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (r : IntSym) : rtBaBridgeFuncTable arch cfuel fns o r.shim = none := by
  have h0 : notOldShim r.shim := by cases r <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have h5 : StrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h6 : (r.shim == mixHashShim) = false := by cases r <;> decide
  have h7 : (r.shim == ptrEqShim) = false := by cases r <;> decide
  have h8 : BaSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  simp only [rtBaBridgeFuncTable, rtPtrBridgeFuncTable, rtBridgeFuncTable,
    natArrClosureBridgeFuncTable_none_of arch cfuel fns h0, strMixBridgeFuncTable, strBridgeFuncTable,
    mixHashBridgeFuncTable, ptrEqBridgeFuncTable, baBridgeFuncTable, h5, h6, h7, h8,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every runtime callee, the fused `ptrEq`, the `ByteArray` reads and `Int`. -/
def rtIntCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (fn : Name) :
    Option FnSem :=
  (rtBaCalleeSem? arch cfuel fns o fn).or (intRuntimeCalleeSem? arch fn)

/-- LNIR table: every runtime shim, `ptrEq`, the `ByteArray` and the `Int` shims (disjoint symbols). -/
def rtIntBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (s : String) :
    Option FnSem :=
  (rtBaBridgeFuncTable arch cfuel fns o s).or (intBridgeFuncTable arch s)

theorem funcsRel_rt_int (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) :
    FuncsRel ctx (rtIntCalleeSem? ctx.arch cfuel fns o) (rtIntBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or (funcsRel_rt_ba ctx cfuel fns o hn ha hc hs hm hp hb) (funcsRel_int ctx hi)
    fun s h₁ h₂ => by
      obtain ⟨r, rfl⟩ := intBridgeFuncTable_shim h₂
      rw [rtBaBridgeFuncTable_int_none] at h₁; exact nomatch h₁

/-- H3.2-INT declaration theorem over every runtime shim family, `ptrEq`, `ByteArray` and `Int`. -/
theorem lowerRealLCNFDecl_sound_rt_int (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx)
    (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (decl : Decl .impure) (args : List Val)
    (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtIntCalleeSem? ctx.arch cfuel fns o) = .ok (v, hst')) :
    evalDeclWith fuel (rtIntBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_int ctx cfuel fns o hn ha hc hs hm hp hb hi) h_lower h_eval

/-- No runtime shim symbol, `Int` included, is a library copy symbol. -/
theorem rtIntBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (n : Name) : rtIntBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h := shim_find_none IntSym.shim IntSym.all (fun _ _ => rtPrefix_head _) n
  simp only [rtIntBridgeFuncTable, rtBaBridgeFuncTable_lib_none, intBridgeFuncTable, h, Option.map_none,
    Option.none_or]

/-- H3.2-INT + library closure: a caller of copied library constants, of every runtime shim family,
    of the fused `ptrEq`, of the `ByteArray` reads and of the `Int` operations is reproduced, at every
    call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_int (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtIntCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtIntBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_int ctx cfuel fns o hn ha hc hs hm hp hb hi)
    hwf hmod (rtIntBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd h_eval

/-! ### The closed LCNF table -/

/-- `Int.neg`, `Int.mul`, `Int.natAbs`, `Int.toNat`, `Int.ediv` and the fixed-width signed operations
    are not admitted. -/
theorem intLCNF_closed :
    intRuntimeCalleeShim? ``Int.neg = none ∧ intRuntimeCalleeShim? ``Int.mul = none ∧
      intRuntimeCalleeShim? ``Int.natAbs = none ∧ intRuntimeCalleeShim? ``Int.toNat = none ∧
      intRuntimeCalleeShim? ``Int.ediv = none ∧ intRuntimeCalleeShim? ``Int32.add = none := by
  decide

/-- The six admitted names map to their own `lean.h` forwarders. -/
theorem intLCNF_shims :
    intRuntimeCalleeShim? ``Int.ofNat = some "lean_native_rt_nat_to_int" ∧
      intRuntimeCalleeShim? ``Int.add = some "lean_native_rt_int_add" ∧
      intRuntimeCalleeShim? ``Int.sub = some "lean_native_rt_int_sub" ∧
      intRuntimeCalleeShim? ``Int.decEq = some "lean_native_rt_int_dec_eq" ∧
      intRuntimeCalleeShim? ``Int.decLt = some "lean_native_rt_int_dec_lt" ∧
      intRuntimeCalleeShim? ``Int.decLe = some "lean_native_rt_int_dec_le" := by
  decide

/-- The arity gate admits exactly the `lean.h` arity. -/
theorem intCallArity_exact :
    intCallArityOk ``Int.ofNat 1 = true ∧ intCallArityOk ``Int.ofNat 2 = false ∧
      intCallArityOk ``Int.add 2 = true ∧ intCallArityOk ``Int.add 3 = false ∧
      intCallArityOk ``Int.decLt 1 = false := by
  decide

end LeanNative.Proofs.H3.IntBridge
