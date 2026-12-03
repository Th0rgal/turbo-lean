import LeanNative.Proofs.H3.MixHashBridge
import LeanNative.Proofs.H3.ClosureBridge
import LeanNative.Runtime.StrCallee

/-!
# H3.2-X Slice 10a′: `String` runtime calls in the real LCNF bridge

An admitted `String` operation (`strCalleeAdmit?`: closed `strLCNFTable` entry, `runtime_table`
reason for its own `lean.h` symbol, exact borrow flags) is a local callee `fn ↦ r.shim`. The
source table `strRuntimeCalleeSem? arch o` and the LNIR table `strBridgeFuncTable arch o` give it
the same `FnSem` (`strCalleeSem`), so the refinement is reflexive; the declaration theorem is
derived from `lowerRealLCNFDecl_sound_with`. `StrCalleesWF` says the context maps each admitted
name to its own shim, which `buildRealBridgeCtxM` establishes.
-/

namespace LeanNative.Proofs.H3.StrBridge

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.NatBridge LeanNative.Proofs.H3.ArrayBridge LeanNative.Proofs.H3.ClosureBridge

/-- The context maps every admitted `String` operation it calls to that name's shim. -/
def StrCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (strSymOfLCNFName? fn).isSome →
    strRuntimeCalleeShim? fn = some sym

theorem strSym_shim_not_builtin (r : StrSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [StrSym.shim, StrSym.stem, builtinCallNames]

theorem strSym_find_shim (r : StrSym) : StrSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem strBridgeFuncTable_sym (arch : TargetArch) (o : StrOracle) (r : StrSym) :
    strBridgeFuncTable arch o r.shim = some (strCalleeSem arch o r) := by
  simp only [strBridgeFuncTable, strSym_find_shim, Option.map_some]

/-- `strBridgeFuncTable` refines `strRuntimeCalleeSem?` (with equal semantics) at every local callee. -/
theorem funcsRel_str (ctx : RealBridgeCtx) (o : StrOracle) (hwf : StrCalleesWF ctx) :
    FuncsRel ctx (strRuntimeCalleeSem? ctx.arch o) (strBridgeFuncTable ctx.arch o) := by
  intro fn sym f hloc hsf
  unfold strRuntimeCalleeSem? at hsf
  cases hr : strSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    have hshim := hwf fn sym hloc (by rw [hr]; rfl)
    unfold strRuntimeCalleeShim? at hshim
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨strSym_shim_not_builtin r, _, strBridgeFuncTable_sym ctx.arch o r, fun _ _ _ h => h⟩

/-- H3.2-X 10a′ declaration theorem: a declaration that lowers (with admitted `String` calls) and
    runs under the `String` callee semantics is reproduced by the lowered body under
    `strBridgeFuncTable`. -/
theorem lowerRealLCNFDecl_sound_str_callee (fuel : Nat) (ctx : RealBridgeCtx) (o : StrOracle)
    (hwf : StrCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (strRuntimeCalleeSem? ctx.arch o) = .ok (v, hst')) :
    evalDeclWith fuel (strBridgeFuncTable ctx.arch o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_str ctx o hwf)
    h_lower h_eval

/-- No `String` shim is the `mixHash` shim. -/
theorem strSym_shim_ne_mixHash (r : StrSym) : r.shim ≠ mixHashShim := by
  cases r <;> decide

/-- Source table of the `String` and `mixHash` callees (disjoint names). -/
def strMixCalleeSem? (arch : TargetArch) (o : StrOracle) (fn : Lean.Name) : Option FnSem :=
  (strRuntimeCalleeSem? arch o fn).or (mixHashCalleeSem? fn)

/-- LNIR call table of the `String` and `mixHash` shims (disjoint symbols). -/
def strMixBridgeFuncTable (arch : TargetArch) (o : StrOracle) (s : String) : Option FnSem :=
  (strBridgeFuncTable arch o s).or (mixHashBridgeFuncTable s)

theorem strBridgeFuncTable_shim {arch : TargetArch} {o : StrOracle} {s : String}
    (h : (strBridgeFuncTable arch o s).isSome) : ∃ r : StrSym, s = r.shim := by
  unfold strBridgeFuncTable at h
  cases hf : StrSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

theorem funcsRel_str_mix (ctx : RealBridgeCtx) (o : StrOracle) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) :
    FuncsRel ctx (strMixCalleeSem? ctx.arch o) (strMixBridgeFuncTable ctx.arch o) :=
  MixHashBridge.funcsRel_or (funcsRel_str ctx o hs) (MixHashBridge.funcsRel_mixHash ctx hm) fun s h₁ h₂ => by
    rcases strBridgeFuncTable_shim h₁ with ⟨r, rfl⟩
    have hne := strSym_shim_ne_mixHash r
    simp [mixHashBridgeFuncTable, hne] at h₂

/-- H3.2-X 10a′ + 10b declaration theorem: admitted `String` and `mixHash` calls together. -/
theorem lowerRealLCNFDecl_sound_str_mix (fuel : Nat) (ctx : RealBridgeCtx) (o : StrOracle)
    (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (strMixCalleeSem? ctx.arch o) = .ok (v, hst')) :
    evalDeclWith fuel (strMixBridgeFuncTable ctx.arch o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_str_mix ctx o hs hm)
    h_lower h_eval

/-! ### All runtime shims together -/

/-- Source table of every runtime callee: closures, `Nat`, `Array`, `String` and `mixHash`. -/
def rtCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (fn : Lean.Name) :
    Option FnSem :=
  (natArrClosureCalleeSem? arch cfuel fns fn).or (strMixCalleeSem? arch o fn)

/-- LNIR call table of every runtime shim (disjoint symbols). -/
def rtBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (s : String) :
    Option FnSem :=
  (natArrClosureBridgeFuncTable arch cfuel fns s).or (strMixBridgeFuncTable arch o s)

theorem strMixBridgeFuncTable_shim {arch : TargetArch} {o : StrOracle} {s : String}
    (h : (strMixBridgeFuncTable arch o s).isSome) : (∃ r : StrSym, s = r.shim) ∨ s = mixHashShim := by
  unfold strMixBridgeFuncTable at h
  cases h₁ : strBridgeFuncTable arch o s with
  | some _ => exact .inl (strBridgeFuncTable_shim (by rw [h₁]; rfl))
  | none =>
    rw [h₁, Option.none_or] at h
    right
    unfold mixHashBridgeFuncTable at h
    split at h
    · rename_i hs; exact beq_iff_eq.mp hs
    · exact nomatch h

/-- No `Nat`, `Array` or closure shim symbol is `s` (a decidable fact about the four symbol tables). -/
def notOldShim (s : String) : Prop :=
  NatRtSym.all.find? (·.shim == s) = none ∧ NatConvSym.all.find? (·.shim == s) = none ∧
    ArrSym.all.find? (·.shim == s) = none ∧ ClosureRtSym.all.find? (·.shim == s) = none

theorem natArrClosureBridgeFuncTable_none_of (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    {s : String} (h : notOldShim s) : natArrClosureBridgeFuncTable arch cfuel fns s = none := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [natArrClosureBridgeFuncTable, closureBridgeFuncTable, natArrBridgeFuncTable, natBridgeFuncTable,
    arrBridgeFuncTable, h1, h2, h3, h4, Option.map_none, Option.none_or]

theorem notOldShim_str (r : StrSym) : notOldShim r.shim := by
  cases r <;> exact ⟨by decide, by decide, by decide, by decide⟩

theorem notOldShim_mix : notOldShim mixHashShim := ⟨by decide, by decide, by decide, by decide⟩

theorem natArrClosureBridgeFuncTable_str_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (r : StrSym) : natArrClosureBridgeFuncTable arch cfuel fns r.shim = none :=
  natArrClosureBridgeFuncTable_none_of arch cfuel fns (notOldShim_str r)

theorem natArrClosureBridgeFuncTable_mix_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) :
    natArrClosureBridgeFuncTable arch cfuel fns mixHashShim = none :=
  natArrClosureBridgeFuncTable_none_of arch cfuel fns notOldShim_mix

/-- Every runtime callee at once, given each family's well-formedness condition. -/
theorem funcsRel_rt (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) :
    FuncsRel ctx (rtCalleeSem? ctx.arch cfuel fns o) (rtBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or (funcsRel_nat_arr_closure ctx cfuel fns hn ha hc) (funcsRel_str_mix ctx o hs hm)
    fun s h₁ h₂ => by
      rcases strMixBridgeFuncTable_shim h₂ with ⟨r, rfl⟩ | rfl
      · rw [natArrClosureBridgeFuncTable_str_none] at h₁; exact nomatch h₁
      · rw [natArrClosureBridgeFuncTable_mix_none] at h₁; exact nomatch h₁

/-- H3.2-X declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_all (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtCalleeSem? ctx.arch cfuel fns o) = .ok (v, hst')) :
    evalDeclWith fuel (rtBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt ctx cfuel fns o hn ha hc hs hm) h_lower h_eval

/-! ### Encoding and fail-closed facts -/

/-- `utf8ByteSize` / `length` return a boxed small `Nat` (`lean_obj_res`), never a raw `i64`. -/
theorem strCalleeRetTy_utf8ByteSize : strCalleeRetTy .utf8ByteSize = .taggedPtr := rfl

theorem strCalleeRetTy_length : strCalleeRetTy .length = .taggedPtr := rfl

/-- Mutant M3 (`utf8ByteSize` typed `.i64`) is rejected by the result-type gate. -/
theorem utf8ByteSize_i64_mutant_rejected : strCalleeRetTy .utf8ByteSize ≠ .i64 := nofun

/-- The comparisons return `uint8_t` (`i8`). -/
theorem strCalleeRetTy_decEq : strCalleeRetTy .decEq = .i8 := rfl

/-- A small result is the `lean_box` tagged word. -/
theorem strBoxNat_small (arch : TargetArch) (n : Nat) (h : n ≤ maxSmallNat arch) :
    strBoxNat arch n = .ok (.u64 (tagSmallWord n)) := by
  simp [strBoxNat, h]

/-- A result above `LEAN_MAX_SMALL_NAT` fails closed (no big `Nat` from a string size). -/
theorem strBoxNat_big_rejected (arch : TargetArch) (n : Nat) (h : ¬ n ≤ maxSmallNat arch) :
    ∃ e, strBoxNat arch n = .error e := ⟨_, by simp only [strBoxNat, h, ↓reduceIte]; rfl⟩

/-- The `lean.h` argument ownership of `append`: the first argument owned, the second borrowed. -/
theorem strSigBorrows_append : strSigBorrows .append = [false, true] := rfl

/-- Mutant M4 (`append` with its second argument owned) is not admitted. -/
theorem append_owned_mutant_rejected :
    strCalleeAdmit? ``String.append (.runtimeTable "lean_string_append") (some [false, false]) = none := by
  decide

/-- The genuine `append` signature is admitted to its forwarder. -/
theorem append_admitted :
    strCalleeAdmit? ``String.append (.runtimeTable "lean_string_append") (some [false, true]) =
      some "lean_native_rt_string_append" := by
  decide

/-- A `String` name whose reason is not `runtime_table` for its own symbol is not admitted. -/
theorem str_leanBody_reason_rejected (bs : List Bool) :
    strCalleeAdmit? ``String.length .leanBody (some bs) = none := by
  have hne : (InitReason.leanBody == InitReason.runtimeTable StrSym.length.sym) = false := rfl
  simp [strCalleeAdmit?, strSymOfLCNFName?, strLCNFTable, hne]

/-- A name outside `strLCNFTable` is not admitted, whatever its reason. -/
theorem str_unknown_rejected (reason : InitReason) (bs : Option (List Bool)) :
    strCalleeAdmit? ``String.isEmpty reason bs = none := by
  simp [strCalleeAdmit?, strSymOfLCNFName?, strLCNFTable]

/-- Every admitted callee names its own forwarder. -/
theorem strCalleeAdmit_shim {n : Lean.Name} {reason : InitReason} {bs : Option (List Bool)} {s : String}
    (h : strCalleeAdmit? n reason bs = some s) : strRuntimeCalleeShim? n = some s := by
  unfold strCalleeAdmit? at h
  unfold strRuntimeCalleeShim?
  cases hr : strSymOfLCNFName? n with
  | none => rw [hr] at h; exact nomatch h
  | some r =>
    cases bs with
    | none => rw [hr] at h; exact nomatch h
    | some b =>
      rw [hr] at h
      dsimp only at h
      split at h
      · injection h with h; exact congrArg some h
      · exact nomatch h

end LeanNative.Proofs.H3.StrBridge
