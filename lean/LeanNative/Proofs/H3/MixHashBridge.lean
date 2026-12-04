import LeanNative.Proofs.H3.ClosureBridge
import LeanNative.Runtime.MixHash

/-!
# H3.2-X Slice 10b: exact `mixHash` in the real LCNF bridge

`buildRealBridgeCtxM` maps a `mixHash` callee to the forwarder `lean_native_rt_uint64_mix_hash`
(`mixHashCalleeShim?`). The source table `mixHashCalleeSem?` and the LNIR table
`mixHashBridgeFuncTable` give it the same `FnSem` (`mixHashSem`, the `lean.h:2348` formula), so
the refinement is reflexive. `funcsRel_or` is the generic disjoint-union lemma for call tables.
-/

namespace LeanNative.Proofs.H3.MixHashBridge

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime

/-- Union of two refining call tables whose LNIR domains are disjoint. -/
theorem funcsRel_or {ctx : RealBridgeCtx} {sf₁ sf₂ : Lean.Name → Option FnSem} {tf₁ tf₂ : FuncTable}
    (h₁ : FuncsRel ctx sf₁ tf₁) (h₂ : FuncsRel ctx sf₂ tf₂)
    (hdisj : ∀ s, (tf₁ s).isSome → (tf₂ s).isSome → False) :
    FuncsRel ctx (fun fn => (sf₁ fn).or (sf₂ fn)) (fun s => (tf₁ s).or (tf₂ s)) := by
  intro fn sym f hloc hsf
  dsimp only at hsf
  cases hs₁ : sf₁ fn with
  | some f₁ =>
    rw [hs₁] at hsf; simp only [Option.some_or] at hsf
    injection hsf with hf; subst hf
    rcases h₁ fn sym _ hloc hs₁ with ⟨hb, g, hg, hfg⟩
    exact ⟨hb, g, by show (tf₁ sym).or (tf₂ sym) = some g; rw [hg]; rfl, hfg⟩
  | none =>
    rw [hs₁] at hsf; simp only [Option.none_or] at hsf
    rcases h₂ fn sym f hloc hsf with ⟨hb, g, hg, hfg⟩
    refine ⟨hb, g, ?_, hfg⟩
    cases ht : tf₁ sym with
    | none => show (tf₁ sym).or (tf₂ sym) = some g; rw [ht, hg]; rfl
    | some _ => exact (hdisj sym (by rw [ht]; rfl) (by rw [hg]; rfl)).elim

/-- The context maps a `mixHash` callee to its forwarder. -/
def MixHashCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (mixHashCalleeSem? fn).isSome →
    mixHashCalleeShim? fn = some sym

theorem mixHashShim_not_builtin : mixHashShim ∉ builtinCallNames := by
  simp [mixHashShim, builtinCallNames]

theorem funcsRel_mixHash (ctx : RealBridgeCtx) (hwf : MixHashCalleesWF ctx) :
    FuncsRel ctx mixHashCalleeSem? mixHashBridgeFuncTable := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold mixHashCalleeSem? at hsf
  unfold mixHashCalleeShim? at hshim
  split at hsf
  · rename_i hc
    simp only [hc, ↓reduceIte] at hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨mixHashShim_not_builtin, _, by simp [mixHashBridgeFuncTable], fun _ _ _ h => h⟩
  · exact nomatch hsf

/-- H3.2-X 10b declaration theorem under the `mixHash` tables. -/
theorem lowerRealLCNFDecl_sound_mixHash (fuel : Nat) (ctx : RealBridgeCtx) (hwf : MixHashCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst mixHashCalleeSem? = .ok (v, hst')) :
    evalDeclWith fuel mixHashBridgeFuncTable d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_mixHash ctx hwf)
    h_lower h_eval

/-- The shim computes `lean_uint64_mix_hash` on two unboxed words and leaves the heap unchanged. -/
theorem mixHashSem_u64 (h k : UInt64) (st : HeapState) :
    mixHashSem [.u64 h, .u64 k] st = .ok (.u64 (mixHashExact h k), st) := rfl

/-- The formula, unfolded (`lean.h:2348`, `m = 0xc6a4a7935bd1e995`, `r = 47`). -/
theorem mixHashExact_eq (h k : UInt64) :
    mixHashExact h k =
      (h ^^^ ((k * (0xc6a4a7935bd1e995 : UInt64)) ^^^ ((k * (0xc6a4a7935bd1e995 : UInt64)) >>> (47 : UInt64)) ^^^
        (0xc6a4a7935bd1e995 : UInt64))) * (0xc6a4a7935bd1e995 : UInt64) := rfl

/-- Fail-closed: a non-word argument (a boxed object) is rejected, never hashed. -/
theorem mixHashSem_obj_rejected (n : Nat) (k : UInt64) (st : HeapState) :
    ∃ e, mixHashSem [.objPtr n, .u64 k] st = .error e := ⟨_, rfl⟩

/-- Fail-closed arity: one argument is rejected. -/
theorem mixHashSem_arity_rejected (h : UInt64) (st : HeapState) :
    ∃ e, mixHashSem [.u64 h] st = .error e := ⟨_, rfl⟩

/-- Mutant M5: the formula with `r = 48` (instead of `47`). -/
def mixHashR48 (h k : UInt64) : UInt64 :=
  let m : UInt64 := 0xc6a4a7935bd1e995
  let k1 := k * m
  (h ^^^ (k1 ^^^ (k1 >>> 48) ^^^ m)) * m

/-- Mutant M5 (wrong shift) is killed by the vector `(1, 2)`. -/
theorem mixHash_r48_mutant_killed : mixHashR48 1 2 ≠ mixHashExact 1 2 := by decide

/-- Mutant M5' (seed and key swapped) is killed by the vector `(1, 2)`. -/
theorem mixHash_swap_mutant_killed : mixHashExact 2 1 ≠ mixHashExact 1 2 := by decide

/-- Vector `(0, 0)` of the pinned `lean.h`. -/
theorem mixHashExact_vec00 : mixHashExact 0 0 = 3866779316627607737 := by decide

/-- Vector `(2^64-1, 2^64-1)` of the pinned `lean.h`. -/
theorem mixHashExact_vecMax :
    mixHashExact 18446744073709551615 18446744073709551615 = 5932200832493835139 := by decide

/-- The forwarder takes two `uint64_t` (no object, no ownership) and returns `uint64_t`. -/
theorem mixHashSig_scalar : mixHashSig = ⟨[.scalar .u64, .scalar .u64], .scalar .u64⟩ := rfl

/-- `mixHash` is a closed runtime-table key; no other name is admitted by the `mixHash` tables. -/
theorem mixHashCalleeShim_only (n : Lean.Name) (s : String) (h : mixHashCalleeShim? n = some s) :
    n = ``mixHash ∧ s = mixHashShim := by
  unfold mixHashCalleeShim? at h
  split at h
  · injection h with h; exact ⟨by simpa using (by assumption : n == ``mixHash), h.symm⟩
  · exact nomatch h

end LeanNative.Proofs.H3.MixHashBridge
