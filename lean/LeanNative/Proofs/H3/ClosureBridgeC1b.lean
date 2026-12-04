import LeanNative.Proofs.H3.ClosureBridge
import LeanNative.Proofs.RealLCNFBridge.BoxedWrapper
import LeanNative.Proofs.RealLCNFBridge.ClosureStep

/-!
# H3.2-C1b: empty `pap` and local `pap F._boxed`

* An empty `pap` (`num_fixed = 0`) of a target of arity `k ≥ 1` lowers to
  `lean_alloc_closure(funId, k, 0)` with no `lean_closure_set`; the declaration theorems of
  H3.2-C1a (`lowerRealLCNFDecl_sound_closure`, `…_nat_arr_closure`) cover it unchanged, since
  `lowerPap_sound` never relied on `0 < n`. A saturated `pap` (`n = k`) and a zero-arity target are
  still rejected by the lowering and by `allocClosureRaw` (`lean.h:957`).
* `pap F._boxed` for a local `F` allocates the closure of `F`'s own `funId` and arity, whose code
  pointer is the LNIR wrapper `closureBoxedSym funId` (`Proofs/RealLCNFBridge/BoxedWrapper.lean`).
  An external `._boxed` target stays fail-closed.
-/

namespace LeanNative.Proofs.H3.ClosureBridgeC1b

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.Runtime
open LeanNative.Semantics
open LeanNative.Proofs.RealLCNFBridge.BoxedWrapper

/-! ## Empty and saturated `pap` (M1) -/

/-- The arity gate of `lowerPapPure`: `0 < arity ∧ n < arity`. -/
theorem lowerPapPure_arity (ctx : RealBridgeCtx) (st st7 : RealBridgeState) (fn : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (x : Lean.FVarId) (ty : LNIRType)
    (wrap : LNIRCode → LNIRCode)
    (h : lowerPapPure ctx st fn args x ty = .ok (wrap, st7)) :
    ∃ funId arity, ctx.findPapTarget? fn = some (funId, arity) ∧ 0 < arity ∧ args.length < arity := by
  unfold lowerPapPure at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe,
    throw] at h
  cases hp : ctx.findPapTarget? fn with
  | none => rw [hp] at h; exact nomatch h
  | some pt =>
    rcases pt with ⟨funId, arity⟩
    rw [hp] at h; dsimp only at h
    cases hsa : ctx.findLocalCallee? closureAllocCallee with
    | none => rw [hsa] at h; exact nomatch h
    | some _ =>
      rw [hsa] at h; dsimp only at h
      cases hss : ctx.findLocalCallee? closureSetCallee with
      | none => rw [hss] at h; exact nomatch h
      | some _ =>
        rw [hss] at h; dsimp only at h
        cases hty : isHeapPtrType ty <;> simp only [hty, Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true] at h
        · exact nomatch h
        split at h
        · exact nomatch h
        · rename_i hc
          have hc' : (decide (0 < arity) && decide (args.length < arity)) = true := by
            cases hb : (decide (0 < arity) && decide (args.length < arity))
            · rw [hb] at hc; exact absurd rfl hc
            · rfl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
          exact ⟨funId, arity, rfl, hc'.1, hc'.2⟩

/-- M1: a saturated `pap` (`n = arity`) does not lower. -/
theorem lowerPapPure_saturated_rejected (ctx : RealBridgeCtx) (st : RealBridgeState) (fn : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (x : Lean.FVarId) (ty : LNIRType) (funId : Nat)
    (hp : ctx.findPapTarget? fn = some (funId, args.length)) :
    ∀ r, lowerPapPure ctx st fn args x ty ≠ .ok r := by
  rintro ⟨wrap, st7⟩ h
  rcases lowerPapPure_arity ctx st st7 fn args x ty wrap h with ⟨_, arity, hp', -, hlt⟩
  rw [hp] at hp'
  injection hp' with hq
  injection hq with _ hq
  omega

/-- M1: a target of arity `0` admits no `pap`, not even an empty one. -/
theorem lowerPapPure_zero_arity_rejected (ctx : RealBridgeCtx) (st : RealBridgeState) (fn : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (x : Lean.FVarId) (ty : LNIRType) (funId : Nat)
    (hp : ctx.findPapTarget? fn = some (funId, 0)) :
    ∀ r, lowerPapPure ctx st fn args x ty ≠ .ok r := by
  rintro ⟨wrap, st7⟩ h
  rcases lowerPapPure_arity ctx st st7 fn args x ty wrap h with ⟨_, arity, hp', hpos, -⟩
  rw [hp] at hp'
  injection hp' with hq
  injection hq with _ hq
  omega

/-- M1: the empty `pap` (`num_fixed = 0`) of a target of positive arity lowers. -/
theorem lowerPapPure_empty_ok (ctx : RealBridgeCtx) (st : RealBridgeState) (fn : Lean.Name)
    (x : Lean.FVarId) (ty : LNIRType) (funId arity : Nat) (allocSym setSym : String)
    (hp : ctx.findPapTarget? fn = some (funId, arity)) (hpos : 0 < arity)
    (hsa : ctx.findLocalCallee? closureAllocCallee = some allocSym)
    (hss : ctx.findLocalCallee? closureSetCallee = some setSym) (hty : isHeapPtrType ty = true) :
    ∃ r, lowerPapPure ctx st fn [] x ty = .ok r := by
  unfold lowerPapPure
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe,
    throw]
  rw [hp]
  dsimp only
  rw [hsa]
  dsimp only
  rw [hss]
  dsimp only
  have hc : (decide (0 < arity) && decide (([] : List (Lean.Compiler.LCNF.Arg .impure)).length < arity)) = true := by
    simp [hpos]
  simp only [hty, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- M1 runtime side: `lean_alloc_closure` accepts `num_fixed = 0` below the arity … -/
theorem allocClosureRaw_empty_ok (st : HeapState) (funId arity : Nat) (hpos : 0 < arity)
    (hmax : arity ≤ leanClosureMaxArity) (hfun : funId < 2 ^ 64) :
    ∃ objId st', allocClosureRaw st funId arity 0 = .ok (objId, st') := by
  unfold allocClosureRaw
  have h1 : (arity == 0 || decide (arity > leanClosureMaxArity)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have h2 : ¬ (0 ≥ arity) := by omega
  have h3 : ¬ (funId ≥ 2 ^ 64) := by omega
  simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
  exact ⟨_, _, rfl⟩

/-- … and rejects a saturated closure (`num_fixed = arity`). -/
theorem allocClosureRaw_saturated_rejected (st : HeapState) (funId arity : Nat) :
    ∃ e, allocClosureRaw st funId arity arity = .error e := by
  unfold allocClosureRaw
  split
  · exact ⟨_, rfl⟩
  · simp only [Nat.le_refl, ge_iff_le, ↓reduceIte]; exact ⟨_, rfl⟩

/-- … and an arity-`0` closure. -/
theorem allocClosureRaw_zero_arity_rejected (st : HeapState) (funId n : Nat) :
    ∃ e, allocClosureRaw st funId 0 n = .error e := by
  unfold allocClosureRaw
  have h : ((0 : Nat) == 0 || decide (0 > leanClosureMaxArity)) = true := rfl
  simp only [h, ↓reduceIte]; exact ⟨_, rfl⟩

/-! ## `pap F._boxed` (M4, M5, M7) -/

/-- The closure of `pap F._boxed` and of `pap F` run the same code: the wrapper `closureBoxedSym funId`
    under the direct-call table, whose semantics is the table entry of `funId`. -/
theorem boxed_alias_enters_wrapper (fns : ClosureFnTable) (localNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (f : Lean.Name) (hf : f ∈ localNames)
    (hplain : papTargetBase? localNames f = some f) (e : Lean.Name × Nat × Nat)
    (he : papTargetEntry? localNames arityOf (.str f "_boxed") = some e) :
    e.2.1 = localNames.idxOf f ∧
    (papTargetEntry? localNames arityOf f).map (·.2) = some e.2 ∧
    closureDirectFuncs fns (closureBoxedSym e.2.1) = (fns e.2.1).map ClosureFnEntry.sem := by
  have hal := papTargetEntry?_boxed_alias localNames arityOf f hf hplain
  rw [he] at hal
  rcases papTargetEntry?_funId localNames arityOf _ e he with ⟨base, hb, hid, -⟩
  rw [papTargetBase?_boxed_local localNames f hf] at hb
  injection hb with hb; subst hb
  exact ⟨hid, hal.symm, LeanNative.Proofs.H3.Closure.closureDirectFuncs_sym fns e.2.1⟩

/-- M4: the boxed entry is never the unboxed symbol of `F` (no mangled Lean name decodes as a
    closure entry), so a saturated application enters the wrapper. -/
theorem boxed_entry_ne_unboxed (funId : Nat) (fSym : String) (h : decodeClosureBoxedSym? fSym = none) :
    closureBoxedSym funId ≠ fSym := by
  intro he
  have := LeanNative.Proofs.H3.Closure.decodeClosureBoxedSym?_encode funId
  rw [he, h] at this; exact nomatch this

/-- M5: two different local declarations get different `funId`s, whatever `._boxed` aliases exist. -/
theorem funId_injective (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat) (fn₁ fn₂ : Lean.Name)
    (e₁ e₂ : Lean.Name × Nat × Nat) (h₁ : papTargetEntry? localNames arityOf fn₁ = some e₁)
    (h₂ : papTargetEntry? localNames arityOf fn₂ = some e₂) (hid : e₁.2.1 = e₂.2.1) :
    papTargetBase? localNames fn₁ = papTargetBase? localNames fn₂ := by
  rcases papTargetEntry?_funId localNames arityOf fn₁ e₁ h₁ with ⟨b₁, hb₁, hi₁, hm₁⟩
  rcases papTargetEntry?_funId localNames arityOf fn₂ e₂ h₂ with ⟨b₂, hb₂, hi₂, hm₂⟩
  rw [hb₁, hb₂]
  rw [hi₁, hi₂] at hid
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm₁)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm₂)
  have : b₁ = b₂ := by
    rw [← h1, ← h2]; simp only [hid]
  rw [this]

/-- M7: an external `._boxed` name (e.g. `UInt64.ofNat._boxed`) is no `pap` target. -/
theorem external_boxed_rejected (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat) (f : Lean.Name)
    (hf : f ∉ localNames) (hb : Lean.Name.str f "_boxed" ∉ localNames) :
    papTargetEntry? localNames arityOf (.str f "_boxed") = none :=
  papTargetEntry?_boxed_external localNames arityOf f hf hb

theorem uint64_ofNat_boxed_rejected (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat)
    (hf : `UInt64.ofNat ∉ localNames) (hb : `UInt64.ofNat._boxed ∉ localNames) :
    papTargetEntry? localNames arityOf `UInt64.ofNat._boxed = none :=
  papTargetEntry?_boxed_external localNames arityOf `UInt64.ofNat hf hb

/-! ## Declaration theorem -/

/-- H3.2-C1b declaration theorem: a declaration with empty or `._boxed` partial applications is
    covered by the C1a theorem unchanged (the alias only changes `ctx.papTargets`). -/
theorem lowerRealLCNFDecl_sound_closure_c1b (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (hn : LeanNative.Proofs.H3.NatBridge.NatCalleesWF ctx)
    (ha : LeanNative.Proofs.H3.ArrayBridge.ArrCalleesWF ctx)
    (hc : LeanNative.Proofs.H3.ClosureBridge.ClosureCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : LeanNative.IR.RealLCNFSemantics.evalRealLCNFDecl fuel ctx decl args hst
      (LeanNative.Proofs.H3.ClosureBridge.natArrClosureCalleeSem? ctx.arch cfuel fns) = .ok (v, hst')) :
    evalDeclWith fuel (LeanNative.Proofs.H3.ClosureBridge.natArrClosureBridgeFuncTable ctx.arch cfuel fns) d args hst =
      .ok (v, hst') :=
  LeanNative.Proofs.H3.ClosureBridge.lowerRealLCNFDecl_sound_nat_arr_closure fuel ctx cfuel fns hn ha hc decl args
    hst hst' v d mangled h_lower h_eval

end LeanNative.Proofs.H3.ClosureBridgeC1b
