import LeanNative.Transform.AccelRules

/-!
# H3.5 Step 2: per-rule soundness of the accelerator rewrite catalog

One lemma per rule family. Every lemma inverts its matcher through `viewR_eq_some` /
`viewL_eq_some` or a single top-level constructor, then reasons about one operator; there is no
joint case split over `BinOp × ScalarExpr`. The conclusion is scalar refinement
`ExprRefines (.scalar e) (.scalar e')`: whenever `e` evaluates without UB, `e'` evaluates to the
same value. Value-level side conditions (`∀ v, evalBinOp op v (.u64 c) = .ok v`, …) are discharged
per instance in `LeanNative.Transform.AccelCatalog`, using the lemmas at the end of this file.
-/

namespace LeanNative.Proofs.H3.AccelRuleSoundness

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Transform.Accel

/-! ## View inversion -/

theorem viewR_eq_some {e : ScalarExpr} {o : BinOp} {x : ScalarExpr} {c : UInt64} :
    viewR e = some (o, x, c) ↔ e = .binOp o x (.constU64 c) := by
  constructor
  · intro h
    unfold viewR at h
    split at h
    · cases h; rfl
    · contradiction
  · rintro rfl; rfl

theorem viewL_eq_some {e : ScalarExpr} {o : BinOp} {c : UInt64} {x : ScalarExpr} :
    viewL e = some (o, c, x) ↔ e = .binOp o (.constU64 c) x := by
  constructor
  · intro h
    unfold viewL at h
    split at h
    · cases h; rfl
    · contradiction
  · rintro rfl; rfl

/-- Refinement from a pointwise implication on scalar evaluation. -/
private theorem ref_of {e e' : ScalarExpr}
    (h : ∀ env v, evalScalarExpr env e = .ok v → evalScalarExpr env e' = .ok v) :
    ExprRefines (.scalar e) (.scalar e') :=
  ExprRefines.scalar_of_eval h

/-- Evaluating `x op c` when `x` evaluates. -/
private theorem eval_binOp_constR (env : VarEnv) (op : BinOp) (x : ScalarExpr) (c : UInt64) :
    evalScalarExpr env (.binOp op x (.constU64 c)) =
      (evalScalarExpr env x).bind (fun v => evalBinOp op v (.u64 c)) := by
  simp only [evalScalarExpr]
  cases evalScalarExpr env x <;> rfl

private theorem eval_binOp_constL (env : VarEnv) (op : BinOp) (c : UInt64) (x : ScalarExpr) :
    evalScalarExpr env (.binOp op (.constU64 c) x) =
      (evalScalarExpr env x).bind (fun v => evalBinOp op (.u64 c) v) := by
  simp only [evalScalarExpr]
  cases evalScalarExpr env x <;> rfl

private theorem except_bind_ok {α β ε : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : m.bind f = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => contradiction
  | ok a => exact ⟨a, rfl, h⟩

/-- Inversion of a guarded `some`. -/
theorem guard_some {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; contradiction

/-! ## Rule families -/

theorem idR_sound (op : BinOp) (c : UInt64) (h : ∀ v, evalBinOp op v (.u64 c) = .ok v)
    (e e' : ScalarExpr) (he : idR op c e = some e') : ExprRefines (.scalar e) (.scalar e') := by
  obtain ⟨⟨o, x, k⟩, hv, hif⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := guard_some hif
  obtain rfl := viewR_eq_some.mp hv
  refine ref_of fun env v hsrc => ?_
  rw [eval_binOp_constR] at hsrc
  obtain ⟨w, hw, hop⟩ := except_bind_ok hsrc
  rw [h w] at hop; cases hop; exact hw

theorem idL_sound (op : BinOp) (c : UInt64) (h : ∀ v, evalBinOp op (.u64 c) v = .ok v)
    (e e' : ScalarExpr) (he : idL op c e = some e') : ExprRefines (.scalar e) (.scalar e') := by
  obtain ⟨⟨o, k, x⟩, hv, hif⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := guard_some hif
  obtain rfl := viewL_eq_some.mp hv
  refine ref_of fun env v hsrc => ?_
  rw [eval_binOp_constL] at hsrc
  obtain ⟨w, hw, hop⟩ := except_bind_ok hsrc
  rw [h w] at hop; cases hop; exact hw

theorem reduceR_sound (op : BinOp) (c : UInt64) (op' : BinOp) (k : UInt64)
    (h : ∀ v, evalBinOp op v (.u64 c) = evalBinOp op' v (.u64 k))
    (e e' : ScalarExpr) (he : reduceR op c op' k e = some e') :
    ExprRefines (.scalar e) (.scalar e') := by
  obtain ⟨⟨o, x, j⟩, hv, hif⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := guard_some hif
  obtain rfl := viewR_eq_some.mp hv
  refine ref_of fun env v hsrc => ?_
  rw [eval_binOp_constR] at hsrc
  rw [eval_binOp_constR]
  obtain ⟨w, hw, hop⟩ := except_bind_ok hsrc
  rw [hw]; rw [h w] at hop; exact hop

theorem absorbR_sound (op : BinOp) (c r : UInt64)
    (h : ∀ v w, evalBinOp op v (.u64 c) = .ok w → w = .u64 r)
    (e e' : ScalarExpr) (he : absorbR op c r e = some e') :
    ExprRefines (.scalar e) (.scalar e') := by
  obtain ⟨⟨o, x, k⟩, hv, hif⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := guard_some hif
  obtain rfl := viewR_eq_some.mp hv
  refine ref_of fun env v hsrc => ?_
  rw [eval_binOp_constR] at hsrc
  obtain ⟨w, _, hop⟩ := except_bind_ok hsrc
  rw [h w v hop]; rfl

theorem assocR_sound (op : BinOp) (comb : UInt64 → UInt64 → UInt64)
    (h : ∀ v w u c₁ c₂, evalBinOp op v (.u64 c₁) = .ok w → evalBinOp op w (.u64 c₂) = .ok u →
      evalBinOp op v (.u64 (comb c₁ c₂)) = .ok u)
    (e e' : ScalarExpr) (he : assocR op comb e = some e') :
    ExprRefines (.scalar e) (.scalar e') := by
  obtain ⟨⟨o, y, c₂⟩, hv, hif⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨o', x, c₁⟩, hv', hif'⟩ := Option.bind_eq_some_iff.mp hif
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := guard_some hif'
  obtain rfl := viewR_eq_some.mp hv
  obtain rfl := viewR_eq_some.mp hv'
  refine ref_of fun env v hsrc => ?_
  rw [eval_binOp_constR, eval_binOp_constR] at hsrc
  rw [eval_binOp_constR]
  obtain ⟨w, hw, hop⟩ := except_bind_ok hsrc
  obtain ⟨a, ha, hop1⟩ := except_bind_ok hw
  rw [ha]; exact h a w v c₁ c₂ hop1 hop

theorem idem_sound (op : BinOp) (h : ∀ v, evalBinOp op v v = .ok v)
    (e e' : ScalarExpr) (he : idem op e = some e') : ExprRefines (.scalar e) (.scalar e') := by
  cases e with
  | binOp o x y =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := guard_some he
    refine ref_of fun env v hsrc => ?_
    simp only [evalScalarExpr] at hsrc
    cases hx : evalScalarExpr env x with
    | error _ => rw [hx] at hsrc; contradiction
    | ok w =>
      rw [hx] at hsrc
      simp only at hsrc
      rw [h w] at hsrc
      exact hsrc
  | _ => contradiction

theorem constFold_sound (e e' : ScalarExpr) (he : constFold e = some e') :
    ExprRefines (.scalar e) (.scalar e') := by
  unfold constFold at he
  split at he
  · rename_i op a b
    obtain ⟨-, rfl⟩ := guard_some he
    exact ExprRefines.of_scalar_equiv fun env =>
      (LeanNative.Proofs.evalBinOp_const_fold_sound op a b env).symm
  · contradiction

theorem selectTrue_sound (e e' : ScalarExpr) (he : selectTrue e = some e') :
    ExprRefines (.scalar e) (.scalar e') := by
  cases e with
  | select c t f =>
    obtain ⟨rfl, rfl⟩ := guard_some he
    exact ExprRefines.of_scalar_equiv fun env => by simp [evalScalarExpr]
  | _ => contradiction

theorem selectFalse_sound (e e' : ScalarExpr) (he : selectFalse e = some e') :
    ExprRefines (.scalar e) (.scalar e') := by
  cases e with
  | select c t f =>
    obtain ⟨rfl, rfl⟩ := guard_some he
    exact ExprRefines.of_scalar_equiv fun env => by simp [evalScalarExpr]
  | _ => contradiction

theorem selectSame_sound (e e' : ScalarExpr) (he : selectSame e = some e') :
    ExprRefines (.scalar e) (.scalar e') := by
  cases e with
  | select c t f =>
    obtain ⟨rfl, rfl⟩ := guard_some he
    refine ref_of fun env v hsrc => ?_
    simp only [evalScalarExpr] at hsrc
    split at hsrc <;> (try split at hsrc) <;> first | exact hsrc | contradiction
  | _ => contradiction

theorem fmaSplit_sound (e e' : ScalarExpr) (he : fmaSplit e = some e') :
    ExprRefines (.scalar e) (.scalar e') := by
  cases e with
  | fma a b c =>
    cases he
    refine ExprRefines.of_scalar_equiv fun env => ?_
    simp only [evalScalarExpr]
    cases evalScalarExpr env a <;> cases evalScalarExpr env b <;> rfl
  | _ => contradiction

theorem evalUnaryOp_not_not (v w : Val) (h : evalUnaryOp .not v = .ok w) :
    evalUnaryOp .not w = .ok v := by
  unfold evalUnaryOp at h
  cases v <;> simp at h
  all_goals (subst h; simp [evalUnaryOp, UInt256.bitNot])

theorem notNot_sound (e e' : ScalarExpr) (he : notNot e = some e') :
    ExprRefines (.scalar e) (.scalar e') := by
  cases e with
  | unaryOp o a =>
    cases a with
    | unaryOp o' x =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := guard_some he
      refine ref_of fun env v hsrc => ?_
      simp only [evalScalarExpr] at hsrc
      cases hx : evalScalarExpr env x with
      | error _ => rw [hx] at hsrc; contradiction
      | ok u =>
        rw [hx] at hsrc
        simp only at hsrc
        cases hw : evalUnaryOp .not u with
        | error _ => rw [hw] at hsrc; contradiction
        | ok w =>
          rw [hw] at hsrc
          simp only at hsrc
          have := evalUnaryOp_not_not u w hw
          rw [this] at hsrc; cases hsrc; rfl
    | _ => contradiction
  | _ => contradiction

/-! ## Deep (congruence) lifting -/

/-- Bottom-up lifting: if every fired step of `f` refines, so does `deepRewrite f`. -/
theorem deepRewrite_sound (f : ScalarExpr → Option ScalarExpr)
    (hf : ∀ e e', f e = some e' → ExprRefines (.scalar e) (.scalar e')) (e : ScalarExpr) :
    ExprRefines (.scalar e) (.scalar (deepRewrite f e)) := by
  have top : ∀ s, ExprRefines (.scalar s) (.scalar ((f s).getD s)) := fun s => by
    cases h : f s with
    | none => exact ExprRefines.refl _
    | some s' => exact hf s s' h
  induction e with
  | binOp op a b iha ihb =>
    exact ExprRefines.trans (ExprRefines.scalar_binOp_congr iha ihb) (top _)
  | unaryOp op a iha => exact ExprRefines.trans (ExprRefines.scalar_unaryOp_congr iha) (top _)
  | select c t f' ihc iht ihf =>
    exact ExprRefines.trans (ExprRefines.scalar_select_congr ihc iht ihf) (top _)
  | fma a b c iha ihb ihc =>
    exact ExprRefines.trans (ExprRefines.scalar_fma_congr iha ihb ihc) (top _)
  | constU64 _ => exact top _
  | constBool _ => exact top _
  | var _ => exact top _

theorem deep_sound (f : ScalarExpr → Option ScalarExpr)
    (hf : ∀ e e', f e = some e' → ExprRefines (.scalar e) (.scalar e'))
    (e e' : ScalarExpr) (he : deep f e = some e') : ExprRefines (.scalar e) (.scalar e') := by
  unfold deep at he
  simp only at he
  split at he
  · contradiction
  · cases he; exact deepRewrite_sound f hf e

/-! ## Value-level side conditions for catalog instances -/

theorem evalBinOp_mul_zero_absorb (v w : Val) (h : evalBinOp .mul v (.u64 0) = .ok w) :
    w = .u64 0 := by
  unfold evalBinOp at h
  cases v <;> simp at h
  subst h; simp

theorem evalBinOp_and_zero_absorb (v w : Val) (h : evalBinOp .bitAnd v (.u64 0) = .ok w) :
    w = .u64 0 := by
  unfold evalBinOp at h
  cases v <;> simp at h
  subst h; simp

theorem evalBinOp_and_assoc_const (v w u : Val) (c₁ c₂ : UInt64)
    (h₁ : evalBinOp .bitAnd v (.u64 c₁) = .ok w) (h₂ : evalBinOp .bitAnd w (.u64 c₂) = .ok u) :
    evalBinOp .bitAnd v (.u64 (c₁ &&& c₂)) = .ok u := by
  unfold evalBinOp at h₁
  cases v <;> simp at h₁
  subst h₁
  unfold evalBinOp at h₂; simp at h₂; subst h₂
  unfold evalBinOp; simp [UInt64.and_assoc]

/-! Inversion of `evalBinOp op v (.u64 c)` for the three operators whose `u64` right-hand
side is an identity at `0` (`add`, `bitXor`, `bitOr`): either `v` is a `u64`, or `c = 0` and the
value passes through. Each lemma splits one operator's match only. -/

theorem evalBinOp_add_inv (v w : Val) (c : UInt64) (h : evalBinOp .add v (.u64 c) = .ok w) :
    (∃ a, v = .u64 a ∧ w = .u64 (a + c)) ∨ (c = 0 ∧ w = v) := by
  unfold evalBinOp at h
  simp only at h
  split at h
  next hc => cases hc; cases h; exact .inl ⟨_, rfl, rfl⟩
  next hc => cases hc; cases h; exact .inr ⟨rfl, rfl⟩
  next => cases h; exact .inl ⟨_, rfl, rfl⟩
  next hc => cases hc
  next => contradiction

theorem evalBinOp_xor_inv (v w : Val) (c : UInt64) (h : evalBinOp .bitXor v (.u64 c) = .ok w) :
    (∃ a, v = .u64 a ∧ w = .u64 (a ^^^ c)) ∨ (c = 0 ∧ w = v) := by
  unfold evalBinOp at h
  simp only at h
  split at h
  next hc => cases hc; cases h; exact .inl ⟨_, rfl, rfl⟩
  next hc => cases hc; cases h; exact .inr ⟨rfl, rfl⟩
  next => cases h; exact .inl ⟨_, rfl, rfl⟩
  next hc => cases hc
  next => contradiction

theorem evalBinOp_or_inv (v w : Val) (c : UInt64) (h : evalBinOp .bitOr v (.u64 c) = .ok w) :
    (∃ a, v = .u64 a ∧ w = .u64 (a ||| c)) ∨ (c = 0 ∧ w = v) := by
  unfold evalBinOp at h
  simp only at h
  split at h
  next hc => cases hc; cases h; exact .inl ⟨_, rfl, rfl⟩
  next hc => cases hc; cases h; exact .inr ⟨rfl, rfl⟩
  next => cases h; exact .inl ⟨_, rfl, rfl⟩
  next hc => cases hc
  next _ _ hu64 _ =>
    split at h
    · rename_i hb; exact absurd (Val.eq_of_beq hb) (fun he => hu64 c c he rfl)
    · contradiction

theorem evalBinOp_add_u64 (a b : UInt64) : evalBinOp .add (.u64 a) (.u64 b) = .ok (.u64 (a + b)) := by
  unfold evalBinOp; simp
theorem evalBinOp_xor_u64 (a b : UInt64) :
    evalBinOp .bitXor (.u64 a) (.u64 b) = .ok (.u64 (a ^^^ b)) := by
  unfold evalBinOp; simp
theorem evalBinOp_or_u64 (a b : UInt64) :
    evalBinOp .bitOr (.u64 a) (.u64 b) = .ok (.u64 (a ||| b)) := by
  unfold evalBinOp; simp

theorem evalBinOp_add_assoc_const (v w u : Val) (c₁ c₂ : UInt64)
    (h₁ : evalBinOp .add v (.u64 c₁) = .ok w) (h₂ : evalBinOp .add w (.u64 c₂) = .ok u) :
    evalBinOp .add v (.u64 (c₁ + c₂)) = .ok u := by
  rcases evalBinOp_add_inv v w c₁ h₁ with ⟨a, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [evalBinOp_add_u64] at h₂; cases h₂; rw [evalBinOp_add_u64, UInt64.add_assoc]
  · simpa using h₂

theorem evalBinOp_xor_assoc_const (v w u : Val) (c₁ c₂ : UInt64)
    (h₁ : evalBinOp .bitXor v (.u64 c₁) = .ok w) (h₂ : evalBinOp .bitXor w (.u64 c₂) = .ok u) :
    evalBinOp .bitXor v (.u64 (c₁ ^^^ c₂)) = .ok u := by
  rcases evalBinOp_xor_inv v w c₁ h₁ with ⟨a, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [evalBinOp_xor_u64] at h₂; cases h₂; rw [evalBinOp_xor_u64, UInt64.xor_assoc]
  · simpa using h₂

theorem evalBinOp_or_assoc_const (v w u : Val) (c₁ c₂ : UInt64)
    (h₁ : evalBinOp .bitOr v (.u64 c₁) = .ok w) (h₂ : evalBinOp .bitOr w (.u64 c₂) = .ok u) :
    evalBinOp .bitOr v (.u64 (c₁ ||| c₂)) = .ok u := by
  rcases evalBinOp_or_inv v w c₁ h₁ with ⟨a, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [evalBinOp_or_u64] at h₂; cases h₂; rw [evalBinOp_or_u64, UInt64.or_assoc]
  · simpa using h₂

end LeanNative.Proofs.H3.AccelRuleSoundness
