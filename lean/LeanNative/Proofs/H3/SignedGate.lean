import LeanNative.IR.BridgeHelpers.TypesAndSigs

/-!
# H3.2-INT-LOCAL (Slice 19): the local signed-scalar gate

`declUsesSignedScalarLocally` (`IR/BridgeHelpers/TypesAndSigs.lean`) replaces the transitive scan
with the pure scanner `codeSignedLocal c calleeSigned`, which reads the declaration's own code and a
predicate on its direct callees' names. This file proves:

- **Position completeness.** A signed scalar type in any position of the declaration's own code
  makes the scan reject it: a `let` type, value argument or direct callee signature
  (`codeSignedLocal_let`, `codeSignedLocal_let_type`, `codeSignedLocal_let_callee`), a `cases`
  result type or alternative (`codeSignedLocal_cases`, `codeSignedLocal_alt`), and a join point or
  local function parameter, type or body (`codeSignedLocal_jp`, `codeSignedLocal_fun`), plus
  `unreach` (`codeSignedLocal_unreach`) and continuations (`codeSignedLocal_cont`).
- **Monotonicity / body independence.** The result depends on callees only through the predicate
  (`codeSignedLocal_mono`): a larger callee set can only reject more, and no callee body is read.
  `codeSignedLocal_callee_congr` states that predicates agreeing on the direct callees
  (`codeCalleesLocal`) give the same answer.

The gate is a pre-filter: soundness of lowering does not depend on it (the bridge theorems hold for
every admitted declaration), so these lemmas state what it rejects, not what lowering proves.
-/

namespace LeanNative.Proofs.H3.SignedGate

open Lean Lean.Compiler.LCNF LeanNative.IR

variable {pu : Purity}

/-- A `let` whose declaration is signed (type, value or callee signature) is rejected. -/
theorem codeSignedLocal_let (d : LetDecl pu) (k : Code pu) (p : Name → Bool)
    (h : letDeclSignedLocal d p = true) : codeSignedLocal (.let d k) p = true := by
  rw [codeSignedLocal]
  simp [h]

/-- A `let` binder of signed type (e.g. `Int32`) is rejected. -/
theorem codeSignedLocal_let_type (d : LetDecl pu) (k : Code pu) (p : Name → Bool)
    (h : exprUsesSignedScalarType d.type = true) : codeSignedLocal (.let d k) p = true :=
  codeSignedLocal_let d k p (by simp [letDeclSignedLocal, h])

/-- A `let` calling a direct callee whose signature is signed is rejected. -/
theorem codeSignedLocal_let_callee (d : LetDecl pu) (k : Code pu) (p : Name → Bool) (n : Name)
    (hn : letValueCallee? d.value = some n) (hp : p n = true) : codeSignedLocal (.let d k) p = true :=
  codeSignedLocal_let d k p (by simp [letDeclSignedLocal, hn, hp])

/-- A signed `let` continuation keeps the whole `let` rejected. -/
theorem codeSignedLocal_cont (d : LetDecl pu) (k : Code pu) (p : Name → Bool)
    (h : codeSignedLocal k p = true) : codeSignedLocal (.let d k) p = true := by
  rw [codeSignedLocal]
  simp [h]

/-- A `cases` on a signed type, or with a signed result type, is rejected. -/
theorem codeSignedLocal_cases (tn : Name) (rty : Expr) (x : FVarId) (alts : Array (Alt pu))
    (p : Name → Bool)
    (h : isSignedScalarTypeExpr (.const tn []) = true ∨ exprUsesSignedScalarType rty = true) :
    codeSignedLocal (.cases (.mk tn rty x alts)) p = true := by
  rw [codeSignedLocal]
  rcases h with h | h <;> simp [h]

/-- A `cases` alternative with signed parameters or a signed body is rejected. -/
theorem codeSignedLocal_alt (tn : Name) (rty : Expr) (x : FVarId) (alts : Array (Alt pu))
    (p : Name → Bool) (a : Alt pu) (ha : a ∈ alts)
    (h : altParamsSignedLocal a = true ∨ codeSignedLocal a.getCode p = true) :
    codeSignedLocal (.cases (.mk tn rty x alts)) p = true := by
  rw [codeSignedLocal]
  simp only [Bool.or_eq_true, Array.any_eq_true']
  exact .inr ⟨⟨a, ha⟩, by simp, by simpa using h⟩

/-- A join point with a signed parameter, result type or body is rejected. -/
theorem codeSignedLocal_jp (f : FVarId) (b : Name) (ps : Array (Param pu)) (ty : Expr) (v k : Code pu)
    (p : Name → Bool)
    (h : paramsSignedLocal ps = true ∨ exprUsesSignedScalarType ty = true ∨ codeSignedLocal v p = true) :
    codeSignedLocal (.jp (.mk f b ps ty v) k) p = true := by
  rw [codeSignedLocal]
  rcases h with h | h | h <;> simp [h]

/-- A local function (pure phase) with a signed parameter, result type or body is rejected. -/
theorem codeSignedLocal_fun (f : FVarId) (b : Name) (ps : Array (Param .pure)) (ty : Expr)
    (v k : Code .pure) (p : Name → Bool)
    (h : paramsSignedLocal ps = true ∨ exprUsesSignedScalarType ty = true ∨ codeSignedLocal v p = true) :
    codeSignedLocal (.fun (.mk f b ps ty v) k) p = true := by
  rw [codeSignedLocal]
  rcases h with h | h | h <;> simp [h]

/-- An `unreach` at a signed type is rejected. -/
theorem codeSignedLocal_unreach (ty : Expr) (p : Name → Bool)
    (h : exprUsesSignedScalarType ty = true) : codeSignedLocal (.unreach (pu := pu) ty) p = true := by
  rw [codeSignedLocal]
  exact h

theorem letDeclSignedLocal_mono (d : LetDecl pu) (p q : Name → Bool)
    (hpq : ∀ n, p n = true → q n = true) (h : letDeclSignedLocal d p = true) :
    letDeclSignedLocal d q = true := by
  unfold letDeclSignedLocal at h ⊢
  simp only [Bool.or_eq_true, Option.any_eq_true] at h ⊢
  rcases h with (h | h) | ⟨n, hn, hp⟩
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr ⟨n, hn, hpq n hp⟩

/-- Monotonicity in the callee-signature predicate: the scan reads callees only through `p`, so a
    predicate that rejects more callees rejects at least the same code (no callee body is read). -/
theorem codeSignedLocal_mono (c : Code pu) (p q : Name → Bool)
    (hpq : ∀ n, p n = true → q n = true) (h : codeSignedLocal c p = true) :
    codeSignedLocal c q = true := by
  fun_induction codeSignedLocal c p <;> rw [codeSignedLocal.eq_def] <;>
    simp only [Bool.or_eq_true, Array.any_eq_true'] at h ⊢
  case case1 d k ih =>
    rcases h with h | h
    · exact .inl (letDeclSignedLocal_mono d p q hpq h)
    · exact .inr (ih h)
  case case2 ih2 ih1 | case3 ih2 ih1 =>
    rcases h with ((h | h) | h) | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr (ih2 h))
    · exact .inr (ih1 h)
  case case5 alts ih =>
    rcases h with h | ⟨⟨a, ha⟩, hm, h⟩
    · exact .inl h
    · refine .inr ⟨⟨a, ha⟩, hm, ?_⟩
      rcases h with h | h
      · exact .inl h
      · exact .inr (ih a ha h)
  case case8 ih | case9 ih =>
    rcases h with h | h
    · exact .inl h
    · exact .inr (ih h)
  case case10 ih | case11 ih | case12 ih | case13 ih | case14 ih => exact ih h
  all_goals exact h

theorem letDeclSignedLocal_congr (d : LetDecl pu) (p q : Name → Bool)
    (hpq : ∀ n, letValueCallee? d.value = some n → p n = q n) :
    letDeclSignedLocal d p = letDeclSignedLocal d q := by
  unfold letDeclSignedLocal
  cases hc : letValueCallee? d.value with
  | none => simp
  | some n => simp [hpq n hc]

/-- Body independence: predicates that agree on the direct callees of `c` give the same verdict. -/
theorem codeSignedLocal_callee_congr (c : Code pu) (p q : Name → Bool)
    (hpq : ∀ n ∈ codeCalleesLocal c, p n = q n) : codeSignedLocal c p = codeSignedLocal c q := by
  fun_induction codeSignedLocal c p <;> rw [codeCalleesLocal.eq_def] at hpq <;>
    simp only [List.mem_append] at hpq <;> conv => rhs; rw [codeSignedLocal.eq_def]
  case case1 d k ih =>
    rw [letDeclSignedLocal_congr d p q (fun n hn => hpq n (.inl (by simp [hn]))),
      ih (fun n hn => hpq n (.inr hn))]
  case case2 ih2 ih1 | case3 ih2 ih1 =>
    rw [ih2 (fun n hn => hpq n (.inl hn)), ih1 (fun n hn => hpq n (.inr hn))]
  case case5 alts ih =>
    simp only [List.mem_flatMap] at hpq
    congr 1
    congr 1
    funext ⟨a, ha⟩
    show (altParamsSignedLocal a || codeSignedLocal a.getCode p) =
      (altParamsSignedLocal a || codeSignedLocal a.getCode q)
    rw [ih a ha (fun n hn => hpq n ⟨⟨a, ha⟩, by simpa using ha, hn⟩)]
  case case8 ih | case9 ih | case10 ih | case11 ih | case12 ih | case13 ih | case14 ih =>
    rw [ih hpq]
  all_goals rfl

end LeanNative.Proofs.H3.SignedGate
