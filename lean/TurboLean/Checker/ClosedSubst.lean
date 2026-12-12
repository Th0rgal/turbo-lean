import TurboLean.ConLeche

/-! Vertical Slice 3 (TL-16): Proved closed-argument substitution over `ConLeche.Expr`. -/

namespace TurboLean.Checker.ClosedSubst
open ConLeche

/-- Returns `true` iff `e` contains no loose de Bruijn index `≥ cutoff`. -/
def closedAt (cutoff : Nat) : ConLeche.Expr → Bool
  | .bvar idx => idx < cutoff
  | .sort _ | .const _ _ => true
  | .app fn arg => closedAt cutoff fn && closedAt cutoff arg
  | .lam dom body | .forallE dom body => closedAt cutoff dom && closedAt (cutoff + 1) body
  | .letE ty val body => closedAt cutoff ty && closedAt cutoff val && closedAt (cutoff + 1) body

/-- Closed-argument substitution avoiding `ConLeche.Expr.lift depth 0 arg` at exact hits. -/
def substClosed (depth : Nat) (arg : ConLeche.Expr) : ConLeche.Expr → ConLeche.Expr
  | .bvar idx => if idx == depth then arg else if idx > depth then .bvar (idx - 1) else .bvar idx
  | .sort u => .sort u
  | .const name lvls => .const name lvls
  | .app fn a => .app (substClosed depth arg fn) (substClosed depth arg a)
  | .lam dom body => .lam (substClosed depth arg dom) (substClosed (depth + 1) arg body)
  | .forallE dom body => .forallE (substClosed depth arg dom) (substClosed (depth + 1) arg body)
  | .letE ty val body =>
    .letE (substClosed depth arg ty) (substClosed depth arg val) (substClosed (depth + 1) arg body)

/-- Dispatches to `substClosed` when `closedAt 0 arg`, else falls back to `ConLeche.Expr.subst`. -/
def substFast (depth : Nat) (arg body : ConLeche.Expr) : ConLeche.Expr :=
  if closedAt 0 arg then substClosed depth arg body else ConLeche.Expr.subst depth arg body

/-- Fast instantiation of de Bruijn variable `0` with `arg`. -/
def inst0Fast (arg body : ConLeche.Expr) : ConLeche.Expr := substFast 0 arg body

private theorem and_true_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem lift_eq_of_closedAt (e : ConLeche.Expr) (cutoff delta : Nat)
    (h : closedAt cutoff e = true) : ConLeche.Expr.lift delta cutoff e = e := by
  induction e generalizing cutoff with
  | bvar idx =>
    dsimp only [Expr.lift]
    split
    · exact False.elim (Nat.not_le_of_gt (of_decide_eq_true h) ‹_›)
    · rfl
  | sort _ | const _ _ => rfl
  | app fn a ih1 ih2 =>
    have ⟨h1, h2⟩ := and_true_elim h
    rw [Expr.lift, ih1 cutoff h1, ih2 cutoff h2]
  | lam dom body ih1 ih2 | forallE dom body ih1 ih2 =>
    have ⟨h1, h2⟩ := and_true_elim h
    rw [Expr.lift, ih1 cutoff h1, ih2 (cutoff + 1) h2]
  | letE ty val body ih1 ih2 ih3 =>
    have ⟨h12, h3⟩ := and_true_elim h
    have ⟨h1, h2⟩ := and_true_elim h12
    rw [Expr.lift, ih1 cutoff h1, ih2 cutoff h2, ih3 (cutoff + 1) h3]

theorem substClosed_eq (depth : Nat) (arg body : ConLeche.Expr)
    (h : closedAt 0 arg = true) :
    substClosed depth arg body = ConLeche.Expr.subst depth arg body := by
  induction body generalizing depth with
  | bvar idx =>
    dsimp only [substClosed, Expr.subst]
    split
    · exact (lift_eq_of_closedAt arg 0 depth h).symm
    · rfl
  | sort _ | const _ _ => rfl
  | app fn a ih1 ih2 => rw [substClosed, Expr.subst, ih1 depth, ih2 depth]
  | lam dom body ih1 ih2 | forallE dom body ih1 ih2 =>
    rw [substClosed, Expr.subst, ih1 depth, ih2 (depth + 1)]
  | letE ty val body ih1 ih2 ih3 =>
    rw [substClosed, Expr.subst, ih1 depth, ih2 depth, ih3 (depth + 1)]

theorem substFast_eq (depth : Nat) (arg body : ConLeche.Expr) :
    substFast depth arg body = ConLeche.Expr.subst depth arg body := by
  unfold substFast
  split
  · exact substClosed_eq depth arg body ‹_›
  · rfl

theorem inst0Fast_eq (arg body : ConLeche.Expr) :
    inst0Fast arg body = ConLeche.Expr.inst0 arg body := substFast_eq 0 arg body

end TurboLean.Checker.ClosedSubst
