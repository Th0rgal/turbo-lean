import TurboLean.Checker.ClosedSubst

/-! Vertical Slice 3 (TL-17): 9 explicit mutant kills + competing candidate demonstration. -/

namespace TurboLean.Checker.ClosedSubstTests
open ConLeche TurboLean.Checker.ClosedSubst

private abbrev s0 : Expr := .sort .zero
private abbrev cA : Expr := .const "A" []
private abbrev letW : Expr := .letE (.bvar 0) (.bvar 0) (.app (.bvar 0) (.bvar 1))

private def okBvar (d : Nat) (a : Expr) (i : Nat) : Expr :=
  if i == d then a else if i > d then .bvar (i - 1) else .bvar i

private structure MCfg where
  bv : Nat → Expr → Nat → Expr := okBvar
  (lamI letBI appA : Bool := true)
  (domI letVI : Bool := false)

private def substCore (m : MCfg) (d : Nat) (a : Expr) : Expr → Expr
  | .bvar i => m.bv d a i
  | .app f x => .app (substCore m d a f) (if m.appA then substCore m d a x else x)
  | .lam dom b => .lam (substCore m d a dom) (substCore m (if m.lamI then d + 1 else d) a b)
  | .forallE dom b =>
    .forallE (substCore m (if m.domI then d + 1 else d) a dom) (substCore m (d + 1) a b)
  | .letE t v b =>
    .letE (substCore m d a t) (substCore m (if m.letVI then d + 1 else d) a v)
          (substCore m (if m.letBI then d + 1 else d) a b)
  | e => e

private def closedCore (cmp : Nat → Nat → Bool) (lamI : Bool) (c : Nat) : Expr → Bool
  | .bvar i => cmp i c
  | .app f x => closedCore cmp lamI c f && closedCore cmp lamI c x
  | .lam d b => closedCore cmp lamI c d && closedCore cmp lamI (if lamI then c + 1 else c) b
  | .forallE d b => closedCore cmp lamI c d && closedCore cmp lamI (c + 1) b
  | .letE t v b => closedCore cmp lamI c t && closedCore cmp lamI c v && closedCore cmp lamI (c + 1) b
  | _ => true

-- Explicit defective mutants (1–9)
def mutant1OpenAsClosed (arg body : Expr) : Expr := substClosed 0 arg body
def mutant2NoLamInc := substCore { lamI := false }
def mutant3ReplaceShadowed := substCore { bv := fun d a i => if i <= d then a else .bvar (i - 1) }
def mutant4NoDecrement := substCore { bv := fun d a i => if i == d then a else .bvar i }
def mutant5ForallDomInc := substCore { domI := true }
def mutant6BadLetScope := substCore { letVI := true, letBI := false }
def mutant7SkipAppArg := substCore { appA := false }
def mutant8ClosedBinderNoInc := closedCore (· < ·) false
def mutant9EscapingBinderLe := closedCore (· <= ·) true

-- Positive checks and 9/9 explicit mutant kills (each mutant disagrees with its witness)
#guard inst0Fast (.bvar 0) (.lam s0 (.bvar 1)) == .lam s0 (.bvar 1)
#guard mutant1OpenAsClosed (.bvar 0) (.lam s0 (.bvar 1)) != Expr.inst0 (.bvar 0) (.lam s0 (.bvar 1))
#guard inst0Fast cA (.lam s0 (.bvar 1)) == .lam s0 cA
#guard mutant2NoLamInc 0 cA (.lam s0 (.bvar 1)) != Expr.inst0 cA (.lam s0 (.bvar 1))
#guard inst0Fast cA (.lam s0 (.bvar 0)) == .lam s0 (.bvar 0)
#guard mutant3ReplaceShadowed 0 cA (.lam s0 (.bvar 0)) != Expr.inst0 cA (.lam s0 (.bvar 0))
#guard inst0Fast cA (.bvar 2) == .bvar 1
#guard mutant4NoDecrement 0 cA (.bvar 2) != Expr.inst0 cA (.bvar 2)
#guard inst0Fast cA (.forallE (.bvar 0) (.bvar 0)) == .forallE cA (.bvar 0)
#guard mutant5ForallDomInc 0 cA (.forallE (.bvar 0) (.bvar 0)) != Expr.inst0 cA (.forallE (.bvar 0) (.bvar 0))
#guard inst0Fast cA letW == .letE cA cA (.app (.bvar 0) cA)
#guard mutant6BadLetScope 0 cA letW != Expr.inst0 cA letW
#guard inst0Fast cA (.app s0 (.bvar 0)) == .app s0 cA
#guard mutant7SkipAppArg 0 cA (.app s0 (.bvar 0)) != Expr.inst0 cA (.app s0 (.bvar 0))
#guard closedAt 0 (.lam s0 (.bvar 0)) == true
#guard mutant8ClosedBinderNoInc 0 (.lam s0 (.bvar 0)) != closedAt 0 (.lam s0 (.bvar 0))
#guard closedAt 0 (.lam s0 (.bvar 1)) == false
#guard mutant9EscapingBinderLe 0 (.lam s0 (.bvar 1)) != closedAt 0 (.lam s0 (.bvar 1))

-- Competing candidates: 2 valid proved (`inst0Fast`, `inst0ClosedFirst`) vs 1 rejected (`inst0BadCapture`)
def inst0ClosedFirst (arg body : Expr) : Expr := if closedAt 0 body then body else inst0Fast arg body
def inst0BadCapture (arg body : Expr) : Expr := substClosed 0 arg body

private theorem and_true_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem subst_eq_self_of_closedAt (depth : Nat) (arg body : Expr)
    (h : closedAt depth body = true) : ConLeche.Expr.subst depth arg body = body := by
  induction body generalizing depth with
  | bvar idx =>
    have hlt : idx < depth := of_decide_eq_true h
    dsimp only [Expr.subst]
    split
    · exact False.elim (Nat.ne_of_lt hlt (Nat.eq_of_beq_eq_true ‹_›))
    · split
      · exact False.elim (Nat.not_lt_of_gt hlt ‹_›)
      · rfl
  | sort _ | const _ _ => rfl
  | app fn a ih1 ih2 =>
    have ⟨h1, h2⟩ := and_true_elim h
    rw [Expr.subst, ih1 depth h1, ih2 depth h2]
  | lam dom b ih1 ih2 | forallE dom b ih1 ih2 =>
    have ⟨h1, h2⟩ := and_true_elim h
    rw [Expr.subst, ih1 depth h1, ih2 (depth + 1) h2]
  | letE t v b ih1 ih2 ih3 =>
    have ⟨h12, h3⟩ := and_true_elim h
    have ⟨h1, h2⟩ := and_true_elim h12
    rw [Expr.subst, ih1 depth h1, ih2 depth h2, ih3 (depth + 1) h3]

theorem inst0ClosedFirst_eq (arg body : Expr) :
    inst0ClosedFirst arg body = ConLeche.Expr.inst0 arg body := by
  unfold inst0ClosedFirst
  split
  · exact (subst_eq_self_of_closedAt 0 arg body ‹_›).symm
  · exact inst0Fast_eq arg body

private def candidateWitnesses : List (Expr × Expr) :=
  [(cA, .lam s0 (.bvar 0)), (cA, .lam s0 (.bvar 1)), (.bvar 0, .lam s0 (.bvar 1)), (cA, letW)]
#guard candidateWitnesses.all (fun (a, b) => inst0Fast a b == Expr.inst0 a b)
#guard candidateWitnesses.all (fun (a, b) => inst0ClosedFirst a b == Expr.inst0 a b)
#guard !(candidateWitnesses.all (fun (a, b) => inst0BadCapture a b == Expr.inst0 a b))
end TurboLean.Checker.ClosedSubstTests
