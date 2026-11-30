import LeanNative.Runtime.InitCalls

/-!
# H3.2-X `Init` call classification: contract and mutant kill

`InitClassSound cls` is the §3.4 obligation on a classifier: whatever it calls `leanBody` has no
foreign implementation (`@[extern]` or `@[implemented_by]`), so compiling its Lean body is the
behaviour of the compiled program; whatever it calls `tableEntry` is an `@[extern]` whose C
symbol is a table key (R2).

The §3.4 mutant classifies an `@[implemented_by]` constant as `leanBody`. It is killed
here by a proof on the fact of a real `v4.35.0` constant, `Array.foldlM` (`@[implemented_by
Array.foldlMUnsafe]`, checked against the environment by `Tests/H3InitClassTests.lean`), and by
the differential vector in that test file where the Lean body and the `implemented_by` body
disagree.
-/

namespace LeanNative.Proofs.H3.InitCallSoundness

open LeanNative.Runtime

/-- The §3.4 contract of a classifier relative to `inTable`. -/
def InitClassSound (inTable : String → Bool) (cls : InitCallFact → InitClass) : Prop :=
  (∀ f, cls f = .leanBody → f.hasExtern = false ∧ f.implementedBy? = none ∧ f.externSym? = none) ∧
  (∀ f, cls f = .tableEntry → f.hasExtern = true ∧ ∃ s, f.externSym? = some s ∧ inTable s = true)

theorem initClassWith_sound (inTable : String → Bool) : InitClassSound inTable (initClassWith inTable) :=
  ⟨fun f h => by obtain ⟨-, h2, h3, h4, -⟩ := (initClassify_leanBody_iff inTable f).1 h; exact ⟨h3, h2, h4⟩,
   fun f h => by obtain ⟨-, -, h3, h4⟩ := (initClassify_tableEntry_iff inTable f).1 h; exact ⟨h3, h4⟩⟩

/-- Mutant (§3.4): an `@[implemented_by]` constant is classified `leanBody` (its Lean body would be
    compiled in place of the implementation). -/
def initClassifyMutantImplLeanBody (inTable : String → Bool) (f : InitCallFact) : InitReason :=
  match f.implementedBy? with
  | some _ => if f.inEnv then .leanBody else initClassify inTable f
  | none => initClassify inTable f

/-- `Array.foldlM` as `readInitCallFact` reads it at `v4.35.0` (pinned against the environment by
    the `#eval expectFact` pin for `Array.foldlM` and the `arrayFoldlMFact` drift check in
    `LeanNative/Tests/H3InitClassTests.lean`). -/
def arrayFoldlMFact : InitCallFact :=
  { inEnv := true, hasExtern := false, externSym? := none,
    implementedBy? := some ``Array.foldlMUnsafe, hasLCNF := false }

theorem arrayFoldlMFact_class : initClassOfFact arrayFoldlMFact = .unsupported := rfl

theorem mutantImplLeanBody_killed (inTable : String → Bool) :
    ¬ InitClassSound inTable (fun f => (initClassifyMutantImplLeanBody inTable f).cls) := fun h => by
  have := (h.1 arrayFoldlMFact rfl).2.1
  simp [arrayFoldlMFact] at this

end LeanNative.Proofs.H3.InitCallSoundness
