/-
  TurboLean.Contracts.MaterializePlan: Frozen Lean 4 contract for CAS materialization plans.
-/
import TurboLean.PolicyGates

namespace TurboLean.Contracts

inductive MaterializeMode where
  | hardlink | copy | skipExistingVerified
  deriving DecidableEq, Repr, BEq

structure ArtifactReq where
  dest : String
  expectedDigest : String
  required : Bool
  deriving DecidableEq, Repr, BEq

structure MaterializeOp where
  dest : String
  sourceDigest : String
  mode : MaterializeMode
  deriving DecidableEq, Repr, BEq

abbrev MaterializePlan := List MaterializeOp

/-- Safe relative path: non-empty, no leading `/`, no `\` or NUL, no empty/`.`/`..` segments. -/
def isSafeRelPath (p : String) : Bool :=
  !p.isEmpty && !p.startsWith "/" &&
  !(p.toList.any fun c => c == '\\' || c == '\x00') &&
  (p.splitOn "/").all fun seg => !seg.isEmpty && seg != "." && seg != ".."

def noDupDests : List String → Bool
  | [] => true
  | d :: ds => !(ds.any (· == d)) && noDupDests ds

def reqCovered (plan : MaterializePlan) (req : ArtifactReq) : Bool :=
  !req.required || plan.any fun op => op.dest == req.dest && op.sourceDigest == req.expectedDigest

def opDeclared (reqs : List ArtifactReq) (op : MaterializeOp) : Bool :=
  reqs.any fun req => req.dest == op.dest && req.expectedDigest == op.sourceDigest

/-- Fail-closed validator: safe paths, unique dests, required coverage, declared digests only. -/
def validateMaterializePlan (reqs : List ArtifactReq) (plan : MaterializePlan) : Bool :=
  PolicyGates.validateMaterializePlanC (plan.all (fun op => isSafeRelPath op.dest))
    (noDupDests (plan.map MaterializeOp.dest)) (reqs.all (reqCovered plan)) (plan.all (opDeclared reqs))

theorem noDupDests_sound : ∀ ds : List String, noDupDests ds = true → ds.Nodup
  | [], _ => .nil
  | d :: ds, h => by
      simp only [noDupDests, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
      exact List.pairwise_cons.mpr
        ⟨fun x hx heq => h.1 x hx (beq_iff_eq.mpr heq.symm), noDupDests_sound ds h.2⟩

theorem validateMaterializePlan_sound (reqs : List ArtifactReq) (plan : MaterializePlan)
    (h : validateMaterializePlan reqs plan = true) :
    (∀ op ∈ plan, isSafeRelPath op.dest = true) ∧
    (plan.map MaterializeOp.dest).Nodup ∧
    (∀ req ∈ reqs, req.required = true →
      ∃ op ∈ plan, op.dest = req.dest ∧ op.sourceDigest = req.expectedDigest) ∧
    (∀ op ∈ plan,
      ∃ req ∈ reqs, req.dest = op.dest ∧ req.expectedDigest = op.sourceDigest) := by
  simp only [validateMaterializePlan, PolicyGates.validateMaterializePlanC, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hSafe, hNoDup⟩, hCov⟩, hDecl⟩
  refine ⟨?_, noDupDests_sound _ hNoDup, ?_, ?_⟩
  · simpa [List.all_eq_true] using hSafe
  · intro req hReq hNeed
    have hc := (List.all_eq_true.mp hCov) req hReq
    simp [reqCovered, hNeed, List.any_eq_true] at hc; exact hc
  · intro op hOp
    simpa [opDeclared, List.any_eq_true] using (List.all_eq_true.mp hDecl) op hOp

private def sampleReqs : List ArtifactReq :=
  [ ⟨".lake/build/lib/lean/Foo.olean", "dig_foo_olean", true⟩
  , ⟨".lake/build/lib/lean/Foo.ilean", "dig_foo_ilean", true⟩
  , ⟨".lake/build/ir/Foo.c", "dig_foo_c", false⟩ ]

-- Positive reachable trace
#guard validateMaterializePlan sampleReqs
  [ ⟨".lake/build/lib/lean/Foo.olean", "dig_foo_olean", .skipExistingVerified⟩
  , ⟨".lake/build/lib/lean/Foo.ilean", "dig_foo_ilean", .hardlink⟩ ] == true
-- Mutant kill 1: wrong digest
#guard validateMaterializePlan sampleReqs
  [ ⟨".lake/build/lib/lean/Foo.olean", "WRONG_DIGEST", .copy⟩
  , ⟨".lake/build/lib/lean/Foo.ilean", "dig_foo_ilean", .copy⟩ ] == false
-- Mutant kill 2: path traversal `../evil.olean`
#guard validateMaterializePlan [⟨"../evil.olean", "dig_evil", true⟩]
  [⟨"../evil.olean", "dig_evil", .copy⟩] == false
-- Mutant kill 3: missing required artifact
#guard validateMaterializePlan sampleReqs
  [⟨".lake/build/lib/lean/Foo.olean", "dig_foo_olean", .hardlink⟩] == false
-- Mutant kill 4: duplicate destination
#guard validateMaterializePlan sampleReqs
  [ ⟨".lake/build/lib/lean/Foo.olean", "dig_foo_olean", .hardlink⟩
  , ⟨".lake/build/lib/lean/Foo.olean", "dig_foo_olean", .copy⟩
  , ⟨".lake/build/lib/lean/Foo.ilean", "dig_foo_ilean", .hardlink⟩ ] == false

#print axioms validateMaterializePlan_sound

end TurboLean.Contracts
