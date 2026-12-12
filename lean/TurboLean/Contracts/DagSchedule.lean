import TurboLean.PolicyGates

namespace TurboLean.Contracts

structure DagNode where
  id : Nat
  deps : List Nat
  weight : Nat

abbrev DagGraph := List DagNode
abbrev SchedulePlan := List Nat

def strictlyBefore (depPos nodePos : Nat) : Bool :=
  if depPos < UInt64.size ∧ nodePos < UInt64.size then
    PolicyGates.verifyDagScheduleStep 0 0 0 depPos.toUInt64 nodePos.toUInt64
  else decide (depPos < nodePos)

theorem strictlyBefore_iff (depPos nodePos : Nat) :
    strictlyBefore depPos nodePos = true ↔ depPos < nodePos := by
  unfold strictlyBefore
  split <;> simp_all [PolicyGates.verifyDagScheduleStep, UInt64.lt_iff_toNat_lt, UInt64.size] <;> omega

def validateSchedulePlan (g : DagGraph) (plan : SchedulePlan) : Bool :=
  let ids := g.map DagNode.id
  decide plan.Nodup && ids.all plan.contains && plan.all ids.contains &&
    g.all fun node => node.deps.all fun dep =>
      decide (dep ∈ ids → strictlyBefore (plan.idxOf dep) (plan.idxOf node.id) = true)

theorem validateSchedulePlan_sound (g : DagGraph) (plan : SchedulePlan)
    (accepted : validateSchedulePlan g plan = true) :
    plan.Nodup ∧ (∀ id, id ∈ g.map DagNode.id → id ∈ plan) ∧
    (∀ id, id ∈ plan → id ∈ g.map DagNode.id) ∧
    ∀ node ∈ g, ∀ dep ∈ node.deps, dep ∈ g.map DagNode.id →
      plan.idxOf dep < plan.idxOf node.id := by
  simpa [validateSchedulePlan, List.all_eq_true, strictlyBefore_iff, and_assoc] using accepted

private def exampleGraph : DagGraph := [⟨1, [0], 1⟩, ⟨2, [1], 2⟩]
#guard validateSchedulePlan exampleGraph [1, 2]
#guard !validateSchedulePlan exampleGraph [2, 1]
#guard !validateSchedulePlan exampleGraph [1]
#guard !validateSchedulePlan exampleGraph [1, 2, 2]
#print axioms validateSchedulePlan_sound

end TurboLean.Contracts
