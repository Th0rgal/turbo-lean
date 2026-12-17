import Lean

/-!
# Imported fixtures for `NestedContainerTests` (#812)

Pure, safe containers in their own module, so that the tests see them as imported, the way the
gate sees `Cedar.Data.Set` from `Cedar.Spec.Value`. This module holds no `unsafe`,
`implemented_by`, `extern` or axiom-using declaration: the workspace audit compiles it. The
negative controls that need those (#834's Aesop shapes, an `unsafe` container) are temporary
modules in `scripts/test_kernel_gate_audit.py`.
-/

namespace TurboLean.Tests.KernelGateFixtures

universe u v

/-- `Cedar.Data.Set` (cedar-spec `b182068f`). -/
inductive CSet (α : Type u) where
  | mk (l : List α)

/-- `Cedar.Data.Map`. -/
inductive CMap (α : Type u) (β : Type v) where
  | mk : List (α × β) → CMap α β

/-- A wrapper over a wrapper. -/
structure Bag (α : Type u) where
  sets : CSet α
  counts : List (α × Nat)

/-- A parameter in a function domain: not a wrapper. -/
inductive Pred (α : Type u) where
  | mk (f : α → Bool)

/-- A bare parameter field (`scripts/test_kernel_gate_audit.py`'s imported `MyBox`): not a wrapper. -/
structure Box (α : Type) where
  v : α

/-- Recursive: not a container. -/
inductive RTree (α : Type u) where
  | leaf (a : α)
  | node (l : List (RTree α))

/-- A `Sort u` parameter (possibly `Prop`): not a container. -/
inductive SortSet (α : Sort u) where
  | mk (l : List (PLift α))

end TurboLean.Tests.KernelGateFixtures
