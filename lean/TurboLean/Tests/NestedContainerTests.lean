import Lean
import TurboLean.ZygoteWorker
import TurboLean.Tests.KernelGateFixtures

/-!
# Kernel-gate regression tests: nested inductives through plain containers

`nestedInductiveAllowed` admits nesting through `List`/`Array`/`Option`/`Prod` and through a
`plainNestedContainer` (lean-native's `LNIR0.Alt (Code : Type)` shape). The checks below are on
containers only, so this module defines no inductive the gate rejects.

#812: an imported wrapper (`KernelGateFixtures.CSet`/`CMap`, the `Cedar.Data.Set`/`Map` shapes)
is admitted, so `Value` (the `Cedar.Spec.Value` shape) is too. A home non-lifting polymorphic sum
(`Qualified`, the `Option` shape) is admitted, so `CedarType` is too; `Poly`/`ULift` (one
constructor) and lifting, `Sort u`, phantom-universe, binder and recursive sums are not. Imported containers with a
function-domain, bare-parameter, recursive or `Sort u` parameter are not (an imported `unsafe`
container is checked in `scripts/test_kernel_gate_audit.py`, since this workspace has no unsafe code).
-/

namespace TurboLean.Tests.NestedContainerTests

open Lean TurboLean.ZygoteWorker TurboLean.Tests.KernelGateFixtures

/-- Plain: fields closed, a parameter, or an allowlisted container of them. -/
inductive Alt (C : Type) where
  | ctorAlt (tag : Nat) (binds : List (Nat × Nat)) (body : C)
  | litAlt (body : C) (extra : Option C)

/-- Plain through another plain container. -/
inductive Outer (C : Type) where
  | mk (a : Alt C) (n : Nat)

/-- Nested through `List (Alt Code)` (the `LNIR0.Code` shape): admitted. -/
inductive Code where
  | ret
  | cases (alts : List (Alt Code)) (default? : Option Code)

/-- Recursive: not plain. -/
inductive Tree (C : Type) where
  | leaf (c : C)
  | node (l r : Tree C)

/-- A wrapper around a recursive container: not plain (no smuggling through a wrapper). -/
inductive Box (C : Type) where
  | mk (t : Tree C)

/-- Indexed: not plain. -/
inductive Vec (C : Type) : Nat → Type where
  | nil : Vec C 0
  | cons {n : Nat} (c : C) (v : Vec C n) : Vec C (n + 1)

/-- A parameter in a function domain: not plain. -/
inductive Neg (C : Type) where
  | mk (f : C → Nat)

/-- A parameter under a function codomain: not plain. -/
inductive Fn (C : Type) where
  | mk (f : Nat → C)

/-- Universe-polymorphic: not plain. -/
inductive Poly.{u} (C : Type u) where
  | mk (c : C)

/-- A dependent field: not plain. -/
inductive Dep (C : Type) where
  | mk (n : Nat) (v : Vec C n)

/-- `Cedar.Validation.Qualified`: a non-lifting polymorphic sum (the `Option` shape): plain. -/
inductive Qualified.{u} (α : Type u) where
  | optional (a : α)
  | required (a : α)

/-- Universe-lifting sum (`ULift`'s result universe): not plain. -/
inductive LiftSum.{u, v} (α : Type u) : Type (max u v) where
  | some (a : α)
  | none

/-- Lifting with every universe bound by a parameter: not plain. -/
inductive LiftSucc.{u} (α : Type u) : Type (u + 1) where
  | some (a : α)
  | none

/-- A phantom universe bound by no parameter: not plain. -/
inductive PhantomSum.{u, v} (α : Type u) : Type u where
  | some (a : α) (h : PUnit.{v} = PUnit.{v})
  | none

/-- A `Sort u` parameter (may be `Prop`): not plain. -/
inductive SortSum.{u} (α : Sort u) where
  | some (a : α)
  | none

/-- A parameter in a function domain of a polymorphic sum: not plain. -/
inductive NegSum.{u} (α : Type u) where
  | some (f : α → Nat)
  | none

/-- A recursive polymorphic sum: not plain. -/
inductive RecSum.{u} (α : Type u) where
  | leaf (a : α)
  | node (l r : RecSum α)

/-- `Cedar.Validation.CedarType`: nested through `CMap String (Qualified CedarType)`. -/
inductive CedarType where
  | bool
  | set (ty : CedarType)
  | record (rty : CMap String (Qualified CedarType))

/-- `Cedar.Spec.Value`: nested through imported wrappers, one of them over another. -/
inductive Value where
  | prim (n : Nat)
  | set (s : CSet Value)
  | record (m : CMap String Value)
  | bag (b : Bag Value)

def checkNestedContainers : CoreM Unit := do
  let env ← getEnv
  for n in [``Alt, ``Outer, ``Qualified] do
    unless plainNestedContainer env none n do throwError s!"{n} must be a plain container"
  for n in [``Tree, ``Box, ``Vec, ``Neg, ``Fn, ``Poly, ``Dep, ``Code, ``Sigma, ``Subtype, ``ULift,
      ``LiftSum, ``LiftSucc, ``PhantomSum, ``SortSum, ``NegSum, ``RecSum] do
    if plainNestedContainer env none n then throwError s!"{n} must not be a plain container"
  -- A container from another module is never plain, however simple (`Option`'s home is core).
  if plainNestedContainer env none ``Option then throwError "an imported container must not be plain"
  let some (.inductInfo v) := env.find? ``Code | throwError "Code missing"
  unless v.isNested && nestedInductiveAllowed env v do
    throwError "Code (nested through List (Alt Code)) must be admitted"
  for n in [``CSet, ``CMap, ``Bag] do
    unless plainNestedContainer env none n do throwError s!"imported wrapper {n} must be a plain container"
  for n in [``Pred, ``Box, ``RTree, ``SortSet, ``ULift, ``Thunk, ``Task] do
    if plainNestedContainer env none n then throwError s!"imported {n} must not be a plain container"
  let some (.inductInfo v) := env.find? ``Value | throwError "Value missing"
  unless v.isNested && nestedInductiveAllowed env v do
    throwError "Value (nested through imported CSet/CMap/Bag) must be admitted"
  let some (.inductInfo v) := env.find? ``CedarType | throwError "CedarType missing"
  unless v.isNested && nestedInductiveAllowed env v do
    throwError "CedarType (nested through CMap String (Qualified CedarType)) must be admitted"
  let viaLift := mkApp (.const ``LiftSum [.zero, .zero]) (.const ``Value [])
  if nestedOccurrencesAllowed env none [``Value] viaLift then
    throwError "a nested occurrence through a lifting sum must be rejected"
  let viaPred := mkApp (.const ``Pred [.zero]) (.const ``Value [])
  if nestedOccurrencesAllowed env none [``Value] viaPred then
    throwError "a nested occurrence through `Pred` (function domain) must be rejected"
  IO.println "[NestedContainerTests] plain containers admitted; non-lifting polymorphic sums admitted; recursive/indexed/wrapped/binder/lifting/one-constructor polymorphic rejected"

#eval checkNestedContainers

end TurboLean.Tests.NestedContainerTests
