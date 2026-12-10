import Lean
import TurboLean.ZygoteWorker

/-!
# Kernel-gate regression tests: nested inductives through project containers

`nestedInductiveAllowed` admits nesting through `List`/`Array`/`Option`/`Prod` and through a
`plainNestedContainer`: a safe, non-indexed, single, non-recursive, non-nested project
inductive (lean-native's `LNIR0.Alt (Code : Type)` shape). Everything else stays rejected.
-/

namespace TurboLean.Tests.NestedContainerTests

open Lean TurboLean.ZygoteWorker

inductive Alt (C : Type) where
  | ctorAlt (tag : Nat) (body : C)
  | litAlt (body : C)

/-- Nested through a plain container inside `List` (the `LNIR0.Code` shape): admitted. -/
inductive Code where
  | ret
  | cases (alts : List (Alt Code)) (default? : Option Code)

/-- A recursive container is not plain. -/
inductive Tree (C : Type) where
  | leaf (c : C)
  | node (l r : Tree C)

/-- Nested through a recursive container: rejected. -/
inductive ViaTree where
  | mk (t : Tree ViaTree)

/-- An indexed container is not plain. -/
inductive Vec (C : Type) : Nat → Type where
  | nil : Vec C 0
  | cons {n : Nat} (c : C) (v : Vec C n) : Vec C (n + 1)

/-- A container that is itself nested is not plain. -/
inductive Wrap (C : Type) where
  | mk (c : C)

def checkNestedContainers : CoreM Unit := do
  let env ← getEnv
  let allowed (n : Name) : Bool := match env.find? n with
    | some (.inductInfo v) => v.isNested && nestedInductiveAllowed env v
    | _ => false
  let nested (n : Name) : Bool := match env.find? n with
    | some (.inductInfo v) => v.isNested
    | _ => false
  unless plainNestedContainer env ``Alt do throwError "Alt must be a plain container"
  unless plainNestedContainer env ``Wrap do throwError "Wrap must be a plain container"
  if plainNestedContainer env ``Tree then throwError "recursive Tree must not be plain"
  if plainNestedContainer env ``Vec then throwError "indexed Vec must not be plain"
  if plainNestedContainer env ``Code then throwError "nested Code must not be plain"
  unless allowed ``Code do throwError "Code (nested through List (Alt Code)) must be admitted"
  unless nested ``ViaTree && !allowed ``ViaTree do throwError "ViaTree must be rejected"
  IO.println "[NestedContainerTests] plain containers admitted; recursive/indexed/nested rejected"

#eval checkNestedContainers

end TurboLean.Tests.NestedContainerTests
