import Lean
import TurboLean.ZygoteWorker

/-!
# Kernel-gate regression tests: the Lean v4.36 derived `ctorIdx` exemption

Lean v4.36 auto-derives `<Ind>.ctorIdx` with the compiler-synthesized pair
`@[implemented_by <Ind>.ctorIdx._impl]` (`Lean.Meta.Constructions.CtorIdx`), whose `_impl`
half is unsafe by construction. The worker audits admit exactly that pair and nothing else,
through `isDerivedCtorIdxImplDecl` (the unsafe `_impl` half, pair direction included) and
`isDerivedCtorIdxImplPair` (the `implemented_by` conjunct of the bridge check only), both in
`TurboLean.ZygoteWorker.KernelAudit`. Verified here through `checkShardWithEnv`, which runs
the production shard pipeline (`kernelReplayNewDecls` plus `auditNewKernelDecls`) on this
module's own environment:

1. positive: a shard declaring `inductive C | a | b` passes — the derived pair is admitted;
2. negative: an unsafe `c._impl` whose `c` carries no `implemented_by` pointing back at it
   is rejected — the pair direction;
3. negative: `attribute [extern ...]` on a derived `ctorIdx` is rejected — the exemption
   covers only the `implemented_by` conjunct, never the extern half;
4. measured pin: `Lean.isCtorIdxCore?` is name-shape based (it recognizes a hand-written
   `ctorIdx` on a `Prop` inductive, which the deriver skips), so a hand-written pair that
   also carries the real `implemented_by` attribute is ADMITTED by the audit. The pin keeps
   that residual admission visible; tightening it (rejecting `Prop` parents, or checking the
   `_impl` value against the shape `mkCtorIdx` produces) is a policy change, not a
   regression, and flips test 4 deliberately.
-/

namespace LeanNative.Tests.KernelAuditCtorIdxTests

open Lean TurboLean.ZygoteWorker

/-- A derived pair of this module's own, for the direct predicate checks. -/
inductive PinC
  | a
  | b

/-- A `Prop` inductive gets no derived `ctorIdx`, so this hand-written one elaborates; by
    the measured pin in the module docstring, `Lean.isCtorIdxCore?` still recognizes it.
    Nothing here names a `PinP.ctorIdx._impl`, which is what the pair-direction predicate
    check below relies on. -/
inductive PinP : Prop
  | mk

def PinP.ctorIdx : PinP → Nat := fun _ => 0

-- Direct predicate layer over this module's environment.
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let c := ``PinC.ctorIdx
  let cImpl := Lean.Name.mkStr c "_impl"
  -- The derived pair is recognized in both directions...
  unless isDerivedCtorIdxImplPair env c cImpl do
    throwError "predicate: derived pair not recognized in the implemented_by direction"
  unless isDerivedCtorIdxImplDecl env cImpl do
    throwError "predicate: derived `_impl` not recognized in the declaration direction"
  -- ...and nothing else is: a non-`_impl` target, a non-`_impl` declaration, and an
  -- `_impl` whose parent never names it via `implemented_by` (the pair direction).
  if isDerivedCtorIdxImplPair env c c then
    throwError "predicate: a non-`_impl` target must not be exempt"
  if isDerivedCtorIdxImplDecl env c then
    throwError "predicate: a non-`_impl` declaration must not be exempt"
  unless (Lean.isCtorIdxCore? env ``PinP.ctorIdx).isSome do
    throwError "measured pin moved: Lean.isCtorIdxCore? no longer recognizes a hand-written `Prop` ctorIdx, so its name-shape basis changed; re-measure test 4 and the module docstring"
  if isDerivedCtorIdxImplDecl env (Lean.Name.mkStr ``PinP.ctorIdx "_impl") then
    throwError "predicate: an `_impl` whose parent never names it must not be exempt"

-- Audit layer: each shard elaborates on this module's environment through the worker's own
-- entry point, so the verdicts below are the production pipeline's.
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let mut failures : List String := []
  -- 1. positive: the derived pair of a plain enum inductive is admitted.
  let (ok1, _, _, _, errs1, _, _, _, _, _) ← checkShardWithEnv env "inductive KAShardT1 | a | b"
  unless ok1 && errs1.isEmpty do
    failures := failures ++ [s!"test 1 (derived pair admitted): expected pass, got ok={ok1} errs={errs1}"]
  -- 2. negative: an unsafe `c._impl` without `implemented_by c._impl` on `c`. The parent is
  -- a hand-written `Prop` ctorIdx, which `Lean.isCtorIdxCore?` recognizes, so only the pair
  -- direction separates this from the derived shape.
  let src2 := "inductive KAShardP2 : Prop | mk
def KAShardP2.ctorIdx : KAShardP2 → Nat := fun _ => 0
unsafe def KAShardP2.ctorIdx._impl : KAShardP2 → Nat := fun _ => 0"
  let (ok2, _, _, _, errs2, _, _, _, _, _) ← checkShardWithEnv env src2
  let rejected2 := !ok2 && errs2.any fun e =>
    e.startsWith "[TurboLean.KernelGate]" && e.contains "KAShardP2.ctorIdx._impl" && e.contains "is forbidden"
  unless rejected2 do
    failures := failures ++ [s!"test 2 (unpaired `_impl` rejected): expected a KernelGate rejection of KAShardP2.ctorIdx._impl, got ok={ok2} errs={errs2}"]
  -- 3. negative: a post-hoc `attribute [extern ...]` on a derived `ctorIdx` whose pair is
  -- otherwise intact; the extern half of the bridge check must still flag it.
  let src3 := "inductive KAShardT3 | a | b
attribute [extern \"turbo_lean_test_fake_ctoridx_symbol\"] KAShardT3.ctorIdx"
  let (ok3, _, _, _, errs3, _, _, _, _, _) ← checkShardWithEnv env src3
  let rejected3 := !ok3 && errs3.any fun e =>
    e.startsWith "[TurboLean.KernelGate]" && e.contains "bypass on" && e.contains "KAShardT3.ctorIdx"
  unless rejected3 do
    failures := failures ++ [s!"test 3 (extern'd ctorIdx rejected): expected a KernelGate bypass rejection of KAShardT3.ctorIdx, got ok={ok3} errs={errs3}"]
  -- 4. measured pin: the hand-written `Prop` pair with the real attribute is admitted
  -- (`Lean.isCtorIdxCore?` is name-shape based; see the module docstring).
  let src4 := "inductive KAShardP4 : Prop | mk
unsafe def KAShardP4.ctorIdx._impl : KAShardP4 → Nat := fun _ => 0
@[implemented_by KAShardP4.ctorIdx._impl] def KAShardP4.ctorIdx : KAShardP4 → Nat := fun _ => 0"
  let (ok4, _, _, _, errs4, _, _, _, _, _) ← checkShardWithEnv env src4
  unless ok4 && errs4.isEmpty do
    failures := failures ++ [s!"test 4 (measured pin, hand-written pair admitted): the audit now rejects it, so the residual admission closed; update the pin and the module docstring, got ok={ok4} errs={errs4}"]
  unless failures.isEmpty do
    throwError s!"KernelAuditCtorIdxTests failures:\n{String.intercalate "\n" failures}"

end LeanNative.Tests.KernelAuditCtorIdxTests
