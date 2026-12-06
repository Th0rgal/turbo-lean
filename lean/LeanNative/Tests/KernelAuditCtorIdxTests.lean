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
4. negative: a hand-written `Prop` inductive `ctorIdx` / `ctorIdx._impl` pair carrying the
   real `@[implemented_by]` attribute is rejected even though `Lean.isCtorIdxCore?` still
   recognizes the name shape (`Prop` parents and arbitrary `_impl` bodies are forbidden);
5. negative: a hand-written 1-ctor non-`Prop` inductive `ctorIdx._impl` pair is rejected
   (Lean uses `.macroInline` with no `_impl` for 1-ctor inductives);
6. negative: a hand-written 2-ctor non-`Prop` inductive `ctorIdx._impl` pair with an
   arbitrary unsafe body (using `set_option genCtorIdx false`) is rejected;
7. positive: a universe-polymorphic parameterized & indexed 2-ctor inductive passes —
   verifying exact De Bruijn matching of the derived `ctorIdx` / `ctorIdx._impl` ASTs.
-/

namespace LeanNative.Tests.KernelAuditCtorIdxTests

open Lean TurboLean.ZygoteWorker

/-- A derived pair of this module's own, for the direct predicate checks. -/
inductive PinC
  | a
  | b

/-- A `Prop` inductive gets no derived `ctorIdx`, so this hand-written one elaborates;
    `Lean.isCtorIdxCore?` still recognizes it by name shape, while our tightened predicates
    reject both directions. -/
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
  -- ...and nothing else is: a non-`_impl` target, a non-`_impl` declaration, and any
  -- `Prop` / unpaired / non-derived `ctorIdx._impl`.
  if isDerivedCtorIdxImplPair env c c then
    throwError "predicate: a non-`_impl` target must not be exempt"
  if isDerivedCtorIdxImplDecl env c then
    throwError "predicate: a non-`_impl` declaration must not be exempt"
  unless (Lean.isCtorIdxCore? env ``PinP.ctorIdx).isSome do
    throwError "measured pin moved: Lean.isCtorIdxCore? no longer recognizes a hand-written `Prop` ctorIdx"
  if isDerivedCtorIdxImplPair env ``PinP.ctorIdx (Lean.Name.mkStr ``PinP.ctorIdx "_impl") then
    throwError "predicate: a `Prop` inductive `ctorIdx` pair must not be exempt"
  if isDerivedCtorIdxImplDecl env (Lean.Name.mkStr ``PinP.ctorIdx "_impl") then
    throwError "predicate: an unpaired / `Prop` `_impl` must not be exempt"

-- Audit layer: each shard elaborates on this module's environment through the worker's own
-- entry point, so the verdicts below are the production pipeline's.
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let mut failures : List String := []
  -- 1. positive: the derived pair of a plain enum inductive is admitted.
  let (ok1, _, _, _, errs1, _, _, _, _, _) ← checkShardWithEnv env "inductive KAShardT1 | a | b"
  unless ok1 && errs1.isEmpty do
    failures := failures ++ [s!"test 1 (derived pair admitted): expected pass, got ok={ok1} errs={errs1}"]
  -- 2. negative: an unsafe `c._impl` without `implemented_by c._impl` on `c`.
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
  -- 4. negative: a hand-written `Prop` pair carrying the real `@[implemented_by]` attribute
  -- MUST be rejected (rejects `Prop` parents and arbitrary unsafe `_impl` bodies).
  let src4 := "inductive KAShardP4 : Prop | mk
unsafe def KAShardP4.ctorIdx._impl : KAShardP4 → Nat := fun _ => 0
@[implemented_by KAShardP4.ctorIdx._impl] def KAShardP4.ctorIdx : KAShardP4 → Nat := fun _ => 0"
  let (ok4, _, _, _, errs4, _, _, _, _, _) ← checkShardWithEnv env src4
  let rejected4 := !ok4 &&
    errs4.any (fun e => e.startsWith "[TurboLean.KernelGate]" && e.contains "KAShardP4.ctorIdx._impl" && e.contains "is forbidden") &&
    errs4.any (fun e => e.startsWith "[TurboLean.KernelGate]" && e.contains "bypass on" && e.contains "KAShardP4.ctorIdx")
  unless rejected4 do
    failures := failures ++ [s!"test 4 (hand-written Prop pair rejected): expected KernelGate rejections for KAShardP4.ctorIdx._impl and KAShardP4.ctorIdx, got ok={ok4} errs={errs4}"]
  -- 5. negative: a hand-written 1-ctor non-`Prop` inductive pair with unsafe `_impl` is rejected.
  let src5 := "set_option genCtorIdx false in
inductive KAShardS5 | mk
unsafe def KAShardS5.ctorIdx._impl : KAShardS5 → Nat := fun _ => 0
@[implemented_by KAShardS5.ctorIdx._impl] def KAShardS5.ctorIdx : KAShardS5 → Nat := fun _ => 0"
  let (ok5, _, _, _, errs5, _, _, _, _, _) ← checkShardWithEnv env src5
  let rejected5 := !ok5 &&
    errs5.any (fun e => e.startsWith "[TurboLean.KernelGate]" && e.contains "KAShardS5.ctorIdx._impl" && e.contains "is forbidden") &&
    errs5.any (fun e => e.startsWith "[TurboLean.KernelGate]" && e.contains "bypass on" && e.contains "KAShardS5.ctorIdx")
  unless rejected5 do
    failures := failures ++ [s!"test 5 (1-ctor forged pair rejected): expected KernelGate rejections for KAShardS5.ctorIdx._impl and KAShardS5.ctorIdx, got ok={ok5} errs={errs5}"]
  -- 6. negative: a hand-written 2-ctor non-`Prop` inductive pair with arbitrary unsafe `_impl`
  -- body is rejected even when `genCtorIdx` is disabled.
  let src6 := "set_option genCtorIdx false in
inductive KAShardF6 | a | b
unsafe def KAShardF6.ctorIdx._impl : KAShardF6 → Nat := fun _ => 42
@[implemented_by KAShardF6.ctorIdx._impl] def KAShardF6.ctorIdx : KAShardF6 → Nat := fun _ => 0"
  let (ok6, _, _, _, errs6, _, _, _, _, _) ← checkShardWithEnv env src6
  let rejected6 := !ok6 &&
    errs6.any (fun e => e.startsWith "[TurboLean.KernelGate]" && e.contains "KAShardF6.ctorIdx._impl" && e.contains "is forbidden") &&
    errs6.any (fun e => e.startsWith "[TurboLean.KernelGate]" && e.contains "bypass on" && e.contains "KAShardF6.ctorIdx")
  unless rejected6 do
    failures := failures ++ [s!"test 6 (2-ctor forged unsafe `_impl` rejected): expected KernelGate rejections for KAShardF6.ctorIdx._impl and KAShardF6.ctorIdx, got ok={ok6} errs={errs6}"]
  -- 7. positive: a universe-polymorphic parameterized & indexed 2-ctor inductive is admitted.
  let src7 := "universe u
inductive KAShardT7 (α : Type u) : Nat → Type u
  | a (x : α) : KAShardT7 α 0
  | b : KAShardT7 α 1"
  let (ok7, _, _, _, errs7, _, _, _, _, _) ← checkShardWithEnv env src7
  unless ok7 && errs7.isEmpty do
    failures := failures ++ [s!"test 7 (parameterized & indexed derived pair admitted): expected pass, got ok={ok7} errs={errs7}"]
  unless failures.isEmpty do
    throwError s!"KernelAuditCtorIdxTests failures:\n{String.intercalate "\n" failures}"

-- StatementHash layer (`TurboLean.StatementHash.shouldReportUnsafeDecl` /
-- `shouldReportImplementedBy`, used by `pr-verify`'s `--base` policy gate):
-- verify genuine non-`Prop` derived `ctorIdx` / `ctorIdx._impl` pairs are exempted while
-- forged `Prop` and forged non-`Prop` pairs are still flagged.
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let mut failures : List String := []
  let c := ``PinC.ctorIdx
  let cImpl := Lean.Name.mkStr c "_impl"
  match env.find? cImpl with
  | some cImplInfo =>
    if TurboLean.StatementHash.shouldReportUnsafeDecl env none cImplInfo then
      failures := failures ++ ["StatementHash: genuine PinC.ctorIdx._impl must be exempted from unsafe_decls"]
  | none =>
    failures := failures ++ ["StatementHash: expected PinC.ctorIdx._impl in environment"]
  if TurboLean.StatementHash.shouldReportImplementedBy env none c then
    failures := failures ++ ["StatementHash: genuine PinC.ctorIdx must be exempted from implemented_by"]

  let elabEnv (src : String) : IO Environment := do
    let baseState := Lean.Elab.Command.mkState env {} {}
    let (_, _, _, _, errs, _, _, _, _, _, finalSt) ←
      runCommandsFromState baseState src "<stmt-hash-ctoridx-test>"
    if finalSt.messages.hasErrors then
      throw <| IO.userError s!"failed to elaborate test shard: {errs}"
    return finalSt.env

  -- Forged `Prop` inductive `ctorIdx` / `ctorIdx._impl` pair must STILL be flagged.
  let envProp ← elabEnv "inductive SHPinP : Prop | mk
unsafe def SHPinP.ctorIdx._impl : SHPinP → Nat := fun _ => 0
@[implemented_by SHPinP.ctorIdx._impl] def SHPinP.ctorIdx : SHPinP → Nat := fun _ => 0"
  match envProp.find? `SHPinP.ctorIdx._impl with
  | some info =>
    unless TurboLean.StatementHash.shouldReportUnsafeDecl envProp none info do
      failures := failures ++ ["StatementHash: forged Prop SHPinP.ctorIdx._impl must be flagged in unsafe_decls"]
  | none =>
    failures := failures ++ ["StatementHash: missing elaborated SHPinP.ctorIdx._impl"]
  unless TurboLean.StatementHash.shouldReportImplementedBy envProp none `SHPinP.ctorIdx do
    failures := failures ++ ["StatementHash: forged Prop SHPinP.ctorIdx must be flagged in implemented_by"]

  -- Forged 2-ctor non-`Prop` pair (`genCtorIdx false`) with arbitrary unsafe body must STILL be flagged.
  let envForged ← elabEnv "set_option genCtorIdx false in
inductive SHPinF | a | b
unsafe def SHPinF.ctorIdx._impl : SHPinF → Nat := fun _ => 42
@[implemented_by SHPinF.ctorIdx._impl] def SHPinF.ctorIdx : SHPinF → Nat := fun _ => 0"
  match envForged.find? `SHPinF.ctorIdx._impl with
  | some info =>
    unless TurboLean.StatementHash.shouldReportUnsafeDecl envForged none info do
      failures := failures ++ ["StatementHash: forged 2-ctor SHPinF.ctorIdx._impl must be flagged in unsafe_decls"]
  | none =>
    failures := failures ++ ["StatementHash: missing elaborated SHPinF.ctorIdx._impl"]
  unless TurboLean.StatementHash.shouldReportImplementedBy envForged none `SHPinF.ctorIdx do
    failures := failures ++ ["StatementHash: forged 2-ctor SHPinF.ctorIdx must be flagged in implemented_by"]

  -- Genuine universe-polymorphic parameterized & indexed 2-ctor inductive must be exempted.
  let envGen ← elabEnv "universe u
inductive SHPinT (α : Type u) : Nat → Type u
  | a (x : α) : SHPinT α 0
  | b : SHPinT α 1"
  match envGen.find? `SHPinT.ctorIdx._impl with
  | some info =>
    if TurboLean.StatementHash.shouldReportUnsafeDecl envGen none info then
      failures := failures ++ ["StatementHash: genuine SHPinT.ctorIdx._impl must be exempted from unsafe_decls"]
  | none =>
    failures := failures ++ ["StatementHash: missing elaborated SHPinT.ctorIdx._impl"]
  if TurboLean.StatementHash.shouldReportImplementedBy envGen none `SHPinT.ctorIdx then
    failures := failures ++ ["StatementHash: genuine SHPinT.ctorIdx must be exempted from implemented_by"]

  unless failures.isEmpty do
    throwError s!"StatementHash CtorIdx tests failed:\n{String.intercalate "\n" failures}"

end LeanNative.Tests.KernelAuditCtorIdxTests
