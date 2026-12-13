import Lake
open Lake DSL

package «turbo-lean-proofs» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require «lean-sys» from git
  "https://github.com/Th0rgal/lean-sys.git" @ "077775ba387f1eeb2976cb8763b4633b8d5ce313"

@[default_target]
lean_lib «TurboLean» where
  roots := #[
    `TurboLean,
    `TurboLean.FastCheckCore,
    `TurboLean.ConLeche,
    `TurboLean.ElabAudit,
    `TurboLean.ProvedRuns,
    `TurboLean.Contracts.MaterializePlan,
    `TurboLean.Proofs.KernelElabProofs,
    `TurboLean.Proofs.ProvedRunsProofs,
    `TurboLean.Proofs.AxiomAudit,
    `TurboLean.Tests.ZygoteWorkerSplitPin,
    `TurboLean.Tests.KernelAuditCtorIdxTests,
    `TurboLean.Tests.NestedContainerTests,
    `TurboLean.Tests.AuditChildPanicTests,
    `TurboLean.Checker.ClosedSubst,
    `TurboLean.Checker.ClosedSubstTests
  ]
  globs := #[
    .one `TurboLean,
    .one `TurboLean.FastCheckCore,
    .one `TurboLean.FastCheck,
    .one `TurboLean.PolicyGates,
    .one `TurboLean.Contracts.DagSchedule,
    .one `TurboLean.Kernel,
    .one `TurboLean.Spec,
    .one `TurboLean.Blake3,
    .one `TurboLean.ShmIpc,
    .one `TurboLean.Reflection,
    .one `TurboLean.Inspector,
    .one `TurboLean.Assembler,
    .one `TurboLean.StatementHash,
    .one `TurboLean.ZygoteFork,
    .one `TurboLean.ZygoteWorker,
    .submodules `TurboLean.ZygoteWorker,
    .one `TurboLean.ConLeche,
    .one `TurboLean.ElabAudit,
    .one `TurboLean.ProvedRuns,
    .submodules `TurboLean.Contracts,
    .submodules `TurboLean.Proofs,
    .submodules `TurboLean.Tests,
    .submodules `TurboLean.Checker
  ]

@[default_target]
lean_exe «turbo-zygote» where
  root := `TurboLean.ZygoteWorker
  supportInterpreter := true

@[default_target]
lean_exe «turbo-lean-native» where
  root := `TurboLean.Orchestrator

@[default_target]
lean_exe «bench-closed-subst» where
  root := `TurboLean.Bench.ClosedSubst
