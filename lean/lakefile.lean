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
    `TurboLean.Proofs.KernelElabProofs,
    `TurboLean.Proofs.AxiomAudit,
    `TurboLean.Tests.ZygoteWorkerSplitPin,
    `TurboLean.Tests.KernelAuditCtorIdxTests
  ]
  globs := #[
    .one `TurboLean,
    .one `TurboLean.FastCheckCore,
    .one `TurboLean.FastCheck,
    .one `TurboLean.PolicyGates,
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
    .submodules `TurboLean.Proofs,
    .submodules `TurboLean.Tests
  ]

@[default_target]
lean_lib «LeanNative» where
  globs := #[.andSubmodules `LeanNative]

@[default_target]
lean_lib «LeanNativeCore» where
  roots := #[`LeanNative.Core]

-- Shadow-semantics checker fixtures (scripts/check_shadow_semantics.lean --self-test).
-- Not a default target: built only by the CI self-test step (`lake build ShadowFixtures`).
lean_lib «ShadowFixtures» where
  roots := #[`ShadowFixtures]
  globs := #[.andSubmodules `ShadowFixtures]

@[default_target]
lean_exe «turbo-zygote» where
  root := `TurboLean.ZygoteWorker
  supportInterpreter := true

@[default_target]
lean_exe «turbo-lean-native» where
  root := `TurboLean.Orchestrator
  supportInterpreter := false

@[default_target]
lean_exe «lean-native-core» where
  root := `LeanNative.Driver.CoreMain
  supportInterpreter := false

@[default_target]
lean_exe «lean-native» where
  root := `LeanNative.Driver.Main
  supportInterpreter := true
