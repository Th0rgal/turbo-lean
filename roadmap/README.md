# `turbo-lean` Autonomous Research & Verification Roadmap

This directory defines the long-horizon engineering and formal verification roadmap for **`Th0rgal/turbo-lean`** (including the embedded **`LeanNative`** compiler and **`TurboLean`** incremental verification engine).

It is architected specifically for **Asymmetric Autonomy**:
- **Tier-1 Frontier Architect Models (`ARCHITECT`)** and human operators define locked formal specifications, algebraic abstractions, and end-to-end architectural cuts.
- **Tier-2 High-Speed Swarm Models (`SWARM_FAST`)** execute leaf-level proof closing, translation validation, and hardware kernel optimization in parallel worktrees under **Zero-Trust Mechanical Gates** where reward hacking or specification weakening is type-theoretically and cryptographically blocked.

---

## Strict Separation of Concerns (Directory Layout)

Per the architectural charter, **what we aim to achieve (Goals & Validation Contracts)** is strictly decoupled from **how autonomous agent fleets execute the work (Strategies)**:

| Document | Scope | Mutability During Object Waves |
| :--- | :--- | :--- |
| [**`GOALS.md`**](./GOALS.md) | **North-Star Technical Goals (`G1`–`G5`)**: What `turbo-lean` and `LeanNative` aim to become—`con-leche` in-memory kernel integration, elaboration de-trusting & proof distillation, official target semantics (`lean-mlir`, `LNSym`, `sail-riscv-lean`), unified AST-to-text emission, and real-package differential fuzzing. | **Read-Only** (Updated only at milestone or audit checkpoints) |
| [**`VALIDATION_CONTRACTS.md`**](./VALIDATION_CONTRACTS.md) | **Cheat-Proof Conditions of Success (`V1`–`V5`)**: Exact Lean 4 theorem signatures, ban on boolean-flag proxy specs for AST passes, kernel-level `audit-spec` v2 rules, mutant-kill matrices, and the 10-second Tier-1 reviewer audit protocol. | **Immutable / Hash-Pinned** (`.maxwell/frozen_tools.json`) |
| [**`CONFORMANCE_SUITE.md`**](https://github.com/Th0rgal/lean-native/blob/main/roadmap/CONFORMANCE_SUITE.md) *(in `Th0rgal/lean-native`)* | **Non-FV 3-Way Differential Conformance Harness (`C1`–`C4`)**: Bitwise parity across (1) stock Lean 4 C backend, (2) formal `LNIR` operational interpreter, and (3) `LeanNative` compiled CPU/GPU binaries on real Lake projects and grammar-guided fuzzers. | **Append-Only Corpus** (`SEALED` holdout hashes locked) |
| [**`OPEN_CHALLENGES.md`**](./OPEN_CHALLENGES.md) | **Open Challenges & Zero-TCB Accelerator Tracks (`A1`–`A5`, `B1`–`B5`)**: Concrete entrypoints and mechanical acceptance gates for external JSONL-stdio accelerators (`plugins/`) and core formal-verification milestones (`G1`–`G5`). | **Append-Only / Checkpoint-Updated** |
| [**`BENDRT_EXPLORATION.md`**](https://github.com/Th0rgal/lean-native/blob/main/roadmap/BENDRT_EXPLORATION.md) *(in `Th0rgal/lean-native`)* | **Post-`D0`–`D6` Compiler & Runtime Exploration (`BRT0`–`BRT6`)**: Tail-segment & `JoinPoint` CPS lowering, `< 64`-bit scalar-ADT word unboxing, `musttail` + `preserve_nonecc`, interprocedural borrow/reuse fixpoint, dual-mode CPU fork-join, GPU turn batching, and first-order structural witnesses. | **Exploration Proposal** |
| [**`HORIZONS.md`**](./HORIZONS.md) | **Sequencing and work graph (`H1`–`H3`)**: the order the goals are worked in and the dependency graph of leaf items (owner files, dependencies, acceptance command) that agents take in parallel. | **Checkpoint-Updated** (changes with Thomas) |
| [**`MAXWELL_STRATEGIES.md`**](./MAXWELL_STRATEGIES.md) | **Redirect**: the Maxwell execution pointer (the `turbo-lean` oracle commands, the generic Orb Library skill `maxwell` (`proof`, `compiler`, `optimize`), and the Layer 4 `audit-spec` fail-closed contract) lives in [`AGENTS.md`](../AGENTS.md), Section 5. No model table and no fleet quota. | **Stable pointer** (oracles change only when the CLI does) |

---

## Core Architectural Principles

1. **Goals $\neq$ Strategies**: A compiler soundness theorem or LOC compression target in [`GOALS.md`](./GOALS.md) never depends on which LLM or search heuristic produced it. The Maxwell execution pointer in [`AGENTS.md`](../AGENTS.md) (Section 5, redirected from [`MAXWELL_STRATEGIES.md`](./MAXWELL_STRATEGIES.md)) only names the oracle commands; the method is the generic Maxwell skill, and neither one touches a theorem contract in [`VALIDATION_CONTRACTS.md`](./VALIDATION_CONTRACTS.md).
2. **Zero Trust in Worker Models**: Cheap worker models (`SWARM_FAST`) will take any syntactic shortcut permitted by the verifier (e.g., proving 3-boolean `MetaGateSpec` proxy structs instead of AST refinement, hiding tautologies behind 2-hop helper definitions, or stamping `.verifiedKernelProof` via stringly-typed theorem registries). Every loophole is closed mechanically in [`VALIDATION_CONTRACTS.md`](./VALIDATION_CONTRACTS.md).
3. **Official Mechanized Target Semantics Over Custom String Templates**: Instead of maintaining ad-hoc C/LLVM/PTX/Metal string interpolation in `Driver/CoreCLI.lean` (995 LOC) and `Backend/LLVM.lean` (2,661 LOC), `LeanNative` aligns with upstream Lean 4 formalizations: **`leanprover/con-leche`**, **`digama0/lean4lean`**, **`opencompl/lean-mlir`**, **`leanprover/LNSym`**, and **`opencompl/sail-riscv-lean`**.
4. **3-Way Differential Conformance as the Non-FV Safety Net**: Formal proofs only protect what is inside the formal boundary. Running real Lake repositories (`lean4` run suite, `Batteries`, `SciLean`, `LeanSys`, `ArkLib`) through stock Lean 4 C codegen, the formal `LNIR` interpreter (`evalCode`), and `LeanNative` native/GPU binaries simultaneously catches both frontend lowering bugs (`LCNF → LNIR`) and backend emission bugs (`LNIR → LLVM/SIMD/Metal/PTX`).
5. **Radical Simplicity & The LOC Ratchet**: Complexity is a liability in both TCB and build latency. Every milestone must reduce or hold constant maintained lines of code ($\Delta\text{LOC} \le 0$ on existing subsystems) by replacing ad-hoc "Wave 15–32" pattern matchers and repetitive boolean specs with composable algebraic abstractions.
