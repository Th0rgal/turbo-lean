# AGENTS.md — Architectural Charter (`turbo-lean` ⟷ `lean-native` ⟷ `lean-sys` ⟷ `orb`)

> **Using TurboLean in another Lean project?** Run `turbo-lean setup` and `turbo-lean doctor`, then follow [docs/AGENT_ONBOARDING.md](docs/AGENT_ONBOARDING.md).
> The rest of this file is the **contributor charter** for working on this repository itself.

## 1. Symbiosis & Architectural Roles

`turbo-lean`, [`lean-native`](https://github.com/Th0rgal/lean-native), [`lean-sys`](https://github.com/Th0rgal/lean-sys), and [`orb`](https://github.com/Th0rgal/orb) form a co-designed formal verification, native compilation, and systems runtime stack for Lean 4:

- **`turbo-lean` (`lean/TurboLean/` + `crates/turbo-lean/` — Incremental Verification, Parallel Lake Orchestration, Untrusted PR Gate & Zygote MCP Daemon)**:
  Partitions Lean modules into topological dependency cones and sub-proof cuts, caches artifacts across content-addressed memory and persistent stores (`.tlpack`), orchestrates warm `Command.State` Zygote workers (`turbo-zygote`), exposes an MCP server (`turbo_fast_check`, `turbo_agent_step`, `turbo_audit_spec`, `turbo_check_decl`, `turbo_pr_verify`, `turbo_agent_analytics`, `pool.*`) with structured counterexample triage (`CandidateBug | SpecTooStrong | ReferenceDiscrepancy`), and enforces an in-kernel soundness gate (`0 sorryAx`, `0 native_decide`, `0 trustCompiler`, statement pinning, and nested-inductive hygiene).
- **`lean-native` (`Th0rgal/lean-native` — Standalone Verified `LNIR` Native Compiler & Hardware Backends)**:
  Maintained in its own repository [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native). Lowers pure Lean 4 / `LNIR` to verified C-ABI SIMD, LLVM IR, NVIDIA PTX, Apple Metal 3.0, and Cloud TPU (`StableHLO` / `Pallas`) kernels. When installed on `PATH` (or via `LEAN_NATIVE_CORE_BIN`), `turbo-lean` optionally delegates `LNIR` worker RPCs (`eval-cex`, `superopt`, backend emission) to the external `lean-native-core` binary with fail-closed provenance verification; `TurboLean` itself has zero compile-time or Lean-import dependency on `LeanNative`.
- **`lean-sys` & `orb` (`Th0rgal/lean-sys` & `Th0rgal/orb` — Verified Systems & Orchestration Kernels)**:
  `turbo-lean` links **<!-- inventory:turbo_cabi_exports -->75<!-- /inventory:turbo_cabi_exports --> zero-runtime C-ABI symbols** (<!-- inventory:turbo_cabi_breakdown -->`49 turbo_spec_*` + `26 leansys_*`<!-- /inventory:turbo_cabi_breakdown -->) directly into `libturbo_spec_cabi.a` (`crates/turbo-lean/src/c_abi.rs`, `owner_count == 1` verified via `nm`). `turbo-lean --json audit-spec` audits `lean/TurboLean/Spec.lean` (<!-- inventory:turbo_tight_specs -->100/100<!-- /inventory:turbo_tight_specs --> tight specs) and downstream formal specs (`LeanSys/Spec.lean`, `Orb/Spec.lean`, `LeanNative/Spec.lean`) for non-vacuity, tightness, and zero horizontal packing warnings.
- **Shared Layer-0 Contracts**: Consumes the universal `MetaGateSpec` and `SpeculativeGate` contracts from `LeanSys.Gate` (`LeanSys.Contracts.MetaGate` and `LeanSys.Contracts.SpeculativeGate`), enforcing non-vacuity, tightness, and zero-trust speculative execution across all verification stages.

```
Agent / CLI / MCP ──► Stage 0: Cone & CAS Filter (`TurboLean/Spec.lean` + `LeanSys` C-ABI Gates)
                  ──► Stage 1: In-Process Counterexample Triage & Fast-Check (`TurboLean/FastCheckCore.lean`)
                  ──► Stage 2: Speculative Tactic Racing & Warm Zygote Replay (`ZygoteWorker.lean`)
                  ──► Stage 3: In-Kernel Axiom & Statement Pinning Gate (`Inspector.lean` / `AxiomAudit.lean`)
```

---

## 2. Eight Non-Negotiable Engineering Rules

1. **Zero Model-Code Gap via Direct C-ABI (`@[inline, export]`)**:
   Executable decision gates, cost models, counterexample triage rules, and state transitions affecting soundness or routing live in `lean/TurboLean/Spec.lean`, `lean/TurboLean/PolicyGates.lean` (C-ABI gates; `lean/TurboLean/Kernel.lean` is an export alias), and `lean/TurboLean/FastCheckCore.lean` (with zero compiler-frontend dependencies) and are compiled directly to unboxed C-ABI primitives (`<!-- inventory:turbo_cabi_exports -->75<!-- /inventory:turbo_cabi_exports -->` symbols in `libturbo_spec_cabi.a`). Host runtimes call the compiled Lean specification directly instead of re-implementing shadow logic in Rust.

2. **Two-Layer Specification Compression (`Layer I` Meta-Specs vs. `Layer II` Corollaries ≤ 3 Lines)**:
   - **Layer I (Universal Meta-Specifications & Combinators)**: Structural reasoning lives in reusable algebraic combinators (`MetaGateSpec`, `MetaAlgorithmSpec`, `SpeculativeGate`, `SoundCacheTier`, `ObservationalProj`, `WitnessRefuter`, `ArgminRouteFold`, `ClockedStepBudget`), shared with `LeanSys.Contracts`.
   - **Layer II (Declarative Corollaries)**: Concrete subsystem properties are instantiated as `MetaGateSpec` / `MetaAlgorithmSpec` bundles or corollaries of **≤ 3 lines** discharging directly through Layer I combinators.

3. **Hermetic Segregation of Formal Kernel vs. Untrusted Heuristic Plugins behind `SpeculativeGate`**:
   All heuristic accelerators, tactic synthesizers, external JSONL-stdio processes (`plugins/`), and optional external `lean-native-core` worker calls are treated as untrusted proposals. Every proposal is gated by `SpeculativeGate` (`evalWithUntrustedAccelerator` / `evalWithUntrustedOptPlugin`) and verified by the Lean kernel (`0 sorryAx`, `0 native_decide`), with transparent fallback to the baseline on timeout or rejection.

4. **Mathlib4 Algebraic Proof Style**:
   Proofs in `Spec.lean` and across `lean/TurboLean/` must follow concise Mathlib4 algebraic idioms (`split <;> simp_all`, `simpa`, `omega`, `iff` equivalences, and point-free combinators). Verbose `cases <;> cases` cascades and repetitive boilerplate are forbidden.

5. **LOC Reduction Ratchet**:
   Every refactoring, bug fix, or feature addition must actively compress or factor existing code and specifications. New capabilities are integrated by generalizing Layer I combinators or unified runtime traits rather than accreting ad-hoc modules or duplicating logic across repositories.

6. **Doc & Context Ratchet (`scripts/sync_docs_inventory.py`)**:
   Any commit that changes `TurboLean/Spec.lean` tight-spec counts (`<!-- inventory:turbo_tight_specs -->100/100<!-- /inventory:turbo_tight_specs -->`) or C-ABI exports (`<!-- inventory:turbo_cabi_exports -->75<!-- /inventory:turbo_cabi_exports -->`) must update `AGENTS.md` in the same change. `./scripts/ci_verify.sh` checks those counters.

7. **End-to-End Amdahl & Ablation Ratchet (`ΔE2E >= 1%` or Delete)**:
   - **No Micro-Benchmark-Only Optimizations**: No cache tier, heuristic pass, or scheduler path lands without a measured wall-clock speedup on the end-to-end verification pipeline.
   - **Mandatory Ablation & Pruning**: Any optimization or heuristic tier with 0 hits on the canonical corpus or whose ablation degrades E2E geomean by < 1% must be deleted to enforce ΔLOC ≤ 0.

8. **Zero Shadow-Namespace / Zero-Stubbing Rule & Tier-1 Refusal Escalation (`Contract V1–V3`)**:
   - **Forbidden Shadow Stubs**: Never define local shadow/stub namespaces (`namespace ConLeche`, `namespace TurboLean.Kernel.ConLeche`, `namespace TurboLean.ElabAudit`, `namespace LCNF`, `namespace LeanMLIR`, `namespace LNSym`) inside `lean/**/Proofs/**` or define tautological evaluators (`def evalSrc := evalTgt ∘ lower`, `def CICValid := ... ∧ d.ty = d.val`, `def parseOleanShard := if bytes.size >= 4 then .ok { decls := [] }`) just to make a theorem signature compile.
   - **Tier-1 Refusal Escalation**: Whenever a Tier-1 auditor refuses to prove a milestone theorem because the underlying external dependency or domain semantics (`con-leche`, `lean4lean`) does not yet exist in the repository, **treat that refusal as a blocking architectural finding (`BLOCKED_MISSING_DEPENDENCY`)** — never override it by instructing a worker or subagent to invent self-contained toy structures.

---

## 3. Repository Layout & Verification Entrypoints

- **Formal Specifications & C-ABI Gates**: [`lean/TurboLean/PolicyGates.lean`](lean/TurboLean/PolicyGates.lean) (gate implementations; [`lean/TurboLean/Kernel.lean`](lean/TurboLean/Kernel.lean) is an export alias), [`lean/TurboLean/Spec.lean`](lean/TurboLean/Spec.lean) (`<!-- inventory:turbo_tight_specs -->100/100<!-- /inventory:turbo_tight_specs -->`), & [`lean/TurboLean/FastCheckCore.lean`](lean/TurboLean/FastCheckCore.lean)
- **Kernel Replay, ConLeche Bridge & Axiom Audit**: [`lean/TurboLean/Assembler.lean`](lean/TurboLean/Assembler.lean), [`lean/TurboLean/Inspector.lean`](lean/TurboLean/Inspector.lean), [`lean/TurboLean/Proofs/AxiomAudit.lean`](lean/TurboLean/Proofs/AxiomAudit.lean), [`verification/con-leche-bridge/`](verification/con-leche-bridge/)
- **Warm Elaboration & Rust Orchestrator**: [`lean/TurboLean/ZygoteWorker.lean`](lean/TurboLean/ZygoteWorker.lean), [`crates/turbo-lean/src/`](crates/turbo-lean/src/)
- **CI Verification & Inventory Ratchet**: [`scripts/ci_verify.sh`](scripts/ci_verify.sh), [`scripts/sync_docs_inventory.py`](scripts/sync_docs_inventory.py), [`scripts/check_con_leche_bridge_sync.py`](scripts/check_con_leche_bridge_sync.py)
- **Autonomous Research & Verification Roadmap**: [`roadmap/README.md`](roadmap/README.md) ([`GOALS.md`](roadmap/GOALS.md), [`VALIDATION_CONTRACTS.md`](roadmap/VALIDATION_CONTRACTS.md); the Maxwell execution pointer is Section 5 below, with [`roadmap/MAXWELL_STRATEGIES.md`](roadmap/MAXWELL_STRATEGIES.md) kept as a redirect)

---

## 4. Optimization Objectives & Resource Envelopes (`ObjectiveReceipt`)

1. **Layer 1 — Hard Formal Gate (`G(x) = true`)**:
   - `untrusted_accelerator_kernel_replay_sound` (every heuristic candidate replays through the Lean kernel in a prefix-truncated environment with zero target self-reference), `queryTier_eq_oracle` (`0` false-positive CAS hits), `witness_refutes_forall` (`0` false refutations), `0 sorryAx`, `0 native_decide`.
2. **Layer 2 — Lexicographic Objective (`J_turbo`)**:
   - **Primary**: Minimize agent feedback loop latency $\text{Geomean}(\text{latence\_p50}_{\text{warm}}, \text{latence\_p95}_{\text{edit}}, \text{build}_{\text{cone}})$ and deterministic verification heartbeats.
   - **Secondary**: Maximize Tier-0 (`< 10 ms`) masked proof regeneration rate and `proof_term_nodes` compression.
   - **Resource Envelope**: $\text{RSS}_{\text{peak}} \le \text{RAM}_{\text{cap}}$ and $\Delta\text{LOC} \le 0$ (simplicity ratchet).

---

## 5. Maxwell Execution Pointer (Pre-PR Oracles)

How this repository is proved and optimized is the generic Maxwell method, not a strategy written for one campaign. The method lives in the Orb Library skill `maxwell` (`Th0rgal/orb-library`, `skill/maxwell/`), with three thin subdocuments:

- `references/proof.md` — frozen contracts, one owner per open file, one harvest path, push before the VM dies.
- `references/compiler.md` — freeze the spec and attack it before implementation; degrade the quorum when a model family is down.
- `references/optimize.md` — refute fast, measure the real pipeline, delete a pass that does not move it.

This section only names the oracles for `turbo-lean`. It does not choose models, fleet sizes, or telemetry. [`roadmap/GOALS.md`](roadmap/GOALS.md) and [`roadmap/VALIDATION_CONTRACTS.md`](roadmap/VALIDATION_CONTRACTS.md) stay the "what."

### Oracles

Confirm the installed binary with `turbo-lean --version` and `turbo-lean --help` before a prompt names a flag. A flag the binary does not have is not an oracle.

| Question | Command |
| --- | --- |
| Does this declaration kernel-check? | `turbo-lean check <file.lean> --decl <Full.Name> --max-memory-mb 6144 --no-auto-worktree-link` |
| Do deep `--decl` prefix outlines & CoW-forked Zygote pools hold `0 sorryAx`? | `TURBO_LEAN_ZYGOTE_FORK_SHARDS=1 turbo-lean --json check <file.lean> --decl <Full.Name> --max-memory-mb 6144 --no-auto-worktree-link` |
| Is the spec non-vacuous and tight? | `turbo-lean --json audit-spec [--policy strict-proofs] [--require-nonempty] <Spec.lean>` |
| Does the compiled `.olean` hide `sorryAx`, axioms, `native_decide`, `implemented_by`/`extern` or `unsafe`? | `lake build && turbo-lean --json audit-spec --kernel <File.lean>` (or `kernel = true` in `[audit_spec]`) |
| Does the diff verify against the base? | `turbo-lean pr-verify --base <ref>` |
| Does the tree meet the repo gate? | `turbo-lean ci-verify --project-dir <dir>` |

The kernel is the accept. A worker report, a green mission, or a missing tool is not.

### Layer 4 `audit-spec` Fail-Closed Contract & Prerequisites

- **Fail-Closed Exit & JSON Semantics**: `turbo-lean --json audit-spec` exits non-zero whenever `"ok": false` — including vacuous/trivial specs, stub definitions, forbidden scope declarations, malformed or unknown keys in `audit-spec.toml` / `turbo-lean.toml`, unknown `--policy` presets, `--decl` filter misses (`"verdict": "decl_not_found"`), `--require-nonempty` on zero-theorem inputs (`"verdict": "no_specs_found"`), or unreadable paths (`"verdict": "error"`). Multi-file batches resolve per-target ancestor policy configs independently so results are permutation-invariant, and cache entries live in private `0700` directories (`--cache-dir`, `TURBO_LEAN_AUDIT_CACHE_DIR`, or private user staging).
- **Witness Provenance**: `audit-spec` distinguishes concrete evaluation refutations (`eval_refuted_postcondition(...)`) from syntactic/structural checks on non-executable domains (`heuristic_unverified_*`); only concrete evaluation or Lean kernel replay constitutes a semantic witness.
- **G1 Transitive Compiled `@[csimp]` Attestation (Closed)**: Exact per-module `global:` / `scoped:<ns>:` entries from `ZygoteWorker.lean` (`Lean.Compiler.CSimp.ext.ext.getModuleEntries`) bind module CAS keys (`compute_module_cas_key_pair_with_dynlibs_and_csimp`), portable `.tlpack` exports (`is_portable_artifact` + `build_cone_export_filter`), `build`/`ci-verify`/`pr-verify` automatic zero-env `transitive_csimp_posture_digest` + `kernel_policy_digest`, and `VerificationReceipt` (`transitive_csimp_posture_digest`) across both workspace and `.lake/packages/*` external `.olean` dependencies; tampered or unparseable `thm:csimp_posture` CAS metadata blobs fail closed (`tests/p5_g1_csimp_posture.rs`).
- **Stage B Queued Follow-Ups (Cross-Module)**: Forwarding `project_dir` in MCP `turbo_audit_spec`, native diagonal seeding inside `fast_check.rs`, and two-sided `MetaGateSpec` / `CveSubspec` Lean gate tests.
- **Git Runtime Prerequisite (`Git >= 2.46`)**: `pr-verify`, `ci-verify`, and Git-backed Rust integration tests enforce `Git >= 2.46` (`trusted_tools::MIN_GIT`) to mitigate Git worktree/submodule CVEs. On hosts whose system `/usr/bin/git` is older (e.g. `2.43.x`), point `TURBO_LEAN_GIT` at a Git `>= 2.46` binary; `audit-spec` and `tests/audit_spec_cli.rs` run standalone without invoking `git`.

### What this section is not

Model matrices, Best-of-k tables, Empirical-Bayes priors, and warm-pool counts were campaign notes that never became the method. A future campaign that wants a race or a telemetry sink says so in its own document. Select models from what is healthy at dispatch time.
