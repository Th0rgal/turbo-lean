# `turbo-lean` Architecture Decisions (`roadmap/ARCHITECTURE_DECISIONS.md`)

> **Canonical decisions through `c1fe38dc` (#776).** The original baseline is `559cef1` (#761).
> **Companion Documents**: [`ROADMAP.md`](./ROADMAP.md) (4-Program Strategic Roadmap & Promotion Gates `G0`–`G7`), [`OPEN_CHALLENGES.md`](./OPEN_CHALLENGES.md) (`TL-01`..`TL-20` executable autoresearch challenges), [`VALIDATION_CONTRACTS.md`](./VALIDATION_CONTRACTS.md) (`V1`–`V5`), [`docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), and [`benchmarks/scoreboard.json`](../benchmarks/scoreboard.json).

---

## ADR-001: Five-Layer Conceptual Architecture

`turbo-lean` targets a five-layer separation so that heuristic optimization and autonomous search can never silently weaken verification semantics or expand the Trusted Computing Base (TCB):

| Layer | Name | Role & Mutability | Primary Artifacts in `turbo-lean` |
| :--- | :--- | :--- | :--- |
| **L1** | **`SPECIFICATION`** | Machine-checkable semantic contracts, invariants, and fail-closed security obligations. Changes require explicit Spec Briefs and independent audit. | [`roadmap/VALIDATION_CONTRACTS.md`](./VALIDATION_CONTRACTS.md), [`docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), [`lean/TurboLean/Spec.lean`](../lean/TurboLean/Spec.lean), [`lean/TurboLean/PolicyGates.lean`](../lean/TurboLean/PolicyGates.lean) |
| **L2** | **`REFERENCE`** | Simple, obviously correct executable baselines and upstream ground-truth oracles against which optimized paths are differentially tested. | Upstream `leanprover/lean4` (`v4.36.0`) `lake` / `Kernel.Environment.replay` / `leanchecker`, [`lean/TurboLean/Inspector.lean`](../lean/TurboLean/Inspector.lean), [`lean/TurboLean/StatementHash.lean`](../lean/TurboLean/StatementHash.lean) |
| **L3** | **`CERTIFICATION`** | Zero-trust verification gates, kernel axiom audits, cryptographic receipts, and Lean-to-upstream soundness bridges. Never trusts L4 or L5 without proof/replay. | [`crates/turbo-lean/src/receipt.rs`](../crates/turbo-lean/src/receipt.rs), [`crates/turbo-lean/src/pr_verify.rs`](../crates/turbo-lean/src/pr_verify.rs), [`lean/TurboLean/Proofs/AxiomAudit.lean`](../lean/TurboLean/Proofs/AxiomAudit.lean), [`verification/con-leche-bridge/`](../verification/con-leche-bridge/), [`scripts/ci_verify.sh`](../scripts/ci_verify.sh) |
| **L4** | **`OPTIMIZED IMPLEMENTATION`** | Production Rust/Lean fast paths (parallel DAG scheduling, CAS/TLCP v1 packs, import-cone caching, CoW zygote workers, streaming kernel bridges). Must preserve L1 observable contracts. | [`crates/turbo-lean/src/module_builder/`](../crates/turbo-lean/src/module_builder/), [`crates/turbo-lean/src/db.rs`](../crates/turbo-lean/src/db.rs), [`crates/turbo-lean/src/pack/`](../crates/turbo-lean/src/pack/), [`crates/turbo-lean/src/shm_cache.rs`](../crates/turbo-lean/src/shm_cache.rs), [`crates/turbo-lean/src/zygote/`](../crates/turbo-lean/src/zygote/), [`crates/turbo-lean/src/kernel.rs`](../crates/turbo-lean/src/kernel.rs) |
| **L5** | **`RESEARCH`** | Untrusted accelerators, experimental alternative kernels, speculative cut planners, and autoresearch challenge candidates (`TL-01`..`TL-20`). Strictly isolated behind L3 fail-closed gates. | [`plugins/`](../plugins/), [`crates/turbo-lean/src/fast_check.rs`](../crates/turbo-lean/src/fast_check.rs), `--kernel alien` / `both-alien` experimental paths, [`roadmap/OPEN_CHALLENGES.md`](./OPEN_CHALLENGES.md) |

**Invariants across layers**:
1. **No upward trust**: L3 never accepts an L4 or L5 optimization without either a kernel-checked proof/replay or a deterministic equivalence witness against L2.
2. **Fail-closed fallback**: Any L5 crash, timeout, schema violation, or digest mismatch must fail closed on trusted paths (`ci-verify`, `pr-verify`, `build --audit`) or fall back cleanly to L2/L4 on speculative paths (`agent-step`, `fast-check`).
3. **Separate measurement regimes**: Performance receipts must never conflate `cold`, `warm`, `incremental`, `audited`, and `kernel_only` wall-clock numbers.

---

## ADR-002: Subsystem Stability Classification

Every core `turbo-lean` subsystem is classified into one of three maturity tiers:
- **`Stable`**: Frozen observable contract, comprehensive regression suite, trusted on production/CI paths; changes require backwards-compatible receipt/API discipline.
- **`Candidate`**: Functional and benchmarked on real corpora, but retains open correctness obligations, monolithic coupling, or incomplete structural proofs before promotion to `Stable`.
- **`Experimental`**: Active research or opt-in path; forbidden as a sole trust anchor on CI/PR paths until all promotion gates pass.

| Subsystem | Primary Source Path(s) | Layer | Stability | Observable Contract & Current Status |
| :--- | :--- | :--- | :--- | :--- |
| **`dag`** | [`crates/turbo-lean/src/module_builder/dag.rs`](../crates/turbo-lean/src/module_builder/dag.rs) | L4 | **`Candidate`** | Topological module build/replay scheduling with overlap and per-worker `LEAN_NUM_THREADS` capping. #766 checks plan admission. See ADR-005 for remaining proof obligations. |
| **`dep_cone`** | [`crates/turbo-lean/src/module_builder/dep_cone.rs`](../crates/turbo-lean/src/module_builder/dep_cone.rs) | L4 | **`Candidate`** | Transitive import-cone hashing and TLCP v1 32 MiB zstd pack shard bundling (`#760`, `#758`). Soundness of invalidation closure targeted by `TL-02`. |
| **`freshness`** | [`crates/turbo-lean/src/module_builder/freshness.rs`](../crates/turbo-lean/src/module_builder/freshness.rs), [`crates/turbo-lean/src/lake_build/freshness.rs`](../crates/turbo-lean/src/lake_build/freshness.rs) | L4 | **`Candidate`** | Import-cone and file-digest freshness checks; avoids redundant `statx`/opens (`p4_h3_import_cone_cache.json`). Monolithic (~409 KB + ~303 KB); needs pure policy trait split. |
| **`publish`** | [`crates/turbo-lean/src/module_builder/publish.rs`](../crates/turbo-lean/src/module_builder/publish.rs) | L4 | **`Candidate`** | Atomic artifact publication and `"local_unaudited"` vs `"trusted"` CAS isolation (`#751`). Monolithic (~389 KB); targeted for `TL-07` verified CAS materialization. |
| **`db`** | [`crates/turbo-lean/src/db.rs`](../crates/turbo-lean/src/db.rs) | L4 | **`Stable`** | BLAKE3 content-addressed blob/action store, `is_non_package_lake_build_path` security boundary, HMAC replay stamps, and uncompressed sidecar safety (`#743`). #768 serializes SQLite bootstrap and avoids check shard hit writes. [#771](../benchmarks/sqlite_startup_768.json) demonstrates fewer lock failures on interrupted startup only. Shared throughput remains open. |
| **`shm_cache`** | [`crates/turbo-lean/src/shm_cache.rs`](../crates/turbo-lean/src/shm_cache.rs) | L4 | **`Candidate`** | Advisory shared-memory import-cone and digest cache; non-blocking (advisory `sync_all` removed in `#743`). Must always remain strictly advisory over `db` truth. |
| **`zygote`** | [`crates/turbo-lean/src/zygote/`](../crates/turbo-lean/src/zygote/), [`crates/turbo-lean/src/zygote.rs`](../crates/turbo-lean/src/zygote.rs) | L4 | **`Candidate`** | Copy-on-Write (`fork`) multi-agent worker pool (`p5_cow_zygote_pool.json`: 73.4%–91.0% RAM savings, 14.86 ms p95 warm edit at N=8). Untrusted cut shard bwrap sandboxing (`#728`) remains open. |
| **`check`** | [`crates/turbo-lean/src/check/`](../crates/turbo-lean/src/check/), [`crates/turbo-lean/src/check.rs`](../crates/turbo-lean/src/check.rs) | L4 | **`Stable`** | Single-file, single-declaration, directory, and `agent-step` checking with kernel statement-hash pinning and subgoal-cut implication verification (`#725`). |
| **`pr_verify`** | [`crates/turbo-lean/src/pr_verify.rs`](../crates/turbo-lean/src/pr_verify.rs) | L3 | **`Stable`** | Fail-closed PR verification with `--base` policy isolation, `--disallow-statement-changes`, protected-path guards, and negative-control hygiene fixtures (`#759`). Monolithic coupling slated for trait extraction (`TL-13`). |
| **`receipt`** | [`crates/turbo-lean/src/receipt.rs`](../crates/turbo-lean/src/receipt.rs) | L3 | **`Stable`** | `VerificationReceipt` (`schema_version = 2`), domain-separated `compute_receipt_blake3`, optional Ed25519 `ed25519-v1` signing, and offline `verify-receipt`. #764 adds optional Alien export provenance (ADR-006). |
| **`kernel`** | [`crates/turbo-lean/src/kernel.rs`](../crates/turbo-lean/src/kernel.rs) | L3 / L5 | **`Experimental`** *(for `alien`/`con-leche`)* / **`Stable`** *(for `standard`)* | Pluggable kernel engine router (`standard`, `auto`, `con-leche`, `both`, `alien`, `both-alien`). `standard` is `Stable`; `con-leche` and `alien` streaming/caching (`#755`, `#761`) are `Experimental` pending independent validation and full-path evidence. |
| **`cache_sync`** | [`crates/turbo-lean/src/cache_sync.rs`](../crates/turbo-lean/src/cache_sync.rs), [`crates/turbo-lean/src/pack/http_sync.rs`](../crates/turbo-lean/src/pack/http_sync.rs) | L4 | **`Candidate`** | Remote CAS push/pull with transient retries on idempotent requests (#762), `tlpack` delta packs (`p5_delta_tlpack.json`: 96.97% archive byte reduction), and `lean.ci` sync. Requires trusted-CAS-only push enforcement and attestation binding. |

---

## ADR-003: Frozen Observable Contracts

Autoresearch and engineering optimizations in L4/L5 may freely change internal data structures, concurrency, and algorithms, **provided they preserve these frozen observable contracts**:

1. **CLI & Exit-Code Sovereignty**:
   - `turbo-lean build` is **fast-local by default** (isolated `"local_unaudited"` CAS, 0 HMAC stamps, 0 `"trusted"` CAS writes); trusted build and verification paths require kernel checks and fail closed. Cache publication requires trusted provenance.
   - Explicit `--kernel con-leche`, `--kernel both`, and `--kernel both-alien` fail closed (non-zero exit, no verified receipt) on unavailable/incompatible binaries or digest mismatches; standalone `--kernel alien` is forbidden on trusted CI/PR paths.
2. **Base-Ref Policy Isolation**:
   - In `pr-verify` and `ci-verify --base <ref>`, security policy (`[kernel] engine`, protected paths, axiom allowlists) is read strictly from `--base`, never from an untrusted PR checkout.
3. **Receipt & Cache-Key Domain Separation**:
   - `VerificationReceipt` (`schema_version = 2`) binds `kernel_engine`, `lean_toolchain`, and kernel revision/binary digest inside `compute_receipt_blake3` and optional `ed25519-v1` signatures. #764 binds the export extension when present. Require positive provenance evidence for export claims (ADR-006).
4. **Zero-Trust Axiom & Hygiene Gate**:
   - `0 sorryAx`, `0 native_decide` (`Lean.ofReduceBool`/`Lean.ofReduceNat`), `0 trustCompiler`, `0` unpinned `@[extern]`/`@[implemented_by]`/`@[csimp]`, and `0` non-standard axioms outside `{propext, Quot.sound, Classical.choice}`.
5. **No-Silent-Downgrade CAS Boundary**:
   - Untrusted/local builds can read from `"trusted"` CAS (`#758`), but `"trusted"` CAS and `cache push` may only be populated by full kernel-replayed verified runs.

---

## ADR-004: Closing the Proxy-Scalar Gap & Extracting Pure Policy Traits

### 1. The Proxy-Scalar Gap (`PolicyGates.lean` & `Spec.lean`)
Currently, [`lean/TurboLean/PolicyGates.lean`](../lean/TurboLean/PolicyGates.lean) and [`lean/TurboLean/Spec.lean`](../lean/TurboLean/Spec.lean) export pure C-ABI gates (`turbo_spec_*`) such as `verifyDagScheduleStep`, `verifyModuleCacheKey`, `verifyModuleArtifactSet`, and `verifyStaticLakeConfig`. While these gates are kernel-verified with `0 sorryAx` and zero hand-written C fallbacks, they accept **pre-computed booleans and scalar counts computed in Rust** (e.g., `toolchainMatch`, `argsMatch`, `inDegree`, `completedDeps`) rather than operating over the actual structural DAG, artifact manifest, or cache-key inputs.

**Decision**:
- Do **not** add new boolean-proxy `MetaGateSpec` theorems.
- Evolve critical policy decisions from boolean proxies to **structural decision functions** over compact canonical representations (edge lists, normalized paths, canonical key tuples, partition manifests), backed by Lean proofs and differential Rust/Lean property tests (`TL-04`, `TL-07`, `TL-13`).

### 2. Monolithic Rust Coupling & Pure Policy Trait Extraction
Several critical Rust files currently interleave pure algorithmic policy with filesystem I/O, process spawning, SQLite/CAS persistence, and CLI orchestration:
- [`crates/turbo-lean/src/module_builder/dag.rs`](../crates/turbo-lean/src/module_builder/dag.rs) (~592 KB)
- [`crates/turbo-lean/src/module_builder/freshness.rs`](../crates/turbo-lean/src/module_builder/freshness.rs) (~409 KB)
- [`crates/turbo-lean/src/module_builder/publish.rs`](../crates/turbo-lean/src/module_builder/publish.rs) (~389 KB)
- [`crates/turbo-lean/src/module_builder.rs`](../crates/turbo-lean/src/module_builder.rs) and [`crates/turbo-lean/src/pr_verify.rs`](../crates/turbo-lean/src/pr_verify.rs)

Because policy and side effects are tightly coupled, autonomous optimization agents cannot safely swap a scheduling, invalidation, or materialization algorithm without risking I/O or security regressions.

**Decision**:
- Extract **pure, deterministic, side-effect-free Rust policy traits** (`DagSchedulerPolicy`, `InvalidationClosurePolicy`, `MaterializationPolicy`, `PrVerifyPolicy`) before opening broad autoresearch competition on those subsystems (`TL-13`).
- Host I/O remains in thin, audited adapters (`host_effects.rs`, `db.rs`, `receipt.rs`); candidate implementations only implement the pure trait and are tested against the L2 reference implementation and L1 Lean specification.

---

## ADR-005: Three Planned Certified Vertical Slices

Rather than attempting a monolithic whole-tool verification, `turbo-lean` will prove **three high-leverage vertical slices** end-to-end from Lean specification (`L1`) through certified/verified implementation (`L4`) with mechanical differential and receipt binding (`L3`):

| Slice | Challenge ID(s) | Scope | Formal Obligation |
| :--- | :--- | :--- | :--- |
| **Slice 1** | [`TL-04`](./OPEN_CHALLENGES.md#tl-04) | **Certified DAG Scheduler** | Prove topological validity, deadlock freedom, completion monotonicity, and deterministic tie-breaking over structural module graphs (replacing the boolean-scalar `verifyDagScheduleStep` proxy). |
| **Slice 2** | [`TL-07`](./OPEN_CHALLENGES.md#tl-07) *(or [`TL-02`](./OPEN_CHALLENGES.md#tl-02))* | **Verified CAS Materialization** *(or **Invalidation Closure**)* | Either (`TL-07`) prove atomic staging, BLAKE3 integrity binding, and `"local_unaudited"`/`"trusted"` non-interference during CAS materialization, or (`TL-02`) prove soundness and completeness of transitive dependency-cone invalidation and early cutoff. |
| **Slice 3** | [`TL-16`](./OPEN_CHALLENGES.md#tl-16) / [`TL-17`](./OPEN_CHALLENGES.md#tl-17) | **Proved Kernel Primitive** | Certify core alternative-kernel primitives — WHNF/definitional equality reduction (`TL-16`) and sparse `.olean` binary decoding / constant-closure validation (`TL-17`) — grounded in upstream `leanprover/con-leche` without shadow namespaces. |

**Implementation boundary at `5e011cb9`**

- Slice 1. [#766 admission contract](../docs/specs/DAG_SCHEDULE_SPEC_CARD.md) proves uniqueness, coverage and dependency order in the Lean list model. Rust still extracts edges, checks coverage and calls the scalar gate per edge. Both weighted and fallback orders face validation. Dispatch readiness, Rust/Lean equivalence and measured speed remain outside that proof.
- Slice 3. [#765](../lean/TurboLean/Checker/ClosedSubst.lean) proves `substFast_eq` and `inst0Fast_eq` against ConLeche. The [microbenchmark](../benchmarks/closed_subst_receipt.json) includes open and absent arguments. It cannot certify WHNF, DefEq, binary decoding or a deployed checker.

---

## ADR-006: PR #761 (`559cef1`) Blocking Correctness Obligations (`B1`–`B3`)

**Decision.** #761 recorded warm export savings and cold regressions (see [Program D](./ROADMAP.md#program-d--alternative-kernel-tl-16tl-20)). #764 (`3c729f5`) implemented the three mitigations below. Alien remains experimental. Keep standard replay authoritative on trusted paths.

| #761 defect | Implementation at #771 | Trust and evidence still needed for G1 |
| --- | --- | --- |
| B1 accepted nonempty NDJSON | [kernel.rs](../crates/turbo-lean/src/kernel.rs) authenticates the BLAKE3 content digest with HMAC-SHA256 under a key context covering exporter SHA-256, format, ordered search path, roots and closure. An absent export misses, an unsafe node key disables caching, and an existing export with missing or invalid manifest or changed bytes fails closed. Alien rechecks hits. | Trust the exporter, stable inputs during export and private node secret outside the workspace. Authentication proves integrity under those assumptions. It cannot establish exporter semantics. Test stale/swapped payloads and forged manifests. |
| B2 chose the first file per path | The first search directory containing `Pkg/` or `Pkg.olean` owns the package. Missing requested roots and invalid entries fail closed. The digest covers sorted visible compiled paths and content, including unused modules. | Check resolution differentially against pinned Lean across shadowed packages, missing roots and non-UTF-8 paths. A conservative scan alone cannot prove equivalence. |
| B3 omitted export identity | [receipt.rs](../crates/turbo-lean/src/receipt.rs) binds `exporter_digest`, `export_format`, `resolved_closure_digest`, `ndjson_digest` and `partition_count` under `alien-export-v1` in the v2 digest and optional Ed25519 signature. One partition uses its content digest. Multiple partitions commit to ordered root groups and digests via BLAKE3 of compact JSON. | This is a commitment plus count. The literal TL-12 `partition_manifest` is absent. Offline validation checks the extension as a group when present. Legacy absence can still verify. Require the extension and independently check partition coverage before claiming full provenance. |

Use the [trusted-base assumptions](../docs/TRUSTED_BASE.md#alien-export-cache), [CLI tamper tests](../crates/turbo-lean/tests/pluggable_kernel_cli.rs) and kernel/receipt unit tests as the starting evidence. Keep G1 open for independent contract review, negative controls and a reproducible authenticated rerun. A valid digest alone establishes neither signer identity nor semantic agreement.

---

## ADR-007: Ecosystem & Repository Boundaries

Stale assumptions in older roadmap documents (`roadmap/GOALS.md`, `roadmap/HORIZONS.md`) treated `LeanNative` as an embedded directory inside `turbo-lean`. That split is complete. The canonical ecosystem boundaries are:

| System / Repository | Ownership & Responsibility | Interface Boundary with `turbo-lean` |
| :--- | :--- | :--- |
| **`Th0rgal/turbo-lean`** *(this repo)* | Incremental Lean 4 build engine, CAS/TLCP packs, multi-agent CoW `zygote` pool, `fast-check`, `pr-verify`/`ci-verify`, `VerificationReceipt`, and pluggable kernel routing (`standard`, `con-leche`, `alien`). | CLI, JSON/MCP APIs, `VerificationReceipt` (`schema_version = 2`), `TLCP v1` / `tlpack` archives, JSONL-stdio plugin protocol. |
| **[`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native)** *(standalone)* | Verified native/SIMD/GPU/TPU compiler (`LCNF → LNIR`, `LLVM`/`PTX`/`Metal`/`StableHLO` emitters, `HeapObj` ABI proofs, upstream `lean-mlir`/`LNSym`/`sail-riscv-lean` bridges, and `C1`–`C4` differential conformance). | **Separate repository** (split landed at `lean-native@9d700f83d463`, cleaned up in `#665`). `turbo-lean` does not host `LeanNative` source or compiler challenges (`A4`, `A5`, `B3`–`B5`). |
| **`lean-sys`** | Low-level Lean 4 systems primitives (mmap, POSIX IPC, store/hash bindings) consumed as a pinned dependency (`crates/turbo-lean/build_support/leansys_pin.rs`). | Pinned C-ABI (`leansys_*` exports) checked by `leansys_pin_gate` tests. |
| **`Maxwell`** | Generic autonomous formal-verification and research execution methodology (certified search, wave execution, fail-closed `audit-spec` oracles). | Consumes `turbo-lean` CLI/MCP oracles and `roadmap/OPEN_CHALLENGES.md`; **Goals & Contracts never depend on Maxwell orchestration heuristics**. |
| **`lean.ci`** | Managed ephemeral verification & benchmark compute infrastructure running clean N=5 Latin-square receipts and remote CAS hydration. | Invokes `turbo-lean ci-verify`, `build --audit`, and `cache push/pull`; produces committed hardware receipts in `benchmarks/`. |
| **`Orb`** | Fleet control plane, governed compute provisioning, and mission coordination across projects. | Orchestrates `lean.ci` VMs and agent missions; strictly outside `turbo-lean`'s TCB and runtime dependencies. |

---

## ADR-008 Evidence boundaries

**Decision.** Preserve the scope of each observation when passing results between Maxwell, Orb and lean.ci. Keep candidate code outside the trusted evaluator. An independent evaluator checks the pinned inputs, implementation revision, command, policy and actual outputs before reporting a result. Missing evidence leaves the corresponding gate open.

| Observation | Supported conclusion | Further evidence required |
| --- | --- | --- |
| [Challenge runner](../scripts/challenge_gate.py) reports `focused_pass` or `pin_sync_pass` | One selected test passed or a particular pin check succeeded. | Bind the proposed implementation to the frozen contract, exercise negative controls and evaluate the full verification gate. A dry run supplies no result. |
| [Trace verifier](../scripts/bench_agent_trace.py) accepts a corpus-bound trace | The workload matches the pinned corpus and dispatch specification. | Retain per-slot source and dependency identities, outcome, output ownership and semantic observations. Check invalid edits, repairs and pollution probes. Include rejected work and retries in the batch clock. |
| A clean artifact is copied back and successfully imported | The restored bytes can be imported in that environment. | Exercise the actual build driver on the edit and revert path before claiming invalidation or regeneration. Compare with clean outputs and source behavior. |
| A CI retry succeeds | The observed attempt succeeded within its recorded scope. | Bind reused and rerun checks to the same revision and policy. Report first submission to usable green separately from summed job time. Require independent replay and reject contradictory diagnostics before trusting an audit result. |

These rules describe promotion evidence. They do not change production receipt compatibility or grant authority to a research runner.

---

## ADR-009 Incremental rebuild coverage

**Proposed decision for TL-02.** A producer may propose a rebuild set. An independent validator must require every dirty root and propagate from every required module to each importer unless the evaluator establishes that the importer's complete observable input remained unchanged. A missing witness requires propagation. Missing graph coverage, unresolved identities or unknown global inputs require conservative reconstruction or refusal. Keep every independently dirty root even when all of its incoming edges admit a cutoff.

Compare the dependency as seen by each consumer. For direct imports between Lean `module` files, the [visibility and artifact selectors](../crates/turbo-lean/src/module_builder/freshness.rs) distinguish public, meta and full views. Repeated imports require the strongest view. If either endpoint uses the legacy non-`module` system, require the full view. Target settings can also require the full view. A public digest alone cannot justify skipping an `import all` consumer. The [private edit regression](../crates/turbo-lean/tests/pillar1_module_early_cutoff.rs) changes `secretHelper` from 42 to 99. A public consumer must still lack access, while the old full-view proof must fail on the changed definition.

Account for transitive observations. Suppose B imports A and C imports B. If C can observe more of A than B can, equality for B alone cannot justify cutting off C. Represent the additional observation as a dependency from A to C or independently establish that the comparison already covers it. Otherwise retain C for rebuild.

The trusted evaluator owns old and new graph extraction, import resolution, edit classification, view selection, host inputs, configuration and toolchain identity. It must cover removed edges and changed resolution as well as additions. The producer cannot certify its own omissions. A proof of closure on supplied edges leaves these extraction obligations open. Confirm that the actual builder, shard cache and persistent environment use the validated decision before claiming product coverage.

A safe superset can waste work. Compare against the least required set for the same witnesses and against clean builds for actual semantics. Keep the existing TL-02 differential, proof and timing gates. This proposal grants no scope extension or cache authority.

---

## ADR-010 Independent inventory authority for TL-07

**Proposed decision.** Before staging, publication and reuse, require an independent evaluator to derive the complete output inventory from current keyed inputs and versioned policy. Bind source and dependency resolution, declared inputs, effective targets and facets, toolchain, environment, platform and trust domain. Bind varying optional selections to action identity. Neither a directory walk nor a producer manifest may decide what belongs.

For every required or selected destination, establish one canonical in-tree path, owner, role, companion requirements and current production or validated reuse evidence. Include dependency and project records where justified. Require exact one-to-one agreement with offered rows and verify sizes, BLAKE3 digests, permissions and provenance. Distinct authorized paths may share bytes. Reject competing owners even for identical bytes. Exclude demonstrably unrelated files before any staging effects and preserve their bytes, permissions and links. Refuse ambiguous overlap.

**Why independent inputs matter.** The #785 Lean theorem concerns supplied requests and facts. Rust calls scalar gates and checks the plan against supplied data. The forward argument depends on faithful projection, ABI and gate behavior. Removing a destination from both requests and plan can leave coverage satisfied. Retain the authoritative requests and unambiguous observations outside the proposer. Bind them to the same snapshot, validate the exact returned operations and recheck physical identity, bytes and mode eligibility through installation. Prevent unaudited writes from gaining trusted authority. Local unaudited lookup can read eligible trusted entries. Require the applicable replay before accepting reuse.

**Distinguishing controls at `ec56eab4`.** Compare independent empty-target leader misses at the same in-tree project path with identical keyed inputs, trusted invocation without audit, fresh audited A artifacts and all live checks passing. Assume stable ordinary files and successful ingestion and fresh publication. No source, import, facet or declared input covers M. Adding only `.lake/build/ir/M.c.hash` can add a published destination under the same key. Require unchanged authorized rows and an untouched leftover. A declared directory input selecting it invalidates the comparison.

Separately inherit that hash and `lib/lean/M.trace` under the build root with explicit null outputs and no M.c. Both can enter the action. On a writing restore installing both, trace cleanup can delete the listed hash. The lone hash lacks that trigger. Conversely, for checked M with optional C, the orphan hash blocks the freshness shortcut even with null outputs. Fallback does not guarantee repair. This conditional analysis establishes neither origin nor observed semantic impact.

**Success and failure.** Authorize obsolete companion deletions independently before writing. Reject any conflict with admitted outputs. Omission alone grants no deletion rights. Verify every survivor after cleanup through return. Require exclusive ownership, private staging and recoverable atomic publication or refuse writes. Inject interruption after the first rename and require no visible partial success or false installation records. A final database transaction alone cannot guarantee filesystem isolation.

Keep all TL-07 proof, differential, failure and performance gates and prior negative results. Require independent review of the exact revision before adoption. This proposal grants no certification, trust or promotion change.
