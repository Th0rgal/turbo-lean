# `turbo-lean` Architecture Decisions (`roadmap/ARCHITECTURE_DECISIONS.md`)

> **Status**: Canonical Architecture Decision Document (base commit `559cef1`, PR #761).
> **Companion Documents**: [`ROADMAP.md`](./ROADMAP.md) (4-Program Strategic Roadmap & Promotion Gates `G0`–`G7`), [`OPEN_CHALLENGES.md`](./OPEN_CHALLENGES.md) (`TL-01`..`TL-20` executable autoresearch challenges), [`VALIDATION_CONTRACTS.md`](./VALIDATION_CONTRACTS.md) (`V1`–`V5`), [`docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md), and [`benchmarks/scoreboard.json`](../benchmarks/scoreboard.json).

---

## ADR-001: Five-Layer Conceptual Architecture

`turbo-lean` enforces a strict five-layer separation so that heuristic optimization and autonomous search can never silently weaken verification semantics or expand the Trusted Computing Base (TCB):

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
| **`dag`** | [`crates/turbo-lean/src/module_builder/dag.rs`](../crates/turbo-lean/src/module_builder/dag.rs) | L4 | **`Candidate`** | Topological module build/replay scheduling with overlap and per-worker `LEAN_NUM_THREADS` capping. Monolithic (~592 KB); slated for pure scheduler trait extraction and `TL-04` certified vertical slice. |
| **`dep_cone`** | [`crates/turbo-lean/src/module_builder/dep_cone.rs`](../crates/turbo-lean/src/module_builder/dep_cone.rs) | L4 | **`Candidate`** | Transitive import-cone hashing and TLCP v1 32 MiB zstd pack shard bundling (`#760`, `#758`). Soundness of invalidation closure targeted by `TL-02`. |
| **`freshness`** | [`crates/turbo-lean/src/module_builder/freshness.rs`](../crates/turbo-lean/src/module_builder/freshness.rs), [`crates/turbo-lean/src/lake_build/freshness.rs`](../crates/turbo-lean/src/lake_build/freshness.rs) | L4 | **`Candidate`** | Import-cone and file-digest freshness checks; avoids redundant `statx`/opens (`p4_h3_import_cone_cache.json`). Monolithic (~409 KB + ~303 KB); needs pure policy trait split. |
| **`publish`** | [`crates/turbo-lean/src/module_builder/publish.rs`](../crates/turbo-lean/src/module_builder/publish.rs) | L4 | **`Candidate`** | Atomic artifact publication and `"local_unaudited"` vs `"trusted"` CAS isolation (`#751`). Monolithic (~389 KB); targeted for `TL-07` verified CAS materialization. |
| **`db`** | [`crates/turbo-lean/src/db.rs`](../crates/turbo-lean/src/db.rs) | L4 | **`Stable`** | BLAKE3 content-addressed blob/action store, `is_non_package_lake_build_path` security boundary, HMAC replay stamps, and uncompressed sidecar safety (`#743`). |
| **`shm_cache`** | [`crates/turbo-lean/src/shm_cache.rs`](../crates/turbo-lean/src/shm_cache.rs) | L4 | **`Candidate`** | Advisory shared-memory import-cone and digest cache; non-blocking (advisory `sync_all` removed in `#743`). Must always remain strictly advisory over `db` truth. |
| **`zygote`** | [`crates/turbo-lean/src/zygote/`](../crates/turbo-lean/src/zygote/), [`crates/turbo-lean/src/zygote.rs`](../crates/turbo-lean/src/zygote.rs) | L4 | **`Candidate`** | Copy-on-Write (`fork`) multi-agent worker pool (`p5_cow_zygote_pool.json`: 73.4%–91.0% RAM savings, `< 15 ms` p95 warm edit). Untrusted cut shard bwrap sandboxing (`#728`) remains open. |
| **`check`** | [`crates/turbo-lean/src/check/`](../crates/turbo-lean/src/check/), [`crates/turbo-lean/src/check.rs`](../crates/turbo-lean/src/check.rs) | L4 | **`Stable`** | Single-file, single-declaration, directory, and `agent-step` checking with kernel statement-hash pinning and subgoal-cut implication verification (`#725`). |
| **`pr_verify`** | [`crates/turbo-lean/src/pr_verify.rs`](../crates/turbo-lean/src/pr_verify.rs) | L3 | **`Stable`** | Fail-closed PR verification with `--base` policy isolation, `--disallow-statement-changes`, protected-path guards, and negative-control hygiene fixtures (`#759`). Monolithic coupling slated for trait extraction (`TL-13`). |
| **`receipt`** | [`crates/turbo-lean/src/receipt.rs`](../crates/turbo-lean/src/receipt.rs) | L3 | **`Stable`** | `VerificationReceipt` (`schema_version = 2`), domain-separated `compute_receipt_blake3`, optional Ed25519 `ed25519-v1` signing, and offline `verify-receipt`. Open obligation `B3` for `alien` NDJSON export provenance. |
| **`kernel`** | [`crates/turbo-lean/src/kernel.rs`](../crates/turbo-lean/src/kernel.rs) | L3 / L5 | **`Experimental`** *(for `alien`/`con-leche`)* / **`Stable`** *(for `standard`)* | Pluggable kernel engine router (`standard`, `auto`, `con-leche`, `both`, `alien`, `both-alien`). `standard` is `Stable`; `con-leche` and `alien` streaming/caching (`#755`, `#761`) are `Experimental` pending `B1`–`B3` closure and direct `.olean` integration. |
| **`cache_sync`** | [`crates/turbo-lean/src/cache_sync.rs`](../crates/turbo-lean/src/cache_sync.rs), [`crates/turbo-lean/src/pack/http_sync.rs`](../crates/turbo-lean/src/pack/http_sync.rs) | L4 | **`Candidate`** | Remote CAS push/pull, `tlpack` delta packs (`p5_delta_tlpack.json`: 96.97% archive byte reduction), and `lean.ci` sync. Requires trusted-CAS-only push enforcement and attestation binding. |

---

## ADR-003: Frozen Observable Contracts

Autoresearch and engineering optimizations in L4/L5 may freely change internal data structures, concurrency, and algorithms, **provided they preserve these frozen observable contracts**:

1. **CLI & Exit-Code Sovereignty**:
   - `turbo-lean build` is **fast-local by default** (isolated `"local_unaudited"` CAS, 0 HMAC stamps, 0 `"trusted"` CAS writes); `turbo-lean build --audit`, `ci-verify`, `pr-verify`, `audit-spec --kernel`, and `cache push` are strictly kernel-replayed and fail closed.
   - Explicit `--kernel con-leche`, `--kernel both`, and `--kernel both-alien` fail closed (non-zero exit, no verified receipt) on unavailable/incompatible binaries or digest mismatches; standalone `--kernel alien` is forbidden on trusted CI/PR paths.
2. **Base-Ref Policy Isolation**:
   - In `pr-verify` and `ci-verify --base <ref>`, security policy (`[kernel] engine`, protected paths, axiom allowlists) is read strictly from `--base`, never from an untrusted PR checkout.
3. **Receipt & Cache-Key Domain Separation**:
   - `VerificationReceipt` (`schema_version = 2`) binds `kernel_engine`, `lean_toolchain`, and kernel revision/binary digest inside `compute_receipt_blake3` and optional `ed25519-v1` signatures. Once `B3` closes, `alien`/`both-alien` receipts must also bind exporter digest, export format, resolved `.olean` closure digest, NDJSON digest, and partition manifest.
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

---

## ADR-006: PR #761 (`559cef1`) Blocking Correctness Obligations (`B1`–`B3`)

Audit of PR #761 (`559cef1`, *stream and CAS-cache `leanexport` NDJSON with parallel multi-main partitioning*) confirmed genuine warm-path wins (**1.68×** warm 28-mod `ci-verify`, **2.53×** warm `Spec.lean`, and full 29-mod multi-`main` compatibility), but also surfaced a **cold-path regression** (**+6.44%** slower cold `ci-verify` at 90.30 s vs 84.83 s; **+28.94%** slower cold `Spec.lean` at 39.22 s vs 30.42 s) and **three blocking correctness obligations** that must be closed before `--kernel alien`/`both-alien` NDJSON caching can advance out of `Experimental` (see `TL-12` and Gate `G1`):

1. **`B1` — Unbound Cached NDJSON Warm Hit**:
   - *Defect*: Warm cache hits check only that the cached NDJSON file is a non-empty regular file (`alien.accepts(cached_ndjson)`), without cryptographically binding the cached artifact to the requested `.olean` snapshot, exporter binary identity, and export semantics (`cached_ndjson = export(requested_snapshot, exporter_identity, semantics)`).
   - *Required Fix*: Key and verify cached NDJSON blobs by `BLAKE3(exporter_bin_sha256 || export_format_version || sorted_resolved_olean_closure_digests || partition_roots || semantics_flags)` and re-verify the cached NDJSON content digest before replay.
2. **`B2` — Non-Equivalent Multi-Root Path Resolution (`winning.entry(rel).or_insert(path)`)**:
   - *Defect*: First-file-wins map insertion across search roots is not equivalent to Lean's package-root search resolution, and silently skips missing or non-UTF-8 entries rather than failing closed when any requested root fails to resolve.
   - *Required Fix*: Mirror Lean's exact ordered `LEAN_PATH` / package-root resolution semantics, reject non-UTF-8 or unresolved roots fail-closed, and add differential tests against `lake env lean` search resolution.
3. **`B3` — Incomplete `VerificationReceipt` Provenance for `alien` / `both-alien`**:
   - *Defect*: `VerificationReceipt` binds `alien_rev` and `alien_bin_digest`, but omits `exporter_digest`, `export_format`, `resolved_olean_closure_digest`, `ndjson_digest`, and `partition_manifest`.
   - *Required Fix*: Extend `VerificationReceipt` provenance (domain-separated inside `compute_receipt_blake3` and `ed25519-v1` signatures) to bind all five fields whenever `kernel_engine` uses `leanexport`/NDJSON, and enforce fail-closed validation in `verify-receipt`.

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
