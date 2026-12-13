# Trusted base (`docs/TRUSTED_BASE.md`)

> **Purpose**: the statement of what the verification guarantees in `turbo-lean` rest on, and where
> the formal proofs stop and the Trusted Computing Base (TCB) begins. Nothing here weakens any
> contract in [`roadmap/VALIDATION_CONTRACTS.md`](../roadmap/VALIDATION_CONTRACTS.md).
>
> **Scope after the standalone split**: verified native/SIMD/GPU/TPU code generation (`LCNF → LNIR`,
> `LLVM`/`PTX`/`Metal`/`StableHLO` emitters, `HeapObj` ABI proofs, and the `lean-native` runtime
> shims) lives in [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) (split landed at
> `Th0rgal/lean-native@9d700f83d463`). This document inventories the TCB of standalone `turbo-lean`.

## 1. Upstream Lean 4 Kernel & Independent `con-leche` Auditor

- **Primary trusted kernel (upstream)**: the toolchain is pinned by [`lean/lean-toolchain`](../lean/lean-toolchain)
  (`leanprover/lean4:v4.36.0`). The kernel that finally accepts Lean proofs is the upstream Lean 4
  `v4.36.0` kernel shipped by that toolchain.
- **Pluggable kernel routing (proved in Lean, C-ABI linked)**: `turbo-lean` wraps kernel *selection*,
  not the kernel itself, in [`crates/turbo-lean/src/kernel.rs`](../crates/turbo-lean/src/kernel.rs)
  (`parse_selection`, `resolve_kernel_engine_in_workspace`), backed by the C-ABI gate
  `routeKernelEngine` in [`lean/TurboLean/PolicyGates.lean`](../lean/TurboLean/PolicyGates.lean).
- **Independent `con-leche` second-kernel auditor (zero TCB expansion)**:
  - Upstream `leanprover/con-leche` is pinned at commit `525bff7f8fc2eb65e0a5ea909cba43bdebb540a0`
    in both [`crates/turbo-lean/src/kernel.rs`](../crates/turbo-lean/src/kernel.rs) and
    [`verification/con-leche-bridge/`](../verification/con-leche-bridge/) (`31` audited bridge
    theorems verified in CI by [`scripts/check_con_leche_bridge_sync.py`](../scripts/check_con_leche_bridge_sync.py),
    with `0 sorryAx` and only standard axioms).
  - Under `--kernel auto`, `PolicyGates.routeKernelEngine` routes to `con-leche` only when
    `probe_con_leche_support_for_selection` succeeds (exact pinned toolchain match, checkout-boundary
    check, single-pass SHA-256 digest verification with optional
    `TURBO_CON_LECHE_REQUIRE_RECEIPT_SHA256=1` / `TURBO_CON_LECHE_ALLOWLIST_SHA256` pinning, and a
    bounded 2 s `--help` capability probe verifying `--olean`, `--search-path`, `--verified`, and
    `--jobs`), and falls back cleanly to `standard` otherwise.
  - Execution sites re-verify the pinned binary SHA-256 immediately before spawn (blocking TOCTOU
    swaps) and bind `con_leche_bin_digest` into CAS keys, CI action keys, and `schema_version = 2`
    receipts. Exit `1` (`Rejected`) always hard-fails; exit `2` (`Declined`) under `auto` downgrades
    provenance to `standard` without writing a `con-leche` cache key. Historical differential parity
    evidence across the `Proofs/**` corpus is archived in
    [`benchmarks/h3_con_leche_native_receipt.json`](../benchmarks/h3_con_leche_native_receipt.json).

### Alien export cache

`alien` and `both-alien` assume a trusted exporter, stable compiled inputs during export,
and a private node replay key outside the workspace. The first `LEAN_PATH` directory
containing `Pkg/` or `Pkg.olean` owns the whole package. Missing roots and invalid
search entries fail verification. The closure digest covers sorted relative paths and
BLAKE3 hashes of visible compiled artifacts, conservatively including unused modules.

HMAC-SHA256 binds the NDJSON BLAKE3 digest to a key covering the format, exporter
SHA-256, ordered search path digest, roots and closure digest. A missing export is a
miss; without a safe node key, caching is disabled. An existing export with a missing
or invalid manifest or mismatched bytes is a hard error: remove that cached NDJSON
to regenerate it. Invalid partition hints are ignored. `alien` checks every authenticated
snapshot again. Receipts record the raw NDJSON digest for one partition; for multiple
partitions they record BLAKE3 of compact JSON `[ordered_root_groups, ordered_hex_digests]`.

## 2. In-Kernel Axiom Gate, Statement Pinning & Elaboration Audit

- **In-kernel `.olean` & shard gate**: [`lean/TurboLean/ZygoteWorker.lean`](../lean/TurboLean/ZygoteWorker.lean),
  [`lean/TurboLean/ZygoteWorker/KernelAudit.lean`](../lean/TurboLean/ZygoteWorker/KernelAudit.lean),
  [`lean/TurboLean/Inspector.lean`](../lean/TurboLean/Inspector.lean), and
  [`lean/TurboLean/Assembler.lean`](../lean/TurboLean/Assembler.lean) inspect kernel environments
  for transitive axioms (`{propext, Quot.sound, Classical.choice}`), reject `sorryAx`,
  `Lean.ofReduceBool` / `Lean.ofReduceNat` (`native_decide`), `Lean.trustCompiler`, `unsafe`,
  unpaired `_unsafe_rec` hijacks, non-core nested inductives, unpinned `@[csimp]`, and unpinned
  `@[extern]` / `@[implemented_by]` declarations.
- **Worker binary cache**: the gate runs in a binary compiled on first use from the sources the CLI
  embeds, and cached per user as `fastcheck_bins/turbo_zygote_<key>`. Only regular files owned by the
  user and not group/other-writable, whose BLAKE3 still matches the `turbo_zygote_<key>.blake3` seal
  (mode 0600) written when they were published (fsynced, then atomically renamed), are executed. A
  store binary that fails this is deleted and rebuilt; a shared-dir copy that fails it is skipped. The key ([`compute_zygote_bin_name`](../crates/turbo-lean/src/zygote/worker.rs)) digests
  every input of that binary: each embedded module's name, path, `.olean` emission, C optimization
  level and source, in link order; a build-time digest of `zygote/worker.rs` (module manifest and
  compile/link recipe); os and arch; and the toolchain `lean` path plus the size and mtime of `lean`,
  `leanc`, `lib/lean/libleanshared*` and `lib/lean/libLake_shared*` (plus the elan selection for a
  `lean` outside a toolchain layout). Every compile step runs with a cleared environment
  ([`zygote_compile_env`](../crates/turbo-lean/src/zygote/worker.rs)): only `PATH` (toolchain `bin`,
  then fixed system directories), `HOME`, `TMPDIR`, `LEAN_PATH` (scratch dir, then the toolchain) and
  `LEAN_SYSROOT` (the toolchain root), so no project or caller variable reaches a cached worker. The CLI
  build epoch is not part of the key: a new CLI reuses the worker when these inputs are unchanged. The
  `--allow-macro-cmd` poison-gate plugin is keyed, built and sealed the same way.
- **In-repo kernel soundness proofs**: [`lean/TurboLean/Proofs/AxiomAudit.lean`](../lean/TurboLean/Proofs/AxiomAudit.lean)
  (`#verify_turbo_lean_axioms`, enforced by [`scripts/ci_verify.sh`](../scripts/ci_verify.sh))
  mechanically audits all `26` registered theorems across [`lean/TurboLean/ConLeche.lean`](../lean/TurboLean/ConLeche.lean),
  [`lean/TurboLean/ElabAudit.lean`](../lean/TurboLean/ElabAudit.lean),
  [`lean/TurboLean/FastCheckCore.lean`](../lean/TurboLean/FastCheckCore.lean), and
  [`lean/TurboLean/Proofs/KernelElabProofs.lean`](../lean/TurboLean/Proofs/KernelElabProofs.lean)
  via `Lean.collectAxioms` (`0 sorryAx`, `0` non-standard axioms).
- **Trusted elaboration & runtime components**: the upstream Lean 4 elaborator (`Lean.Elab`),
  `libleanrt` runtime, and `lake` driver shipped by `leanprover/lean4:v4.36.0` remain part of the
  trusted toolchain when producing `.olean` files; `turbo-lean` pins toolchain binary resolution and
  validates Lake compiler flags against a strict static allowlist.

## 3. Zero-Runtime C-ABI Specification Gates & `lean-sys`

- **Compiled Lean decision gates (`libturbo_spec_cabi.a`)**:
  [`crates/turbo-lean/build.rs`](../crates/turbo-lean/build.rs) compiles `75` unboxed, zero-runtime
  C-ABI symbols (`49 turbo_spec_*` + `26 leansys_*`) directly from
  [`lean/TurboLean/Spec.lean`](../lean/TurboLean/Spec.lean) (`100/100` tight specs verified by
  `turbo-lean --json audit-spec`), [`lean/TurboLean/PolicyGates.lean`](../lean/TurboLean/PolicyGates.lean),
  [`lean/TurboLean/FastCheckCore.lean`](../lean/TurboLean/FastCheckCore.lean), and the exact
  git-pinned [`lean-sys`](https://github.com/Th0rgal/lean-sys) dependency in
  [`lean/lake-manifest.json`](../lean/lake-manifest.json), linked through
  [`crates/turbo-lean/src/c_abi.rs`](../crates/turbo-lean/src/c_abi.rs) (`owner_count == 1`
  verified via `nm`).
- **Trusted compiler & linker chain**: the Lean-to-C emitter (`lean -c`), host C compiler (`cc`),
  archiver (`ar`), and Rust compiler (`rustc` / `cargo --locked`) that compile and link
  `libturbo_spec_cabi.a` and the `turbo-lean` binary are trusted, not formally verified.

## 4. Untrusted PR Sandbox, CAS & `.tlpack` Provenance

- **Untrusted PR isolation (`--mode untrusted`)**: untrusted Lean elaboration and reverse-dependent
  re-verification execute inside a Linux `bubblewrap` (`bwrap`) sandbox with network and namespace
  isolation. Policy tables (`[axioms] allow`, `[csimp] allow`, `[ffi] allow`, `[host_effects] trust`)
  are read strictly from `--base`, never from the untrusted PR head. The Linux kernel namespace
  implementation, `bwrap`, and the Git binary (`Git >= 2.46`, enforced by `trusted_tools::MIN_GIT`)
  are trusted host primitives.
- **Content-addressed storage & receipts**: BLAKE3 hashing (`blake3` crate + `TurboLean/Blake3.lean`),
  SQLite metadata storage, optional Ed25519 receipt signatures (`ed25519-dalek`,
  [`crates/turbo-lean/src/receipt.rs`](../crates/turbo-lean/src/receipt.rs)), and `.tlpack` archive
  imports enforce trust-domain separation (`trusted` vs `untrusted`) and host-architecture matching
  for native objects.
- **Verified import-cone rows**: a `verified_import_cones` row in `state.db` stands in for the
  kernel-replay or audit authority row of every module of one imported `.olean` cone, so a hit skips
  those per-module lookups. Its MAC is keyed by the store's replay HMAC key and bound to the build
  epoch, the replay version and the Lean toolchain; it is cleared with the authority rows, and it is exactly as strong as the stat-cached
  `verified_dep_digest` of each module that its cone digest commits to.
- **Kernel-replay authority rows**: a `kernel_replayed_oleans_auth` row attests that one module's
  `.olean`+`.ilean` (by digest) passed independent kernel replay against the import environment its
  environment digest names; it never vouches for those imports, which need rows of their own.
  Kernel replay of imported modules that need no audit (`kernel_replay_modules_with_zygote`)
  records a batch's rows as soon as that batch's replay child succeeds (a failed or interrupted
  batch records nothing), after re-checking that the sealed closure snapshot whose digests it read
  is unchanged, so an interrupted first replay resumes where it stopped. Audit runs, and replays
  combined with an audit, still record only after every batch has passed.

## 5. External Accelerators & Optional `lean-native-core` Worker (Zero TCB Expansion)

- **Zero-TCB heuristic plugins ([`plugins/`](../plugins/))**: external JSONL-stdio tactic
  accelerators and counterexample finders are completely untrusted; every candidate proof must replay
  through the Lean 4 kernel in a prefix-truncated environment with zero target self-reference behind
  `SpeculativeGate` (`untrusted_accelerator_kernel_replay_sound`).
- **Optional external `lean-native-core` worker ([`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native))**:
  native code generation (`LCNF → LNIR → LLVM/PTX/Metal/StableHLO`), `HeapObj` ABI contracts, and
  `lean-native` runtime shims are maintained and audited in `Th0rgal/lean-native`. When an optional
  external `lean-native-core` binary is installed (`LEAN_NATIVE_CORE_BIN` or `PATH`),
  [`crates/turbo-lean/src/zygote/worker.rs`](../crates/turbo-lean/src/zygote/worker.rs) treats it as
  an untrusted out-of-process worker: requiring executable regular-file permissions, binding
  uncached pre- and post-RPC SHA-256 binary digests, validating `LNIR_WIRE_V1` payloads fail-closed,
  and never admitting uncertified outputs without real worker execution and provenance checks.

## 6. Assumptions Register (Relied On, Not Proved In-Repo)

1. **Upstream toolchain & host OS TCB**: the Lean 4 `v4.36.0` kernel, `libleanrt`, host C/Rust
   compilers (`cc`/`rustc`), `bwrap`, `git >= 2.46`, and Linux kernel isolation primitives behave
   according to their specifications.
2. **Host-effect trust declarations (`[host_effects] trust`)**: modules explicitly listed by a
   downstream repository under `[host_effects] trust` (for clean git-pinned dependencies only) are
   the project's own audited claim that those modules build host-independent `.olean` files;
   `turbo-lean` binds the list into the kernel policy digest so verdicts are never reused across
   different trust lists, but does not formally prove absence of host-state dependence inside those
   listed dependency modules.
3. **Prebuilt binary distribution**: users who install the prebuilt `turbo-lean` (`install.sh`, release
   `turbo-lean-bin`) trust the GitHub release and the CI build that produced it; the SHA-256 beside
   each asset only detects corruption, and the verification path is the build-provenance attestation
   (`gh attestation verify turbo-lean-<arch>-<os>.tar.gz --repo Th0rgal/turbo-lean`).
4. **Cryptographic primitives**: BLAKE3 collision resistance and Ed25519 signature unforgeability
   (for signed receipts and CAS keys) are standard cryptographic assumptions.
5. The `Contract V4 M2`/`M3` theorems are stated over the in-repo `"OLEN"` v1 model —
   [`lean/TurboLean/ConLeche.lean`](../lean/TurboLean/ConLeche.lean) says so in-file (module
   docstring: "binary `"OLEN"` v1 … shard model format, NOT raw Lean 4 `.olean`"). Leaf `G1b` adds a
   real-`.olean` layer in the same file (section "Real Lean 4 v4.36.0 `.olean` Header & Root-Bounds
   Validator"): `parseRealOleanHeader` checks the 96-byte v4.36.0 header (magic `"olean"`, version
   `2`/`3`, NUL-padded `"4.36.0"`, githash `611c117b…`, little-endian `base_addr` and root pointer)
   and that the root lands 8-aligned inside the object region; `parseRealOleanHeader_iff`,
   `olen_shard_not_real_olean`, `real_olean_bridge_sound` and `real_olean_checkDecl_sound` are
   kernel-checked with `0 sorryAx` and only `propext`, `Quot.sound`, `Classical.choice`.
   **Trusted, not proved:** the compacted object region is decoded into declarations by Lean's C
   runtime (`lean_compacted_region_read`, called from `readModuleData`). The Lean model takes that
   reader's output as the `decoded` argument of `parseRealOlean`; the theorems say those
   declarations are CIC-valid in the `ConLeche` model once the header passes, not that the reader
   decodes the region faithfully, nor that the `ConLeche` model is Lean's kernel. The header layout
   was checked against all 2,591 `.olean` files of the v4.36.0 toolchain, not proved from Lean's C
   sources. The kernel-backed witness of leaf `A2` (`audit-spec --kernel`) reads real `.olean` files
   through Lean's own kernel replay, but it trusts Lake's trace and `.hash` sidecars to bind the
   `.olean` to its source: an attacker who rewrites the `.olean`, its sidecar and its trace
   consistently is caught only by the kernel replay itself, not by the freshness check.
