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
  (`leanprover/lean4:v4.37.1`). The kernel that finally accepts Lean proofs is the upstream Lean 4
  `v4.37.1` kernel shipped by that toolchain.
- **Pluggable kernel routing (proved in Lean, C-ABI linked)**: `turbo-lean` wraps kernel *selection*,
  not the kernel itself, in [`crates/turbo-lean/src/kernel.rs`](../crates/turbo-lean/src/kernel.rs)
  (`parse_selection`, `resolve_kernel_engine_in_workspace`), backed by the C-ABI gate
  `routeKernelEngine` in [`lean/TurboLean/PolicyGates.lean`](../lean/TurboLean/PolicyGates.lean).
- **Independent `con-leche` second-kernel auditor (zero TCB expansion)**:
  - Upstream `leanprover/con-leche` is pinned at commit `4b413316a972b63468800e19d9180c1b6c64bcad`
    in both [`crates/turbo-lean/src/kernel.rs`](../crates/turbo-lean/src/kernel.rs) and
    [`verification/con-leche-bridge/`](../verification/con-leche-bridge/) (the bridge requires 39
    audited theorems and a successful build, plus [`scripts/check_con_leche_bridge_sync.py`](../scripts/check_con_leche_bridge_sync.py),
    with `0 sorryAx` and only standard axioms).
  - Receipt pinning checks the toolchain and upstream revision before comparing digests.
    The archived 4.36 receipt is historical evidence. Generate a fresh receipt from the
    exact binary and validate it before requiring that binary for this compiler.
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

### Independent executable roots

A ConLeche result covers each requested module together with its entire import
closure. Independent executables may each define a top-level `main`. Their
closures need not form a single importable environment. The planner uses source
headers only to choose batches. It checks every requested root exactly once,
including dependent roots. Shared imports can be checked more than once.
All batches use one sealed snapshot and the same pinned checker. A conflict
inside a root's imports fails verification. A rejected batch is never split
or retried to obtain acceptance. In auto mode a decline defers the downgrade
until all remaining batches have been checked, so a later rejection still fails.

The `independent-main-closures-v1` policy separates ConLeche and both-engine
shard digests and CI/PR receipt action keys from the previous single-environment
policy. Preserve historical receipts as evidence. Verify against the expected
action key when checking authorization for the current workload. A receipt's
integrity check alone cannot establish that it covers a different action.
Standard and Alien verification retain their existing key domains.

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
- **In-repo kernel soundness proofs**: [`lean/TurboLean/Proofs/AxiomAudit.lean`](../lean/TurboLean/Proofs/AxiomAudit.lean)
  (`#verify_turbo_lean_axioms`, enforced by [`scripts/ci_verify.sh`](../scripts/ci_verify.sh))
  mechanically audits all `26` registered theorems across [`lean/TurboLean/ConLeche.lean`](../lean/TurboLean/ConLeche.lean),
  [`lean/TurboLean/ElabAudit.lean`](../lean/TurboLean/ElabAudit.lean),
  [`lean/TurboLean/FastCheckCore.lean`](../lean/TurboLean/FastCheckCore.lean), and
  [`lean/TurboLean/Proofs/KernelElabProofs.lean`](../lean/TurboLean/Proofs/KernelElabProofs.lean)
  via `Lean.collectAxioms` (`0 sorryAx`, `0` non-standard axioms).
- **Trusted elaboration & runtime components**: the upstream Lean 4 elaborator (`Lean.Elab`),
  `libleanrt` runtime, and `lake` driver shipped by `leanprover/lean4:v4.37.1` remain part of the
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

1. **Upstream toolchain & host OS TCB**: the Lean 4 `v4.37.1` kernel, `libleanrt`, host C/Rust
   compilers (`cc`/`rustc`), `bwrap`, `git >= 2.46`, and Linux kernel isolation primitives behave
   according to their specifications.
2. **Host-effect trust declarations (`[host_effects] trust`)**: modules explicitly listed by a
   downstream repository under `[host_effects] trust` (for clean git-pinned dependencies only) are
   the project's own audited claim that those modules build host-independent `.olean` files;
   `turbo-lean` binds the list into the kernel policy digest so verdicts are never reused across
   different trust lists, but does not formally prove absence of host-state dependence inside those
   listed dependency modules.
3. **Cryptographic primitives**: BLAKE3 collision resistance and Ed25519 signature unforgeability
   (for signed receipts and CAS keys) are standard cryptographic assumptions.
4. The `Contract V4 M2`/`M3` theorems are stated over the in-repo `"OLEN"` v1 model —
   [`lean/TurboLean/ConLeche.lean`](../lean/TurboLean/ConLeche.lean) says so in-file (module
   docstring: "binary `"OLEN"` v1 … shard model format, NOT raw Lean 4 `.olean`"). Leaf `G1b` adds a
   real-`.olean` layer in the same file (section "Real Lean 4 v4.37.1 `.olean` Header & Root-Bounds
   Validator"): `parseRealOleanHeader` checks the 104-byte v4.37.1 header (magic `"olean"`, version
   `4`, GMP flag `1`, NUL-padded `"4.37.1"`, githash `6be762c4…`, little-endian `base_addr`, data length and root pointer)
   and that the root lands 8-aligned inside the data section. The model requires room for the trailer counts without decoding relocation entries.
   `parseRealOleanHeader_iff`,
   `olen_shard_not_real_olean`, `real_olean_bridge_sound` and `real_olean_checkDecl_sound` are
   kernel-checked with `0 sorryAx` and only `propext`, `Quot.sound`, `Classical.choice`.
   **Trusted, not proved:** the compacted object region is decoded into declarations by Lean's C
   runtime (`lean_compacted_region_read`, called from `readModuleData`). The Lean model takes that
   reader's output as the `decoded` argument of `parseRealOlean`; the theorems say those
   declarations are CIC-valid in the `ConLeche` model once the header passes, not that the reader
   decodes the region faithfully, nor that the `ConLeche` model is Lean's kernel. The header layout
   was checked against all 2,657 `.olean` files of the v4.37.1 toolchain, not proved from Lean's C
   sources. The kernel-backed witness of leaf `A2` (`audit-spec --kernel`) reads real `.olean` files
   through Lean's own kernel replay, but it trusts Lake's trace and `.hash` sidecars to bind the
   `.olean` to its source: an attacker who rewrites the `.olean`, its sidecar and its trace
   consistently is caught only by the kernel replay itself, not by the freshness check.
