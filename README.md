<p align="center">
  <img src="logo.svg" width="160" alt="turbo-lean" />
</p>

<h1 align="center">turbo-lean</h1>

<p align="center">
  <strong>Content-addressed incremental verifier, parallel Lake build orchestrator, sandboxed untrusted PR gate, and persistent Zygote MCP daemon for Lean 4.</strong>
</p>

`turbo-lean` accelerates Lean 4 proof development and hardens CI/PR verification on top of [`lean-sys`](https://github.com/Th0rgal/lean-sys). Verified native/SIMD/GPU/TPU code generation (`LCNF → LNIR → LLVM/MLIR/PTX/Metal/StableHLO` and certified optimization plugins) lives in its standalone companion repository, [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native), which integrates optionally as an external `lean-native-core` worker binary.

---

## Ecosystem & Verified Lean 4 Stack

`turbo-lean` is the incremental verification, caching, and PR-gate pillar of the maintained 3-layer Verified Lean 4 Stack:

### Layer 1 — Core Toolchain, Compiler, Systems & UI Pillars

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) *(this repo)* | Content-addressed incremental Lean 4 build DAG engine, shared-RAM CoW multi-agent Zygote verification workers over MCP, 2-level CAS + diff-scoped `.tlpack` bundles, sandboxed `KernelGate` / `pr-verify`, and `audit-spec` / `spec-card` / CPU `fast-check` |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | Standalone formally verified optimizing compiler (`Lean.Compiler.LCNF` → `LNIR` → Target-IR across LLVM/Arm64/RV64/Wasm/GPU, plus kernel-checked `CodeRewriteCert` optimization plugins) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & network runtime (WAL/CAS/LSM storage, shared-memory IPC, bounded HTTP/1.1 & JSON-RPC 2.0, Landlock sandboxing, and unboxed C-ABI gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType) with kernel-checked layout, damage tracking, focus, and glyph-atlas specifications |

### Layer 2 — Orchestration, CI, Mesh & Certified Research Infrastructure

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | 100% Lean 4 multi-agent orchestration server & node runtime (`OrbCore`, `OrbNode`, `OrbLocald`), shared formal decision kernel (`Orb/Kernel.lean`), native `LeanUI`/WebKit desktop client, and Jetpack Compose Android client |
| `lfglabs-dev/lean.ci` *(private)* | Zero-Trust Cloud-Hypervisor micro-VM CI, prebuild CAS, and JIT runner infrastructure gated by the formally proved `Boost/Kernel.lean` C-ABI policy kernel |
| `lfglabs-dev/maxwell` *(private)* | Formally proved Bayesian research-DAG governor (`ResearchGovernor.lean`, `0 sorryAx`), routing, and multi-agent vacuity/race pruning gates |
| `Th0rgal/lean-mesh` *(private)* | Formally verified WireGuard overlay network control plane (`LeanMesh.Kernel`, `0 import Lean`, `0 sorryAx`) |
| `Th0rgal/orb-library` & `Th0rgal/telemetry-hub` *(private)* | Versioned operational skill library verified in Lean (`OrbLib/Spec.lean`) and campaign telemetry calibration hub |

### Layer 3 — Maintained Verified Applications, Hardware & Systems Showcases

| Repository | Role |
| --- | --- |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler/EDSL and Lean 4 proof infrastructure (Ethereum Verification Benchmark, `lean.ci` + `turbo-lean` `pr-verify`) |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Formally verified FFmpeg demuxing, decoding, and multimedia pipeline components in Lean 4 |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X100VI bridge built on `lean-sys`, `lean-ui` (120 Hz desktop), and Android Compose |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first multi-speaker voice notes, Markdown + LaTeX & live bidirectional interpreter with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald` Hindsight CAS sync, and Jetpack Compose Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Lean 4 hardware coprocessor / chip prototype for Ethereum proof acceleration |

---

## Core Capabilities

1. **Sub-2ms Incremental Proof Verification & Warm Zygote Daemon**:
   - Re-check edited theorems in milliseconds via persistent `turbo-zygote` (`Command.State`) workers, CoW-forked declaration prefix pools, content-addressed `.olean`/shard caching (`.tlpack`), and topological dependency cones instead of rebuilding whole Lake packages.
   - Expose agent-ready tools over MCP (`turbo_fast_check`, `turbo_agent_step`, `turbo_audit_spec`, `turbo_check_decl`, `turbo_try_candidates`, `turbo_auto_close`, `turbo_diagnose_file`, `turbo_pr_verify`, `turbo_agent_analytics`, `pool.*`).
2. **Fail-Closed Untrusted PR Gate (`KernelGate` / `pr-verify` / `ci-verify`)**:
   - Enforce in-kernel transitive axiom checks (`{propext, Quot.sound, Classical.choice}`), reject `sorryAx` / `native_decide` / `trustCompiler` / `unsafe` / unpinned `@[extern]` / `@[implemented_by]` / unpinned `@[csimp]` / non-core nested inductives, pin theorem statements from kernel declarations against `--base`, run untrusted elaboration inside `bubblewrap` (`bwrap`) sandboxes, select kernel engines fail-closed (`--kernel auto|standard|con-leche|both`), and emit BLAKE3 provenance receipts (`schema_version = 2`, with optional Ed25519 signatures).
3. **Specification Auditing & Counterexample Triage (`audit-spec` / `fast-check`)**:
   - Audit Lean specifications for vacuous hypotheses, tautological definitions, shadow stubs, horizontal packing, and compiled `.olean` axiom hygiene (`turbo-lean --json audit-spec [--policy strict-proofs] [--kernel] <Spec.lean>`).
   - Reject false conjectures quickly via local multi-core CPU `fast-check` with Lean-kernel counterexample certification and classify counterexamples (`CandidateBug | SpecTooStrong | ReferenceDiscrepancy`) through 75 zero-runtime C-ABI symbols (`49 turbo_spec_*` + `26 leansys_*`) compiled straight from [`lean/TurboLean/Spec.lean`](lean/TurboLean/Spec.lean), [`lean/TurboLean/PolicyGates.lean`](lean/TurboLean/PolicyGates.lean), [`lean/TurboLean/FastCheckCore.lean`](lean/TurboLean/FastCheckCore.lean), and `lean-sys` into `libturbo_spec_cabi.a`.
4. **Verified Kernel Soundness Bridge (`verification/con-leche-bridge/`)**:
   - Bridges `TurboLean`'s pluggable kernel verification contract to upstream `leanprover/con-leche` (pinned rev `525bff7f8fc2eb65e0a5ea909cba43bdebb540a0`) with `0 sorryAx` and `0` non-standard axioms, alongside `TurboLean.Proofs.AxiomAudit` (`#verify_turbo_lean_axioms`, 26 kernel/elaboration/FastCheck theorems verified in-kernel) and `100/100` tight specs in `lean/TurboLean/Spec.lean`.

---

## Supported Architectures

`turbo-lean` builds and runs natively on `x86_64` and `aarch64` Linux hosts (and Apple Silicon macOS for development). `.tlpack` CAS bundles record the exporting host's architecture: portable artifacts (`.olean`, `.ilean`, `.c`, expr shards) import across architectures, while a pack carrying native objects from a different architecture is refused at import. CI runs the full build, partitioned Rust test suite, Lean/axiom gates, and self-verification on `x86_64`, a native build-and-test leg on `ubuntu-24.04-arm`, and an `aarch64-unknown-linux-gnu` cross-check.

---

## Quick Start & CLI Usage

```bash
# 1. Incremental Build, Theorem Check & Deterministic Eval
turbo-lean build [target...] [--seed-shards] [--project-dir <dir>]
turbo-lean check <file-or-dir> [--decl <id>] [--kernel auto|standard|con-leche|both] [--jobs <N>] [--max-memory-mb <MB>]
turbo-lean eval <file.lean> [--lean-path <paths>] [--timeout-ms <ms>] [--verify-determinism]

# 2. Agent Loop, Fast-Check (with Counterexample Triage) & Spec Audit
turbo-lean agent-step <file.lean> [--decl <id>] [--max-memory-mb <MB>]
turbo-lean fast-check <file.lean> [--decl <id>] [--backend cpu] # local multi-core CPU counterexample search; TURBO_LEAN_FASTCHECK_STATES=<n>
turbo-lean audit-spec <file.lean> [--policy strict-proofs] [--kernel]

# 3. PR/CI Verification, Cache Hydration, Cryptographic Receipts & Portable CAS (.tlpack)
turbo-lean pr-verify [--base <git-ref>] [--mode untrusted|trusted] [--kernel auto|standard|con-leche|both] [--receipt <out.json>] [--signing-key <32-byte-hex>]
turbo-lean ci-verify [--base <git-ref>] [--mode untrusted|trusted] [--kernel auto|standard|con-leche|both] [--receipt <out.json>] [--signing-key <32-byte-hex>]
turbo-lean hydrate-traces [--project-dir <dir>] && turbo-lean seed-oleans [-p <dir>] && turbo-lean seed-shards [--project-dir <dir>]
turbo-lean verify-receipt <receipt.json> [--verify-pubkey <32-byte-hex>] [--require-signature]  # pin expected signer via --verify-pubkey; require any signature via --require-signature
turbo-lean export -o cache.tlpack && turbo-lean import cache.tlpack
```

*(For native `LCNF → LNIR → LLVM/PTX/Metal/StableHLO` compilation and `lean-native` / `lean-native-core` CLIs, see [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native).)*

### Verification & Policy Notes

- **Toolchain & Option Pinning**: Verdict-producing commands resolve `lean`, `lake`, and `leanc` strictly from the installed toolchain (`PATH` restricted to the toolchain plus `/usr/bin:/bin`). Lake compiler flags are validated against a static allowlist (`warn.sorry = true`, `debug.skipKernelTC = false`; disallowed `debug.*` / `internal.*` / `weak.<disallowed>` options are rejected, and source/lakefile scanners reject `run_elab`/`run_cmd`/`run_meta` bypasses). Non-proof edits automatically re-verify reverse-dependent modules (`bwrap`-isolated in `--mode untrusted`).
- **Configurable Axiom & `@[csimp]` Policy (`turbo-lean.toml`)**: Projects using `bv_decide` or `native_decide` can allow auxiliary axioms via `[axioms] allow = ["*._native.bv_decide.ax_*"]` (resolved from `--base` in `pr-verify`; never `sorryAx` or `Lean.trustCompiler`) and `[csimp] allow = [...]`.
- **Project FFI (`[ffi] allow`)**: The kernel gate rejects a root-package `@[extern]` unless the project lists it as trusted FFI, `[ffi] allow = ["App.Posix=App.Posix.getpid=app_getpid"]` (`Module=declaration=c_symbol`). The worker still requires each entry to be a safe `@[extern]` declaration defined in that exact module and bound to that exact symbol, so an entry admits nothing broader. `python3 scripts/ffi_allowlist.py <project-dir>` derives the table from the project's sources (rewriting only `[ffi]` in its `turbo-lean.toml`); run it with `--check` in CI so a new binding cannot surface later as a kernel-gate failure.
- **Host-Effect Trust for Pinned Dependencies (`[host_effects] trust`)**: A dependency module whose source may read host state (environment variables, files) at elaboration or import time cannot be proven fresh, and neither can its importers: `check` refuses them rather than trust their `.olean`. `[host_effects] trust = ["Mathlib.Tactic.Says", "LeanSearchClient.*"]` declares that these modules of **clean git-pinned** dependencies build `.olean`s independent of host state (e.g. their host reads run only inside elaborators that emit messages or add checks). The list is the project's own audited claim, applies to nothing else (root modules, path or dirty dependencies stay untrusted), is resolved from `--base` in `pr-verify`, and is part of the kernel policy digest, so no verdict reached under it is reused without it.
- **Worktree & Telemetry Controls**: Pass `--no-auto-worktree-link` (or `[worktree] auto_link = false`) to keep worktree build artifacts isolated without CAS hardlinking. Telemetry is local-only by default (`remote = false`) and can be disabled completely with `--no-telemetry`, `TURBO_LEAN_TELEMETRY=off`, or `turbo-lean telemetry disable`.

### GitHub Action (`uses: Th0rgal/turbo-lean@main`)

```yaml
# (a) Untrusted PR verification (`pull_request`) with statement pinning & receipt output
- name: Incremental Lean 4 PR Verification
  id: verify
  uses: Th0rgal/turbo-lean@main
  with:
    project-dir: "."
    command: "pr-verify"
    mode: "untrusted"
    base-ref: "origin/main"
    disallow-statement-changes: "true"
    receipt-path: "receipt.json"

# (b) Main-branch CI verification (`push`) with portable .tlpack CAS & GDSF GC
- name: Lean 4 CI Verification & Portable CAS Seed
  id: ci
  uses: Th0rgal/turbo-lean@main
  with:
    project-dir: "."
    command: "ci-verify"
    mode: "trusted"
    seed-shards: "true"
    cache-key-prefix: "turbo-lean-cas"
    max-reclaimable-bytes: "2147483648"
    receipt-path: "ci-receipt.json"

# (c) Optional remote prebuild fetch (outputs: status, interface-hash, action-key, theorem-shards, failing-module, artifact-sha256)
- name: Fetch Remote Prebuild Artifact
  id: prebuild
  uses: Th0rgal/turbo-lean@main
  with:
    project-dir: "."
    command: "remote-prebuild"
    remote-prebuild-url: ${{ vars.TURBO_LEAN_PREBUILD_URL }}
    remote-prebuild-output: "prebuild.export.zst"
    remote-prebuild-format: "export.zst"
    remote-prebuild-timeout-secs: "300"
```

---

## Benchmarks

- **Incremental Proof Verification (Reported Reference Measurements)**: Warm single-theorem checks on `lfglabs-dev/verity` (`Uint256.add_comm`, warm `ZygoteWorker`) reported **`2.80 ms`** (`1,280×` vs. `3,587.5 ms` cold `lake env lean`), cached `pr-verify --base HEAD` across `verity` (9,275 shards) reported **`23.89 ms`**, and in-process C-ABI counterexample triage measured **`~3 ns`** vs. `40 µs` JSON-RPC IPC.

---

## Zero-TCB Tactic Accelerators

External tactic accelerators and counterexample finders run out-of-process over single-line JSONL `stdin`/`stdout` behind `SpeculativeGate` (`untrusted_accelerator_kernel_replay_sound`)—every proposed proof replays through the Lean 4 kernel in a prefix-truncated environment with zero target self-reference. Reference plugins live in [`plugins/`](plugins/).

---

## Contribute in 60 Seconds

See [`CONTRIBUTING.md`](CONTRIBUTING.md) for the full contributor & agent guide and [`ROADMAP.md`](ROADMAP.md) (plus [`./roadmap/`](roadmap/README.md)) for active tracks, disjoint open targets, and 7-day expiring claims.

```bash
# 1. Hydrate prebuilt .olean + Lake traces from rolling release CAS (0 cold rebuild)
turbo-lean cache pull --project-dir lean

# 2. Pick a disjoint target from ROADMAP.md (outside `active-globs`) & iterate in milliseconds
turbo-lean check lean/TurboLean/<File>.lean --decl <Full.Name> --project-dir lean --max-memory-mb 6144

# 3. Verify 0 sorryAx, pinned statements, trust tier & anti-slop budget locally before opening a PR
turbo-lean --json pr-verify --project-dir lean --base origin/main --mode untrusted
```

- **Fast-track PR routing ([`.github/workflows/pr-triage.yml`](.github/workflows/pr-triage.yml))**: Clean `tier:docs-only` and `tier:mechanical-only` PRs (`<= +400` net non-doc LOC, `<= 12` files, `0` protected paths, `0` `.lean` signature edits, `0` option/attribute escalations, `0` active overlaps) arm squash auto-merge on same-repo branches or receive `ready:fast-track` on forks; `tier:spec-or-tcb-delta` PRs require a `## Spec Brief` (`spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`).

---

## Repository Layout

- [`lean/TurboLean/`](lean/TurboLean/) — Incremental verification specs (`Spec.lean`, `100/100` tight), C-ABI policy gates (`PolicyGates.lean`, `FastCheckCore.lean`), statement hashing, in-kernel axiom inspector (`Inspector.lean`, `Proofs/AxiomAudit.lean`), and warm `ZygoteWorker` (`turbo-zygote`).
- [`crates/turbo-lean/`](crates/turbo-lean/) — Rust CLI, MCP server, DAG module scheduler, `bwrap` sandboxed PR verifier, `audit-spec` auditor, CAS/Zygote orchestrator, and C-ABI bridge.
- [`verification/con-leche-bridge/`](verification/con-leche-bridge/) — Formal soundness bridge to upstream `leanprover/con-leche` (`0 sorryAx`).
- [`plugins/`](plugins/) — Reference zero-TCB JSONL-stdio tactic-accelerator plugins.
- [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) & [`roadmap/`](roadmap/README.md) — Trusted computing base boundary, north-star goals ([`GOALS.md`](roadmap/GOALS.md)), open challenges ([`OPEN_CHALLENGES.md`](roadmap/OPEN_CHALLENGES.md)), cheat-proof theorem contracts ([`VALIDATION_CONTRACTS.md`](roadmap/VALIDATION_CONTRACTS.md)), and Maxwell oracle pointer ([`MAXWELL_STRATEGIES.md`](roadmap/MAXWELL_STRATEGIES.md)).
