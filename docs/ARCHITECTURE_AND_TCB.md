# Architecture, CAS Internals & Verification Pipeline

This document collects the deeper internal mechanics of `turbo-lean` that are summarized in [`README.md`](../README.md). For the formal Trusted Computing Base (TCB) boundary and assumptions register, see [`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md); for pinned dependency cones, see [`docs/dependency-cones.md`](dependency-cones.md); for downstream setup, see [`docs/ADOPTION.md`](ADOPTION.md).

---

## 1. Two-Level CAS & Trust-Domain Separation

`turbo-lean` separates local developer builds from audited CI/PR verdicts using strict trust domains:

- **Fast local (`turbo-lean build`)**: Writes to an isolated `"local_unaudited"` CAS domain, skips redundant `Kernel.Environment.replay`, and mints 0 HMAC stamps. Unaudited local artifacts are never exported by `cache push`.
- **Audited trusted (`turbo-lean build --audit`, `ci-verify`)**: Replays every built or restored `.olean` through `Kernel.Environment.replay` and `KernelGate`, then mints `"trusted"` CAS authority eligible for `cache push` and rolling `.tlpack` publication.
- **Untrusted PR (`turbo-lean pr-verify --mode untrusted`)**: Executes untrusted Lean elaboration and reverse-dependent re-verification inside a Linux `bubblewrap` (`bwrap`) sandbox, reads policy tables (`[verify]`, `[axioms]`, `[csimp]`, `[ffi]`, `[host_effects]`, `[hygiene]`) strictly from `--base`, and stores only `"untrusted"` actions.
- **Module private early-cutoff (`#679`)**: Splits each module's public export interface digest from its private proof/body digest so proof-body edits that leave public signatures unchanged avoid cascading downstream rebuilds.
- **Cross-architecture `.tlpack` bundles**: `turbo-lean` builds and runs natively on `x86_64` and `aarch64` Linux hosts (and Apple Silicon macOS for development). `.tlpack` bundles record the exporting host's architecture: portable artifacts (`.olean`, `.ilean`, `.c`, expr shards) import across architectures, while a pack carrying native objects from a different architecture is refused at import.

### Caching FFI Modules (`[ffi] cache_sources`)

By default, a root-package module with `@[extern]` is never cached, and neither is anything that imports it. A project that does not precompile modules can opt in with `[ffi] cache_sources = ["c/shim.c", "c/include/**"]` (project-relative paths; `dir/**` matches every file under `dir`). A module is cached only when:

1. Every `@[extern "sym"]` in it is allowlisted in `[ffi] allow` (`Module=declaration=c_symbol`).
2. It has no `attribute [extern]` command and no `unsafeIO` / `unsafeBaseIO` / `unsafePerformIO`.
3. Every listed path resolves to a regular, non-symlinked file inside the package.

The CAS key binds those files, the bytes of the Lake config file that compiles them, and the module's own `[ffi] allow` entries identically in both trust domains, so an untrusted PR build can reuse what the trusted producer stored while still recording only `untrusted` actions. `Lean.loadDynlib` counts as a host read (keeping the module uncached), and daemon builds currently keep `cache_sources` modules uncached.

### KernelGate: Nested Inductives and `unsafe` Meta Code

The `.olean` audit (`auditImportedModulesInEnv` in `lean/TurboLean/ZygoteWorker.lean`) accepts these two shapes:

- **Nested inductives** (`nestedInductiveAllowed`): nesting through `List`, `Array`, `Option` and `Prod`, or through a plain container (`plainNestedContainer`). A plain container is safe, non-indexed, non-recursive, not itself nested and not mutual, and its parameters live in `Type`.
  - A container from the same module may have fields that are bare parameters.
  - An imported container may be universe-polymorphic, but it must be a wrapper: every field that mentions a parameter is an allowed container applied to parameters (#812).
  - So `Cedar.Data.Set α := mk (List α)` and `Cedar.Data.Map α β := mk (List (α × β))` admit `Cedar.Spec.Value`.
  - An imported `structure Box (α) where v : α`, a function-domain field (`α → Bool`), a recursive, unsafe or `Sort u` container, and `Sigma`/`Subtype`/`ULift`/`Thunk`/`Task` stay rejected.
  - Theorem shards (`KernelAudit`) still reject every nested inductive.
- **`unsafe` meta code** (#834): an `unsafe` constant listed in `[unsafe] allow` (or exempt as compiler-derived) is admitted whether it is a definition or an `unsafe inductive`, including its nesting and any `lcProof` it contains.
  - The kernel forbids every safe constant from referring to it, so no theorem can reach it.
  - Bridges from safe code are still checked on the safe side: `@[implemented_by]` needs `[implemented_by] allow`, and `@[extern]` and `@[csimp]` need their own allowlists.
  - For Aesop under Mathlib, use `[unsafe] allow = ["Aesop.*"]` plus `[implemented_by] allow = ["Aesop.*"]`. Without an allowlist, every unsafe constant is still rejected, and the `unsafe inductive` message now names its `[unsafe] allow` entry.

---

## 2. Build Diagnostics & Toolchain Hygiene

- **Build diagnostics (`build --diagnostics-out <report.jsonl>`)**: Every module's Lean messages are outputs of its cached action (its Lake `.trace` log and `thm:trace_log` CAS entry) and are printed in Lake's format whether compiled, restored from CAS, or reused. Passing `--diagnostics-out <file>` writes JSON lines (`module`, `origin` = `compiled` | `cached` | `reused`, `severity`, `file`, `line`, `column`, `message`) across the targets' root-package cone for CI warning gates.
- **Toolchain & option pinning**: Verdict-producing commands resolve `lean`, `lake`, and `leanc` strictly from the installed toolchain (`PATH` restricted to the toolchain plus `/usr/bin:/bin`). Lake compiler flags are validated against a static allowlist (`warn.sorry = true`, `debug.skipKernelTC = false`; disallowed `debug.*`, `internal.*`, and `weak.<disallowed>` options are rejected, and source/lakefile scanners reject `run_elab` / `run_cmd` / `run_meta` bypasses).
- **Protected-path PR trust tiering (`[verify] protected_paths`)**: `pr-verify` evaluates `[verify] protected_paths`, `max_mechanical_net_loc`, and `max_mechanical_files` strictly from `--base`'s `turbo-lean.toml`, unions `protected_paths` fail-closed with built-in implicit TCB globs (`.github/**`, `turbo-lean.toml`, `TRUSTED.md`, `lakefile.*`, `lean-toolchain`, `**/Spec.lean`, `c/**`, etc.), and emits `trust_tier` (`docs_only` | `mechanical_only` | `spec_or_tcb_delta`), `touched_protected_paths`, `auto_merge_eligible`, and `slop_flags`.
- **Worktree & telemetry controls**: Pass `--no-auto-worktree-link` (or `[worktree] auto_link = false`) to keep worktree build artifacts isolated without CAS hardlinking. Telemetry is local-only by default and can be disabled with `--no-telemetry`, `TURBO_LEAN_TELEMETRY=off`, or `turbo-lean telemetry disable`.

---

## 3. Specification Auditing, Counterexample Triage & C-ABI Gates

- **Specification auditing (`audit-spec`)**: Checks Lean specs for vacuous hypotheses, tautological definitions, shadow stubs, horizontal packing, and compiled `.olean` axiom hygiene (`turbo-lean --json audit-spec [--policy strict-proofs] [--kernel] <Spec.lean>`).
- **Proved-vs-executed verification (`audit-spec --kernel --proved-runs`)**: Runs the formally verified Lean 4 decision procedure `TurboLean.ProvedRuns.verifyProvedRunsCertificate` in-process over compiled `.olean` closures to verify module-wide `0 sorryAx`, trace executable reachability across `@[csimp]` / `@[implemented_by]` / LCNF / IR, enforce `twins` anti-legacy universal equivalence linting, and require line-locked BLAKE3/SHA-256 pins in `TRUSTED.md` for every reachable trust boundary (`extern`, `implemented_by`, `unsafe`, `partial`, `axiom`). See [`docs/specs/PROVED_RUNS_SPEC_CARD.md`](specs/PROVED_RUNS_SPEC_CARD.md).
- **Multi-core CPU `fast-check` & C-ABI decision gates**: Rejects false conjectures locally (`turbo-lean fast-check <file.lean> [--decl <id>] [--backend cpu]`) with Lean-kernel counterexample certification and classifies counterexamples (`CandidateBug | SpecTooStrong | ReferenceDiscrepancy`) through 77 zero-runtime C-ABI symbols (`51 turbo_spec_*` + `26 leansys_*`; canonical count in [`AGENTS.md`](../AGENTS.md)) compiled straight from [`lean/TurboLean/Spec.lean`](../lean/TurboLean/Spec.lean) (`100/100` tight specs), [`lean/TurboLean/PolicyGates.lean`](../lean/TurboLean/PolicyGates.lean), [`lean/TurboLean/FastCheckCore.lean`](../lean/TurboLean/FastCheckCore.lean), and [`lean-sys`](https://github.com/Th0rgal/lean-sys) into `libturbo_spec_cabi.a`.
- **Verified kernel soundness bridge ([`verification/con-leche-bridge/`](../verification/con-leche-bridge/))**: Bridges `TurboLean`'s pluggable kernel contract to upstream `leanprover/con-leche` (pinned rev `4b413316a972b63468800e19d9180c1b6c64bcad`) with `0 sorryAx` and `0` non-standard axioms, alongside `TurboLean.Proofs.AxiomAudit` (`#verify_turbo_lean_axioms`).

---

## 4. Warm Zygote MCP Daemon & Zero-TCB Accelerators

- **Persistent `turbo-zygote` workers & MCP**: `turbo-lean mcp` exposes agent-ready tools (`turbo_fast_check`, `turbo_agent_step`, `turbo_audit_spec`, `turbo_check_decl`, `turbo_try_candidates`, `turbo_auto_close`, `turbo_diagnose_file`, `turbo_pr_verify`, `turbo_agent_analytics`, `pool.*`) backed by persistent `Command.State` workers and CoW-forked declaration prefix pools.
- **Zero-TCB tactic accelerators ([`plugins/`](../plugins/))**: External tactic accelerators and counterexample finders run out-of-process over single-line JSONL `stdin`/`stdout` behind `SpeculativeGate` (`untrusted_accelerator_kernel_replay_sound`)—every proposed proof replays through the Lean 4 kernel in a prefix-truncated environment with zero target self-reference.
- **Reference incremental verification measurements**: Warm single-theorem checks on `lfglabs-dev/verity` (`Uint256.add_comm`, warm `ZygoteWorker`) measured **`2.80 ms`** (`1,280×` vs. `3,587.5 ms` cold `lake env lean`), cached `pr-verify --base HEAD` across `verity` (9,275 shards) measured **`23.89 ms`**, and in-process C-ABI counterexample triage measured **`~3 ns`** vs. `40 µs` JSON-RPC IPC.

---

## 5. Repository Layout

- [`lean/TurboLean/`](../lean/TurboLean/) — Formal specs (`Spec.lean`), C-ABI policy gates (`PolicyGates.lean`, `FastCheckCore.lean`), statement hashing, in-kernel axiom inspector (`Inspector.lean`, `Proofs/AxiomAudit.lean`), proved-runs certificate gate (`ProvedRuns.lean`), and warm `ZygoteWorker`.
- [`crates/turbo-lean/`](../crates/turbo-lean/) — Rust CLI, MCP server, DAG module scheduler, rolling release CAS sync (`cache_sync.rs`), `bwrap` sandboxed PR verifier, `audit-spec` auditor, CAS/Zygote orchestrator, and C-ABI bridge.
- [`verification/con-leche-bridge/`](../verification/con-leche-bridge/) — Formal soundness bridge to upstream `leanprover/con-leche`.
- [`plugins/`](../plugins/) — Reference zero-TCB JSONL-stdio tactic-accelerator plugins.
- [`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md), [`docs/dependency-cones.md`](dependency-cones.md), [`docs/specs/PROVED_RUNS_SPEC_CARD.md`](specs/PROVED_RUNS_SPEC_CARD.md), [`docs/specs/DAG_SCHEDULE_SPEC_CARD.md`](specs/DAG_SCHEDULE_SPEC_CARD.md), & [`roadmap/`](../roadmap/README.md) — TCB boundary, dependency cones (~32 MiB `TLCP` v1 zstd pack shards), proved-runs and DAG schedule admission spec cards, north-star goals ([`GOALS.md`](../roadmap/GOALS.md)), open challenges ([`OPEN_CHALLENGES.md`](../roadmap/OPEN_CHALLENGES.md)), and cheat-proof theorem contracts ([`VALIDATION_CONTRACTS.md`](../roadmap/VALIDATION_CONTRACTS.md)).

---

## 6. `pr-verify` Verification & Policy Notes

When a PR changes a Git dependency, `pr-verify` compares the two revisions using each
manifest's exact commit. The baseline requires full Git pins and project-local path
dependencies present in the base tree. Trusted builds may also use ignored local
packages under the Lake packages directory with matching manifest entries.
Git dependencies with a `subDir` are unsupported
for this comparison.

Statement snapshots omit submodules only when the package configuration places
them outside Lean and Lake inputs. For a HEAD overlay, the index must contain the
same submodule paths and commits as HEAD, with no conflicts. A submodule can be
absent, an empty directory, or a clean checkout at the pinned commit. The check
uses Git status including nonignored untracked files. Initialized checkouts
with nested submodules or Git metadata outside the repository and its Git
directory are unsupported. No submodule contents are copied into the overlay.

Some Lean commands find their package by walking up from the input file to a
Lake configuration file. For trusted local verification, keep declaration
probes and audited proof shards inside that package. From its root, run

```sh
(
  set -eu
  test ! -L .lake
  mkdir -p .lake
  scratch=$(mktemp -d "$PWD/.lake/pr-verify.XXXXXXXX")
  trap 'rm -rf "$scratch"' EXIT
  mkdir -m 700 "$scratch/tmp"
  export TMPDIR="$scratch/tmp" TURBO_LEAN_STAGING_DIR="$scratch/staging"
  export TURBO_LEAN_NO_DAEMON=1
  turbo-lean pr-verify --mode trusted --base origin/main --json
)
```

Use a trusted checkout with a Git-ignored, non-symlinked `.lake` directory.
Let Turbo create the private staging directory with mode `0700`. A directory
with wider permissions may cause a fallback outside the package.
Setting only `TMPDIR`
can leave proof shards under `/dev/shm`. The generated files still have temporary
names. This setup supports ancestor lookup only. It cannot reproduce the exact
source filename or provide a sandbox for untrusted code.

If native Lake recipes need offline inputs, trusted callers can set
`TURBO_LEAN_TRUSTED_BASE_WORKTREE` to a clean checkout of the exact base commit with
its dependencies prepared. Verify the provenance of ignored inputs such as C sources
before using that checkout. Turbo checks the checkout and package pins, copies validated
recipe artifacts privately and disables reuse of the baseline statement cache.
For private Git packages with stripped Git metadata, Turbo gives stock Lake a
snapshot-local path to the same pinned files. The original manifest stays unchanged.
Existing package overrides conflict with this mode. This prevents a second checkout
during fallback. Projects must still prepare any external inputs required by their
own native build recipes.
Untrusted verification ignores the variable and materializes the pinned base dependencies.

