<p align="center">
  <img src="logo.svg" width="160" alt="turbo-lean" />
</p>

<h1 align="center">turbo-lean</h1>

<p align="center">
  <strong>Content-addressed incremental verifier, parallel Lake build orchestrator, sandboxed untrusted PR gate, and persistent Zygote MCP daemon for Lean 4.</strong>
</p>

<p align="center">
  <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <b>turbo-lean</b> ·
  <a href="https://github.com/Th0rgal/lean-native">lean-native</a> ·
  <a href="https://github.com/Th0rgal/lean-sys">lean-sys</a> ·
  <a href="https://github.com/Th0rgal/lean-ui">lean-ui</a>
</p>

## Install (for agents and humans)

```sh
curl -fsSL https://raw.githubusercontent.com/Th0rgal/turbo-lean/main/install.sh | sh   # -> ~/.local/bin/turbo-lean
turbo-lean setup    # registers the MCP server with every Claude Code / Codex / OpenCode found (idempotent; --dry-run, --json)
turbo-lean doctor   # checks toolchain, git >= 2.46, bwrap, MCP handshake, registration (--json)
```

- Needs [elan](https://github.com/leanprover/elan) with the project's toolchain and **git >= 2.46** (Ubuntu: `sudo add-apt-repository ppa:git-core/ppa && sudo apt install git`; macOS: `brew install git`, then copy it out of Homebrew's tree, which is itself a git checkout and is refused (copy again after `brew upgrade git`): `mkdir -p ~/.local/libexec && cp -L "$(brew --prefix)/bin/git" ~/.local/libexec/git`, and `export TURBO_LEAN_GIT=~/.local/libexec/git`; without sudo, build git into your home directory as shown in [docs/AGENT_ONBOARDING.md](docs/AGENT_ONBOARDING.md#git-requirement); or `export TURBO_LEAN_GIT=/abs/path/to/git`. Export it before `turbo-lean setup` so the agents' MCP server inherits it, and rerun `setup` after changing it. With an older git, `check` and MCP still verify a project without git dependencies or host-effect modules, after a warning, re-checking an edit's dependents with Lake; Mathlib-style projects, `pr-verify` and `ci-verify` need git >= 2.46).
- Manual MCP equivalent: `claude mcp add -s user turbo-lean -- ~/.local/bin/turbo-lean mcp` or `codex mcp add turbo-lean -- ~/.local/bin/turbo-lean mcp` (use the absolute path). Then restart the agent session.
- Use the MCP tools (`turbo_check_decl`, `turbo_agent_step`, ...) or `turbo-lean check FILE --decl NAME` for edit/check loops, **not** `lake build`.
- Mathlib-style projects may need `[host_effects] trust` in `turbo-lean.toml`; the agent procedure and who may set which trust knob are in [docs/AGENT_ONBOARDING.md](docs/AGENT_ONBOARDING.md#trust-model).

Full agent runbook: [docs/AGENT_ONBOARDING.md](docs/AGENT_ONBOARDING.md) (also [llms.txt](llms.txt)).

`turbo-lean` accelerates Lean 4 proof development, distributes pre-warmed content-addressed build artifacts across machines and CI runners, and hardens untrusted PR verification on top of [`lean-sys`](https://github.com/Th0rgal/lean-sys). For formally verified native code generation (`LCNF → LNIR0 → LLVMAst`, `--backend=lnir|lake-llvm|hybrid`), see its standalone companion compiler [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native).

---

## Core Capabilities

1. **Sub-2ms Incremental Proof Verification, Module Early-Cutoff & Warm Zygote Daemon**:
   - Re-check edited theorems in milliseconds via persistent `turbo-zygote` (`Command.State`) workers, CoW-forked declaration prefix pools, content-addressed `.olean`/shard caching (`.tlpack`), and topological dependency cones instead of rebuilding whole Lake packages.
   - **Module private early-cutoff (`#679`)**: splits each module's public export interface digest from its private proof/body digest so proof-body edits that leave public signatures unchanged avoid cascading downstream rebuilds.
   - Expose agent-ready tools over MCP (`turbo_fast_check`, `turbo_agent_step`, `turbo_audit_spec`, `turbo_check_decl`, `turbo_try_candidates`, `turbo_auto_close`, `turbo_diagnose_file`, `turbo_pr_verify`, `turbo_agent_analytics`, `pool.*`).
2. **Pre-Warmed Rolling Release CAS Sync (`turbo-lean cache pull` / `cache push`)**:
   - Publish SHA-256-verified portable `.tlpack` bundles to a rolling GitHub Pre-Release (`turbo-lean-cache`, retaining `--keep N` recent `main` entries) on `push` to `main`, and hydrate fresh checkouts or CI runners from the nearest first-parent ancestor via `turbo-lean cache pull` (or automatically via `[cache] auto_pull = true` in `turbo-lean.toml`).
3. **Fail-Closed Untrusted PR Gate & Trust Tiering (`KernelGate` / `pr-verify` / `ci-verify`)**:
   - Enforce in-kernel transitive axiom checks (`{propext, Quot.sound, Classical.choice}`), reject `sorryAx` / `native_decide` / `trustCompiler` / `unsafe` / unpinned `@[extern]` / `@[implemented_by]` / unpinned `@[csimp]` / non-core nested inductives, pin theorem statements from kernel declarations against `--base`, run untrusted elaboration inside `bubblewrap` (`bwrap`) sandboxes, select kernel engines fail-closed (`--kernel auto|standard|con-leche|both`), and emit BLAKE3 provenance receipts (`schema_version = 2`, with optional Ed25519 signatures).
   - **Protected-path PR trust tiering (`[verify] protected_paths`)**: evaluates `[verify] protected_paths` (unioned fail-closed with implicit TCB globs) strictly from `--base`'s `turbo-lean.toml` to classify PRs into `trust_tier` (`docs_only`, `mechanical_only`, or `spec_or_tcb_delta`) along with `touched_protected_paths`, `auto_merge_eligible`, and `slop_flags`.
4. **Specification Auditing (`audit-spec --proved-runs`), `twins` Lint & Counterexample Triage (`fast-check`)**:
   - Audit Lean specifications for vacuous hypotheses, tautological definitions, shadow stubs, horizontal packing, and compiled `.olean` axiom hygiene (`turbo-lean --json audit-spec [--policy strict-proofs] [--kernel] <Spec.lean>`).
   - **Proved-vs-executed verification (`#681`, `audit-spec --kernel --proved-runs`)**: runs the formally verified Lean 4 decision procedure `TurboLean.ProvedRuns.verifyProvedRunsCertificate` in-process over compiled `.olean` closures to verify module-wide `0 sorryAx`, trace executable reachability across `@[csimp]`/`@[implemented_by]`/LCNF/IR, enforce **`twins`** anti-legacy universal equivalence linting, and require line-locked BLAKE3/SHA-256 pins in **`TRUSTED.md`** for every reachable trust boundary (`extern`, `implemented_by`, `unsafe`, `partial`, `axiom`).
   - Reject false conjectures quickly via local multi-core CPU `fast-check` with Lean-kernel counterexample certification and classify counterexamples (`CandidateBug | SpecTooStrong | ReferenceDiscrepancy`) through 75 zero-runtime C-ABI symbols (`49 turbo_spec_*` + `26 leansys_*`) compiled straight from [`lean/TurboLean/Spec.lean`](lean/TurboLean/Spec.lean), [`lean/TurboLean/PolicyGates.lean`](lean/TurboLean/PolicyGates.lean), [`lean/TurboLean/FastCheckCore.lean`](lean/TurboLean/FastCheckCore.lean), and `lean-sys` into `libturbo_spec_cabi.a`.
5. **Verified Kernel Soundness Bridge (`verification/con-leche-bridge/`)**:
   - Bridges `TurboLean`'s pluggable kernel verification contract to upstream `leanprover/con-leche` (pinned rev `525bff7f8fc2eb65e0a5ea909cba43bdebb540a0`) with `0 sorryAx` and `0` non-standard axioms, alongside `TurboLean.Proofs.AxiomAudit` (`#verify_turbo_lean_axioms`, 39 kernel/elaboration/FastCheck/ProvedRuns theorems verified in-kernel) and `100/100` tight specs in `lean/TurboLean/Spec.lean`.

---

## Supported Architectures

`turbo-lean` builds and runs natively on `x86_64` and `aarch64` Linux hosts (and Apple Silicon macOS: the prebuilt `install.sh` binary supports `check`, the MCP server and the daemon; `pr-verify` / `ci-verify` in untrusted mode fail closed because bubblewrap is Linux-only, and there is no prebuilt binary for Intel Macs). `.tlpack` CAS bundles record the exporting host's architecture: portable artifacts (`.olean`, `.ilean`, `.c`, expr shards) import across architectures, while a pack carrying native objects from a different architecture is refused at import. CI runs the full build, partitioned Rust test suite, Lean/axiom gates, and self-verification on `x86_64`, a native build-and-test leg on `ubuntu-24.04-arm`, and an `aarch64-unknown-linux-gnu` cross-check.

---

## Quick Start & CLI Usage

```bash
# 1. Pre-warm local CAS & .lake/build from the rolling `turbo-lean-cache` Pre-Release, then build
turbo-lean cache pull [--project-dir <dir>] [--tag turbo-lean-cache]
turbo-lean build [target...] [--seed-shards] [--project-dir <dir>] [--diagnostics-out <report.jsonl>]
# (Stock fallback without turbo-lean: `lake build`)

# 2. Incremental Theorem Check & Deterministic Eval
turbo-lean check <file-or-dir> [--decl <id>] [--kernel auto|standard|con-leche|both] [--jobs <N>] [--max-memory-mb <MB>]
turbo-lean eval <file.lean> [--lean-path <paths>] [--timeout-ms <ms>] [--verify-determinism]

# 3. Agent Loop, Fast-Check (with Counterexample Triage) & Spec / Proved-Runs Audit
turbo-lean agent-step <file.lean> [--decl <id>] [--max-memory-mb <MB>]
turbo-lean fast-check <file.lean> [--decl <id>] [--backend cpu] # local multi-core CPU counterexample search; TURBO_LEAN_FASTCHECK_STATES=<n>
turbo-lean audit-spec <file.lean> [--policy strict-proofs] [--kernel] [--proved-runs] [--trusted-manifest TRUSTED.md]

# 4. PR/CI Verification, Rolling Cache Publish, Cryptographic Receipts & Portable CAS (.tlpack)
turbo-lean pr-verify [--base <git-ref>] [--mode untrusted|trusted] [--kernel auto|standard|con-leche|both] [--receipt <out.json>] [--signing-key <32-byte-hex>]
turbo-lean ci-verify [--base <git-ref>] [--mode untrusted|trusted] [--kernel auto|standard|con-leche|both] [--receipt <out.json>] [--signing-key <32-byte-hex>]
turbo-lean cache push [--project-dir <dir>] [--tag turbo-lean-cache] [--keep 5]
turbo-lean hydrate-traces [--project-dir <dir>] && turbo-lean seed-oleans [-p <dir>] && turbo-lean seed-shards [--project-dir <dir>]
turbo-lean verify-receipt <receipt.json> [--verify-pubkey <32-byte-hex>] [--require-signature]  # pin expected signer via --verify-pubkey; require any signature via --require-signature
turbo-lean export -o cache.tlpack && turbo-lean import cache.tlpack
```

*(For formally verified native compilation `LCNF → LNIR0 → LLVMAst` and `--backend=lnir|lake-llvm|hybrid`, see [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native).)*

### Verification & Policy Notes

- **Build Diagnostics (`build --diagnostics-out`)**: Every module's Lean messages are outputs of its cached action (its Lake `.trace` log and the `thm:trace_log` CAS entry), printed in Lake's format whether the module was compiled, restored from the CAS or reused, so a cached build prints what a fresh one would. After a successful build, `--diagnostics-out <file>` writes the messages of every root-package module in the targets' cone as JSON lines (`module`, `origin` = `compiled`/`cached`/`reused`, `severity`, `file`, `line`, `column`, `message`) for a CI warning gate.
- **Rolling Release Cache (`[cache]`)**: Configure `[cache] auto_pull = true`, `repo = "OWNER/REPO"`, and `tag = "turbo-lean-cache"` in `turbo-lean.toml` so cold checkouts automatically hydrate from the nearest ancestor entry on the rolling `turbo-lean-cache` Pre-Release (anonymous public HTTPS with strict SHA-256 verification; set `TURBO_LEAN_NO_AUTO_PULL=1` to skip auto-pull when CI invokes `cache pull` explicitly).
- **Dependency cones (`[cache] dep_cones`)**: trusted default-branch pushes publish the kernel-replayed `.olean`s of pinned dependency packages (Mathlib, ProofWidgets, ...) on `cas.lean.ci`; later trusted and untrusted builds install them by BLAKE3 instead of replaying or rebuilding the dependency. See [docs/dependency-cones.md](docs/dependency-cones.md).
- **Protected-Path PR Trust Tiering (`[verify] protected_paths`)**: List repository-specific TCB/spec globs under `[verify] protected_paths = [...]` (alongside `max_mechanical_net_loc` and `max_mechanical_files`). `pr-verify` loads `[verify]` strictly from `--base`, unions it fail-closed with built-in implicit protected paths (`.github/**`, `turbo-lean.toml`, `TRUSTED.md`, `lakefile.*`, `lean-toolchain`, `**/Spec.lean`, `c/**`, etc.), and outputs `trust_tier` (`docs_only` | `mechanical_only` | `spec_or_tcb_delta`), `touched_protected_paths`, `auto_merge_eligible`, and `slop_flags`.
- **Toolchain & Option Pinning**: Verdict-producing commands resolve `lean`, `lake`, and `leanc` strictly from the installed toolchain (`PATH` restricted to the toolchain plus `/usr/bin:/bin`). Lake compiler flags are validated against a static allowlist (`warn.sorry = true`, `debug.skipKernelTC = false`; disallowed `debug.*` / `internal.*` / `weak.<disallowed>` options are rejected, and source/lakefile scanners reject `run_elab`/`run_cmd`/`run_meta` bypasses). Non-proof edits automatically re-verify reverse-dependent modules (`bwrap`-isolated in `--mode untrusted`), while private proof-body edits trigger module early-cutoff (`#679`).
- **Configurable Axiom & `@[csimp]` Policy (`turbo-lean.toml`)**: Projects using `bv_decide` or `native_decide` can allow auxiliary axioms via `[axioms] allow = ["*._native.bv_decide.ax_*"]` (resolved from `--base` in `pr-verify`; never `sorryAx` or `Lean.trustCompiler`) and `[csimp] allow = [...]`.
- **Project FFI (`[ffi] allow`)**: The kernel gate rejects a root-package `@[extern]` unless the project lists it as trusted FFI, `[ffi] allow = ["App.Posix=App.Posix.getpid=app_getpid"]` (`Module=declaration=c_symbol`). The worker still requires each entry to be a safe `@[extern]` declaration defined in that exact module and bound to that exact symbol, so an entry admits nothing broader. `python3 scripts/ffi_allowlist.py <project-dir>` derives the table from the project's sources (rewriting only `[ffi]` in its `turbo-lean.toml`); run it with `--check` in CI so a new binding cannot surface later as a kernel-gate failure.
- **Test modules (`[hygiene] test_modules`)**: turbo-lean refuses to build a module with a top-level `run_cmd` / `run_elab` / `run_meta`, a checking-weakening command. `[hygiene] test_modules = ["App.Tests.*"]` (module globs) lets those modules build: only those commands are waived, never checking-weakening options (`debug.*`, `weak.*`, `warn.sorry false`) or syntax-quoted commands. A waived module counts as having elaboration host effects, so it and everything importing it are built but never cached or published.
- **Caching FFI modules (`[ffi] cache_sources`)**: a root-package module with `@[extern]` is never cached by default, and neither is anything that imports it. A project that does not precompile modules can opt in with `cache_sources = ["c/shim.c", "c/include/**"]` in `[ffi]` (paths relative to the package; `dir/**` takes every file under `dir`). A module is then cached when every `@[extern "sym"]` in it is allowlisted for it in `[ffi] allow`, it has no `attribute [extern]` command and no `unsafeIO`/`unsafeBaseIO`/`unsafePerformIO`, and the listed files resolve to regular, non-symlinked files inside the package. The key of each module with `[ffi] allow` entries then binds those files, the bytes of the Lake config file that compiles them and the module's own entries, identically in both trust domains, so an untrusted PR build can reuse what the trusted producer stored but still stores only `untrusted` actions. Without `precompileModules`, Lean never loads the shim while it elaborates, so the cached `.olean`/`.ilean`/`.c` cannot depend on native code. Any entry that does not resolve keeps the modules uncached. `Lean.loadDynlib` counts as a host read, so an elaborator that loads a shim stays uncached too. The daemon does not forward `cache_sources` yet, so daemon builds keep these modules uncached.
- **Host-Effect Trust for Pinned Dependencies (`[host_effects] trust`)**: A dependency module whose source may read host state (environment variables, files) at elaboration or import time cannot be proven fresh, and neither can its importers: `check` refuses them rather than trust their `.olean`. The refusal names the root-cause modules (not the importers that merely inherit it) and prints the exact `[host_effects] trust` snippet, or says first when trusted git (>= 2.46) is missing. `[host_effects] trust = ["Mathlib.Tactic.Says", "LeanSearchClient.*"]` declares that these modules of **clean git-pinned** dependencies build `.olean`s independent of host state (e.g. their host reads run only inside elaborators that emit messages or add checks). It is **not** "skip re-verification": it makes TurboLean accept, without proving it, that those `.olean`s are faithful builds of their pinned sources (skipping the host-state freshness refusal); imported `.olean`s are still kernel-replayed and declarations kernel-checked. The list is the project's own audited claim (an agent adds it following [the onboarding procedure](docs/AGENT_ONBOARDING.md#trust-model) and reports it to the user), applies to nothing else (root modules, path or dirty dependencies stay untrusted), is resolved from `--base` in `pr-verify`, and is part of the kernel policy digest, so no verdict reached under it is reused without it.
- **Worktree & Telemetry Controls**: Pass `--no-auto-worktree-link` (or `[worktree] auto_link = false`) to keep worktree build artifacts isolated without CAS hardlinking. Telemetry is local-only by default (`remote = false`) and can be disabled completely with `--no-telemetry`, `TURBO_LEAN_TELEMETRY=off`, or `turbo-lean telemetry disable`.

### GitHub Action (`uses: Th0rgal/turbo-lean@main`)

```yaml
# (a) Pull rolling Pre-Release CAS cache on PRs / cold checkouts (read-only)
- name: Pull Rolling turbo-lean CAS Cache
  uses: Th0rgal/turbo-lean@main
  with:
    project-dir: "."
    command: "cache-pull"
    cache-release-tag: "turbo-lean-cache"

# (b) Untrusted PR verification (`pull_request`) with statement pinning, trust tier & receipt output
- name: Incremental Lean 4 PR Verification
  id: verify
  uses: Th0rgal/turbo-lean@main
  with:
    project-dir: "."
    command: "pr-verify"
    mode: "untrusted"
    base-ref: "origin/main"
    cache-release-tag: "turbo-lean-cache"
    disallow-statement-changes: "true"
    receipt-path: "receipt.json"

# (c) Main-branch CI verification (`push` to `main`) and rolling Pre-Release cache publish
#     Keep PR jobs at `permissions: contents: read`; grant `contents: write` only to the
#     dedicated default-branch cache-push job.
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

- name: Push Rolling turbo-lean CAS Cache (main push only; job needs `permissions: contents: write`)
  if: github.event_name == 'push' && github.ref == 'refs/heads/main'
  env:
    GH_TOKEN: ${{ secrets.GITHUB_TOKEN }}
  uses: Th0rgal/turbo-lean@main
  with:
    project-dir: "."
    command: "cache-push"
    cache-release-tag: "turbo-lean-cache"
    cache-keep: "5"
```

*(Optional: self-hosted remote prebuild coordinators remain supported via `command: "remote-prebuild"` with `remote-prebuild-url`; see [`action.yml`](action.yml) for all inputs and outputs.)*

---

## Benchmarks

- **Incremental Proof Verification (Reported Reference Measurements)**: Warm single-theorem checks on `lfglabs-dev/verity` (`Uint256.add_comm`, warm `ZygoteWorker`) reported **`2.80 ms`** (`1,280×` vs. `3,587.5 ms` cold `lake env lean`), cached `pr-verify --base HEAD` across `verity` (9,275 shards) reported **`23.89 ms`**, and in-process C-ABI counterexample triage measured **`~3 ns`** vs. `40 µs` JSON-RPC IPC.

---

## Zero-TCB Tactic Accelerators

External tactic accelerators and counterexample finders run out-of-process over single-line JSONL `stdin`/`stdout` behind `SpeculativeGate` (`untrusted_accelerator_kernel_replay_sound`)—every proposed proof replays through the Lean 4 kernel in a prefix-truncated environment with zero target self-reference. Reference plugins live in [`plugins/`](plugins/).

---

## The Verity Lean Stack

`turbo-lean` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)** — an open-source Lean 4 toolchain, runtime, compiler, and verified application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) *(this repo)* | Content-addressed incremental Lean 4 build DAG engine, rolling GitHub Release CAS sync (`turbo-lean cache pull` / `push`), shared-RAM CoW Zygote MCP workers, sandboxed `pr-verify` / `ci-verify` with `[verify] protected_paths`, and `audit-spec --proved-runs` / `spec-card` / CPU `fast-check` |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | Standalone formally verified optimizing compiler backend (`Lean.Compiler.LCNF` → `LNIR0` → `LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, offline `lean-native optimize` with `@[csimp]` certs, plus opt-in Metal/CUDA/TPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & wire runtime (crash-atomic WAL/CAS/LSM storage, `ShmRing` IPC, zero-copy JSON/JSON-RPC 2.0, HTTP/1.1 Keep-Alive, Landlock sandboxing, and unboxed C-ABI safety gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) | Pure Lean 4 GPU-accelerated native UI engine (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType) with `233/233` kernel-checked layout, damage, focus, glyph-atlas, and Shared Verified Widget Kit specifications |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform (`OrbCore`, `OrbNode`, `OrbLocald`) backed by a formal Lean 4 decision kernel (`Orb/Kernel.lean`), native desktop shell, and Jetpack Compose Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential validation |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Standalone in-process Lean 4 multimedia engine (`lffmpeg` / `LeanAV`) with formally verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X-series camera bridge built on `lean-sys`, `lean-ui` desktop shells, and Jetpack Compose Android clients |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald`, and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor for `leanVM-b` (`LSC-1` and Tiny Tapeout SKY130 `LSC-1µ`) |

---

## Contribute in 60 Seconds

[Find available work, see who has claimed it, or request a maintainer decision.](CONTRIBUTING.md#start-here)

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

- [`lean/TurboLean/`](lean/TurboLean/) — Incremental verification specs (`Spec.lean`, `100/100` tight), C-ABI policy gates (`PolicyGates.lean`, `FastCheckCore.lean`), statement hashing, in-kernel axiom inspector (`Inspector.lean`, `Proofs/AxiomAudit.lean`), proved-runs certificate gate (`ProvedRuns.lean`), and warm `ZygoteWorker` (`turbo-zygote`).
- [`crates/turbo-lean/`](crates/turbo-lean/) — Rust CLI, MCP server, DAG module scheduler, rolling release CAS sync (`cache_sync.rs`), `bwrap` sandboxed PR verifier, `audit-spec` auditor, CAS/Zygote orchestrator, and C-ABI bridge.
- [`verification/con-leche-bridge/`](verification/con-leche-bridge/) — Formal soundness bridge to upstream `leanprover/con-leche` (`0 sorryAx`).
- [`plugins/`](plugins/) — Reference zero-TCB JSONL-stdio tactic-accelerator plugins.
- [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md), [`docs/specs/PROVED_RUNS_SPEC_CARD.md`](docs/specs/PROVED_RUNS_SPEC_CARD.md), & [`roadmap/`](roadmap/README.md) — Trusted computing base boundary, proved-runs spec card, north-star goals ([`GOALS.md`](roadmap/GOALS.md)), open challenges ([`OPEN_CHALLENGES.md`](roadmap/OPEN_CHALLENGES.md)), and cheat-proof theorem contracts ([`VALIDATION_CONTRACTS.md`](roadmap/VALIDATION_CONTRACTS.md)).
