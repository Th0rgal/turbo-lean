<p align="center">
  <img src="logo.svg" width="160" alt="turbo-lean" />
</p>

<h1 align="center">turbo-lean</h1>

<p align="center">
  <strong>Content-addressed incremental build orchestrator, millisecond theorem verifier, and fail-closed PR/CI gate for Lean 4.</strong>
</p>

<p align="center">
  <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <b>turbo-lean</b> ·
  <a href="https://github.com/Th0rgal/lean-native">lean-native</a> ·
  <a href="https://github.com/Th0rgal/lean-sys">lean-sys</a> ·
  <a href="https://github.com/Th0rgal/lean-ui">lean-ui</a>
</p>

`turbo-lean` is a drop-in accelerator for Lean 4 projects: fast content-addressed local builds with module private early-cutoff, millisecond declaration checks via persistent Zygote workers, rolling pre-warmed CAS sync for CI and fresh checkouts, and sandboxed fail-closed PR/CI verification. *(For formally verified native code generation, see [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native).)*

---

## Commands & Trust Model

| Command | Purpose | Trust Domain & Kernel Replay |
| --- | --- | --- |
| `turbo-lean build` | Fast local drop-in for `lake build` | Isolated `"local_unaudited"` CAS; no redundant kernel replay, 0 HMAC stamps |
| `turbo-lean build --audit` | Audited build producing publishable artifacts | Full independent `Kernel.Environment.replay` + `KernelGate` → `"trusted"` CAS authority |
| `turbo-lean check <file> [--decl <name>]` | Fast theorem/file checking with PrefixEnv sharding | Persistent Zygote worker + kernel check on the target cone |
| `turbo-lean pr-verify` | Fail-closed untrusted PR verification | `bwrap`-sandboxed compile + kernel replay + spec/axiom/FFI audit (`--base` policy) |
| `turbo-lean ci-verify` | Fail-closed trusted CI full verification | Full kernel replay + axiom/FFI hygiene + signed `VerificationReceipt` |
| `turbo-lean cache pull` / `cache push` | Rolling CAS sync across machines & CI runners | SHA-256-verified `.tlpack` hydrate; `cache push` exports only kernel-audited `"trusted"` artifacts |

Additional tools: `turbo-lean audit-spec` (spec vacuity & `--proved-runs` audit), `turbo-lean fast-check` (CPU counterexample search), `turbo-lean mcp` (agent MCP server), and `turbo-lean verify-receipt` (offline Ed25519/BLAKE3 receipt verification). See [`docs/ARCHITECTURE_AND_TCB.md`](docs/ARCHITECTURE_AND_TCB.md) and [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) for TCB and CAS internals.

---

## Benchmarks (Batteries, N=5 Clean `lean.ci` VM)

Measured at `456d55e0` on a clean 4 vCPU AMD Ryzen 9 9950X VM (`leanprover-community/batteries`, 189 modules, `--jobs 4`, N=5 median):

| Scenario | `turbo-lean build` | `turbo-lean build --audit` | `lake_default` | Speedup vs `lake_default` |
| --- | --- | --- | --- | --- |
| `cold_build` | **25.13 s** (652 MiB RSS) | 36.84 s (full kernel replay) | 24.06 s (652 MiB RSS) | `0.96×` (identical RSS) |
| `clean_worktree_warm_cas` | **0.93 s** | — | 24.19 s *(lake artifact cache: 0.12 s)* | **25.89×** |
| `large_rebuild_touch_foundational` | **1.80 s** | **5.73 s** | 10.28 s | **5.72×** (`1.77×` with `--audit`) |
| `large_rebuild_revert_warm_cas` | **0.60 s** | — | 10.28 s | **17.19×** |

---

## 5-Minute Quick Start

Install the prebuilt binary (Linux x86-64/arm64, Apple Silicon macOS), then register the MCP server and check the host:

```bash
curl -fsSL https://raw.githubusercontent.com/Th0rgal/turbo-lean/main/install.sh | sh
# Require signed build provenance (`gh attestation verify`) from a reviewed checkout:
#   TURBO_LEAN_REQUIRE_ATTESTATION=1 sh ./install.sh
turbo-lean setup     # register the `turbo-lean mcp` server with detected coding agents
# (or `turbo-lean setup --scope project` to write only project files, then restart the agent)
turbo-lean doctor    # check toolchain, git >= 2.46, bwrap, MCP handshake and registration
```

From source: `cargo install --git https://github.com/Th0rgal/turbo-lean --locked turbo-lean`. In CI, use the composite GitHub Action [`action.yml`](action.yml). Coding agents should follow **[`docs/AGENT_ONBOARDING.md`](docs/AGENT_ONBOARDING.md)**.

Add a minimal `turbo-lean.toml` to your Lean 4 repository root:

```toml
[cache]
auto_pull = true
repo = "OWNER/REPO"
tag = "turbo-lean-cache"
```

Run your daily loop:

```bash
turbo-lean cache pull                              # hydrate pre-warmed .olean + Lake traces
turbo-lean build                                   # fast local drop-in for `lake build`
turbo-lean check MyPkg/Proof.lean --decl my_thm    # millisecond theorem check
turbo-lean build --audit                           # full independent kernel replay before release/push
```

For full downstream onboarding—including complete GitHub Actions workflows for `pr-verify`, `ci-verify`, and `cache push`—see **[`docs/ADOPTION.md`](docs/ADOPTION.md)**:

```yaml
- uses: Th0rgal/turbo-lean@main
  with:
    command: "pr-verify"          # or "ci-verify" / "cache-pull" / "cache-push"
    mode: "untrusted"             # "trusted" on main pushes
    base-ref: "origin/main"
    cache-release-tag: "turbo-lean-cache"
    disallow-statement-changes: "true"
```

---

## Kernel Engines

- **`standard` (default)**: The upstream Lean 4 official kernel pinned by your project's `lean-toolchain`.
- **`con-leche` (optional, `--kernel con-leche|both`)**: Independent second-kernel auditor pinned by commit and SHA-256 binary digest (`--kernel both` runs both kernels; `--kernel auto` probes and falls back cleanly to `standard`). `con-leche` is an optional differential/independent auditor and **never replaces the official Lean 4 kernel on trusted CI paths**.
- **`alien` / `both-alien` (optional, `--kernel alien|both-alien`)**: [`tani/alien`](https://github.com/tani/alien) checker pinned by commit and SHA-256 (`TURBO_ALIEN_SHA256`) over an authenticated NDJSON export cache. `both-alien` runs the official kernel in lockstep with `alien`; standalone **`alien` is forbidden on trusted CI / `ci-verify` / `pr-verify` paths** (fail-closed). See [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md#alien-export-cache) and [`roadmap/STEP3_ALIEN_KERNEL.md`](roadmap/STEP3_ALIEN_KERNEL.md).

---

## Troubleshooting & Escape Hatches

`turbo-lean` fails closed on custom axioms, root-package FFI, checking-weakening commands, and unverified host effects in dependencies. Configure explicit project-audited allowlists in `turbo-lean.toml` (read strictly from `--base` during `pr-verify`):

- **`[axioms]` (`allow = [...]`)** — permit project-approved auxiliary axioms such as `bv_decide` (never `sorryAx` or `Lean.trustCompiler`).
- **`[ffi]` (`allow = ["Module=decl=c_sym"]`, `cache_sources = [...]`)** — allowlist safe root-package `@[extern]` bindings (derivable with `python3 scripts/ffi_allowlist.py <project-dir>`) and optionally cache FFI modules when not precompiled.
- **`[hygiene]` (`test_modules = ["MyPkg.Tests.*"]`)** — waive top-level `run_cmd` / `run_elab` / `run_meta` in test modules (kept uncached; never waives checking-weakening options).
- **`[host_effects]` (`trust = ["Dep.Mod.*"]`)** — declare clean git-pinned dependency modules whose host reads do not affect `.olean` output (bound into the kernel policy digest).

See **[`docs/ADOPTION.md#6-troubleshooting--escape-hatches`](docs/ADOPTION.md#6-troubleshooting--escape-hatches)** for exact copy-pasteable `turbo-lean.toml` snippets.

**`pr-verify` policy notes** — Git dependency revision comparison (full Git pins, local path deps, `subDir` unsupported), statement-snapshot submodule/HEAD-overlay rules, the package-relative staging recipe (`TMPDIR` + `TURBO_LEAN_STAGING_DIR` inside `.lake/`, `TURBO_LEAN_NO_DAEMON=1`), and offline native Lake recipes via `TURBO_LEAN_TRUSTED_BASE_WORKTREE` are documented in **[`docs/ARCHITECTURE_AND_TCB.md#6-pr-verify-verification--policy-notes`](docs/ARCHITECTURE_AND_TCB.md#6-pr-verify-verification--policy-notes)**.

---

## Documentation & Contributing

- **[`docs/ADOPTION.md`](docs/ADOPTION.md)** — 5-minute downstream adoption guide & GitHub Actions templates
- **[`docs/AGENT_ONBOARDING.md`](docs/AGENT_ONBOARDING.md)** — Non-interactive install, `turbo-lean setup` / `doctor`, MCP tools and trust knobs for coding agents
- **[`docs/ARCHITECTURE_AND_TCB.md`](docs/ARCHITECTURE_AND_TCB.md)** — CAS trust domains, diagnostics, `audit-spec --proved-runs`, MCP daemon, and repository layout
- **[`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md)** — Trusted Computing Base boundary and assumptions register
- **[`docs/dependency-cones.md`](docs/dependency-cones.md)** — Pre-replayed dependency cones for Mathlib/Batteries/ProofWidgets, shipped as deterministic ~32 MiB `TLCP` v1 zstd pack shards
- **[`docs/specs/DAG_SCHEDULE_SPEC_CARD.md`](docs/specs/DAG_SCHEDULE_SPEC_CARD.md)** & **[`docs/specs/PROVED_RUNS_SPEC_CARD.md`](docs/specs/PROVED_RUNS_SPEC_CARD.md)** — Spec cards for DAG schedule admission and proved-vs-executed runs
- **[`research/CHARTER.md`](research/CHARTER.md)** & **[`research/FRONTIER.md`](research/FRONTIER.md)** — Continuous performance research constitution, measured frontier, architecture, and experiment ledger across Cold Build, Incremental CI, and Multi-Agent programs
- **[`CONTRIBUTING.md`](CONTRIBUTING.md)** & **[`ROADMAP.md`](ROADMAP.md)** — How to contribute and active work items

`turbo-lean` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)** alongside [`lean-native`](https://github.com/Th0rgal/lean-native), [`lean-sys`](https://github.com/Th0rgal/lean-sys), and [`lean-ui`](https://github.com/Th0rgal/lean-ui).
