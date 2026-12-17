# Adopting `turbo-lean` in a Lean 4 Project (5-Minute Guide)

This guide walks through adopting `turbo-lean` in a downstream Lean 4 repository (using a clean project layout like `lfglabs-dev/verity` as the template): installing the CLI, adding a minimal `turbo-lean.toml`, running the local developer loop, wiring up GitHub Actions for untrusted PRs and trusted `main` CI, selecting kernel engines, and configuring escape hatches.

---

## 1. Install `turbo-lean`

Choose whichever installation path fits your workflow (`x86_64` and `aarch64` Linux, plus Apple Silicon macOS for local development):

### Recommended: `install.sh` + `setup` + `doctor`

```bash
curl -fsSL https://raw.githubusercontent.com/Th0rgal/turbo-lean/main/install.sh | sh   # installs ~/.local/bin/turbo-lean
turbo-lean setup     # registers the `turbo-lean mcp` server with detected coding agents (Claude Code, Codex; prints OpenCode steps)
turbo-lean doctor    # checks toolchain, git, bwrap, MCP handshake and registration; non-zero only on blocking failures
```

The installer verifies the archive's SHA-256 and, when GitHub CLI is available, runs `gh attestation verify <archive> --repo Th0rgal/turbo-lean`. A missing `gh` or failed attestation only warns by default; to require signed build provenance, authenticate `gh`, review `install.sh` from a trusted checkout, and run `TURBO_LEAN_REQUIRE_ATTESTATION=1 sh ./install.sh`. Coding agents should follow [`docs/AGENT_ONBOARDING.md`](AGENT_ONBOARDING.md).

### Option A: `cargo install` (from Git)

```bash
cargo install --git https://github.com/Th0rgal/turbo-lean --locked turbo-lean
turbo-lean --version
```

### Option B: Prebuilt Release Binary

Download the archive for your platform from [GitHub Releases](https://github.com/Th0rgal/turbo-lean/releases), extract `turbo-lean` into a directory on your `PATH` (e.g. `~/.local/bin`), and confirm with `turbo-lean --version`.

### Option C: GitHub Actions (`action.yml`)

No manual install is required in CI: reference `uses: Th0rgal/turbo-lean@main` (or pin a commit SHA) in your workflow. The composite action builds and caches the `turbo-lean` binary automatically per runner OS/arch.

> **Prerequisite for `pr-verify` / `ci-verify`:** Git `>= 2.46` is required (if system `/usr/bin/git` is older, set `TURBO_LEAN_GIT=/path/to/git`). Untrusted PR mode (`--mode untrusted`) uses `bubblewrap` (`bwrap`) on Linux.

---

## 2. Add a Minimal `turbo-lean.toml`

Create `turbo-lean.toml` at your repository root (next to `lakefile.lean` / `lakefile.toml` and `lean-toolchain`):

```toml
# Example template based on a clean downstream Lean 4 project (e.g. lfglabs-dev/verity)

[cache]
auto_pull = true
repo = "lfglabs-dev/verity"
tag = "turbo-lean-cache"

[verify]
max_mechanical_net_loc = 400
max_mechanical_files = 12
protected_paths = [
  "Verity/Specs/**",
  "Verity/Core/Semantics.lean",
]
```

What each section does:

- **`[cache]`**: Enables automatic read-only hydration from the rolling `turbo-lean-cache` GitHub Pre-Release (`TURBO_LEAN_NO_AUTO_PULL=1` disables auto-pull when CI runs `cache pull` explicitly). If your project also uses `cas.lean.ci` dependency cones (Mathlib/Batteries/ProofWidgets), add `url = "https://cas.lean.ci"` and `dep_cones = true` (see [`docs/dependency-cones.md`](dependency-cones.md); cones ship as deterministic ~32 MiB `TLCP` v1 zstd pack shards).
- **`[verify]`**: Read **strictly from `--base`** during `pr-verify` and unioned fail-closed with built-in implicit protected paths (`.github/**`, `turbo-lean.toml`, `TRUSTED.md`, `lakefile.*`, `lean-toolchain`, `**/Spec.lean`, `c/**`). PRs are classified into `docs_only`, `mechanical_only`, or `spec_or_tcb_delta`.

---

## 3. Local Developer Loop

```bash
# 1. Hydrate pre-warmed .olean + Lake traces on a fresh checkout or after rebase
turbo-lean cache pull

# 2. Fast local drop-in for `lake build`
#    Uses isolated "local_unaudited" CAS (no redundant kernel replay, 0 HMAC stamps)
turbo-lean build

# 3. Millisecond single-file or single-declaration check (PrefixEnv sharding + Zygote worker)
turbo-lean check Verity/Proofs/Uint256.lean --decl Verity.Uint256.add_comm

# 4. Full independent kernel replay (`Kernel.Environment.replay` + `KernelGate`)
#    Mints "trusted" CAS authority; run before cutting a release or debugging a CI failure
turbo-lean build --audit
```

> **Trust boundary:** `turbo-lean build` is fast by default because it writes only to the isolated `"local_unaudited"` CAS domain. `turbo-lean cache push` never publishes `"local_unaudited"` artifacts—only artifacts audited by `build --audit` or `ci-verify` receive `"trusted"` CAS authority.

---

## 4. GitHub Actions Workflow (PR Gate + Main CI & Rolling Cache)

Save this as `.github/workflows/lean-verify.yml` (adjust `project-dir` if your `lakefile.lean` lives in a subdirectory):

```yaml
name: Lean 4 Verification

on:
  pull_request:
  push:
    branches: [main]

jobs:
  # Untrusted PR gate: read-only permissions, sandboxed elaboration, statement pinning
  pr-verify:
    if: github.event_name == 'pull_request'
    runs-on: ubuntu-latest
    permissions:
      contents: read
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0

      - name: Pull Rolling turbo-lean CAS Cache
        uses: Th0rgal/turbo-lean@main
        with:
          project-dir: "."
          command: "cache-pull"
          cache-release-tag: "turbo-lean-cache"

      - name: Incremental Lean 4 PR Verification
        id: verify
        uses: Th0rgal/turbo-lean@main
        with:
          project-dir: "."
          command: "pr-verify"
          mode: "untrusted"
          base-ref: "origin/${{ github.base_ref }}"
          cache-release-tag: "turbo-lean-cache"
          disallow-statement-changes: "true"
          receipt-path: "pr-receipt.json"

  # Trusted main-branch CI: full kernel replay, receipt generation, and rolling CAS publish
  ci-verify:
    if: github.event_name == 'push' && github.ref == 'refs/heads/main'
    runs-on: ubuntu-latest
    permissions:
      contents: write
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0

      - name: Full Trusted CI Verification & CAS Seed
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

      - name: Publish Rolling turbo-lean CAS Cache
        env:
          GH_TOKEN: ${{ secrets.GITHUB_TOKEN }}
        uses: Th0rgal/turbo-lean@main
        with:
          project-dir: "."
          command: "cache-push"
          cache-release-tag: "turbo-lean-cache"
          cache-keep: "5"
```

Security note: keep `pull_request` jobs strictly at `permissions: contents: read`. Grant `contents: write` only to the trusted default-branch `push` job that runs `cache-push`.

---

## 5. Kernel Engine Selection & Trust Policy

`check`, `pr-verify`, and `ci-verify` accept `--kernel <engine>` (or `[kernel] engine = "..."` in `turbo-lean.toml`):

| Engine | Behavior |
| --- | --- |
| `standard` *(default)* | Official Lean 4 kernel from your project's pinned `lean-toolchain`. |
| `con-leche` | Independent second-kernel auditor (`leanprover/con-leche`), pinned by commit and verified by SHA-256 immediately before spawn. |
| `both` | Runs **both** the official Lean 4 kernel and `con-leche` and requires both to accept. |
| `auto` | Probes for a pinned, SHA-256-verified `con-leche` binary and falls back cleanly to `standard` if unavailable. |
| `both-alien` | Runs the official Lean 4 kernel in lockstep with the [`tani/alien`](https://github.com/tani/alien) checker (pinned by commit and SHA-256, `TURBO_ALIEN_SHA256`) over an authenticated NDJSON export cache; both must accept. |
| `alien` | `alien` checker alone. Local/differential use only: **forbidden on trusted CI / `ci-verify` / `pr-verify` paths** (fail-closed; use `both-alien`). |

```bash
# Cross-check a declaration or PR with both the official kernel and con-leche
turbo-lean check Verity/Proofs/Uint256.lean --decl Verity.Uint256.add_comm --kernel both
turbo-lean pr-verify --base origin/main --mode untrusted --kernel both
```

Optional `turbo-lean.toml` default:

```toml
[kernel]
engine = "standard" # "standard" | "con-leche" | "both" | "auto" | "both-alien" | "alien" (local only)
```

**Trust policy:** `con-leche` is an optional differential/independent auditor pinned by SHA-256 (`TURBO_CON_LECHE_ALLOWLIST_SHA256` / `TURBO_CON_LECHE_REQUIRE_RECEIPT_SHA256=1`) and **never replaces the official Lean 4 kernel on trusted CI paths**. `alien` / `both-alien` assume a trusted exporter and a private node replay key (see [`docs/TRUSTED_BASE.md#alien-export-cache`](TRUSTED_BASE.md#alien-export-cache)). See [`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md) for the full kernel routing and provenance specification.

**Toolchain and binary pins:**

- `--kernel con-leche` / `both` (and `auto`'s con-leche route) require the project's `lean-toolchain` to match the pinned con-leche toolchain **exactly**; release candidates such as `v4.37.0-rc1` against a `v4.36.0` pin are refused with `toolchain ... does not exactly match pinned ...` (`auto` falls back to `standard`). The pin is part of the kernel trust boundary, so turbo-lean does not accept an "export-format compatible" toolchain instead. To cross-check such a project now, run a stock con-leche over a `leanexport` NDJSON export outside turbo-lean; relaxing the pin needs a spec change (Spec Brief) to `kernel.rs`.
- `--kernel alien` / `both-alien` verify the alien binary against `TURBO_ALIEN_SHA256` before spawning it. The digest depends on the build (SBCL version, build host), so two builds of the same alien revision usually differ: each locally built alien binary needs its own `TURBO_ALIEN_SHA256` entry, computed with `sha256sum` on that binary.

**Sharing builds between machines (`export` / `import` / `sync`):** packs carry only audited (`trusted`) actions. A fast-local `turbo-lean build` records `local_unaudited` actions, which are never exported, so `turbo-lean export` on such a store fails with a message pointing at `turbo-lean build --audit` instead of writing an empty pack; `--allow-empty` writes the empty pack anyway. `export --cone <target>` reads the `--project-dir` (default: current directory) `turbo-lean.toml`, so `[host_effects] trust` applies to it as it does to `build`.

---

## 6. Troubleshooting & Escape Hatches

`turbo-lean` fails closed on non-standard axioms, root-package FFI, checking-weakening commands, and unverified host effects in dependencies. All allowlists below are read from `--base` during `pr-verify` (a PR cannot widen its own policy) and are hashed into the kernel policy digest.

### Custom / Auxiliary Axioms (`[axioms]`)

By default only `{propext, Quot.sound, Classical.choice}` are permitted (`sorryAx` and `Lean.trustCompiler` are **never** allowlistable). If your project uses `bv_decide` or another approved auxiliary axiom:

```toml
[axioms]
allow = [
  "*._native.bv_decide.ax_*",
]
```

*(Similarly, projects with explicit `@[csimp]` rules can allowlist them via `[csimp] allow = [...]`.)*

### Root-Package FFI (`[ffi]`)

The kernel gate rejects any root-package `@[extern]` unless it is explicitly listed as `Module=declaration=c_symbol`:

```toml
[ffi]
allow = [
  "Verity.FFI.Posix=Verity.FFI.Posix.getpid=verity_getpid",
]
# Optional: opt in to caching FFI modules (only when precompileModules is off
# and all listed C sources are regular, non-symlinked files inside the package)
cache_sources = [
  "c/shim.c",
  "c/include/**",
]
```

Tip: generate or verify the `[ffi] allow` table directly from your Lean sources with `scripts/ffi_allowlist.py`:

```bash
python3 scripts/ffi_allowlist.py /path/to/your-project          # update [ffi] in turbo-lean.toml
python3 scripts/ffi_allowlist.py /path/to/your-project --check  # fail CI if a new @[extern] is unlisted
```

### Test Modules with `run_cmd` / `run_elab` / `run_meta` (`[hygiene]`)

`turbo-lean` rejects top-level `run_cmd`, `run_elab`, and `run_meta` as potential checking-weakening commands. Waive test-only modules with module globs:

```toml
[hygiene]
test_modules = [
  "Verity.Tests.*",
]
# Optional: if your project or a dependency defines macros containing
# run_cmd/run_elab/run_meta inside balanced syntax quotations (e.g. Mathlib linters):
allow_macro_cmd = true
```

Waived `test_modules` are built and checked but never cached or published, and checking-weakening options (`debug.*`, `weak.*`, `warn.sorry false`) remain unconditionally rejected.

### Host-Effect Trust for Pinned Dependencies (`[host_effects]`)

If a clean, git-pinned dependency module reads host state (environment variables or files) during elaboration or import (for example a tactic linter or search client), `turbo-lean check` refuses to assume its `.olean` is fresh unless your project explicitly audits and trusts it:

```toml
[host_effects]
trust = [
  "Mathlib.Tactic.Says",
  "LeanSearchClient.*",
]
```

This applies **only** to clean git-pinned dependencies (never root modules or dirty/path dependencies), is read from `--base` in `pr-verify`, and is bound into the kernel policy digest so verdicts are never reused across different trust lists.
