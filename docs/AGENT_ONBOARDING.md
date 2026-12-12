# TurboLean onboarding for coding agents

Audience: an AI coding agent (Claude Code, Codex, OpenCode) that was handed this repository's URL and must get a user's Lean 4 project checking with TurboLean, without asking the user for help. Every step below is non-interactive.

## Install

```sh
curl -fsSL https://raw.githubusercontent.com/Th0rgal/turbo-lean/main/install.sh | sh
```

This installs a prebuilt binary to `~/.local/bin/turbo-lean` (override with `TURBO_LEAN_INSTALL_DIR`). Make sure that directory is on `PATH` (`export PATH="$HOME/.local/bin:$PATH"`). Prerequisites: [elan](https://github.com/leanprover/elan) with the project's toolchain, and git ≥ 2.46 (see [Git requirement](#git-requirement)).

Then run, in this order:

```sh
turbo-lean setup     # registers the MCP server with every coding agent it finds
turbo-lean doctor    # checks toolchain, git, bwrap, MCP handshake, registration
```

Both accept `--json`. `doctor` exits non-zero only on blocking failures (warnings never block).

## MCP setup

`turbo-lean setup [--agent auto|claude|codex|opencode|all] [--scope user|project] [--project-dir DIR] [--dry-run]` registers `<abs-path-to-turbo-lean> mcp` as the MCP server `turbo-lean`. It is idempotent: an identical entry is left alone, a different one is replaced (extra fields such as `env` are kept; if the replacement fails the previous entry is restored). `--project-dir` must exist and is resolved to its Lean project root. `setup` exits non-zero if a selected agent's CLI failed; a missing CLI or an agent without an automatic path is a printed manual step and exits 0. When it creates or updates a project `.mcp.json` it rewrites the file atomically with keys sorted alphabetically. One user-scope registration serves every project, because the server resolves the project and toolchain per call (pass `project_dir` in a tool call to target another project).

| Agent | What `setup` runs | Manual equivalent |
|---|---|---|
| Claude Code | `claude mcp add -s user turbo-lean -- <bin> mcp` (user scope), or writes `.mcp.json` (`--scope project`) | `.mcp.json`: `{"mcpServers":{"turbo-lean":{"type":"stdio","command":"<bin>","args":["mcp"]}}}` |
| Codex | `codex mcp add turbo-lean -- <bin> mcp` (writes `[mcp_servers.turbo-lean]` to `~/.codex/config.toml`) | same command |
| OpenCode | prints the manual step (OpenCode's MCP config layout changed between versions, so `setup` does not write it) | add a local server `turbo-lean` with `{"type":"local","command":["<bin>","mcp"]}` to the `mcp` section of `opencode.json`; the exact nesting depends on your version, see <https://opencode.ai/docs/mcp-servers/> |

After `setup`, **restart the agent session**: MCP servers load at session start. The tools are `turbo_check_decl`, `turbo_agent_step`, `turbo_try_candidates`, `turbo_auto_close`, `turbo_diagnose_file`, `turbo_fast_check`, `turbo_audit_spec`, `turbo_pr_verify`, `turbo_agent_analytics`, and `pool.attach` / `pool.check` / `pool.stats` / `pool.evict`.

**For edit/check loops use these MCP tools (or `turbo-lean check`), not `lake build`.** They keep a warm Lean process and cache by content, so re-checking one declaration takes milliseconds to seconds instead of a full rebuild.

## First check

On a Lean project (a directory with `lean-toolchain` and a lakefile), in the project root:

```sh
turbo-lean build                                             # once, if the project was never built
turbo-lean check Proj/Basic.lean --decl my_theorem --project-dir .
```

Or, from an agent session with MCP, call `turbo_check_decl` with `{"file": "/abs/path/Proj/Basic.lean", "decl": "my_theorem"}` (omit `decl` to check the whole file). A passing result means the Lean kernel accepted the declaration with no `sorryAx` and only standard axioms. On failure the diagnostics are compacted and include a `+`/`-`/`~` proof-state diff against your previous attempt (pass it back as `prior_goals`).

## Trust model

TurboLean never lowers the kernel check. Some projects (typically those depending on Mathlib) need the user's project to declare policy in `turbo-lean.toml` at the project root. Who may set what:

| Knob | Who sets it | Why |
|---|---|---|
| `[host_effects] trust` | The agent, following the procedure below, then tells the user | Declares which clean git-pinned dependency modules build host-independent `.olean`s. Proofs are still kernel-checked. |
| `[host_effects] trust_pure_elab` | The agent proposes, the user confirms | Attests that path-dependency elaborator/macro modules are pure. Config-only, base-pinned in `pr-verify`, forced off in `--mode untrusted`. |
| `[axioms] allow`, `[csimp] allow`, `[ffi] allow` (also `[unsafe] allow`, `[implemented_by] allow`) | **The user only** | They change what "verified" means (extra axioms, `@[csimp]` replacements, native FFI). |
| `--allow-sorry`, `--allow-macro-cmd`, `[hygiene] allow_macro_cmd`, `[hygiene] test_modules` | **The user only** | They relax hygiene or accept unfinished proofs. |
| `pr-verify --disallow-statement-changes` (MCP `turbo_pr_verify` `disallow_statement_changes`) | The user decides | Statement pinning is **opt-in** (default off): it fails closed when a theorem statement or definition signature changed relative to `--base`. Do not turn it off to get a PR through. |
| Always enforced, no knob | n/a | Kernel check of every declaration; no `sorryAx`; only `propext`, `Quot.sound`, `Classical.choice` unless the user allowed more above. |

In `pr-verify` the policy tables in `turbo-lean.toml` are read from the trusted base revision (`--base`), never from the PR head, so editing them in a PR does not weaken that gate. `ci-verify` does the same when given `--base`; without `--base` it ignores project allowlists and uses restrictive defaults (see [TRUSTED_BASE.md](TRUSTED_BASE.md), section 4).

### What `[host_effects] trust` means

It is **not** "skip re-verification", and it does not skip kernel checking. Two halves:

- **What it skips.** Some dependency modules read host state (environment variables, files) while elaborating or importing, or embed files through `include_str` that Lake does not track. TurboLean cannot prove such a module's `.olean` is the faithful build of its source, and refuses it and everything importing it. For a module listed under `[host_effects] trust` that belongs to a **clean, git-pinned dependency** (clean checkout of the revision in `lake-manifest.json`), TurboLean accepts that the `.olean` is the faithful build of its pinned source, without proving it: it skips the host-state freshness refusal and the include/Lake-input coverage check (`crates/turbo-lean/src/module_builder/host_effects.rs`, `source_ineligible_for_stamp_reuse*`). It never applies to the root project, path dependencies or dirty checkouts.
- **What it does not skip.** Every imported non-toolchain `.olean`, trusted or not, must still carry kernel-replay authority in the store or be replayed by the Lean kernel now (`ensure_imported_oleans_replayed_with_roots_and_axioms` in `host_effects.rs`, which never consults the trust list). Declarations of your project are kernel-checked as always.

The residual assumption is therefore that a listed module's `.olean` corresponds to its pinned source (for example, its statements were not shaped by host state), not that its proofs are valid. The list is bound into the kernel policy digest, so no verdict reached under one trust list is reused under another (`docs/TRUSTED_BASE.md`, assumptions register, item 2).

### Procedure when `check` refuses host-effect modules

The refusal reads `Refusing to trust stale external host-effect dependency module(s) ...`. The "rebuild the dependency" advice in it does not apply to a pinned dependency such as Mathlib; trust the modules instead.

1. Run `turbo-lean check` (or `turbo_check_decl`) and collect the module names in the refusal.
2. From that list take the **root** modules: those that themselves read host state, not modules that are listed only because they import one. If unsure, trust the modules the error names first, then re-run: any remaining ones are reported again.
3. For each, confirm it belongs to a git dependency listed in `lake-manifest.json` (its package has `"type": "git"` and the module path starts with that package's library, for example `Mathlib.Tactic.Says` in package `mathlib`). Do not trust modules of the root package or of `path` packages.
4. Add the **exact module names** under `[host_effects] trust` in the project's `turbo-lean.toml`. Avoid whole-package wildcards such as `Mathlib.*`; a narrow trailing glob such as `LeanSearchClient.*` is acceptable for a small package.

   ```toml
   [host_effects]
   trust = ["Mathlib.Tactic.Says", "Mathlib.Tactic.Linter.Header"]
   ```
5. Re-run the check, then tell the user which modules you trusted and why (the user can review the diff of `turbo-lean.toml`).

If the same modules are refused again after the edit, the dependency is probably not clean git-pinned (dirty checkout, path dependency, or unpinned revision); fix that first rather than widening the list.

## Git requirement

TurboLean runs git only through a trusted wrapper that requires git ≥ 2.46 (`crates/turbo-lean/src/trusted_tools.rs`, `MIN_GIT`), because older git silently fetches missing objects of partial clones through repository-configured helpers. Without it, TurboLean fails closed wherever it needs git: `pr-verify` / `ci-verify`, `impact`, cache sync, and the check that a dependency is a clean checkout of its pinned revision (`module_builder/freshness.rs`). That last check is what `[host_effects] trust` depends on, so without git ≥ 2.46 Mathlib-style dependencies count as not pinned, the trust list cannot apply and their host-effect modules stay refused. A project without git dependencies or host-effect modules can still use `check` and MCP. `turbo-lean doctor` reports a too-old git as a warning, not a blocking failure.

Check with `turbo-lean doctor`. Remedies:

- Ubuntu/Debian: `sudo add-apt-repository ppa:git-core/ppa && sudo apt install git`
- macOS: `brew install git`
- Any system: install git ≥ 2.46 anywhere **outside** the project checkout and `export TURBO_LEAN_GIT=/abs/path/to/git`.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `turbo-lean: command not found` | `export PATH="$HOME/.local/bin:$PATH"` (or the `TURBO_LEAN_INSTALL_DIR` you used). |
| Tools are missing in the agent session | Restart the session after `turbo-lean setup`; verify with `turbo-lean doctor` (`mcp_registration`). |
| `Trusted Git unavailable ... Git >= 2.46` | See [Git requirement](#git-requirement). |
| `Refusing to trust stale external host-effect dependency module(s)` | Follow the [procedure](#procedure-when-check-refuses-host-effect-modules). |
| `doctor` reports the toolchain as not usable | Run the `elan toolchain install <toolchain>` line it prints (the project's `lean-toolchain`). TurboLean refuses toolchains older than Lean 4.31 (`resolve_toolchain_compiler_with_roots` in `crates/turbo-lean/src/module_builder/dag.rs`). |
| First `check` on a large project (Mathlib) is slow or times out | Run `turbo-lean build` once to warm the caches. The per-request budget is 90 s by default: raise it with `TURBO_LEAN_TIMEOUT_MS=900000` or `turbo-lean check --timeout SECONDS`. |
| `pr-verify` / `ci-verify` says bubblewrap is unavailable | `sudo apt install bubblewrap` (Linux only; not needed for `check` or MCP). |
| `claude`/`codex` CLI not found by `setup` | Install the CLI, or use the manual equivalents in [MCP setup](#mcp-setup). |
| OpenCode tools missing | OpenCode is configured manually; check with `opencode mcp list`. |
