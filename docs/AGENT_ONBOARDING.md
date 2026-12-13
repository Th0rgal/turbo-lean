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
| Codex | `codex mcp add turbo-lean -- <bin> mcp` (writes `[mcp_servers.turbo-lean]` to `~/.codex/config.toml`). User scope only: Codex has no project-scoped MCP config, so `--scope project` prints this as a manual step | same command |
| OpenCode | prints the manual step (OpenCode's MCP config layout changed between versions, so `setup` does not write it) | add a local server `turbo-lean` with `{"type":"local","command":["<bin>","mcp"]}` to the `mcp` section of `opencode.json`; the exact nesting depends on your version, see <https://opencode.ai/docs/mcp-servers/> |

After `setup`, **restart the agent session**: MCP servers load at session start. The tools are `turbo_check_decl`, `turbo_agent_step`, `turbo_try_candidates`, `turbo_auto_close`, `turbo_diagnose_file`, `turbo_fast_check`, `turbo_audit_spec`, `turbo_pr_verify`, `turbo_agent_analytics`, and `pool.attach` / `pool.check` / `pool.stats` / `pool.evict`.

**For edit/check loops use these MCP tools (or `turbo-lean check`), not `lake build`.** They keep a warm Lean process and cache by content, so re-checking one declaration takes milliseconds to seconds instead of a full rebuild.

## First check

On a Lean project (a directory with `lean-toolchain` and a lakefile), in the project root:

```sh
turbo-lean build                                             # once, if the project was never built
turbo-lean check Proj/Basic.lean --decl my_theorem --project-dir .
```

The first check on a toolchain needs TurboLean's proof worker, compiled once per toolchain (about 45 s). Run from the project root (or with `--project-dir`), `turbo-lean setup` starts that build in the background and returns; `turbo-lean doctor` shows it as `proof_worker` (built, building or not built). A `check` that arrives during the build waits for it before its timeout starts. An MCP call waits up to 30 s, then answers with an error result saying the worker is still compiling: nothing was checked, call the tool again.

Or, from an agent session with MCP, call `turbo_check_decl` with `{"file": "/abs/path/Proj/Basic.lean", "decl": "my_theorem"}` (omit `decl` to check the whole file). A passing result means the Lean kernel accepted the declaration with no `sorryAx` and only standard axioms. On failure the diagnostics are compacted and include a `+`/`-`/`~` proof-state diff against your previous attempt (pass it back as `prior_goals`).

### Projects that depend on Mathlib

A project that imports Mathlib (or another large library) needs a one-time kernel replay of that library before its first check: TurboLean re-checks every imported library `.olean` (2,069 modules for a small Mathlib project) with the Lean kernel and records the result in its store. This is paid once per machine and library version, not per project or session.

1. Set `[host_effects] trust` first (see [Trust model](#trust-model)). Until then the first check refuses the library before any replay starts.
2. Run the first check from the shell, not through MCP: `turbo-lean check <file> --project-dir .`, with a command timeout of at least 10 minutes (or in the background). MCP clients time out tool calls (Codex after 60 s by default). On an idle 8-core VM, with this release, a cold first check took about 2.5 min (158 s, 65 s of it the replay) once the proof worker was built, and 5 min (300 s) including the worker's one-time build. It takes longer under load or on fewer cores.
3. The replay is resumable. Each batch of imported modules is recorded as soon as the kernel accepts it, so an interrupted first check (Ctrl-C, a killed command, a timeout) keeps that work, and the next check replays only the rest. Imported modules that also need a policy audit are recorded only once the whole audit run passes.
4. If an MCP call times out anyway, call it again. The shared daemon behind the MCP server keeps running the check after the client gives up. In our test the daemon kept replaying after the client gave up, and an immediate retry passed in 35 s.
5. Later checks of the project take seconds (about 8 s from the CLI or MCP).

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

- **What it skips.** Some dependency modules read host state (environment variables, files) while elaborating or importing, or embed files through `include_str` that Lake does not track. TurboLean cannot prove such a module's `.olean` is the faithful build of its source, and refuses it and everything importing it. For a module listed under `[host_effects] trust` that belongs to a **clean, git-pinned dependency** (clean checkout of the revision in `lake-manifest.json`), TurboLean accepts that the `.olean` is the faithful build of its pinned source, without proving it: in the module-eligibility check (`crates/turbo-lean/src/module_builder/host_effects.rs`, `source_ineligible_for_stamp_reuse*`) it skips both the host-state refusal and the `include_str` / Lake-input coverage test. It does **not** reach the separate purge of untraced `include_str` modules (`purge_untraced_include_str_artifacts`, run by `check`'s freshness pass), which never reads the trust list: a dependency module refused there stays refused, and the error says so. Trust never applies to the root project, path dependencies or dirty checkouts.
- **What it does not skip.** Every imported non-toolchain `.olean`, trusted or not, must still carry kernel-replay authority in the store or be replayed by the Lean kernel now (`ensure_imported_oleans_replayed_with_roots_and_axioms` in `host_effects.rs`, which never consults the trust list). Declarations of your project are kernel-checked as always.

The residual assumption is therefore that a listed module's `.olean` corresponds to its pinned source (for example, its statements were not shaped by host state), not that its proofs are valid. The list is bound into the kernel policy digest, so no verdict reached under one trust list is reused under another (`docs/TRUSTED_BASE.md`, assumptions register, item 2).

### Procedure when `check` refuses host-effect modules

The refusal starts with `Refusing to trust stale external host-effect dependency module(s)`. It is short and tells you what to do:

- If it says first that trusted git is unavailable, fix that before anything else (see [Git requirement](#git-requirement)). Without trusted git no dependency can be shown to be clean git-pinned, so no trust list helps.
- Otherwise it lists the **root causes** (modules refused on their own account, with package and reason) and only counts the importers that inherit the refusal. Untrustable roots are listed first. For roots in clean git-pinned dependencies it prints a `[host_effects] trust = [...]` snippet with their exact names.
- Roots in the root package, `path` dependencies, dirty checkouts, unreadable or test modules are reported as untrustable, with the fix that applies. An `include_str` module that appears among the snippet's roots is trusted like any other. Only modules refused by the separate untraced-`include_str` purge are reported in their own paragraph (`... root cause(s) embed files via include_str that no Lake input target covers`). That check never reads the trust list, so a trust entry would not help there (the library must declare the file as a Lake `needs` input, or the module must not be imported).

1. Check each module in the snippet against `lake-manifest.json`: its package must have `"type": "git"` and the module must belong to that package's library (for example `Mathlib.Tactic.Says` in package `mathlib`).
2. **Merge** the names into `trust` in the existing `[host_effects]` table of the project's `turbo-lean.toml`, keeping its current entries. A second `[host_effects]` table is a TOML error and replacing the list brings back earlier refusals. Use exact names; avoid whole-package wildcards such as `Mathlib.*`.

   ```toml
   [host_effects]
   trust = ["Mathlib.Tactic.Says", "Plausible.Testable"]
   ```
3. Re-run the check. If the snippet said that only the first N names fit, merge them, re-run, and merge the next ones the same way. Then tell the user which modules you trusted and why (the user can review the diff of `turbo-lean.toml`).

If the same modules are refused again after the edit, the dependency is probably not clean git-pinned (dirty checkout, path dependency, or unpinned revision); fix that first rather than widening the list.

## Git requirement

TurboLean runs git only through a trusted wrapper that requires git ≥ 2.46 (`crates/turbo-lean/src/trusted_tools.rs`, `MIN_GIT`), because older git silently fetches missing objects of partial clones through repository-configured helpers. Without it, TurboLean fails closed wherever it needs git: `pr-verify` / `ci-verify`, `impact`, cache sync, and the check that a dependency is a clean checkout of its pinned revision (`module_builder/freshness.rs`). That last check is what `[host_effects] trust` depends on, so without git ≥ 2.46 Mathlib-style dependencies count as not pinned, the trust list cannot apply and their host-effect modules stay refused. A project without git dependencies or host-effect modules can still use `check` and MCP. `turbo-lean doctor` reports a too-old git as a warning, not a blocking failure.

Check with `turbo-lean doctor`. Remedies:

- Ubuntu/Debian: `sudo add-apt-repository ppa:git-core/ppa && sudo apt install git`
- macOS: `brew install git`, then copy the binary out of Homebrew's tree (`mkdir -p ~/.local/libexec && cp -L "$(brew --prefix)/bin/git" ~/.local/libexec/git`) and `export TURBO_LEAN_GIT=~/.local/libexec/git` (copy again after `brew upgrade git`). Homebrew's own prefix is a git checkout, so TurboLean refuses the symlink in `/opt/homebrew/bin`, and Apple's `/usr/bin/git` was 2.39 on the macOS 15 runners we tested (`check` and MCP still work with it, but edit-locality is disabled and every edit re-checks its dependents).
- Linux without sudo: build git into your home directory. This needs a C compiler, `make` and the zlib headers, and took 15–20 s on 8 cores in the onboarding benchmark:
  ```sh
  curl -fsSL https://mirrors.edge.kernel.org/pub/software/scm/git/git-2.47.1.tar.xz | tar -xJ -C /tmp
  make -C /tmp/git-2.47.1 -j"$(nproc)" prefix="$HOME/.local/opt/git" NO_GETTEXT=1 NO_TCLTK=1 NO_EXPAT=1 NO_CURL=1 NO_PERL=1 NO_PYTHON=1 install
  export TURBO_LEAN_GIT="$HOME/.local/opt/git/bin/git"
  ```
  A git built with `NO_CURL=1` cannot fetch over HTTPS. That is enough for `check` and MCP. For `pr-verify` on a project whose dependencies it must fetch, drop `NO_CURL=1`; that build needs the libcurl headers.
- Any system: install git ≥ 2.46 anywhere **outside** the project checkout and `export TURBO_LEAN_GIT=/abs/path/to/git`.

Set `TURBO_LEAN_GIT` before running `turbo-lean setup` so the MCP server inherits it: `setup` vets the path with the same checks as at runtime and, if it passes, registers it as the server's `env` (OpenCode: `environment`, added by hand). A value that fails the checks is reported and not registered. After changing it, rerun `setup`.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `turbo-lean: command not found` | `export PATH="$HOME/.local/bin:$PATH"` (or the `TURBO_LEAN_INSTALL_DIR` you used). |
| Tools are missing in the agent session | Restart the session after `turbo-lean setup`; verify with `turbo-lean doctor` (`mcp_registration`). |
| `Trusted Git unavailable ... Git >= 2.46` | See [Git requirement](#git-requirement). |
| `Refusing to trust stale external host-effect dependency module(s)` | Follow the [procedure](#procedure-when-check-refuses-host-effect-modules). |
| `doctor` reports the toolchain as not usable | Run the `elan toolchain install <toolchain>` line it prints (the project's `lean-toolchain`). TurboLean refuses toolchains older than Lean 4.31 (`resolve_toolchain_compiler_with_roots` in `crates/turbo-lean/src/module_builder/dag.rs`). |
| A tool answers `TurboLean is compiling its proof worker` | The one-time worker build for this toolchain is still running (about 45 s); call the tool again. `turbo-lean doctor` shows `proof_worker`; the background build started by `setup` or the MCP server logs to `fastcheck_bins/prewarm.log` in the cache directory (`~/.cache/turbo-lean` by default). |
| `the proof worker build for ... failed` with a cleared-environment note | The worker is compiled with only `PATH`, `HOME`, `TMPDIR`, `LEAN_PATH` and `LEAN_SYSROOT` set, so a toolchain whose `leanc` is a wrapper needing other variables (e.g. Nix's `NIX_*`) cannot build it; use an elan-installed toolchain. A failed build is retried at most every 10 minutes by a running MCP server or daemon. |
| First `check` on a large project (Mathlib) is slow or times out | The first check replays the library once (see [Projects that depend on Mathlib](#projects-that-depend-on-mathlib)): run `turbo-lean check <file>` from the shell, not through MCP. If it was interrupted, run it again; it resumes. Run `turbo-lean build` once to warm the caches. By default each Lean request gets 90 s and the checking phase 15 min in total; the one-time import replay of a large dependency such as Mathlib is not counted. To raise it, set `TURBO_LEAN_TIMEOUT_MS` or `turbo-lean check --timeout SECONDS`: a total budget from the start of the check, import replay included. |
| `not enough free disk space to snapshot the import closure` | The closure snapshot cache needs room for one copy of the imported `.olean` files: free space on that filesystem, or point `TURBO_LEAN_CACHE_DIR` at a larger one. Until then `check` runs without a snapshot (nothing cached for that closure) and audits refuse. |
| `pr-verify` / `ci-verify` says bubblewrap is unavailable | `sudo apt install bubblewrap` (Linux only; not needed for `check` or MCP). |
| Stopping TurboLean's background processes | `turbo-lean daemon stop` stops every TurboLean daemon and pool worker of your user, in all projects and caches, after the commands still running (a proof-worker build included) finish. To keep one set of processes apart, give it its own `TURBO_LEAN_STAGING_DIR` (a private directory, mode 0700) in every shell that runs it, including the one that stops it. |
| `claude`/`codex` CLI not found by `setup` | Install the CLI, or use the manual equivalents in [MCP setup](#mcp-setup). |
| OpenCode tools missing | OpenCode is configured manually; check with `opencode mcp list`. |
