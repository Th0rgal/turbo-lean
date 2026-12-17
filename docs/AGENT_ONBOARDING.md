# TurboLean onboarding for coding agents

Audience: an AI coding agent (Claude Code, Codex, OpenCode) that was handed this repository's URL and must get a user's Lean 4 project checking with TurboLean, without asking the user for help. Every step below is non-interactive.

## Install

```sh
curl -fsSL https://raw.githubusercontent.com/Th0rgal/turbo-lean/main/install.sh | sh
```

This installs a prebuilt binary to `~/.local/bin/turbo-lean` (override with `TURBO_LEAN_INSTALL_DIR`). Make sure that directory is on `PATH` (`export PATH="$HOME/.local/bin:$PATH"`). Prerequisites: [elan](https://github.com/leanprover/elan) with the project's toolchain, and git ≥ 2.46 (see [Git requirement](#git-requirement)).

The installer supports Linux x86-64 and arm64 with glibc 2.34 or newer, and Apple Silicon macOS 13 or newer. It checks the archive against the adjacent SHA-256 file before unpacking. That detects corruption but cannot authenticate the publisher if both files are replaced.

When GitHub CLI is available, the installer also runs `gh attestation verify <archive> --repo Th0rgal/turbo-lean` to check the archive against the repository’s signed build provenance. By default a missing CLI or failed verification prints a warning and installation continues. To require verified provenance, authenticate `gh`, review the installer from a trusted checkout, and run

```sh
TURBO_LEAN_REQUIRE_ATTESTATION=1 sh ./install.sh
```

Then run

```sh
turbo-lean setup     # registers the MCP server with every coding agent it finds
# or, without touching user-wide config (no need to ask the user), then restart the agent:
turbo-lean setup --scope project
turbo-lean doctor    # checks toolchain, git, bwrap, MCP handshake, registration
```

Both accept `--json`. `doctor` exits non-zero only on blocking failures (warnings never block).

## MCP setup

`turbo-lean setup [--agent auto|claude|codex|opencode|all] [--scope user|project] [--project-dir DIR] [--dry-run]` registers `<abs-path-to-turbo-lean> mcp` as the MCP server `turbo-lean`. The scope defaults to `user`, or to `project` when `--project-dir` is given. `--scope project` writes only files inside the project root (`.mcp.json`, `opencode.json`, `.codex/config.toml`) and prints the `.git/info/exclude` line that keeps them out of git (`--json`: `git_exclude`). It is idempotent: an identical entry is left alone, a different one is replaced (extra fields such as `env` are kept; if the replacement fails the previous entry is restored). `--project-dir` must exist and is resolved to its Lean project root. `setup` exits non-zero if a selected agent's CLI failed; a missing CLI or an agent without an automatic path is a printed manual step and exits 0. When it creates or updates a project `.mcp.json` it rewrites the file atomically with keys sorted alphabetically. New files use mode `0600` and updates preserve existing permissions. Both commands refuse a symlink at `.mcp.json`, at project `opencode.json` / `.codex/config.toml` or at `.codex`; `setup` never replaces a symlinked config file (such as a dotfile-managed `opencode.json`) and prints the manual step instead. One user-scope registration serves every project, because the server resolves the project and toolchain per call (pass `project_dir` in a tool call to target another project).

| Agent | What `setup` runs | Manual equivalent |
|---|---|---|
| Claude Code | `claude mcp add -s user turbo-lean -- <bin> mcp` (user scope), or writes `.mcp.json` (`--scope project`) | `.mcp.json`: `{"mcpServers":{"turbo-lean":{"type":"stdio","command":"<bin>","args":["mcp"]}}}` |
| Codex | `codex mcp add turbo-lean -- <bin> mcp` (writes `[mcp_servers.turbo-lean]` to `~/.codex/config.toml`); `--scope project` appends that table to `.codex/config.toml` (read by Codex for trusted projects), leaving the rest of the file and its comments untouched. A different existing project entry is reported as a manual edit | same command |
| OpenCode | merges `mcp.turbo-lean` into `opencode.json` (`--scope project`) or `$XDG_CONFIG_HOME/opencode/opencode.json` (user scope, default `~/.config/opencode`), keeping every other key; a new file gets `"$schema": "https://opencode.ai/config.json"`. If an `opencode.jsonc` exists next to it, `setup` prints the manual step instead of writing (it does not parse JSONC) | add `"turbo-lean": {"type":"local","command":["<bin>","mcp"],"enabled":true}` to the `mcp` object of `opencode.json`, see <https://opencode.ai/docs/mcp-servers/> |

After `setup`, **restart the agent session**: MCP servers load at session start. The tools are `turbo_check_decl`, `turbo_agent_step`, `turbo_try_candidates`, `turbo_auto_close`, `turbo_diagnose_file`, `turbo_fast_check`, `turbo_audit_spec`, `turbo_pr_verify`, `turbo_agent_analytics`, and `pool.attach` / `pool.check` / `pool.stats` / `pool.evict`.

**For edit/check loops use these MCP tools (or `turbo-lean check`), not `lake build`.** They keep a warm Lean process and cache by content, so re-checking one declaration takes milliseconds to seconds instead of a full rebuild.

## First check

On a Lean project (a directory with `lean-toolchain` and a lakefile), in the project root:

```sh
turbo-lean build                                             # once, if the project was never built
turbo-lean check Proj/Basic.lean --decl my_theorem --project-dir .
```

The first check may take longer while TurboLean compiles its proof worker. Run it in a terminal if your MCP client has a short timeout.

Or, from an agent session with MCP, call `turbo_check_decl` with `{"file": "/abs/path/Proj/Basic.lean", "decl": "my_theorem"}` (omit `decl` to check the whole file). A passing result means the Lean kernel accepted the declaration with no `sorryAx` and only standard axioms. On failure the diagnostics are compacted and include a `+`/`-`/`~` proof-state diff against your previous attempt (pass it back as `prior_goals`).

### Projects that depend on Mathlib

A project that imports Mathlib (or another large library) needs a one-time kernel replay of that library before its first check: TurboLean re-checks every imported library `.olean` (2,069 modules for a small Mathlib project) with the Lean kernel and records the result in its store. This is paid once per machine and library version, not per project or session.

1. Set `[host_effects] trust` first (see [Trust model](#trust-model)). Until then the first check refuses the library before any replay starts.
2. Run `turbo-lean check <file> --project-dir .` in a terminal. Allow several minutes for the first check. MCP clients may time out before it finishes.
3. Once the first check succeeds, use MCP for subsequent edits.

## Trust model

TurboLean never lowers the kernel check. Some projects (typically those depending on Mathlib) need the user's project to declare policy in `turbo-lean.toml` at the project root. Who may set what:

| Knob | Who sets it | Why |
|---|---|---|
| `[host_effects] trust` | The agent, following the procedure below, then tells the user | Declares which clean git-pinned dependency modules build host-independent `.olean`s. Proofs are still kernel-checked. |
| `[host_effects] trust_pure_elab` | The agent proposes, the user confirms | Attests that path-dependency elaborator/macro modules are pure. Config-only, base-pinned in `pr-verify`, forced off in `--mode untrusted`. |
| `[axioms] allow`, `[csimp] allow`, `[ffi] allow` (also `[unsafe] allow`, `[implemented_by] allow`) | **The user only** | They change what "verified" means (extra axioms, `@[csimp]` replacements, native FFI). |
| `--allow-sorry`, `--allow-macro-cmd`, `[hygiene] allow_macro_cmd`, `[hygiene] test_modules` | **The user only** | They relax hygiene or accept unfinished proofs. |
| `pr-verify --disallow-statement-changes` (MCP `turbo_pr_verify` `disallow_statement_changes`) | The user decides | Statement pinning is **opt-in** (default off): it fails closed when a theorem statement or definition signature changed relative to `--base`. Do not turn it off to get a PR through. |
| `check --disallow-statement-changes` | The agent, for proof-only edits | Before any Lean run, refuses the file if its statements differ from `HEAD`, and reports the dependent closure size. Without it, a statement edit makes `check` re-check every dependent with Lake. |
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

TurboLean runs git only through a trusted wrapper that requires git ≥ 2.46 (`crates/turbo-lean/src/trusted_tools.rs`, `MIN_GIT`), because older git silently fetches missing objects of partial clones through repository-configured helpers and has no `GIT_NO_LAZY_FETCH` to stop it.

Git 2.39 to 2.45 (Debian 12 ships 2.39, Ubuntu 24.04 ships 2.43) is accepted for one repository at a time, when its metadata on disk shows there is nothing to fetch lazily (`no_lazy_fetch_source`). The check reads the `.git` directory, the `.git` file plus `commondir` of a linked worktree or submodule, or a bare repository itself. It runs on every repository a command touches, including a `-C` target and the source of a local clone or fetch. It requires all of the following:

- no `promisor`, `partialclone` or `include` in `config` / `config.worktree`, and every `repositoryformatversion` entry exactly 0 or 1;
- a valid `HEAD` and `refs`, and no stray bare-repository files (`HEAD`, `objects`, `refs`, `commondir`) between the directory and its repository;
- a real `objects` directory with no `*.promisor` pack and no `objects/info/alternates`;
- no symlinked or unreadable metadata.

A plain `git clone` and its `git worktree add` checkouts pass. A `--filter` partial clone, a `--reference`/`--shared` clone, or a directory outside any repository still needs git ≥ 2.46, and the warning names the marker it found. Without a usable git, TurboLean fails closed wherever it needs git: `pr-verify` / `ci-verify`, `impact`, cache sync, and the check that a dependency is a clean checkout of its pinned revision (`module_builder/freshness.rs`). That last check is what `[host_effects] trust` depends on, so without git ≥ 2.46 Mathlib-style dependencies count as not pinned, the trust list cannot apply and their host-effect modules stay refused. A project without git dependencies or host-effect modules can still use `check` and MCP. `turbo-lean doctor` reports a too-old git as a warning, not a blocking failure.

Check with `turbo-lean doctor`. Remedies:

- Ubuntu/Debian: `sudo add-apt-repository ppa:git-core/ppa && sudo apt install git`
- macOS: `brew install git`, then copy the binary out of Homebrew's tree (`mkdir -p ~/.local/libexec && cp -L "$(brew --prefix)/bin/git" ~/.local/libexec/git`) and `export TURBO_LEAN_GIT=~/.local/libexec/git` (copy again after `brew upgrade git`). Homebrew's own prefix is a git checkout, so TurboLean refuses the symlink in `/opt/homebrew/bin`, and Apple's `/usr/bin/git` was 2.39 on the macOS 15 runners we tested (`check` and MCP still work with it, but edit-locality is disabled and every edit re-checks its dependents).
- Linux without sudo: build git into your home directory. This needs a C compiler, `make` and the zlib headers, and took 15–20 s on 8 cores in the onboarding benchmark:
  ```sh
  set -e
  (
    set -u
    tmp="$(mktemp -d)"
    trap 'rm -rf "$tmp"' EXIT
    cd "$tmp"
    curl -fsSL https://www.kernel.org/pub/software/scm/git/git-2.47.1.tar.xz -o git.tar.xz
    echo 'f3d8f9bb23ae392374e91cd9d395970dabc5b9c5ee72f39884613cd84a6ed310  git.tar.xz' | sha256sum -c -
    tar -xJf git.tar.xz
    make -C git-2.47.1 -j"$(nproc)" prefix="$HOME/.local/opt/git" NO_GETTEXT=1 NO_TCLTK=1 NO_EXPAT=1 NO_CURL=1 NO_PERL=1 NO_PYTHON=1 install
  )
  export TURBO_LEAN_GIT="$HOME/.local/opt/git/bin/git"
  ```
  A git built with `NO_CURL=1` cannot fetch over HTTPS. That is enough for `check` and MCP. For `pr-verify` on a project whose dependencies it must fetch, drop `NO_CURL=1`; that build needs the libcurl headers.
- Any system: install git ≥ 2.46 anywhere **outside** the project checkout and `export TURBO_LEAN_GIT=/abs/path/to/git`.

Set `TURBO_LEAN_GIT` before running `turbo-lean setup` so the MCP server inherits it: `setup` vets the path with the same checks as at runtime and, if it passes, registers it as the server's `env` (OpenCode: `environment`). An absolute `TURBO_LEAN_HOME` is passed through the same way. A value that fails the checks is reported and not registered. After changing it, rerun `setup`.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `turbo-lean: command not found` | `export PATH="$HOME/.local/bin:$PATH"` (or the `TURBO_LEAN_INSTALL_DIR` you used). |
| Tools are missing in the agent session | Restart the session after `turbo-lean setup`; verify with `turbo-lean doctor` (`mcp_registration`). |
| `Trusted Git unavailable ... Git >= 2.46` | See [Git requirement](#git-requirement). With git 2.39–2.45, the message names the partial-clone marker that was found. |
| `Refusing to trust stale external host-effect dependency module(s)` | Follow the [procedure](#procedure-when-check-refuses-host-effect-modules). |
| `doctor` reports the toolchain as not usable | Run the `elan toolchain install <toolchain>` line it prints (the project's `lean-toolchain`). TurboLean refuses toolchains older than Lean 4.31 (`resolve_toolchain_compiler_with_roots` in `crates/turbo-lean/src/module_builder/dag.rs`). |
| First check on a large project times out | Run `turbo-lean check <file> --timeout 600` from the shell and allow time for the first library replay. |
| `not enough free disk space to snapshot the import closure` | The closure snapshot cache needs room for one copy of the imported `.olean` files: free space on that filesystem, or point `TURBO_LEAN_CACHE_DIR` at a larger one. Until then `check` runs without a snapshot (nothing cached for that closure) and audits refuse. |
| `pr-verify` / `ci-verify` says bubblewrap is unavailable | `sudo apt install bubblewrap` (Linux only; not needed for `check` or MCP). |
| Stopping TurboLean's background processes | `turbo-lean daemon stop` stops the daemon. To keep one set of processes apart, give it its own `TURBO_LEAN_STAGING_DIR` (a private directory, mode 0700) in every shell that runs it, including the one that stops it. |
| `claude`/`codex` CLI not found by `setup` | Install the CLI, or use the manual equivalents in [MCP setup](#mcp-setup). |
| OpenCode tools missing | OpenCode is configured manually; check with `opencode mcp list`. |
