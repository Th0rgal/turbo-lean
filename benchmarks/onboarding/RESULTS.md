# Onboarding benchmark: results ledger

This file is the single source of truth for onboarding measurements. Every benchmark phase adds a section here, and later phases are compared with the baseline below. The baseline is not re-measured.

## Protocol (the same for every phase)

**Projects:** both are already compiled with `lake build` before timing starts.
- **A:** standalone Lean project, toolchain `leanprover/lean4:v4.36.0`, no dependencies. Theorems:
  - `Arith/Basic.lean`: `two_mul_sumTo`
  - `Arith/Lists.lean`: `rev_rev`, `rev_append`, `length_rev`
- **B:** Mathlib project (mathlib rev `31ce06ea`, fetched with `lake exe cache get`), toolchain `leanprover/lean4:v4.37.0-rc1`. Theorems in `Geo/Basic.lean`: `amgm2`, `sq_sum_nonneg`, `sum_range_id`.

**Simulated user:** a coding agent given only `https://github.com/Th0rgal/turbo-lean`.
- No prior TurboLean install.
- A fresh `TURBO_LEAN_HOME`.
- MCP configured only at project scope.
- Existing `~/.elan`, `~/.cargo` and `~/.cache/mathlib` are allowed.

**Measured:**
- Time to the first verified proof, split into categories.
- A warm re-check.
- A re-check after editing one tactic.
- MCP handshake and first `tools/call`.
- Errors, guessed steps and human interventions.

## Phase 0: baseline (`main` @ `559cef17`, measured 2026-12-12)

**Host:** 8-core x86_64, Ubuntu 24.04, git 2.43.0. Load average was 20–50 during the run because other agents were running alongside, so absolute times are inflated. Idle reference points from CI and lock-file history:
- Cold `cargo build`: 214 s
- Cold `lake build`: 88 s
- Worker compile: about 45 s

| Metric | A (standalone, v4.36.0) | B (Mathlib, v4.37.0-rc1) |
|---|---|---|
| **Time to first verified proof** | **1,366.6 s** | **2,576 s** |
| Rust build (`cargo install`) | 1,105.4 s | 1,117 s |
| First check | 96.6 s (worker compiled on first use) | 599 s: two failures, then a 435 s timeout, then a 122 s success |
| Cache init | none | 593 s (`hydrate-traces`; may not have been needed) |
| Troubleshooting | – | 99 s building git 2.47 from source |
| Reading docs | 16.9 s | 14 s |
| Agent overhead | about 146 s | about 120 s |
| Warm re-check | 0.31 s | 44.9–56.7 s |
| Re-check after editing one tactic | 1.32–1.46 s (decl), 1.71–1.88 s (file) | 53.7 s (CLI); MCP 139–152 s |
| MCP handshake + `tools/list` | 0.04 s, 13 tools | 3 ms, 13 tools |
| MCP `turbo_check_decl` | 0.26–1.83 s | 88–152 s |
| Peak memory during a check | – | about 2.1 GB |
| Extra disk | 8.4 MB | 3.1 GB (copied import closure) |
| Human interventions or guesses | 2: install method, MCP config format | 5: install method, MCP config, git ≥ 2.46, `[host_effects] trust` list, `TURBO_LEAN_TIMEOUT_MS=900000` |

### Errors observed
- **No install section and no prebuilt binary.** The only release is `turbo-lean-cache`, which holds `.tlpack` files only.
- **No MCP setup docs.** `turbo-lean mcp` is mentioned only in `benchmarks/mcp_eval/README.md`.
- **Git too old:** `trusted Git unavailable … git version 2.43.0 … verification requires Git >= 2.46 (GIT_NO_LAZY_FETCH): fail-closed`.
- **Dependencies refused:** `Refusing to trust stale external host-effect dependency module(s) …`. This listed 1,967 modules in a 350 KB message, and the fix it suggests ("rebuild the dependency") is the wrong one.
- **Timeout:** `declaration identity unconfirmed … Lean request timed out … (90 s default)`.
- **Version mismatch:** MCP `serverInfo.version` reports 0.5.0 while the CLI reports 0.1.0.
- **`pool.check` bug:** called with `file` and `decl`, it returns "Missing required 'worktree' or 'file'".
- **`daemon stop` hung** for more than 120 s (A).
- **Staging location:** `/dev/shm` staging ignores `TURBO_LEAN_HOME`.
- **Names:** `--decl` requires the fully qualified name.

### Bottlenecks, in order
1. Building from source (about 1,100 s).
2. Compiling the worker on first use, inside the 90 s request timeout.
3. Mathlib projects refused because of host effects.
4. The git ≥ 2.46 requirement.
5. A fixed `import_refresh` of about 40 s per Mathlib check.
6. No install or MCP docs.
7. Closure copies taking 3.1 GB.

### Supplementary scripted reference (`scripts/bench_onboarding.py`, before P0)

These numbers are not a re-measurement of the baseline above. They come from validating the benchmark script itself.

**Conditions:**
- Main @ `c37b8c79` template binary.
- `--fixture generated` (a tiny Lake project, v4.36.0), 3 trials, medians.
- Idle Boat VM: 8 vCPU / 16 GB, Ubuntu 24.04, git 2.43.
- `setup` was the manual `.mcp.json` write, because `turbo-lean setup` did not exist yet.

| Step (ms) | cold worker, daemon on (real-user path) | cold worker, daemon off | warm worker, daemon on | warm worker, daemon off |
|---|---|---|---|---|
| install (copy binary) | 12 | 9 | 16 | 8 |
| first_check_cli | **31,963** | 15,864 | 563 | 522 |
| first_mcp_call | 41 | 313 | 44 | 313 |
| warm_recheck | 35 | 2 | 39 | 3 |
| edit_recheck | 223 | 141 | 230 | 137 |
| total (install + setup + first check) | 31,976 | 15,873 | 580 | 531 |

On an idle machine, the cold first check is dominated by compiling the worker on first use. With the daemon on, that cost roughly doubles (about 32 s against about 16 s). Once the worker exists, onboarding a small project already takes under 1 s.

## Targets

| Metric | After P0 | After P1 |
|---|---|---|
| A: first verified proof | about 50 s on the first setup for a toolchain; < 10 s afterwards | same |
| A: re-check after an edit | ≤ 2 s (no regression) | same |
| B: first verified proof | about 2 min | < 1 min |
| B: warm check / re-check after an edit | – | < 2 s / < 5 s |
| B: extra disk | – | < 100 MB |
| Human interventions | 0 | 0 |

## Phase 1: after P0 (binary `a7861916`, measured 2026-12-13)

**Binary:** commit `a7861916`, which contains every P0 item:
- T0: benchmark script
- T1: prebuilt binaries + `install.sh`
- T2: `setup` / `doctor` / agent docs
- T3: proof worker keyed on its own inputs, built in the background by `setup`
- T4: actionable host-effect trust error
- T7: macOS binary
- T8: CI gate

It does not contain the P1 items: T5 (warm Mathlib checks) and T6 (closure links). It was installed by `install.sh` from a fork test release.

**Simulated users:** coding agents (Sonnet), given the Phase 0 prompts with three harness-only substitutions:
- the docs and installer come from the unmerged fork at that commit;
- user-level actions only, no sudo;
- every command runs over SSH, about 1 s per call, which is not subtracted.

**Machines:** idle Boat VMs, 8 vCPU / 16 GB, Ubuntu 24.04, system git 2.43, load below 1.3. A ran on one VM, B on another. Phase 0 ran on a host with load 20–50, so part of the gain on compute-bound steps is the quieter machine. The large items (building from source, failing timeouts, guessed steps) are removed outright, not made faster.

| Metric | A, Phase 0 | A, Phase 1 | B, Phase 0 | B, Phase 1 |
|---|---|---|---|---|
| **Time to first verified proof** | **1,366.6 s** | **44 s** | **2,576 s** | **357 s** |
| Install | 1,105.4 s (`cargo install`) | 2.3 s (prebuilt) | 1,117 s (`cargo install`) | 2 s (prebuilt) |
| Configure (`doctor`, `setup`, trust) | guessed | 2.7 s | guessed | about 8 s, including pasting the printed trust snippet |
| Git >= 2.46 | ran degraded | optional; 15.6 s user-level source build | 99 s source build | about 20 s user-level source build |
| Proof worker | 96.6 s, inside the first check | about 18 s wait (build started by `setup`) | inside a 435 s timeout | not limiting |
| First check | 96.6 s | 14.0 s, including the worker wait | 599 s (two failures, a timeout, then 122 s) | 14 s refusal printing the trust snippet, then 246 s cold check (one-time kernel replay of the Mathlib closure) |
| `hydrate-traces` | – | – | 593 s | not needed |
| Warm re-check | 0.31 s | 0.05 s (git 2.47) / 0.20 s (git 2.43) | 44.9–56.7 s | 22.1–24.0 s (CLI), 38.7 s (MCP) |
| Re-check after editing one tactic | 1.3–1.9 s | 0.07–0.12 s (git 2.47) / 0.63–0.95 s (git 2.43) | 53.7 s (CLI), 139–152 s (MCP) | 21.9–22.9 s (CLI), 57.9 s (MCP) |
| Cold MCP `turbo_check_decl` | – | – | timed out | 181.8 s, one call, no client timeout |
| Peak memory during a check | – | – | about 2.1 GB | 1.93 GB |
| Extra disk | 8.4 MB | – | 3.1 GB | 3.1 GB |
| Human interventions or guesses | 2 | 0 | 5 | 0 |

**Against the targets:**
- **A:** the after-P0 target of about 50 s on the first setup is met at 44 s, and the re-check after an edit dropped from about 1.5 s to 0.1 s. No human intervention.
- **B:** the after-P0 target of about 2 min is missed at 357 s. 246 s of it is the one-time kernel replay of the Mathlib closure, which is paid once per machine and Mathlib version; plan v2's estimate left the replay out. No human intervention: the trust snippet was pasted as printed, and git was built at user level.
- **Still open for P1:** B's warm re-check and re-check after an edit (about 20 s per call: a fixed `import_refresh` of about 19.6 s, then about 18 s more per MCP call), and the 3.1 GB closure copy.

**Doc gaps both users hit (fixed after this run):**
- The docs offered only `sudo` remedies for git >= 2.46, and no user-level recipe.
- They didn't say that Codex has no project scope.
- The README didn't say to rerun `setup` after exporting `TURBO_LEAN_GIT`.
- `doctor` warned about an unregistered Codex after a correct Claude-only setup.

## Phase 2: after P1 (binary `75c47c8d`, measured 2026-12-13)

**Binary:** commit `75c47c8d`, the whole branch:
- every P0 item;
- T5: warm Mathlib checks;
- T6: closure snapshot links;
- T9: resumable first replay of a Mathlib closure, and first-check docs for Mathlib projects.

It was installed by `install.sh` from a fork test release.

**Users and machines:** the same as Phase 1:
- the same prompts and substitutions;
- A on the same VM, B on the same VM;
- load average 0.3–1.0 during both runs.

| Metric | A, Phase 1 | A, Phase 2 | B, Phase 1 | B, Phase 2 |
|---|---|---|---|---|
| **Time to first verified proof** | **44 s** | **46 s** | **357 s** | **327 s** |
| Install | 2.3 s | 2.2 s | 2 s | 4.4 s, including the git source download |
| Configure (`setup`, `doctor`, trust) | 2.7 s | 2.7 s | about 8 s | about 4 s, pasting the printed trust snippet |
| Git >= 2.46 | 15.6 s user-level build (optional) | not built (git 2.43, warning) | about 20 s user-level build | 22 s user-level build |
| Proof worker | about 18 s wait | 17 s wait (build started by `setup`) | not limiting | 27 s, inside the first check, which printed the trust refusal |
| First check | 14.0 s | 12.7 s, of which the check itself took 0.98 s | 246 s cold | 221 s cold (one-time kernel replay of the Mathlib closure) |
| Warm re-check, CLI | 0.05 s (git 2.47) / 0.20 s (git 2.43) | 0.19 s (git 2.43) | 22.1–24.0 s | **3.4–4.9 s** |
| Warm re-check, MCP | – | 0.18 s | 38.7 s | **6.0–6.5 s**; 13.0 s for the first call of a fresh server |
| Re-check after editing one tactic | 0.07–0.12 s (git 2.47) / 0.63–0.95 s (git 2.43) | 0.55 s (CLI), 0.92 s (MCP) | 21.9–22.9 s (CLI), 57.9 s (MCP) | **4.3 s (CLI), 9.3 s (MCP)** |
| Peak memory during a check | – | – | 1.93 GB | 1.84 GB |
| Extra disk | – | – | 3.1 GB | **1.6 GB** (plus 360 MB of staging in `/dev/shm`) |
| Human interventions or guesses | 0 | 0 | 0 | 0 |

**Against the targets:**
- **A:** met. The first setup takes 46 s, about 20 s of it the agent reading docs, and 17 s the one-time proof-worker build, which overlaps with `setup` and `doctor`. Every later check takes under 1 s, warm or after an edit, through the CLI or MCP. Phase 1 and 2 are the same, as expected: the P1 items target Mathlib projects.
- **B, first verified proof:** missed (< 1 min target, 327 s measured).
  - 221 s of it is the one-time kernel replay of the Mathlib closure, paid once per machine and Mathlib version.
  - The target was set before that replay was measured.
  - T9 makes the replay resumable after an interruption. In its own measurement, the import phase of the replay went from 131 s to 65 s.
- **B, warm re-check:** missed (< 2 s target, 3.4 s CLI measured). It is about 7 times faster than Phase 1. About 2.4 s of the remaining time is the Mathlib identity probe, kept strict on purpose (see the open questions in the PR).
- **B, re-check after an edit:** met through the CLI (< 5 s target, 4.3 s measured). Through MCP it takes 9.3 s.
- **B, extra disk:** missed (< 100 MB target, 1.6 GB measured, down from 3.1 GB). The remaining 1.6 GB was not broken down.
- **Human interventions:** 0 for both users, as in Phase 1.

**Still open:**
- MCP calls on B take about 3 s more than the server-reported check time. A fresh server's first call took 13.0 s.
- An MCP call on a cold Mathlib project was not measured in this phase: user B ran the cold check from the shell, as the docs now advise.

**Doc gaps found (fixed after this run):**
- The trust procedure read as if no `include_str` module could be trusted. Only the separate untraced-`include_str` purge ignores the trust list.
- The README did not say that `check` still verifies with git < 2.46 on projects without git dependencies.
- `daemon stop` covering every project of the user was undocumented.

## Round 2: real-repo onboarding benchmark (`Verity`, `teorth/analysis`, `cedar-spec`, measured 2026-12-13)

Tracking issue: [#819](https://github.com/Th0rgal/turbo-lean/issues/819).

We tested what a new user sees when an AI coding agent is asked to set up TurboLean on their existing
project. The agent got one short prompt and no other help. We ran the current release and the original
baseline (559cef17) on the same three repos, then re-measured the same theorems ourselves on clean VMs.

The data was collected by AI agents (Claude) on boat.dev VMs. Raw logs and scripts are available on
request. Related: #799, the same kind of benchmark on riemann-hypothesis with 559cef17.

Summary: **1 of 3 repos works out of the box (Verity). On the other two the agent could only get a
verified proof after editing the project's lakefile in a scratch copy (Cedar), or not at all
(Analysis).** The sub-issues below list each blocker with its repro and data.

### Setup

| | |
|---|---|
| Machines | Boat `large` VMs: 8 vCPU, 16 GB RAM, Ubuntu 24.04, system git 2.43.0, cargo present, elan installed |
| Lean | `leanprover/lean4:v4.36.0` (all three repos) |
| TurboLean "new" | release binary `6811b93e` (install.sh at 2026-12-13 19:08 UTC). Failures re-checked on `b7a14032` (current `turbo-lean-bin`, = main) |
| TurboLean "old" | `559cef17`, built from source by the agent |
| Agent | OpenCode 2.4.3, model claude-sonnet-5-5 at effort `high`, `opencode run --auto` started in the project folder |
| Repos | lfglabs-dev/verity `c34c3a7bd96b`; teorth/analysis `554b68e71ada`; cedar-policy/cedar-spec `b182068fb59a` (Lean in `cedar-lean/`) |
| Project state | already built (`lake exe cache get` + `lake build`), no TurboLean installed |

Prompt (new):

> I'm working on <repo URL> (this folder is my checkout, already built). Set me up to use TurboLean
> (https://github.com/Th0rgal/turbo-lean) and show me it works on one of my theorems.

Prompt (old): the same, plus "at commit 559cef17 (use exactly that version, not a newer one)".

### Agent runs

| Run | First verified proof | Agent done | What happened |
|---|---|---|---|
| verity / new | 1,155 s (`Verity.Core.Uint256.add_comm`) | 1,209 s | install.sh 6 s; built git 2.47.1 (22 s); first `check` took 18m07 (see #813, #814); wrote a project `opencode.json` for MCP |
| verity / old | ~1,038 s (`Contracts.Counter.Proofs.increment_adds_one`) | 1,092 s | clone 63 s + cargo build 112 s (+71 s rebuild after moving the checkout); built git 2.56.1; first check 11m39 |
| cedar / new | ~93 s (`applicative_none`) | 107 s | lakefile refused 4 times in a row (#810); agent removed `meta if` + the `checkThm` script **in a /tmp scratch copy**; no MCP registration (#817) |
| cedar / old | ~360 s (`List.canonicalize_idempotent`) | 380 s | cargo build 114 s; same lakefile refusals; `Cedar.Thm.lub_comm` refused by the nested-inductive gate (#812) |
| analysis / new | **none** | 192 s + 158 s resumed | lakefile refused (#810, #811), Verso dependency lakefile refused (#810); agent rewrote the config as `lakefile.toml` in a scratch copy, dropped Verso and both options, stripped the manifest, wrote a 17-module `[host_effects] trust` list, built git; its detached check then ran 320 s and failed on the decl name (#815); the right name fails the soundness audit (#790) |
| analysis / old | **none** (gave up) | 559 s | cargo build 84 s; same refusals; `hydrate-traces` 178 s; then a `run_cmd` hygiene refusal; agent stopped: "can't without weakening config or checks" |

Note: the six agent runs ran on VMs restored from a snapshot, where `/home` is a FUSE filesystem. That
made the new version much slower than it is on a local disk (#814). The timings below come from new VMs
with a plain ext4 home and are the ones to compare.

### Same theorem, measured directly (new VMs, ext4, empty TurboLean store)

`turbo-lean check <file> --decl <decl> --project-dir .`, `TURBO_LEAN_GIT` = git 2.47.1, store moved
aside before "cold". "edit" = small proof edit that keeps it valid; "revert" = undo it.

| Repo / theorem | Version | Cold | Warm (x3) | Edit | Revert | Store |
|---|---|---|---|---|---|---|
| verity / `Verity.Core.Uint256.add_comm` | new 6811b93e | **486 s** (user 1,325 s, sys 409 s, maxrss 3.1 GB) | 0.96 / 0.77 / 0.72 s | 6.7 s | 0.83 s | 2.3 GB |
| verity / same | old 559cef17 | 602 s (user 1,475 s, sys 469 s, maxrss 3.9 GB) | 1.80 / 1.35 / 1.36 s | 4.3 s | 1.45 s | 5.4 GB |
| cedar / `applicative_none` (agent's lakefile) | new | 37.3 s (≈35 s is the proof-worker build) | 0.04 s | 0.22 s | | 3.8 MB |
| cedar / same | old | 21.7 s | 0.03 s | 0.14 s | | 3.8 MB |
| analysis / `Chapter2.Nat.add_comm` (agent's config) | new | 386 s, then **FAIL** (#790) | 88 / 57 / 59 s, each **FAIL** | 61 s FAIL | 98 s FAIL | 2.5 GB |

Verity cold: the theorem itself was `SHARD VERIFIED` after **6.7 s**. The other ~450 s went to a
project-wide Lake input re-check and replay, while the CLI kept printing
"still checking `Verity.Core.Uint256.add_comm`". Details in #813.

What improved since 559cef17: install went from cargo build (84–114 s, plus a 63–79 s clone) to a 6 s
prebuilt download. Warm re-checks are about 2x faster on Verity (0.7–1.0 s vs 1.4–1.8 s). The cold check
is 19% faster and the store 57% smaller.

### Re-check on the current release `b7a14032`

Five fixes landed after the binary the agents used (6811b93e), so we re-ran every failure on fresh VMs
with the current `turbo-lean-bin` (`b7a14032` = main):

| Finding | Still on b7a14032? |
|---|---|
| Lake gate refusals on cedar-spec and teorth/analysis (#810) | yes; also any root `script` or `def` |
| `doc.verso` refused; "not plain" message (#811) | yes |
| Analysis proofs rejected (#790) | yes; reduced to a 20-line repro without Mathlib, which fails in 1.3 s |
| Cedar `Value` nested inductive (#812) | yes; 238 of 268 Cedar proof modules are affected |
| Worker built before the config refusal; `doctor` blind to it; decl lookup late (#815) | yes |
| `--project-dir` on `audit-spec` / `fast-check` (#818) | yes |

#813 and #814 (performance) were measured on 6811b93e only. The commits since then don't touch those paths.

### Sub-issues

- #810: Static Lake config gate refuses the lakefiles of teorth/analysis and cedar-spec (`meta if`, any
  root `script` or `def`), and also checks the lakefiles of dependencies that are not imported (Verso).
- #811: leanOptions: `doc.verso` is not allowed, and the "not plain" error blames `where`/`open` when the
  cause is `meta if`; quoted TOML keys need a hint.
- #790 (already open; we added the new data there): `check --decl` rejects valid proofs: inside `namespace X`, the body of `theorem Nat.foo` can't see
  `X.Nat.*` by short name. It blocks teorth/analysis, comes with a 20-line repro, the reported line
  numbers are wrong, and failures are not cached.
- #812: KernelGate refuses `Cedar.Spec.Value` (nested inductive through Cedar's `Set`/`Map`), which blocks
  89% of cedar-spec's proof modules.
- #813: A cold check on a Mathlib project spends 450 of 486 s after the theorem is already verified, with
  progress output that misattributes the time.
- #814: `state.db` I/O on a FUSE home: the cold check ran for more than 1h55 (killed); 559cef17 took 856 s on the same disk.
- #815: Fail fast: the proof worker is built before the lakefile is refused, `doctor` misses the config
  problem, the `--decl` lookup comes late, and there is no "did you mean".
- #816: git ≥ 2.46: 4 of 6 agent runs built git from source to get past the warning.
- #817: MCP setup during onboarding: 1 of 6 runs registered MCP; `setup` writes only user-wide config, and
  OpenCode is manual.
- #818: `audit-spec` and `fast-check` reject `--project-dir`.

Separately for lfglabs-dev/verity: its AGENTS.md / CLAUDE.md TurboLean section is stale (lfglabs-dev/verity#3181).
