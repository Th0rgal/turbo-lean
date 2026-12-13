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
