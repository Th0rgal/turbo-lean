# `EXP-C02` — Sound CoW attach, dependency-trust parity, store-authority reuse, multi-agent contention fixes

**Branch**: `exp/multi-agent/epoch2-subminute-attach-and-mcp-scaling` @ `1367a140` (base `origin/main` `b8baef49`).
**Status**: experimental only (Stage 1). Not eligible for production claims.

## 1. What changed

| Item | Commit | Change |
| --- | --- | --- |
| F1, D4 | `4f643bf2` | One full bound base snapshot, taken over the plain root names (full `.olean` + `.olean.server`/`.olean.private` entries). The same bytes serve the master's export-only import and the two-phase gate. A non-empty base that does not bind fails attach closed (no live-path master, no second audit snapshot). Binding is re-checked after the master's warm import. |
| F2 | `4f643bf2` | `CowAuditPolicy` resolves the request policy, strictness and pinned-FFI allowances once. The same object builds every audit command (bisected retries included), the closure memo key and the cone memo key. |
| F3 | `4f643bf2` | Worktree source hygiene runs on every attach. It is memoized only by (source path, source BLAKE3, allowed axioms). Every candidate source of an ambiguous module must pass. |
| F4, F5 | `4f643bf2` | The gated set is the snapshot's own non-toolchain entries: no namespace filter, no live re-classification. Cones are published only for modules verified now or by an established verdict. Memo entries record whether the module was policy-audited. |
| F6 | `4f643bf2` | A refused root `lean_lib` `srcDir` is kept as `refused_src_dir` and resolved against the package `srcDir`. Every source root must canonicalize inside the worktree, else attach fails closed (`..` inside the package is fine; `../..` or a symlink escape is refused). |
| F7 | `4f643bf2` | Executable-only modules are deferred as delta modules (compiled and gated on import), never dropped. |
| F8 | `4f643bf2` | Singleflight lock maps evict only idle keys. |
| D5 | `4f643bf2` | `check` / `pr-verify` parity: every imported module is kernel-replayed. The `--audit-modules` policy gate runs on root-package and FFI-admitted modules, and also on any dependency outside a clean git-pinned manifest package (stricter than `check`). |
| D2 | `4f643bf2` | Pending modules skip on `TurboStore` HMAC replay/audit authority. Audit rows are reused or recorded only when the request policy equals the ambient policy the rows are keyed by. Passing replay slices and audit chunks are recorded immediately. |
| D1 | `0295f840` | Detected memory budgets are capped by the lowest cgroup v2 `memory.high`/`memory.max` up the cgroup tree. |
| C2-a | `9ae6e365` | An inert (all-empty) `/mcp` caller policy runs `agent-step` in process. It only does so when the daemon env holds no policy keys and the target `turbo-lean.toml` has no config-only lists. A non-empty policy still isolates. |
| C2-e | `1367a140` | Store-open failures retry, then answer HTTP 503 `daemon_store_unavailable`. Clients no longer SIGTERM the shared daemon on that error. |
| B1.2, B1.3 | `3f2feca6`, `b255f71b` | Cherry-picked from Program B: the root package parses as root, and Lake `cache_service` is passive. |

**Not implemented: C2-b (hardlinking under the shared lease).** The proposed design re-hashes a snapshot file when its ctime moves. That does not prove the bytes were stable while a worker read them: a same-user process could write and then restore content and mtime, and the ctime check exists to catch exactly that. Sound alternatives for Epoch 3:
- a reflink-capable `TURBO_LEAN_HOME` (xfs reflink or btrfs; the code already prefers reflinks);
- fs-verity on blob files (immutable by kernel enforcement, so a link can be accepted when the measured digest matches).

**Not implemented: trusting clean git-pinned dependencies without kernel replay.** `check` and `pr-verify` replay every dependency `.olean`; they skip only the policy audit. Skipping replay would create a new, weaker epistemic tier, which is a Director/TCB decision.

## 2. Tests

- Local: 20/20 new focused tests (F2, F3, F6, F7, F8, cone digest, D1 cgroup parsing, C2-a isolation, C2-e 503 path).
- VM (boat `xlarge`): **81/81** focused unit tests and **15/15** `tests/p5_cow_zygote_pool.rs`. These include the forged `skipKernelTC` `.olean` rejection, sibling-`sorry` rejection, per-request policy, `srcDir`, CoW isolation at N=4/8, and zero-zombie eviction.

## 3. Stage-1 measurement

Environment: `riemann-hypothesis` @ `6825a872`, **unmodified** (Lean `v4.37.0`, Mathlib `b19a33db`, 15,930-module closure). boat `xlarge`: 16 vCPU, 32 GiB, ext4. Job cgroup has `memory.max` 25.07 GiB; the attach block cgroup was capped at 24 GiB. Fresh store.

| Step | Result |
| --- | --- |
| Setup | `lake exe cache get` 720 s, then `lake build` 6.5 s (nothing rebuilt). turbo-lean release build 273 s. |
| Config gates | Unmodified project accepted: `cache_service` and `srcDir = ".."` caused **no refusal**. `scripts.Cache` (root `lean_exe`) was deferred. |
| Gate classification | **15,930 modules kernel-replayed, 819 policy-audited** (root package only). **0 rejections** (EXP-005: 483 dependency-only rejections). |
| Cold attach, replay progress | Gate started at 270 s (snapshot 12 GiB plus hygiene over 15,930 modules). Replay authority recorded: 2,336 at 2 min, 6,080 at 10 min, 9,568 at 25 min, 10,048 at 34 min, **10,112 at 2 h 16 min (stopped)**. |
| Cold attach, stall | One 32-module slice (`Mathlib.MeasureTheory.Measure.TotalVariation.Defs …`) sat at 15.1–15.8 GB RSS for about 2 h without finishing. A second slice (`TauCeti…Brauer.Unramified …`) sat at 7.1 GB. |
| Cold attach, memory | Anonymous memory reached 21.8 GiB of the 24 GiB cap and the page cache was evicted. **5.8 TB read from disk**; PSI `full avg300` was 15%. 0 OOM kills. |
| Cold attach, MCP failure | The MCP call errored after 7,459 s: `Shared daemon request failed: Resource temporarily unavailable (os error 11)`. A follow-up request was answered by a **second daemon on the same store** while the first was still replaying. |
| Re-attach after restart | Fresh daemon, same store: the gate line arrived at 470 s, `reused 0 (memo) + 9920 (store authority); replaying 6010, auditing 819`. The remaining 6,010 include the slices that stalled in the cold run, so it was stopped there. |
| Ladder | `stock_lake` and `turbo_mcp` ran (1 round each; table below). `turbo_pool` was not run because no attach completed. |

| Arm | N | Correct | Checks/min | p50 s | p95 s | p99 s | Peak system RAM added (GiB) | Σ PSS (GiB) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `stock_lake` | 1 | 7/7 | 2.9 | 18.7 | 28.6 | 30.8 | 1.1 | 3.0 |
| `stock_lake` | 4 | 25/25 | 7.1 | 26.0 | 50.3 | 52.2 | 3.5 | 5.5 |
| `stock_lake` | 16 | 97/97 | 14.3 | 54.7 | 82.2 | 90.2 | 9.4 | 8.7 |
| `stock_lake` | 32 | 193/193 | 20.2 | 76.9 | 126.4 | 155.8 | 13.4 | 12.7 |
| `turbo_mcp` | 1 | 2/7 (0/5 valid) | 1.3 | 43.1 | 65.6 | 69.9 | 1.5 | 0.9 |
| `turbo_mcp` | 4 | 5/25 (0/20 valid) | 3.0 | 49.5 | 86.6 | 88.3 | 3.7 | 3.5 |
| `turbo_mcp` | 16 | 17/97 (0/80 valid) | 12.5 | 45.6 | 88.7 | 106.3 | 9.9 | 9.3 |
| `turbo_mcp` | 32 (240 s box) | 13/112 done of 193 | 20.5 | 68.3 | 192.2 | 220.4 | 9.1 | 9.0 |

How to read the `turbo_mcp` rows:
- **The arm reached no verdict on any valid proof.** Every call failed closed before elaborating. On this unmodified project (no `turbo-lean.toml`), the `check` path's host-effects gate refuses 7,754 dependency modules: 16 root causes, all in clean git-pinned dependencies (`Batteries.Linter.Frontend`, `Mathlib.Tactic.Linter.Header`, `ProofWidgets.Component.Basic` `include_str`, …), plus their importers.
- **Further failures were daemon errors.** Under concurrency there were HTTP 404 `not_found` errors from `/mcp` (1 at N=4, 27 at N=16, 34 at N=32, on distinct daemon ports) and 30 timeouts at N=32.
- **"Correct" counts for broken and `sorry` probes are refusals, not kernel verdicts.** There were 0 wrong accepts.
- **C2-a held:** 0 `agent-step` child processes were observed in any `turbo_mcp` block.
- **The comparable latency is `stock_lake`.** The `turbo_mcp` latencies time the refusal path, not elaboration.

## 4. Findings

**Confirmed:**
- **D2 resume across daemon restarts.** A fresh daemon reused 9,920 of 15,930 modules from store authority, leaving 6,010 to replay.
- **C2-a in-process `/mcp`.** 0 `agent-step` children were seen at any N.
- **D5 parity removes every dependency-only rejection on an unmodified Mathlib-scale project.** 0 of 15,930 rejected, against 483 in EXP-005. No allowlists were needed.
- **D2 records authority incrementally.** 10,112 replay rows survived the stop, which `check` and later attaches can reuse.
- **The F1/F6/F7 scope rules hold on the real corpus**: one full bound snapshot (12 GiB), and `srcDir = ".."` plus `cache_service` accepted unmodified.

**Falsified:**
- **`< 2 min` cold attach on a fresh store.** It is not reachable while all of Mathlib must be kernel-replayed once per store.
- **"D1 alone stops the thrash."** Capping the *number* of replay workers by the cgroup does not cap any *one* worker. A single 32-module slice whose combined import closure needs 15+ GB ran with no `RLIMIT_DATA` (none applies without `--max-memory-mb`). Inside a 24 GiB cgroup it evicted the page cache, and replay re-read `.olean`s from disk: 5.8 TB of reads, about 2 h stuck on one slice.

**New defects (Epoch 3 inputs):**
- **D3 — slices are not sized by memory.** Replay slices are 32 modules regardless of import footprint, and the per-worker cap is unset unless the operator gives a budget. Needed: a default per-worker `RLIMIT_DATA` derived from the cgroup budget, slicing by summed import bytes, and isolating huge-closure modules into singleton slices before they start.
- **D6 — a long MCP request can split the shared daemon.** After the 2 h request, the client failed with `EAGAIN` and a second daemon came up on the same store. Daemon-identity and lock handling for long requests need hardening; the C2-e path only covers store-open failures.
- **D7 — re-attach repeats O(closure) work before any reuse.** Re-snapshotting and running hygiene over 15,930 modules took 470 s before the gate line (which then reused 9,920 store rows). A persisted snapshot label plus a source-verdict index would make warm re-attach O(changed).
- **D8 — the shared daemon splits under concurrent MCP clients.** At N=16 and N=32, `turbo_check_decl` clients reached daemons on several ports, and some answered `/mcp` with HTTP 404 `not_found`, which is consistent with a token/route mismatch across daemon generations. Like D6, this needs one daemon identity per store.
- **D9 — the host-effects gate refuses clean pinned dependencies by default.** The `check`/MCP path refuses 16 clean git-pinned Mathlib/Batteries/ProofWidgets modules (linters, `include_str`) unless the project trusts them in `[host_effects]`. Whether clean pinned dependencies should be admitted by default (the gate already prints the exact `trust` list) is a policy decision. Today every unmodified Mathlib-scale project needs a config edit before `check` or MCP can verify anything.

## 5. Next (ranked)

1. **Imported, signed replay authority** (`.tlpack` authority bundles produced once per Mathlib/TauCeti commit on a big machine). This turns the per-store 23.7k CPU-s replay into a verified import without weakening the tier: rows stay HMAC/signature-bound to exact bytes. It is the only path to a sub-minute *first* attach.
2. **D3 memory-aware replay**: a cgroup-derived default per-worker cap, slicing by summed import footprint, and singleton slices for heavy modules. Without it, cold attach on 32 GiB machines does not finish.
3. **D7 warm re-attach** (persisted snapshot label and source verdicts) and **D6 daemon split**.
4. **C2-b via a reflink or fs-verity home**, then the multi-agent ladder (`turbo_pool` / `turbo_mcp` vs `stock_lake`) on a pre-authorized store.
