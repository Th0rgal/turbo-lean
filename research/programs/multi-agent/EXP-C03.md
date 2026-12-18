# `EXP-C03` — Portable signed replay authority, memory-weighted replay, single daemon identity

**Branch**: `exp/multi-agent/epoch3-portable-authority-and-32agent-ladder` @ `bcba6e70`, on `integrate/exp-c02-cow-gate-cgroup-and-mcp` `50348b7`. Program B's H-B11 (`81536134`) is excluded after the review flagged it unsound.

**Status**: Stage 1, experimental. VM spend **$1.10 of $1.20** (boat `xlarge`, harvested and destroyed).

## 1. What changed

| Item | Commit | Change |
| --- | --- | --- |
| D3 | `5f23116`, `bcba6e70` | Replay and audit children are weighed by the `.olean` bytes of the import closure they load, started heaviest first, and admitted only while their estimates fit **50%** of the operator/cgroup budget (`TURBO_LEAN_REPLAY_ANON_BUDGET_PCT`); the rest is left as page cache for the shared mmapped closure. Slices estimated above a quarter of the budget split into contiguous topological runs of ≤ 4 modules. The detected budget bounds each child's `RLIMIT_DATA`. Replay logs its plan. |
| D7 | `83f7a66` | The worktree scan uses the stat-trusted process digest memo; attach and gate log per-phase timings. |
| H-C3a | `ea75ce3` | `turbo-lean authority export / import`: Ed25519-signed bundles of HMAC-verified replay rows, plus audit rows bound to the exact audit-policy digest. On import, a row is granted only if the local `.olean` digest **and** the locally recomputed environment digest (transitive import replay digests + Lean githash) match, and, for audit rows, only if the local audit-policy digest matches. The trust root is `TURBO_LEAN_PACK_TRUSTED_PUBKEY` or `--trusted-pubkey`; import fails closed without it. |
| D6, D8 | `e7bacc3` | Each daemon holds an exclusive leader `flock` for its lifetime; a second daemon exits untouched. A timeout or EAGAIN while the leader is alive means busy, not dead. A 404 or 401 from `/mcp` re-reads the record and retries once. Forwarded `/mcp` reads time out after 6 h (configurable). |

## 2. Tests

- Local: authority 6/6, memory admission 2/2, CoW scope/cone 9+1, `daemon`/`server::`/`transport` 41/41 (built binary).
- VM: 46–48/48 focused unit tests on all three builds. `p5_cow_zygote_pool` 15/15 on `f603273` and `24e97b11`, including the forged `skipKernelTC` `.olean` rejection and CoW isolation.

## 3. Stage-1 measurement

Environment: riemann-hypothesis `6825a872`, unmodified (no `turbo-lean.toml`, no allowlists). boat `xlarge`: 16 vCPU, 32 GiB, ext4. Scope `memory.high` 22.6 GiB. Ubuntu Git 2.43 with no `TURBO_LEAN_GIT`.

**Which build ran what.** Steering messages reach a VM worker only between its turns, so the run used three builds:
- `f603273`: pre-rebase, still contains H-B11.
- `24e97b11`: rebased, no H-B11.
- `bcba6e70`: `24e97b11` plus the D3 page-cache headroom fix.

The receipt keeps each build's results separate.

| Measurement | Result |
| --- | --- |
| Setup | `lake exe cache get` 262 s, `lake build` 6 s. 32 worktrees (`cp -al` build, symlinked packages) in 12.4 s. |
| D9 (`24e97b11`: B1.4 plus symlinked packages) | **Not fixed. All 16 EXP-C02 root causes still refuse** (8 host-state readers, 8 ProofWidgets `include_str`; 7,754 modules refused in total). Git 2.43 is accepted, so the refusal comes from host-effect classification itself. H-B11 (`f603273`) did not clear them either. |
| D10 (new) | In the real checkout, `check` / `turbo_check_decl` is refused *before* the host-effect gate: `cannot resolve Lake output ownership for …/.lake/packages/TauCeti`. TauCeti's `lakefile.toml` sets `downloadCacheService`, which `dag.rs` keeps unsupported. |
| Cold attach, D3 v1 (100% admission) | Hygiene **42 s** (EXP-C02's gate began only after ~270 s). 300–410 rows/min with 4 children, then three heavy slices (9.4 + 7.6 + 5.8 GiB) were admitted together. Anonymous memory reached 23.1 GiB, page cache fell to 0, and the system livelocked in reclaim: PSI 20–32%, 865 GiB read, 0 OOM. Stalled at 5,938 rows; aborted at 41 min. Reproduced on `24e97b11` (6,098 rows). |
| Cold attach, D3 v2 (50% admission) | **No livelock**: PSI ≤ 4.9%, 10–18 GiB page cache kept. But only **~82 rows/min** (1–2 children). The heaviest estimate was 4.8 GiB, yet a child peaked at **10.2 GiB**: estimates are about 2× low, so v2 under-admits. 2,474 rows in 30 min. |
| Authority export / import | Export of 5,938 rows: 0.34 s, 1.4 MB. Fresh-store import: **5,938/5,938 granted** in 115 s (6,098 in 226 s; 2,474 in 61 s). The imported store reuses exactly what the origin store does (5,137 rows). |
| Authority negatives | All refused: byte flip in an entry, edited entry digest, edited header, wrong signing key, no trust root (the store stayed empty). A scratch worktree with one `.olean` byte flipped: **1 `digest_mismatch` + 563 dependents `env_mismatch`**, the other 5,374 granted. |
| D11 (new): build-bound authority | Rows written by `f603273` / `24e97b11` were **not accepted** by `bcba6e70` (0 of 8,126 reused). Local row HMACs and bundles are bound to the exact turbo-lean build. |
| Same-binary resume | 1,745 of 2,474 `bcba6e70` rows reused. The remaining 729 are unexplained; follow up. |
| Warm re-attach after restart | Gate line at 180 s (hygiene 5.8 s): about 12 GiB is re-hashed because the digest memo lives only in the process. **< 5 s not met.** |
| Attach targets | `< 60 s` fresh-store attach, `< 5 s` 2nd worktree, `< 5 s` warm re-attach: **not runnable**, because no full closure ever completed, so no complete authority existed to export. |

**Ladder (1 round each):**

| Arm | N=1 | N=4 | N=16 | N=32 |
| --- | --- | --- | --- | --- |
| `stock_lake` checks/min (all correct) | 6.1 | 14.2 | 32.5 | 29.1 |
| `stock_lake` p95 (s) | 11.8 | 25.0 | 35.8 | 91.8 |
| `turbo_mcp` valid verdicts | 0/5 | 0/20 | 0/80 | 0/160 |
| `turbo_pool` | attach timeout at 420 s | not run | not run | not run |

About the `turbo_mcp` row:
- Every check was refused by the D9 host-effect gate; its broken and `sorry` "correct" counts are refusals, not kernel verdicts.
- It accepted nothing it should not have.
- It ran in process (0 `agent-step` children) with ΣPSS of 0.16–2.1 GiB.

## 4. Findings

**Confirmed:**
- **H-C3a mechanism.** Signed bundles carry authority across stores with exact digest and closure binding, and every negative case was refused.
- **D3 v2 prevents the reclaim livelock.**
- **D6/D8 single leader and retry**, by unit tests and the manual second-daemon check. The concurrent `/mcp` arm reached the daemon with 0 HTTP 404s, but every call was refused by D9.
- **The hygiene phase dropped from minutes to 6–42 s.**

**Falsified or not achieved:**
- Any `pool.attach` completing on a fresh store within ~2 h of VM time: D3 v1 livelocks, and D3 v2 is ~4× slower.
- The `< 60 s` / `< 5 s` attach targets: not measurable without a complete closure.
- D9 via B1.4 plus symlinked packages: the 16 refusals remain.

**New defects:**
- **D10** (TauCeti `downloadCacheService` ownership gate).
- **D11** (build-bound authority: every turbo-lean upgrade invalidates all stored and portable authority).
- **D3 estimate miscalibration** (~2×).
- **729 unexplained non-reused rows** on a same-binary resume.

## 5. Next (ranked)

1. **Produce the full-closure authority once** on a big machine (leanci `2xlarge`, 32 vCPU / 96 GiB, so heavy slices fit concurrently), then import it. This is the only realistic path to the attach targets and the `turbo_pool` ladder. It requires D11 to be resolved, either by versioning authority by verifier semantics rather than build, or by one bundle per release.
2. **D3 v3**: calibrate estimates from measured child RSS (keep a per-closure RSS history), then admit up to ~85% of the budget.
3. **D9 / D10 with Program B**: a sound fail-closed rule for the 16 modules (ProofWidgets in-package `include_str`, linters), and a passive `downloadCacheService`.
4. **D7**: a persisted stat-keyed digest index for `< 5 s` warm re-attach.
5. **The 729-row gap.**

## 6. Pre-merge hardening (cross-family review `648ef3ce`)

All BLOCKER, HIGH and MEDIUM items are addressed, each with regression tests:

| Commit | Items | Changes |
| --- | --- | --- |
| `20cc712` | H-C3a-01..06 | Module name bound into replay/audit MACs, SQL keys, lookups and bundles; schema v9 drops unnamed rows. Import uses one frozen closure snapshot, re-checked before publishing. Cyclic or incomplete closures are rejected. Bundle input: 64 MiB regular file, bounded before signature verification. Exclusive `0600` atomic export. All-or-nothing transactional install with the actual row count reported. |
| `707742b` | H-C3c-01..04, D6/D8-01 | Leadership lock errors fail closed. Retirement needs exclusive leadership plus the exact record. Generation nonce proven by `/health`. Stale-route recovery is discovery-only (injected-transport tests: zero spawns). Canonical record identity. Generation-safe shutdown. |
| `eff49c5` | D3-01..03, D7-01/02 | Cancellation re-checked before every grant. Unknown closure cost is admitted alone. Operator budget capped by the cgroup budget. Injectable planner with a 4/4/3 graph test. The worktree scan takes one stable observation and fails closed. |

**Verification on the merged head:**
- Focused unit tests: 89/89 (authority, admission, scope, cone, scan, daemon, `server::`, transport, cgroup, inbound, store).
- `p5_cow_zygote_pool`: 15/15.
- `zygote::tests`: 152/153. The one failure, `test_zygote_transitive_olean_closure_and_module_visibility_isolation`, is a known intermittent that also fails on the unmodified base; it passes 2/2 when run alone.

**Not exercised on this host** (no `bwrap`; Git 2.43 < 2.46): two `dep_cone` tests and one `pr-verify` test.
