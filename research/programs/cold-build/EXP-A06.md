# EXP-A06 — Deferred CAS, compiler budgets and audit recovery

**2026-12-17 · PARTIAL. Keep the switches opt-in.** Both combined arms won 6 of 12 same-round comparisons against their respective controls. The 16-job Batteries queue improvement did not generalize to Cedar. All 12 Cedar audit builds passed on the #889 base without any additional gate change.

[Chronological CSV](EXP-A06.csv) · [Six diagnostic traces summarized by arm](EXP-A06.json). Signed prototype `3a37638b67a57f102cd88fc1d09ba101e9cebf04`, parent `4dca3bbc6f25288b578f19582478cefd735b2999`. One binary, experimental flags unset for control, not a second compilation of main.

## Protocol

Boat xlarge, 16 vCPU, nominal 32 GiB; Rust 1.97.1, Lean 4.36.0, `cargo build --release --locked -p turbo-lean --bin turbo-lean`. Executor-reported binary SHA-256 `e08c6d1dc788dc9d93509e7159d69097bba591169bb0b9a7cf76f3ddadaf87da`. B = Batteries `66e469188fe07963e5cf666c7d4433f45b8131c5`, Lean 4.35.0, `discover_batteries_targets` in `scripts/bench_cold_build_vs_lake.py` (189 explicit targets, five MLList/Nondet exclusions, same benchmark policy as E5). C = cedar-spec `b182068fb59ab06789b565e177156b7abceeafce`, cwd `cedar-lean`, Lean 4.36.0, upstream Batteries `b4b25a3886a16daacaf6615c2eea7170a6e8f458`.

IDs: corpus, CPU width, arm, then paired round `1`–`3`, isolated `i` or separate timeline `t`. Interleaved order in CSV. Fresh store and deleted project/upstream build outputs per invocation; OS page cache uncontrolled. Affinity CPUs 0 through width−1, `TURBO_LEAN_JOBS` and `LEAN_NUM_THREADS` equal width, `LAKE_ARTIFACT_CACHE=false`. Lake `build` vs `turbo-lean build --project-dir "$PWD" --cache-dir "$TURBO_LEAN_HOME" --no-daemon --no-telemetry --json` plus targets. Turbo `EMIT_C=1`; audits also `--audit`, `PROFILE_PHASES=1`, `AUDIT_CPU=1`. All uppercase switches here use prefix `TURBO_LEAN_`; only `t` adds `BUILD_TIMELINE=1`.

| Arm | Meaning |
|---|---|
| L | Lake, `Cedar:irArts` on C vs Turbo `Cedar` |
| F / A | Fast / audited control |
| D / P / S / V | Fast, only `DEFER_CAS` / `RESPONSIVE` / `SPARE_THREADS` / `TARGET_COVERAGE` respectively |
| H | Audited, only `JOIN_AUDIT` |
| X / J | Fast D+P+S+V / audited D+P+S+V+H; H gated at ≥8 jobs |

CSV wall in monotonic seconds, user/sys in CPU seconds and peak RSS in KiB from wait4; blank for inapplicable fields. Counts cover compilation, cache hits, reuse, replay/audit records, trusted/local publications, then root and upstream (`u`) output counts. 60 paired primary runs, nine isolated screens and six traces, all successful. Isolates ran once each **after** the paired campaign: no causal effect size inferred from them. No isolated Cedar audit or 4-job traces. No timed join activation counts.

## Primary evidence

Median wall seconds (N=3); percentages are ratios of medians. CPU columns are medians of user+system per invocation. Differences below are treatment minus control in seconds; negative favors treatment.

| Corpus | L | F | X | X/F Δ | A | J | J/A Δ | CPU F→X | CPU A→J |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B4 | 30.196 | 29.693 | 28.934 | −2.56% | 35.573 | 47.104 | +32.41% | 114.23→110.26 | 135.92→179.91 |
| B16 | 14.445 | 13.619 | 16.730 | +22.85% | 23.964 | 22.932 | −4.31% | 149.46→178.18 | 214.32→228.18 |
| C4 | 135.892 | 153.832 | 150.427 | −2.21% | 203.681 | 176.644 | −13.27% | 594.66→579.98 | 768.96→675.19 |
| C16 | 83.276 | 83.726 | 78.286 | −6.50% | 99.194 | 101.459 | +2.28% | 633.27→580.21 | 795.32→828.85 |

| Corpus | X−F rounds 1/2/3 | J−A rounds 1/2/3 | X−L rounds 1/2/3 |
|---|---|---|---|
| B4 | +2.9026 / −8.2970 / +2.0361 | +16.5469 / +11.5308 / −0.6137 | +2.3994 / −5.3799 / +2.7542 |
| B16 | −0.7978 / +6.4884 / +0.2683 | +10.3227 / −3.4170 / −1.1949 | −1.5246 / +5.6617 / +0.9084 |
| C4 | −3.4051 / +23.7443 / −34.5272 | −13.2739 / −31.9769 / +1.6252 | −16.7298 / +31.4945 / −7.9906 |
| C16 | −9.9872 / −2.9159 / +13.3027 | −13.3249 / +1.1031 / +2.2651 | −4.9902 / −21.4239 / +15.7231 |

All contrasts change sign. Even B4's lower fast median hides two paired losses. C16 fast wins two pairs against both comparators, but the third loses by over 13 s. B16 J has a lower wall median and higher CPU median. No unconditional production gain.

## Diagnostics, separate from timings

Chain = start from the last observed compiler exit and follow the latest publishing direct predecessor backwards. Queue covers predecessor enqueue→dequeue. Gap covers publish-end→successor spawn. CAS is summed synchronous service time across all modules, not additive to queue or compiler time. All values below in ms except counts.

| Trace | Nodes | Queue | Gap | CAS total | Lease→staged | Deferred/flushed | Last exit→artifacts |
|---|---:|---:|---:|---:|---:|---:|---:|
| B16 F | 11 | 597 | 117 | 5056 | 4852 | 0 | 15 |
| B16 X | 11 | 79 | 218 | 2659 | 2523 | 187/187 | 376 |
| B16 A | 11 | 942 | 93 | 2625 | 2131 | 0 | 5148 |
| B16 J | 11 | 79 | 277 | 2220 | 1768 | 159/159 | 4296 |
| C16 F | 58 | 260 | 587 | 5765 | 5394 | 0 | 10 |
| C16 X | 58 | 2079 | 2050 | 16374 | 15913 | 306/306 | 303 |

**H-A11 — deferral relocates stalls.** The scheduler retains staged bytes while compiles are outstanding and flushes FIFO at quiescence or pressure. The 64-entry/64 MiB threshold is checked before admission, not a hard byte limit (C16 X reached 79,576,745 bytes). All six traces matched queued and committed module sets. The prior 165-publication anomaly did not recur even in controls, so this cannot establish its cause or a fix.

Of C16 X's 2.028 s of chain queue waits above 10 ms, 1.808 s intersected CAS. `Cedar.SymCC.Compiler` occupied CAS from 41.812989 to 43.684530 s, including 1.869279 s between lease and staging completion. `Cedar.Thm.Validation.Typechecker.Types` queued at 42.372293 and was dequeued at 43.734256 s. This single intersection accounts for 1.312 s. The interval includes publication guard acquisition, optional ingest setup and blob staging; it does **not** isolate SQLite. Next split lock wait, hashing, blob storage and transaction time before considering a dedicated writer.

**H-A12 — reservations enforce the budget, not a wall win.** The peak sum of configured per-compiler thread counts from spawn to observed exit was B16 F/X 20/16, A/J 24/16 and C16 F/X 34/16. These are requested budgets, not measured runnable threads. Control `peak_reserved` counts jobs, not their thread shares. B16 fast one-thread modules actually rose 166→167 of 189. C16 rose 59→141 of 362. In C16 X the 2050 ms gap breaks into 1407 ms before evaluation, 425 ms evaluation→dispatch, 11 ms dispatch→pickup, 206 ms pickup→spawn (rounded independently). Optimize admission before worker pickup. Isolated B4/B16 D 27.660/10.997 s, P 36.179/10.977 s, S 34.317/16.299 s are screening data only.

**H-A13 — recovery works; coverage hypothesis rejected on this trace.** B16 J recorded three one-replay/one-policy joins, zero retries and 1.777356 s of simultaneous replay/policy activity. H alone took 22.542 s once. At 4 jobs the join is disabled, so the B4 regression cannot be assigned to overlap. C16 F→X coverage exclusions fell 1585→45 µs, while inputs-end→coverage-DAG remained 1.041→1.050 s. V alone took 139.524/80.713 s at C4/C16. The dominant interval precedes exclusion evaluation: instrument prefix resolution, DAG traversal and source analysis rather than removing live checks.

JSON times in µs except `config` payload ms. `edges`/`sums` are differences between adjacent `steps` for each chain edge and their sums. `queues` covers all then chain predecessors; `long_cas` intersects waits >10 ms with CAS. `cas.parts` splits start→lease→staged→end. `threads` is a histogram of per-compiler budgets. `active` gives replay, policy and simultaneous interval unions. `markers` retains startup, exclusion, join and completion events. Logging, polling and CPU variability limit cross-trace comparisons.

## Acceptance and custody

Thirty focused tests passed both with all five switches enabled and unset, including forced join failure during warm adoption and waived-module handling, authority and rollback checks, thread grants and coverage shadow rejection. On join failure policy maps are discarded and replay plus sequential chunk recovery must re-establish results. Drained compile errors are held through pending snapshot recording. No gate change in this prototype.

Checked all 75 success statuses, timings and artifact path sets against archived per-arm metadata, and all six chain identities and CAS sets. Every Turbo arm compiled all modules with no hits or reuse. Batteries: 189 `.olean` and C files, 188 publications (`Batteries.Lean.IO.Process` excluded in traces). Cedar: 324 root + 38 upstream `.olean` and C files, 306 publications. No objects/libraries. Audited runs had all expected replay and root audit names (189/189 or 362/324), 64-character MAC fields checked, not recomputed. Fast arms had zero authenticated records and only local publications; audited publications were trusted.

Mission `771cc081-5650-4671-bd83-8692e8c01cd7`, transcript 5931. Harvested `exp-a06-receipt.tar.gz`, 89 members, 1,801,440 bytes, local SHA-256 `e52ec25a942525a7d91a2934b778aa6d59860a486ea8918b30586e991b4c1247` matched the executor. Cgroup high/max/peak 24226275328/26918084608/20404273152 bytes, no high/max/OOM events. Destroy action `0e596835-9cc1-4cb9-979c-1af4a65ec2ab`, zero active. Requested 120 minutes, mission elapsed about 93 minutes; closing ledger reflects 150 minutes, reason unverified, $0.50 closed against $0.60 cap.
