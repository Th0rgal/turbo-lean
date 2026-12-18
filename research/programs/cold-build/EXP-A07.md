# EXP-A07 — Background CAS, depth priority and joined audit

**Closeout clarification (Epoch 8):** The Director confirmed a preventative 30-minute extension at 01:53 UTC, accounting for the 03:00:22 expiry in the closing record below.

**PARTIAL. Keep all three switches opt-in.** Background CAS won every 16-job fast pair but spent more CPU and lost two of three Cedar 4-job pairs. The handoff target was missed. Depth priority and joined audit had no consistent advantage across workloads. Lake remained faster than the fast controls in all nine pairs.

## Design and provenance

Base `50348b72c01242051fe4a31de2755b53c4997f4b`. The exact prototype `6e97a8e3954686e424dc9b003fc81e530cf17e09` passed 22 focused tests with switches enabled and 22 unset, but the release build exited 101: `Arc` was imported only under `cfg(test)`. The executor added `use std::sync::Arc;` at line 1 of `module_builder/publish.rs` and built once on that HEAD. Its tracked diff against signed `c1442a3a2a16c9105d4f825bddee860c36cb4e4a` was empty (tree `abefea3b1dce7513ba0c2a4a7eff0a120342e8d2`). Non-test `cargo check --locked` passed locally. No timings preceded the fix. Rust 1.97.1, `cargo build --release --locked -p turbo-lean --bin turbo-lean`, binary SHA-256 `8ea7795a7b079c869cad20ad5a68f9425445476fa60ad2659fb1a45e17413728` throughout.

One Boat xlarge (16 vCPU, 32 GB). Three interleaved rounds per cell. Same [A06](EXP-A06.md) corpora and policy: Batteries `66e469188fe07963e5cf666c7d4433f45b8131c5` (Lean 4.35.0, 189 explicit targets, `lcProof` allowed, wildcard unsafe/implemented_by/csimp), cedar-spec `b182068fb59ab06789b565e177156b7abceeafce` (`cedar-lean`, Lean 4.36.0, Batteries `b4b25a3886a16daacaf6615c2eea7170a6e8f458`). Lake `Cedar:irArts` versus Turbo `Cedar` with C emission. Clean project and upstream outputs, empty stores, worker binary prewarmed, OS page cache uncontrolled. Cleanup stopped after the second saved run on sealed-directory permissions; the harness resumed with the next arm after fixing cleanup.

CPU affinity 0 through j−1, `LEAN_NUM_THREADS=TURBO_LEAN_JOBS=j`, `LAKE_ARTIFACT_CACHE=false`. Turbo `build --no-daemon --no-telemetry --json` with explicit project/cache paths, `TURBO_LEAN_EMIT_C=1`; audit arms add `--audit`, `TURBO_LEAN_PROFILE_PHASES=1` and `TURBO_LEAN_AUDIT_CPU=1`. L = Lake; F/A = fast/audit controls with experimental flags unset on the same binary. G = `TURBO_LEAN_ASYNC_CAS=1`; K = `TURBO_LEAN_CP_SCHED=1`; H = audit with `TURBO_LEAN_JOIN_AUDIT=1`; GH = both G and H under audit. GH is exploratory: no audit-only G cell to estimate a factorial interaction. No spare-thread or deferred-CAS treatment.

## Primary evidence

[CSV](EXP-A07.csv): monotonic wall and wait4 user/system seconds, peak RSS KiB, counts and exit status; `u` columns denote upstream. IDs end in round 1–3 or `t` for separate timelines. Median wall seconds (N=3); percentages are ratios of arm medians, not median paired changes.

| Cell | L | F | G | K | A | H | GH |
|---|---:|---:|---:|---:|---:|---:|---:|
| Batteries 16 | 14.004 | 82.552 | 77.197 | 113.585 | 99.412 | 100.016 | 98.290 |
| Cedar 16 | 80.229 | 137.420 | 128.155 | 136.407 | 223.761 | 202.570 | 208.630 |
| Cedar 4 | 116.581 | 148.751 | 163.798 | 177.221 | — | — | — |

| Cell | Comparison | Paired seconds, treatment minus control | Median change |
|---|---|---|---:|
| B16 | G−F | −1.726, −5.355, −5.015 | −6.49% |
| C16 | G−F | −18.989, −86.456, −6.222 | −6.74% |
| C4 | G−F | +16.314, +29.542, −15.476 | +10.12% |
| B16 | K−F | +21.164, +56.264, +1.044 | +37.59% |
| C16 | K−F | −0.686, −78.441, −0.800 | −0.74% |
| C4 | K−F | +4.862, +34.601, +28.470 | +19.14% |
| B16 | H−A | −0.917, −40.684, +1.459 | +0.61% |
| C16 | H−A | +97.929, −7.304, −66.784 | −9.47% |
| B16 | GH−A | −3.561, −42.409, +53.742 | −1.13% |
| C16 | GH−A | −28.292, +6.069, −60.724 | −6.76% |

**H-A14:** Median CPU seconds F→G: B16 113.95→199.61, C16 547.91→641.73, C4 429.74→510.37. The six wide wins justify further investigation, not default adoption. Large round swings, especially C16 F2, limit inference. Absolute times differ substantially from A06; no cross-VM causal comparison.

**H-A15:** F already uses a weighted bottom-level heap. K ranks by remaining unit depth, weighted level then admitted rank, retaining validation and compiler grant logic. K won 3/3 only on C16, including two wins under one second. It lost all six other pairs. Reject as a general default.

**H-A13a′:** H won 4/6, with a 97.929 s loss in C16 round 1. Joined policy chunks are capped at 64 and run in bounded waves. Failed reader maps are discarded; recorded child statuses are forgiven only after successful union replay and audit recovery. Local tests included an injected cap, bounded chunks, warm adoption, waived modules, CAS error/drain and deterministic depth ordering. Both H timelines joined (B16 2 plans, C16 15), with 0.813 and 13.087 s of simultaneous replay/policy activity and no retries. This shows overlap, not a measured recovery speedup.

## Diagnostic attribution

Seven [trace summaries](EXP-A07.json) from `TURBO_LEAN_BUILD_TIMELINE=1`. Event-pair fields are summed elapsed microseconds unless labeled as counts or quantiles. `overlap` intersects unions of slice and policy intervals; `drain` is the outstanding count. Queue waits overlap across jobs and cannot be added to wall time. Trace timings are excluded from primary medians. C16 K trace and optional B4 matrix did not fit the time window.

| Trace | CAS start→committed s | Blob prestage s | Stripe acquired→installed s | Prepare→enqueue s | Reserve→enqueue s | Handoff <200 µs |
|---|---:|---:|---:|---:|---:|---:|
| B16 F | 51.116 | 23.150 | 26.228 | 0.040 | — | 132/188 |
| B16 G | 66.735 | 29.821 | 34.762 | 5.947 | 5.915 | 138/188 |
| C16 F | 81.988 | 35.727 | 42.754 | 0.126 | — | 164/306 |
| C16 G | 106.447 | 46.981 | 55.340 | 38.527 | 38.309 | 44/306 |

G uses one scoped worker with its own store connection, non-following stat checks including ctime, staged digest revalidation and a 48 MiB reservation budget (one oversized job allowed alone). Publication follows acceptance; optional remote push remains on successful completion. The scheduler no longer executes the commit, but can block on byte admission. Prepare→enqueue is a proxy ending just before channel send. G median/p95 were 166/131,369 µs on B16 and 390.5/995,336 µs on C16. The long tail defeats the handoff goal.

C16 G lease→guard totaled 52 ms; stage transaction begin wait 13 ms; staged→committed 351 ms. Much larger intervals surround blob prestaging and installation inside the transaction. These include filesystem checks and work beyond writes; no independent compression or fsync attribution. Next isolate durability, install and verification costs, and test nonblocking admission without weakening immutable-output checks. Avoid inferring SQLite or storage hardware causality from elapsed spans alone.

C16 F/G coverage took 956/980 ms. Initial discovery took 18/23 µs, source reads 5/5 ms, header parsing 24/26 ms, header-end→host-scan 172/176 ms, host-effect scans 444/451 ms and host-end→split-end 208/214 ms. Prioritize source scans and splitting over initial discovery. Instrumentation overhead and unmarked intervals remain.

## Verification and closeout

All 61 runs exited zero. Checked archived per-run timings, enabled flags, CPU sets, cold state, and compiler artifact paths against same-cell Lake round 1. All 52 Turbo runs compiled 189 or 362 modules with zero hits/reuse. Compared path sets, not bytes or whole bookkeeping trees. Audited Batteries/Cedar had 189/362 matching replay names and 189/324 root audit names; MAC length and hex indicators checked, not recomputed. Fast runs had no authenticated rows. Each Turbo run had 188/306 distinct completed module publications in `local_unaudited` or `trusted` as appropriate. All seven traces had identical enqueue/pickup/start/commit/done key sets matching publications and zero outstanding at drain. Job cgroup peak 11,119,288,320 bytes, no recorded high/max/OOM events.

Executor `72c3fdaa-1e3c-45e8-b323-60937eecd369`, final transcript 263. Final `exp-a07-receipt.tar.gz` (3,267,084 bytes, 238 members), SHA-256 `4e9271a2b0e2c034c0404435c022a6fded8997eebda3435658445dcbade86986`, verified after source-equivalence update. Initial failure archive SHA-256 `45b296c3e4ea870aa9ab6148a2010e3c7de452a3fc7425891771818fd0f9230a`. Destroy action `bebf2ef7-8156-405b-8e19-fbb62ce825a3` confirmed destroyed, zero mission VMs active, $0.60 closed against $0.80 cap. Requested 150 minutes; original expiry 02:30:22 UTC, closing record 03:00:22 UTC. No extension requested by this controller; cause unverified.
