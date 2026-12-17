# EXP-A02 — Release preflight and audit CPU

Program A, Epoch 2. Stacked prototype `5ff77cfffeb4a6f5655fd22a65dd5d4eafc0ac24` on `f523648ab13eed624b9f48a10367044fd765ad70`. Experimental only.

## H-A3: release preflight (PARTIAL)

15,020 generated `Bench.+` files importing `Init`, fresh tree per invocation, no corpus compilation. Shared Linux x86-64 i7-7700, 62 GiB, XFS, Rust 1.100.1, Lean 4.36.0, isolated target and home, `CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=1`. One screen per arm, uncontrolled OS caches, no distribution or production inference. Stop below 1 s; prototype above 1.5 s.

```sh
cargo test --release --locked -p turbo-lean --bin turbo-lean -- prescan_15020 --ignored --test-threads=1 --nocapture
```

| Seconds | Config + DAG | Output validation | Sum |
|---|---:|---:|---:|
| Frozen E1 | 1.5485 | 6.1422 | 7.6907 |
| E2 preflight changes | 1.4948 | 2.2297 | 3.7245 |

Output time fell 63.7%; total fell 51.6%. The 54 ms DAG difference is inconclusive. The original explanation was only partly correct: `load_source_analysis_cached` already reuses stat-bound analyses; raw text remains necessary for actual upstream trigger searches. Defer the local-filesystem probe until shared cache access and avoid Git-pin canonicalization when quoted-command policy does not consult it. No unconditional reuse of recently written files. `check_dir` already deduplicates canonicalization. Move immutable protected-ancestor checks into that same per-parent scope, hash namespace membership, and avoid re-enumerating 13 `LEAN_OUTPUTS` when the identical spelling is covered by refresh. Retain alternate paths, dotted stems, leaf ownership and symlink checks.

## H-A4: coalesce cold completions

The adaptive batch *limit* does not fill the queue: the scheduler drains whatever is ready on each event. A singleton may trigger a policy worker and a nested kernel child. Larger waves already get topologically partitioned union replay in `zygote/audit.rs`, but `module_builder/host_effects.rs` splits policy checks again at eight. Each subprocess imports its own environment. `TURBO_LEAN_COALESCE_COLD_AUDITS=1` holds freshly compiled work until 16 completions or no outstanding compile, and raises the policy chunk floor to 16. There is no timer, and no wait unless a compile owes a completion. Explicit batch sizes and untrusted execution retain their original paths. Screen for lower aggregate CPU and at least 1% audited wall improvement; reject a universal default if either job count regresses.

`TURBO_LEAN_AUDIT_CPU=1` samples Linux process user + system ticks (excluding children) around frontier import/finalization, `replayKernelConstants`, private policy import and policy/CSimp collection. Nested child samples are forwarded; divide by `CLK_TCK`. These are quantized diagnostic intervals, not authority. Startup, target reads, constant assembly, duplicate checks, snapshots, CAS, compiler variation and teardown are outside the four intervals. The historical 40.48 CPU-s gap at `456d55e0` cannot be attributed exactly from aggregate receipts. Compare matched arms on the new binary.

### Batteries protocol

One clean lean.ci xlarge (16 vCPU, 64 GiB). Build `14edbd362779dd4a6e3ed80c629f0da1b3f6cf0b` and E2 separately via `cargo build --release --locked -p turbo-lean --bin turbo-lean`. Use Batteries `66e469188fe07963e5cf666c7d4433f45b8131c5` with Lean 4.35.0, `scripts/bench_cold_build_vs_lake.py` target discovery and Batteries policy unchanged (189/194, five MLList/Nondet exclusions). Pin CPUs 0–3 or 0–15, set both `LEAN_NUM_THREADS` and `TURBO_LEAN_JOBS` to the width. Prewarm the worker binary; remove `.lake/build` and use a unique fresh cache per run. Cold module state, not cold page cache.

Primary comparison: three interleaved rounds per width, six arms (Lake, main and E2 fast, main audit, E2 audit control and coalesced). All 36 succeeded; 189 compiled, zero cache hits. Audited runs returned `audited: true` and 189 distinct authenticated audit and replay records. Only 188 trusted module-cache publications: `Batteries.Lean.IO.Process` was audited but not published. Timers are diagnostic; E2 vs main includes the stacked E1 changes. Only the two E2 audit arms isolate the combined batching intervention.

Run `lake build` with `LAKE_ARTIFACT_CACHE=false` or `turbo-lean build --project-dir "$PWD" --cache-dir "$fresh" --no-daemon --no-telemetry --json [--audit]`, appending each discovered target separately. Use `TURBO_LEAN_HOME=$fresh`, per-revision worker TMPDIR, `TURBO_LEAN_PROFILE_PHASES=1 TURBO_LEAN_AUDIT_CPU=1` on audits and the coalescing flag only for coal. Common policy digest `fe48c0d1359d5b090678e7f2454479ec5e1989776702aabd0ffa9fe7d843e5dd`. Fast builds reported local_unaudited.

### Observations and decision (PARTIAL)

Monotonic wall and wait4 user/system seconds, peak process RSS in KiB (not concurrent sum). Columns within each triple follow rounds 5/6/7. CPU median is computed after adding user and system per trial.

```text
jobs arm       wall                    user                       sys                   RSS                   CPU median
4    Lake      26.053/24.164/24.142    88.459/83.142/83.283       11.105/10.387/10.423  662868/665656/664748  93.71
4    main      30.764/25.229/25.067    103.389/85.054/84.954      12.786/10.937/10.897  662516/668696/668636  95.99
4    E2        28.401/24.864/24.315    95.445/83.651/82.516       12.174/10.769/10.829  669248/662868/660748  94.42
4    mainAudit 37.308/32.731/32.505    124.377/108.439/108.521    17.235/15.614/15.435  806312/802376/817800  124.05
4    control   33.736/32.392/32.374    113.103/108.269/108.767    16.235/15.617/15.705  807012/802416/808372  124.47
4    coal      31.719/31.086/30.683    105.492/103.523/103.005    14.388/14.174/14.144  834212/813252/830276  117.70
16   Lake      10.261/9.491/9.961      104.779/98.819/100.921     13.721/13.323/13.278  665576/663244/671140  114.20
16   main      11.934/10.513/10.625    114.941/102.172/104.569    15.736/13.952/14.483  665500/664584/662984  119.05
16   E2        11.710/10.206/10.307    111.999/102.393/105.571    16.003/13.919/14.381  667044/665844/668428  119.95
16   mainAudit 15.082/15.917/15.594    124.160/132.248/124.521    17.710/19.376/18.185  825736/807428/805620  142.71
16   control   16.452/16.818/14.976    130.527/129.772/124.347    19.285/19.460/17.823  813472/811068/825760  149.23
16   coal      16.757/15.933/14.877    133.659/118.177/123.197    18.744/16.749/17.372  810368/826608/826900  140.57
```

Ratios of median walls: E2 fast vs main −1.45%/−2.99% (4/16 jobs), still slower than Lake. Coal vs main audit −5.03%/+2.18%; vs control −4.03%/−3.15%. Paired coal minus control walls were −2.016/−1.306/−1.691 s and +0.305/−0.885/−0.099 s respectively. Median paired aggregate CPU differences were −7.32 and −1.60 CPU-s. Round 5 had several unusually slow runs; retain all three rounds.

Median E2 intervals in CPU-s (100 ticks/s). Total is median of sums; every phase covered 189 modules. Dispatch and policy launch counts differ because batches split.

| Jobs, arm | Frontier | Kernel | Policy import | Policy | Total | Dispatches | Policy launches |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4 control | 2.08 | 5.56 | 3.75 | 11.31 | 22.94 | 15 | 30 |
| 4 coal | 1.63 | 5.58 | 1.88 | 7.97 | 17.05 | 10 | 16 |
| 16 control | 1.75 | 5.69 | 3.03 | 10.34 | 21.03 | 8 | 21 |
| 16 coal | 1.75 | 5.53 | 2.01 | 8.50 | 17.90 | 7 | 13 |

Separate process traces (one per arm, excluded from timing): Linux ptrace fork/clone/exec and wait4, process leaders only, subtract direct children's inclusive usage once. Each cell is **189 Lean compiler invocations including output / audit workers / driver and other**, CPU-s, excluding tracer. Do not subtract these from independently timed medians.

| Arm | 4 jobs | 16 jobs |
|---|---:|---:|
| Lake | 93.675 / 0 / 0.365 | 112.955 / 0 / 0.527 |
| main | 93.796 / 0 / 2.233 | 119.055 / 0 / 2.690 |
| E2 | 95.474 / 0 / 1.778 | 123.683 / 0 / 2.514 |
| main audit | 97.578 / 26.681 / 3.885 | 128.889 / 24.435 / 4.450 |
| control | 101.547 / 27.222 / 3.501 | 121.438 / 23.204 / 4.072 |
| coal | 99.391 / 20.437 / 3.305 | 130.184 / 23.039 / 3.973 |

At four jobs phase savings came mostly from policy and policy import, not kernel replay. Worker CPU fell 24.9% in the trace. At sixteen jobs the trace saved only 0.7% despite a 14.9% reduction in timed phase counters. The earlier four-arm screen (32 successful runs; rounds 2–4 used because cleanup lost two first-round databases) found control → coal 33.25 → 31.20 s and 15.21 → 15.54 s. **Reject universal enablement**: sixteen-job direction flips. Keep opt-in and isolate policy chunk size from queue delay before attributing savings to either.

Evidence limitation: the VM verified `a02-extended.tar.gz` (728,940 bytes, SHA-256 `98cadac6a32ab2cc7d51e216db27b75cce789206c4d24fb93b4d64e54f4782c7`) and matched its compact summary to the standalone copy. Provider transfer failed with `harvest_provider_output_missing`. Tables transcribed from the on-VM readback (mission `7b6658d7-6d9d-4796-9fda-30bc6e37bd77`, event 4445); raw logs and harness were not recovered locally. VM destroyed, ledger closed at $0.27.

### Spec Brief — spec:simplify

Only scheduling and diagnostic observation change in the audit path. Keep sealed snapshot checks, topological partition and bridge rules, full kernel replay, policy and panic checks, epoch rollback, ancestor gating and live-digest verification before trusted publication. Eight targeted tests passed: layout overlap, late sibling/dangling symlink and alternate path, dotted stems, stale transitive macro dependency, panic rejection, both replay diagnostic streams, six-module ancestor rollback and fast-local isolation/audit upgrade. The upgrade emitted all four CPU phases; the rejected ancestor batch did not produce trusted success.
