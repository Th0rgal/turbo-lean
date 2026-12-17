# EXP-A04 — Audit tail and cold-build critical paths

**PARTIAL. Keep adaptive opt-in.** Four-job adaptive won all three pairs against default. At sixteen jobs it lost two of three against both default and static 32. The strongest follow-ups are the pre-policy interval in the final batch and the delay between compiler exit and publication start. Neither is yet a measured recoverable saving.

Program A, Epoch 4. Prototype `b0576b90f157f3db961d96c5ec907bb7c66a3526` on E3 code `0c40dd32c1ca94520918916108ac9b91ba7e3372`. Experimental only.

## Local profile and design

Before changing the scheduler, a debug 13-module fan-in (12 independent trivial Lean files and one importer, Lean 4.36.0, one job, policy floor 32) reached config/DAG at 24.396/26.165 ms, first compiler spawn at 59.319 ms, last observed exit at 3045.930 ms and validated artifacts at 3684.724 ms. Three modules still awaited audit completion at last exit. The penultimate batch began at 2919.002 ms but entered policy at 3092.347 ms, after compilation ended. The final singleton finished auditing at 3641.940 ms. This motivates sampling occupancy **after replay**; it does not estimate release speedup.

`TURBO_LEAN_POLICY_CHUNK=adaptive` reads the scheduler's outstanding compile count after replay. For trusted automatic batches over four modules it chooses between one and four slots, limited by available CPUs/jobs minus outstanding compiles, replay budget, ceil(modules/4), and cgroup v2 headroom divided by the replay worker RSS estimate (default 4096 MiB). Each ancestor contributes min(high,max) minus its own current usage. At least one worker must progress; this is a sizing heuristic, not a reservation. The sample can become stale, and `memory.current` includes reclaimable cache. Split evenly, clamping chunk size to 4–32. Bound concurrent launches in waves even when a chunk-size ceiling produces more chunks than slots. No queue holdback. Explicit batch and untrusted paths retain their existing policy grouping. This experiment does not resize compiler or kernel replay pools.

Seven focused Rust tests passed: planner, cgroup sibling usage and throttling, audit upgrade, ancestor/live-digest authority, speculative rollback, microbatch/CAS overlap, and panicked-success rejection. No changes to proof checking, ancestry, snapshot, digest or trust acceptance rules.

## Measurement definitions and decision rules

Use the same release binary for all Turbo arms. Compare adaptive to both default and static 32. Require lower wall at both widths against default, corroborated by within-round comparisons and complete coverage, before recommending a default change. Separate changes in compiler span from changes in post-compile drain. A shorter tail caused by a later compiler finish is not a wall win.

Separate `TURBO_LEAN_BUILD_TIMELINE=1` diagnostics emit `[build-us]` monotonic microseconds from Rust `main`, event, JSON. `spawn` follows successful spawn; `exit` is the first successful `try_wait` (poll sleep up to 5 ms, plus scheduling delay). `audit_end` is batch return, before scheduler acceptance. `policy_start/end` bracket chunk work including verification and any retries, not OS-level CPU utilization. `publish_end` includes atomic publication and digest; `cas_end` is local commit return. `artifacts_done` follows validation, before CLI teardown. Path-based hash samples time selected BLAKE3 calls in ns, not file reads or every internal hash. Setup spans include construction, serialization and writes. Hashes can be nested within publication; background CAS and compiler times overlap. A latest-publishing-predecessor chain describes observed dependencies, not the counterfactual saving from eliminating any one phase.

## Release protocol and evidence

[Chronological trial CSV](EXP-A04.csv): B = Batteries; C = Cedar; I = Cedar IR comparator. Width 4 or 16. L = Lake, F = fast Turbo, A = default audit, D = static 32, T = adaptive. Suffix 1–3 = timed rounds; p = separate diagnostic, excluded from medians. Wall monotonic, CPU and peak process RSS from wait4, 100 ticks/s. All 48 timed and 16 diagnostic invocations succeeded. One lean.ci xlarge, Ryzen 9 9950X, 16 vCPU, 64 GiB nominal, 2026-12-17. Cgroup high/max/peak bytes 48541876224/53935419392/29774065664; no high, max or OOM events. This tests scheduling below memory pressure, not behavior under throttling.

Rust 1.100.1, Lean 4.36.0, `cargo build --release --locked -p turbo-lean --bin turbo-lean`, SHA-256 `6aa87386279ae2496f2443c35022448cdfeec69dc8e8ed706f0dba20709663c2`. Use [E2 Batteries discovery and policy](EXP-A02.md#batteries-protocol) on `66e469188fe07963e5cf666c7d4433f45b8131c5` (Lean 4.35.0), 189 explicit targets. Cedar `cedar-policy/cedar-spec@b182068fb59ab06789b565e177156b7abceeafce`, cwd `cedar-lean`, Batteries dependency `b4b25a3886a16daacaf6615c2eea7170a6e8f458`, Lean 4.36.0. Fetch manifest deps, prewarm worker only with `turbo-lean prewarm-worker --project-dir "$PWD" --no-daemon --no-telemetry` in disposable homes with common TMPDIR. Before each run clear project and Cedar dependency `.lake/build` and use a fresh store. OS caches uncontrolled.

```sh
export TURBO_LEAN_HOME="$stores/$id" TURBO_LEAN_JOBS=$j LEAN_NUM_THREADS=$j LAKE_ARTIFACT_CACHE=false
taskset -c "0-$((j-1))" lake build "${targets[@]}"
# or, separately, with --audit only for A/D/T:
taskset -c "0-$((j-1))" turbo-lean build --project-dir "$PWD" --cache-dir "$TURBO_LEAN_HOME" --no-daemon --no-telemetry --json [--audit] "${targets[@]}"
```

Audits set `TURBO_LEAN_PROFILE_PHASES=1 TURBO_LEAN_AUDIT_CPU=1`; `TURBO_LEAN_POLICY_CHUNK` unset/32/adaptive for A/D/T respectively. No depth, holdback or explicit batch override. Cedar target `Cedar`, alternate Lake target `Cedar:irArts`.

All runs cold, zero cached/reused. Exact module sets matched within each project. All 24 audited builds covered 189 modules in each phase, both authenticated tables and trusted CSimp observations. MAC fields checked for presence/length, not independently recomputed. Policy `fe48c0d1359d5b090678e7f2454479ec5e1989776702aabd0ffa9fe7d843e5dd`. 188 trusted module publications, excluding `Batteries.Lean.IO.Process`. Fast runs had zero authenticated records, 188/306 local unaudited publications for Batteries/Cedar. Cedar built 324 project and 38 upstream modules.

## Paired results

Seconds, first minus second; negative favors first. Percent uses ratio of median walls. Paired values computed before rounding the CSV, so subtraction can differ by 1 ms. CPU is user + system. Keep all rounds, including B16D2 at 19.655 s (845 kernel ticks vs 594/545 in its other rounds).

| Width and comparison | Median walls | Δ wall rounds 1 / 2 / 3 | Median paired Δ wall | Ratio change | Median paired Δ CPU |
|---|---|---|---:|---:|---:|
| B4 T−A | 33.081 / 35.760 | −3.849 / −1.762 / −4.418 | −3.849 | −7.49% | −7.079 |
| B4 D−A | 33.275 / 35.760 | −3.655 / −1.558 / −4.792 | −3.655 | −6.95% | −7.183 |
| B4 T−D | 33.081 / 33.275 | −0.194 / −0.205 / +0.375 | −0.194 | −0.58% | +0.673 |
| B16 T−A | 15.442 / 16.349 | +0.082 / −0.909 / +0.519 | +0.082 | −5.55% | −3.292 |
| B16 D−A | 16.169 / 16.349 | −0.549 / +3.306 / +0.293 | +0.293 | −1.10% | −6.335 |
| B16 T−D | 15.442 / 16.169 | +0.631 / −4.216 / +0.226 | +0.226 | −4.50% | +2.486 |
| B4 F−L | 27.200 / 26.277 | +0.923 / −0.172 / +0.800 | +0.800 | +3.51% | +1.648 |
| B16 F−L | 12.411 / 10.753 | +1.431 / +2.009 / +0.362 | +1.431 | +15.42% | +2.851 |
| C4 F−L | 113.952 / 141.682 | −33.109 / −27.730 / −15.541 | −27.730 | −19.57% | −97.483 |
| C4 F−IR | 113.952 / 118.510 | +5.215 / −3.525 / −5.479 | −3.525 | −3.85% | +7.171 |
| C16 F−L | 67.354 / 68.779 | −1.960 / −0.594 / −1.701 | −1.701 | −2.07% | −71.329 |
| C16 F−IR | 67.354 / 65.589 | +1.231 / +1.891 / +0.207 | +1.231 | +2.69% | +5.350 |

### H-A7: policy fan-out increased, tail not eliminated

Median aggregate CPU A/D/T was 134.771/125.761/126.434 s at four jobs and 154.916/148.239/150.016 s at sixteen. Median policy import + policy per-trial sums were 14.74/9.58/9.44 and 12.62/7.41/9.85 CPU-s. At sixteen jobs T launched 21 policy chunks versus D's 10 (medians). D saved the most aggregate CPU at both widths.

One diagnostic per arm. Times in seconds from main. Pending = modules without `audit_end` at last exit. Batches and policy chunks include straddlers. Peak/mean counts clip chunk intervals to last exit through last audit return. Union is time with at least one such chunk active.

| Arm | Last exit | Pending | Batches | Chunks | Peak / mean | Union s | Last audit | Artifacts done |
|---|---:|---:|---|---|---|---:|---:|---:|
| B4A | 31.672392 | 18 | 15/3 | 8/7/3 | 2 / 0.610 | 0.261 | 32.368501 | 32.399063 |
| B4D | 29.880868 | 18 | 16/2 | 16/2 | 1 / 0.332 | 0.270 | 30.694773 | 30.714723 |
| B4T | 30.289840 | 20 | 14/6 | 4/4/4/2/4/2 | 4 / 1.416 | 0.329 | 30.937341 | 31.003148 |
| B16A | 12.849105 | 67 | 16/51 | 8/8/13/13/12/13 | 4 / 1.107 | 1.336 | 15.786489 | 16.510527 |
| B16D | 10.839391 | 66 | 16/50 | 16/32/18 | 2 / 0.566 | 1.349 | 14.666335 | 15.286578 |
| B16T | 11.006673 | 70 | 16/54 | 4/4/4/4/14/14/14/12 | 4 / 0.950 | 1.075 | 14.729379 | 15.303696 |

The final static 16-job batch actually had 50 modules and two chunks, not a single worker. Adaptive saw zero outstanding compiles and capacity for five workers before the four-slot ceiling. It shortened policy union by 274 ms vs static, but the final 54-module batch started at 11.877051 s and first entered policy at 14.078517 s. That 2.201466 s includes snapshot/replay and other pre-policy work; it is not isolated kernel time. Last audit returned 3.722706 s after last exit, then another 0.574317 s elapsed to validated artifacts. More policy workers alone cannot remove those intervals. Split pre-policy and acceptance costs before further tuning.

### H-A8: critical path depends on workload; no general parity

The previous ~0.6 s Batteries median gap was not stable. This run's 16-job median gap was 1.658 s, paired median 1.431 s. The separate diagnostic gap was 2.263 s; do not subtract diagnostic components from timed medians. Lake sampled `/proc` every ~3 ms for Lean `-o` processes from before taskset launch, observing every expected module once. Different origins and profiling overhead limit precision.

```text
Fast milestones (µs): config DAG firstSpawn lastExit lastPublish lastCAS schedulerEnd artifactsDone wall
B4   351089  357532  415316  25177044  25178585  25183067  25183193  25184079  25190560
B16  308701  315311  374162  12296783  12302713  12310471  12311530  12312569  12320537
C4  1126833 1185477 1373716 115378522 115379892 111621890 115383465 115385969 115399520
C16 1293684 1353050 1549418  73661849  73663209  61926584  73667293  73669398  73681914

Fast minus Lake (µs): pre-first, compiler span, post-last, total
B4    384482     38434 -110448    312468
B16   345794   1987283  -70401   2262676
C4    930500 -19947029  -90172 -19106701
I4    929140 -10846786 -102130 -10019776
C16  1057009  -2407673 -145256  -1495920
I16  1090417   5301824  -97885   6294356
```

Starting from the last observed exit, trace back through the latest publishing direct dependency. In µs, last exit = first chain spawn + compiler + gap + wait + publish − terminal publish. Gap is predecessor publication end to successor spawn; wait is nonterminal exit to publish start. Setup and hashes are separate work counters, not additional terms.

```text
     nodes edges depth chain firstSpawn compiler gap      wait    publish terminal setup casHash sourceNs artifactNs
B4   189   234   12    2     23620846   273339   1280334  113     3899    1487     664   15      661      72526
B16  189   234   12    11    374162     10090889 73072    1701199 60108   2647     8288  142     61795    12305366
C4   362   1745  68    54    1374597    90816606 22769754 93275   325506  1216     59719 778     200727   50088368
C16  362   1745  68    58    1549440    70803279 431804   410962  467574  1210     73764 1252    229311   43587093
```

B4's terminal chain starts late and omits most resource contention. B16 mean compiler occupancy was 9.046 vs Lake 9.872. `Batteries.Classes.Order` alone waited 1.032391 s between observed exit and publication start. That interval can include worker cleanup, event delivery and scheduler work; it is not evidence of a specific lock. The 11-node chain's 8.288 ms setup and ~12.37 ms sampled source/artifact hashing are too small to explain the observed gap. Instrument result enqueue, dequeue and scheduler service next.

Turbo beat `lake build Cedar` in all six pairs, but Lake also produced `libCedar_Cedar.a` and 301 object completions. Against `Cedar:irArts`, Turbo lost every sixteen-job pair. Even that comparator emitted C for 38 upstream modules Turbo omitted; both emitted C for 324 project modules. On Batteries Lake emitted C for 189 vs Turbo zero where counted (counter introduced during round two). Equal module names do not establish equal artifacts. The two graphs cannot isolate depth from workload, toolchain and output differences.

## Evidence boundary

Executor `d8fdd2e4-ae3e-4117-b98c-90dabd2c2fe3`, transcript sequence 9358. VM verified 212 archive members against originals; `exp-a04-receipt.tar.gz` 1,729,429 bytes, SHA-256 `0e516c5f4f914ba277664454b16afe0be0522e283f1a06f65d476f9b7dcbe901`. Provider returned `harvest_provider_output_missing`. CSV and diagnostics recovered from the transcript; no local archive, raw logs or harness. VM destroyed, zero active verified, closed ledger $0.27 of $1.00.
