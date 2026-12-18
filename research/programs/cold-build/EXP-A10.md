# EXP-A10 — Inline file waves and load-sensitive sync lanes

**Stopped during baseline validation on `e231d511`.** Both experimental switches remain off by default. No paired speed result or diagnostic traces were obtained.

## Clean VM receipt

The archived run has SHA-256 `c806500c41e8b3996901f9ca26830236b53c433d7721df6a830e349e7f432ff0` (177,297 bytes). The Boat xlarge was destroyed at a ledger cost of $0.59. All four commands in `raw.csv` exited zero. The harness rejected the fourth result, synchronous fast `B16p16F1`, because it expected 188 local publications. The executor summary counts only three accepted commands.

For Batteries `66e469188fe07963e5cf666c7d4433f45b8131c5`, the 189 unique compiler output paths for .olean files match Lake. Reuse was zero. The 186 unique completed local unaudited publications equal the Lake set minus exactly these three modules.

| Module | Reason |
|---|---|
| `Batteries.Lean.IO.Process` | Direct host-state exclusion under both policies |
| `Batteries.Tactic.Lint.Frontend` | Newly detected host helpers under #894, including `lintCore` and `formatLinterResults` |
| `Batteries.Tactic.Lint` | Public import of the excluded frontend at line 7 |

A local Rust probe evaluated the `5b39eb4b` and `bf0cde02` versions of `source_may_read_host_state` side by side in the latter crate on all 189 pinned source files. Only the frontend changed from false to true. The splitter is unchanged between `bf0cde02` and `e231d511`. The importer follows the dependency rule in `compute_cache_exclusions`. This accounts for the difference before either experimental arm ran.

For a repeat, independently enumerate expected exclusions per corpus, pin and trust mode. Compare exact paths, unique completed rows and authority classes for every arm. Reject any unexplained difference. Preserve existing replay, audit, integrity and drain checks.

## Repeat harness

Run `python3 benchmarks/cold-build/prepare_a10.py exp-a10-receipt.tar.gz run.py` from the repository root with the archived receipt above. This writes a new runner without executing it. The generator verifies the original runner digest and refuses to overwrite an existing file. Use only with the original pins and targets.

The expected publication sets come from all 56 Turbo records in the independent A09 archive below. Cedar retains all 306 eligible paths. Batteries removes exactly the two newly excluded lint paths from the previous 188. Each corpus has the same eligible set in fast and audit modes. The runner checks SHA-256 over sorted, newline-separated full relative paths without a trailing newline. It also checks unique keys, unique paths, completed status and the required authority class for each arm. The existing Lake path, replay, audit, trace and store checks remain in place.

Offline validation accepted those 56 adjusted historical sets and both A10 fast baselines. Both baselines rejected each of five mutations (wrong authority, pending status, duplicate key, duplicate path and a same-count path substitution). No A10 audit run took place. This repair leaves the original stopped receipt intact.

## Prior evidence

The following analysis uses [A09](EXP-A09.md), archive SHA-256 `c866fcb8071fb621a62251b92a18789f05cdcbe99c2fd2c5c3b28790dd722e83`. No A10 timing claim. Largest directly timed synchronous scheduler component in the C16 fast trace: **22.416 s staging module blobs**, including 13.174 s in blob preparation and 8.603 s between stripe acquisition and installation. This is a target, not a causal allocation of the 31.183 s round-three Lake gap.

## Paired primary deltas

Seconds, test minus control in [CSV](../../../benchmarks/cold-build/EXP-A09.csv) round order (negative favors test). Wall, user and system are independent columns, not additive. Lake used `lake build` under the same affinity and `LEAN_NUM_THREADS` cap, not a literal `-j` option.

| Cell | Difference | Wall 1 / 2 / 3 | User 1 / 2 / 3 | System 1 / 2 / 3 |
|---|---|---|---|---|
| B4 | G−F | −2.346 / −11.777 / +5.750 | −9.624 / −38.280 / +19.927 | −1.076 / −4.799 / +2.282 |
| B4 | GA−A | −15.003 / +21.349 / +1.848 | −49.878 / +91.918 / +9.152 | −5.212 / +12.444 / +2.313 |
| C4 | G−F | −29.005 / −102.210 / −37.340 | −103.881 / −366.262 / −131.246 | −7.572 / −32.450 / −11.116 |
| C4 | GA−A | −2.403 / −72.844 / −77.873 | +12.242 / −242.031 / −277.913 | −1.735 / −25.467 / −26.893 |
| B16 | G−F | −0.052 / +2.807 / −2.732 | +3.539 / +26.830 / +2.109 | +0.689 / +4.907 / −0.803 |
| B16 | GA−A | −5.055 / −0.082 / −0.511 | −26.629 / +9.933 / +5.811 | −4.307 / −0.090 / +0.053 |
| C16 | G−F | −45.610 / +36.938 / −27.463 | −276.643 / +279.789 / −174.141 | −32.506 / +34.337 / −20.730 |
| C16 | GA−A | −9.189 / −19.822 / +25.600 | −30.179 / −123.108 / +185.521 | −2.556 / −19.057 / +28.102 |
| B16 | F−L | −0.161 / −2.217 / −5.419 | −5.432 / −31.953 / −95.342 | +0.268 / −3.940 / −11.993 |
| C16 | F−L | +60.598 / +9.905 / +31.183 | +390.819 / +45.705 / +206.444 | +40.327 / +3.348 / +22.488 |
| B16 | A−F | +8.880 / +14.552 / +2.023 | +39.489 / +89.221 / +4.004 | +6.667 / +16.226 / +1.456 |
| C16 | A−F | −41.739 / +51.440 / −37.912 | −220.963 / +390.587 / −208.578 | −16.378 / +71.646 / −7.669 |

**The strongest reproducible splits are C4 fast (both CPU components fall every round) and B16 fast (user CPU rises every round).** B4 audited is nearly flat by medians and loses two pairs. Both C16 async comparisons lose by median CPU but win two CPU pairs. Large user changes dwarf system changes. Waiting for I/O alone cannot account for this. CPU seconds divided by wall time are nearly constant on C4 fast (3.88–3.92), so finishing earlier at similar occupancy also means using less total CPU. This does not isolate a reduction in compiler work.

## Pressure and compiler attribution

`taskset` allowed only CPUs 0–3 at 4j and 0–15 at 16j. **Neither** has spare CPU at full width. Median cgroup CPU PSI `some` percentage (delta of cumulative µs / wall µs), and median wait4 CPU / wall in equivalent cores, from each run's before/after record:

| Cell | L | F | G | A | GA |
|---|---:|---:|---:|---:|---:|
| B4 | 53.5 / 3.89 | 52.2 / 3.85 | 51.8 / 3.84 | 57.4 / 3.78 | 59.6 / 3.86 |
| C4 | 53.8 / 3.71 | 59.6 / 3.89 | 60.3 / 3.89 | 64.3 / 3.83 | 67.0 / 3.87 |
| B16 | 27.2 / 11.75 | 19.5 / 10.99 | 27.7 / 11.35 | 20.4 / 9.32 | 25.9 / 9.89 |
| C16 | 9.9 / 7.53 | 9.6 / 7.39 | 10.5 / 7.57 | 10.7 / 7.99 | 10.6 / 8.05 |

B16 fast PSI rises in every async pair; C16 fast pressure barely moves. These are scope-wide counters, not a count of runnable Lean threads. `dispatch` reports capped queue demand (in flight + next + ready), not actual occupancy. B16 F/G dispatched at demand 16 on 163/189 and 163/189 modules; C16 only 59/362 and 63/362. Four persistent sync lanes **started**, but the writer waits on replies and lanes block on files or channels. Even F has a hashing worker. A constant 21 runnable threads is not established.

Lake stdout `Built` duration sums (189 or 362 lines each; approximate rounded concurrent task-seconds): B4 128.25/146.10/215.50, C4 676.83/894.13/843.93, B16 168.02/205.50/322.74, C16 446.29/585.65/721.09. These are neither child CPU nor wall time. A09 lacks Turbo compile-end events, per-child wait4, Lake child argv and 4j timelines. Dispatch→CAS includes scheduler delay and sometimes audit, and excludes 1 B / 56 C modules. It cannot supply the missing child sum. Turbo source uses weak then strong args, `--json`, `-Dwarn.sorry=true`, `-Ddebug.skipKernelTC=false`, source/root, staged `-o/-i`, `--setup`, `-c`, and a capped per-worker thread share. No measured attribution to argument differences. Large Lake drift and N=3 preclude assigning a unique cause to user CPU changes.

## Separate 16-job traces, seconds

First dispatch from build clock, preflight, coverage DAG including prescan, sum of consecutive dispatch gaps >100 ms, staging transaction time, union of replay slice and policy windows, overlap of that union with gaps. Gaps include useful Lean execution. Windows overlap; do not subtract them from primary pairs.

| Trace | First | Preflight | Coverage | Gaps | Tx | Audit union | Audit ∩ gaps |
|---|---:|---:|---:|---:|---:|---:|---:|
| B16F | .453 | .042 | .332 | 12.193 | 2.918 | 0 | 0 |
| B16G | .494 | .036 | .378 | 13.067 | 1.492 | 0 | 0 |
| B16A | .653 | .054 | .449 | 30.699 | 6.732 | 29.758 | 23.606 |
| B16GA | .548 | .045 | .399 | 18.860 | .880 | 26.383 | 16.489 |
| C16F | 2.013 | .089 | 1.354 | 156.122 | 8.929 | 0 | 0 |
| C16G | 2.026 | .085 | 1.361 | 118.024 | 2.088 | 0 | 0 |
| C16A | 1.852 | .077 | 1.324 | 143.787 | 6.269 | 119.119 | 113.455 |
| C16GA | 2.322 | .100 | 1.599 | 194.618 | 2.779 | 159.974 | 154.981 |

Synchronous `cas_start`→`cas_committed` by module key; `stage` is ingest-ready→staged, `action` staged→committed. Blob preparation includes reuse probes, digest validation, writes, sealing and file barriers. Install includes links and directory barriers. SQL tail is installed→transaction end, not just SQLite. Blob/install/SQL columns include CSimp stages on audited traces; they are not a partition of module-only stage. Acquisition waits are separately [tabulated in A09](EXP-A09.md).

| Trace | Module CAS | CAS ∩ gaps | Stage | Action | Blob prep | Install | SQL tail |
|---|---:|---:|---:|---:|---:|---:|---:|
| B16F | 7.278 | 5.796 | 6.991 | .214 | 3.973 | 2.753 | .115 |
| C16F | 23.241 | 22.944 | 22.416 | .646 | 13.174 | 8.603 | .260 |
| B16A | 17.540 | 15.506 | 14.863 | 2.591 | 8.087 | 6.447 | .228 |
| C16A | 14.908 | 14.776 | 12.362 | 2.430 | 8.438 | 5.943 | .275 |

Primary A configuration/DAG ms: B16 0/9, 0/9, 0/8; C16 42/81, 51/116, 44/95. Separate A traces 0/12 and 38/93. Fast configuration not separately profiled. A09 hashing worker pickup→scheduler commit includes queueing and publication; no isolated hash timer. B16 traced A−F +24.189 s, C16 −4.530 s. No matched Lake timeline exists.

Zygote `[audit-cpu]` sums in CPU seconds (Linux USER_HZ 100; self utime+stime differences, quantized, excluding startup and unsampled work). Order: frontier import / kernel replay / policy import / policy checks. These are components of A, not additive A−F deltas.

| Cell | Round 1 | Round 2 | Round 3 | A trace | GA trace |
|---|---|---|---|---|---|
| B16 | 3.02/8.40/5.01/13.59 | 3.43/9.93/7.56/16.80 | 3.15/8.42/6.28/14.96 | 4.01/9.97/9.00/19.39 | 4.11/10.42/6.95/15.53 |
| C16 | 5.42/39.85/10.91/42.06 | 9.92/56.20/19.81/60.92 | 9.36/46.98/16.01/50.41 | 9.48/51.17/17.61/56.26 | 14.09/64.08/27.25/74.39 |

## Prototype and falsification plan

1. `TURBO_LEAN_INLINE_CAS_WAVE=1` (W): fast local only, async off. Keep normal hash handoff, run the existing grouped installer on the scheduler with one action. Overlap file barriers and deduplicate directory barriers inside that module, combining action and blob SQL. No coalescing deadline or writer connection. Above 128 file items fall back to F. Compare W−F staging, total CPU and wall; a faster stage without end-to-end benefit fails the performance gate.
2. `TURBO_LEAN_CAS_SYNC_BUDGET=1` (S): independently cap W or async sync lanes at min(4, files, available parallelism minus sampled outstanding compiles). Below two lanes sync on the caller; never wait for compiler permits, never move ownership or defer drain. Sleeping lanes can be reused. This is not a hard thread cap: compiler thread share, audit, changing load and other processes matter. Async takes precedence over W. Compare G+S vs G, GA+S vs GA, W+S vs W, including pressure and CPU. Reject if serial waves increase wall without reliable CPU relief. Both switches default off.
3. Collect `lean_run_start/end` by module (command wrapper wall including spawn, waits and collection), `lean_thread_share`, `cas_hash_begin/end` (raw missing digests only), `cas_inline_wave` and `sync_budget` (cores, outstanding, files, helper count). Compare matched Lake task durations; collect per-child CPU separately if available. Keep primaries untraced; interleave controls and separate width from affinity by testing four jobs on both four and sixteen allowed CPUs. Require exact publication, trust, output and durability checks before interpreting speed. No default change without consistent paired wall and CPU results across corpora and widths.
