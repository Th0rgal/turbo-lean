# EXP-A05 — Completion latency and concurrent snapshot checks

**2026-12-17 · EXP-A05b PARTIAL.** Keep all three switches opt-in. The combined audit changes won all three Batteries 16-job pairs but increased the 4-job median. Cedar fast improved at 16 jobs; Cedar audit was blocked in both arms. The interrupted first attempt is preserved below.

## Replacement campaign — `691c0c38cb206d8c3bedb5b10f593246eba31d09`

[Chronological observations](EXP-A05b.csv) · [Diagnostic arrays](EXP-A05b.json). 66 successful timed builds, 12 separate successful traces and two failed audit attempts. Single locked release binary SHA-256 `3a2143a32037c9643b913792b5d75dd1736d7931ad566e17d0ed6e932a1290c9`, Rust 1.97.1, Lean 4.36.0. Continued from `3a22d495` on the `207487f5` base. Controls use the same instrumented executable with experimental switches unset, not an independent build of main or #889.

Responsive mode now drains completed compiles before batch validation, between module finalizations, before each snapshot record and after recording. It uses the same epoch and publication handler; other events remain FIFO with their outstanding counts intact. No new work launches inside this drain. Individual validation, finalize, record and CAS operations remain synchronous. Validation checks required recipes, external libraries and custom inputs; it is not a walk of every module output. No gate was removed. Nineteen focused tests passed with all three switches enabled. A local development trace showed Bench.H publication between C and D finalizations; a separate 139 ms queue wait remained.

### Protocol and coverage

Boat xlarge, 16 AMD EPYC vCPUs, nominal 32 GiB. [E4 project pins and discovery](EXP-A04.md): B = Batteries `66e46918`, Lean 4.35.0, 189 explicit targets; C = Cedar `b182068f`, Lean 4.36.0, upstream Batteries `b4b25a38`. IDs encode corpus, jobs, arm and round 1–3 or `p` for diagnostics. Interleaved order as recorded. Fresh stores and clean root/upstream build trees per arm, worker-only prewarm, shared TMPDIR, uncontrolled page cache. Affinity CPUs 0 through jobs−1, `LEAN_NUM_THREADS=TURBO_LEAN_JOBS` (both set to width), `LAKE_ARTIFACT_CACHE=false`. `lake build` or `turbo-lean build --project-dir "$PWD" --cache-dir "$TURBO_LEAN_HOME" --no-daemon --no-telemetry --json` with targets. All Turbo arms set `TURBO_LEAN_EMIT_C=1`; all audits used `--audit`, `TURBO_LEAN_PROFILE_PHASES=1` and `TURBO_LEAN_AUDIT_CPU=1`. Only diagnostics enabled the timeline and audit RSS sampler. CSV: monotonic wall and wait4 user/system seconds, max RSS KiB, compiled/cache/reused, distinct replay/audit and trusted/local module counts, then root and upstream (`u`) output counts. Blanks unavailable or inapplicable.

| Arm | Settings (experimental variables prefixed `TURBO_LEAN_`, enabled with `1`) |
|---|---|
| L / I | Lake explicit targets or `Cedar` / `Cedar:irArts` |
| F / S / R | Fast control / `RESPONSIVE` / `RESPONSIVE` + `CSIMP_PREFILTER` |
| A / T / J | Audit control / R flags with audit / T plus `JOIN_AUDIT` |

Checked all 80 rows against archived metadata and all 12 chain identities. Successful builds matched `.olean` sets and C counts: B 189/189, C 324/324 root plus 38/38 upstream. Only Cedar L additionally emitted 301 `.o.export` objects and one archive. Turbo compiled every module with zero hits/reuse. Every successful B audit had the 189 expected names in both authenticated tables (MAC lengths 64, not independently recomputed), policy `fe48c0d1359d5b090678e7f2454479ec5e1989776702aabd0ffa9fe7d843e5dd`, 188 trusted module publications. Fast arms had zero authenticated records and zero trusted publications; local counts B 188 except B16F1 **165**, C 306. Retain the anomalous control but treat its publication work as unmatched. Store cleanup overlapped C4I2. No observations silently dropped.

C16A1 and C16J1 both failed the kernel gate on `Cedar.Validation.CedarType` through a non-core container in `Cedar.Validation.Types`. Partial replay/audit counts 97/59 and 104/66 are not successful coverage. No repeat or 4-job audit after this deterministic rejection. No Cedar audit performance verdict.

### Primary measurements

Median wall seconds. Percentages below are ratios of medians; differences subtract the same-round control in seconds. Three rounds describe this host, not a significance test.

| Workload | L | I | F | S | R | A | T | J |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| B4 | 32.483 | — | 30.757 | 33.394 | 30.316 | 39.488 | 41.554 | 41.230 |
| B16 | 12.936 | — | 16.062 | 14.154 | 17.431 | 19.924 | 21.707 | 18.089 |
| C4 | 166.259 | 163.193 | 146.622 | — | 145.026 | — | — | — |
| C16 | 88.353 | 85.516 | 89.074 | — | 85.888 | — | — | — |

| Contrast | Round 1 | Round 2 | Round 3 | Δ median ratio |
|---|---:|---:|---:|---:|
| B4 S−F | −0.419 | −6.175 | +3.134 | +8.57% |
| B16 S−F | −5.854 | +2.498 | +0.018 | −11.88% |
| B4 R−S | +0.472 | −3.488 | +0.761 | −9.22% |
| B16 R−S | +3.277 | +1.479 | −0.353 | +23.15% |
| B4 R−F | +0.053 | −9.663 | +3.895 | −1.43% |
| B16 R−F | −2.577 | +3.977 | −0.335 | +8.52% |
| B4 J−A | −1.059 | +3.932 | −7.458 | +4.41% |
| B16 J−A | −2.644 | −2.252 | −1.099 | −9.21% |
| B4 J−T | −0.303 | +1.866 | −3.967 | −0.78% |
| B16 J−T | +0.040 | −4.035 | −0.411 | −16.67% |
| C4 R−F | +8.915 | −8.438 | +5.472 | −1.09% |
| C16 R−F | −1.959 | −3.186 | −6.372 | −3.58% |
| C4 R−I | −2.517 | −18.167 | −11.362 | −11.13% |
| C16 R−I | +0.993 | +0.372 | −3.264 | +0.44% |

**H-A9:** S alone lost two B16 pairs; adding the filter lost two pairs at each width. B16 R lost all three against Lake. C16 R won all three against F but lost two against I. C4 F and R beat I in every pair. No general fast-path win. **H-A10:** B16 median CPU (user + system) A/T/J 189.300/176.504/179.022 s; B4 150.667/158.841/157.082 s. B16 J−A paired median −2.252 s, but the join-only J−T paired median was −0.411 s with one loss. B4 J−A paired median −1.059 s despite the higher J wall median. The package looks promising at 16 jobs; these comparisons do not establish an independent default for any switch.

### Separate diagnostics: where time moved

* B16 F→R, 11-node chain: predecessor enqueue→dequeue 776→141 ms, but publish-end→successor-spawn gaps 112→2,670 ms. Of 767 ms of F chain queues above 10 ms, 618 ms intersected CAS commits, 52 ms finalization and 9 ms evaluation. A→J queue 2,010→45 ms and gap 143→2,329 ms. Next trace ready/dispatch/worker pickup separately and break down synchronous CAS commits. Faster publication alone does not ensure earlier successor execution.
* All resolver payloads were 0 whole ms. C16 F reached `config` at 1.359 s; 1.130 s was between `inputs_end` and `coverage_end` versus 1.135 s for R. First spawn 1.706/1.678 s. Investigate coverage planning before optimizing config parsing.
* B16 A→J: 50→40 modules in batches straddling or following last exit. Final batch 34→24; snapshot 101→88 ms, active replay 1.253→1.634 s, policy 0.687→0.835 s, simultaneous 0→0.812 s. Last exit→audit return 3.873→2.049 s, then 669→642 ms to artifacts. Different batches and other settings preclude attributing the entire change to overlap. Five J plans each reserved two replay slots and one policy slot; only the last reached two replay workers. B4 J trace had no joins; timed activation unknown. B16 J max individual policy/replay RSS 948212/909784 KiB: no large policy discount. Sampling by command line and resident pages, nominal 10 ms plus scan; shared pages count repeatedly, J sampler stopped late.
* B16 A/J whole-build batch validation summed to 206/329 **µs**, versus 1.874/1.950 s inclusive finalization and 359/359 ms recording. End validation to artifacts took 23/19 µs. No case here for skipping validation.

Diagnostic JSON in µs unless noted. `m`: preflight start/config-end/end, output config start/end, inputs end, coverage end, config timestamp, resolver ms, DAG, first spawn, last observed exit, last publication/CAS ends, scheduler end, end validation start, artifacts done. `c`: chain length, first spawn, compiler sum, gap sum, exit→enqueue→dequeue→service→publish-start intervals (excluding terminal), publication sum, terminal publication. Follow latest-publishing direct predecessors from last exit. `q`: all then predecessor queues over 10 ms, count/total/evaluation/finalization/record/CAS/publication/validation/dispatch/other; waits overlap across modules. `b`: final batch size, audit start, snapshot and union bounds, partitions, join slots, slice/chunk sizes, replay/policy peaks, active replay/policy/overlap, audit end. `t`: tail batch sizes, peaks, active times and overlap, final validation bounds, finalize end and record bounds. `tail`: clipped snapshot/union durations, partitions, slices, chunks, last finalize start. `accept`: validation/record/inclusive finalize sums. `j`: slots, peaks and active times/overlap per join. `r`: samples, peak summed policy/replay and individual policy/replay KiB.

### Recovery and cost

Mission `823ef6c6-d218-4a29-95d8-13b4cd76378a`, final transcript 14616. Harvested `exp-a05-receipt.tar.gz` (125 members, 2,323,446 bytes); local SHA-256 `e40d84c2ced891aeab8260ba36ba5e496994c132f980aae68878acff29f27568` matches executor. Cgroup high/max/peak 24225521664/26917249024/21253677056 bytes, zero high/max/OOM events. Destroyed after harvest, action `cee58e58-2a9a-4fb3-8751-3602a226b324`, zero active. Requested 120 minutes, mission ran about 90 minutes; closing ledger shows a 165-minute reservation ($0.55 of $0.60, versus estimated $0.40). Cause of extra reservation unverified.

## Original EXP-A05 — interrupted

Base `207487f5`, signed E4 port `57dbbd59`, signed prototype `52ea608d7d855272dbe74da42d238ed48033ccc3`.

## Surviving evidence

The provider reaped the sole lean.ci xlarge at 19:44:43 UTC (notification time; expiry scheduled for 21:29:06). Mission `ee341571-e127-4671-b811-631cb914cbf8`, events 866 and 870–871: the results command completed but the persisted event has no stdout, then `managed_worker_lost`. No final transcript, shared files or recoverable archive (`managed_machine_not_running`). The ledger shows destroyed, cleanup completed, $0.27 closed, zero active. No replacement within the one-machine limit. There are **zero recoverable release pairs**; this does not establish how many builds ran.

The [CSV](EXP-A05.csv) is a separate **local debug diagnostic** on a shared host. Lean 4.36.0, fresh project and empty store, `lakefile.toml` package `profile`, library `Bench`. `Bench.lean` imports `Bench.A` through `Bench.L` in order and proves `theorem doneBench : True := trivial`; each leaf proves `theorem benchA : True := trivial` with its corresponding letter. From the project root:

```sh
LEAN_NUM_THREADS=1 TURBO_LEAN_JOBS=2 TURBO_LEAN_RESPONSIVE=1 \
TURBO_LEAN_JOIN_AUDIT=1 TURBO_LEAN_BUILD_TIMELINE=1 \
turbo-lean build --project-dir "$PWD" --cache-dir "$fresh_store" --no-daemon --no-telemetry --json --audit Bench
```

CLI: `audited=true`, 13 compiled, zero cached/reused. All five timestamps are ordered for each module, in microseconds since CLI start. Exit is observed by polling; enqueue is immediately before send, dequeue after receive, service at handler entry. Logging and thread scheduling affect these intervals.

## H-A9 — Where the scheduler waits

Responsive mode checks the FIFO channel every eight evaluations and can yield after preparing enough work for idle slots. It does not interrupt an active handler. Three enqueue-to-dequeue waits exceeded 10 ms: H 36.424 ms, G 76.232 ms, root 80.873 ms. The root's observed exit to publication was 81.035 ms. Of its queue interval, 75.098 ms overlapped finalization (validation ended at 2,092,861 µs; enqueue 2,103,998; finalize end 2,179,096), then 5.694 ms overlapped snapshot recording (2,179,104–2,184,798). Dequeue was at 2,184,871. This shows a limit of frontier preemption on this fixture; it does not explain the prior unaudited Batteries trace. Next instrument individual finalize operations before changing transaction boundaries.

The E4 Cedar `config` timestamp was cumulative, not the resolver duration. Here the milestone was 48,649 µs with a resolver payload of 0 whole ms. New markers separate CSimp preflight, dependency scraping, output config, workspace inputs and coverage. Both arms share a fast return when the cleaned stream lacks the literal required by the CSimp attribute matcher. Measuring that change alone requires a separate baseline.

## H-A10 — Evidence required for acceptance

Eligible automatic trusted batches use a pinned snapshot and split spare slots between union replay and policy readers, bounded by worker budget, CPU availability and estimated cgroup headroom. The replay limit affects concurrency, not partition construction. Both sides must succeed and the binding must still hold before policy observations are used. The existing ancestry, live validation and publication checks still apply. Explicit batches and untrusted mode bypass the join.

Fifteen focused Rust tests passed, including concurrent synthetic readers, errors and panics on either side, combined limits, cgroup accounting, CSimp, rollback, authority and fast-local isolation. The real diagnostic batches were 1/3/2/4/2/1, below the eight-module join threshold. No real joined-worker speedup or RSS inference is possible. The six validation spans were 19/22/16/18/20/16 µs and the end-validation marker to artifacts done was 50 µs. No live checks were removed.

## Outstanding release protocol

Use the [E4 pins and target policy](EXP-A04.md), three interleaved cold rounds at each of 4 and 16 jobs on Batteries and Cedar. Clear root and upstream builds, use fresh stores and prewarm only workers. Compare fast default vs responsive only, audited default vs join only, all with `TURBO_LEAN_EMIT_C=1`. Count actual project/upstream oleans, C, objects and libraries against Lake, separating `Cedar` from `Cedar:irArts`. Verify authenticated replay/audit and trusted/local publication counts before reporting paired wall deltas, ratios of medians, CPU and peak RSS. Trace separately, reporting actual join activation, worker RSS and overlap. Persist each round outside the VM through a verified durable channel before starting the next; command completion metadata alone is insufficient.
