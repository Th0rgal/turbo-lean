# EXP-A05 — Completion latency and concurrent snapshot checks

**2026-12-17 · INTERRUPTED.** Neither H-A9 nor H-A10 has a paired release verdict. Keep both switches opt-in. Base `207487f5`, signed E4 port `57dbbd59`, signed prototype `52ea608d7d855272dbe74da42d238ed48033ccc3`.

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
