# EXP-A08 — Grouped CAS and path handoff

**PARTIAL. Keep async CAS and joined audit opt-in.** G won 10/12 fast pairs, reversing Cedar 4j's A07 regression. Cedar 16j lost twice with higher CPU. Both wide audit medians worsened with GA and GH. No cross-width default or consistent join benefit.

## Protocol and custody

Clean `5417bd5e9d433e756bfc3af7730161b5da2618cc` over `5ba7a076`, locked release SHA-256 `7356aab7ee10733ac4d99b774ed7b628ef68ce84ae8aa45e2b655e4a4ad5c207`. One 16-vCPU 32 GB Boat VM, destroyed, $0.50 closed. Final receipt 3,676,183 bytes SHA-256 `14dacee6f7ea823fd037bdcc90f1735afe2dc5b46ce4af242464dd28fb2c6628`. [CSV in execution order](EXP-A08.csv), [all paired wall and CPU deltas and trace aggregates](EXP-A08.json). Three rotated interleaved rounds: 54 required, six separate fast diagnostics, then 18 optional 4j audits. No exclusions. Monotonic seconds, wait4 user + system CPU seconds and peak RSS KiB. Only workers prewarmed; uncontrolled page cache. Fresh store, project and upstream build/config outputs each trial. Same corpus pins, policy, Lake targets, affinity and environment as [A07](EXP-A07.md); no depth treatment. L Lake, F synchronous fast, G `TURBO_LEAN_ASYNC_CAS=1`, A synchronous `--audit`, GA grouped audit, GH grouped audit plus `TURBO_LEAN_JOIN_AUDIT=1` (width gate ≥8, so GH at 4j is a repeat condition). No standalone H; no factorial inference.

## Medians (wall / CPU seconds)

|Cell|L|F|G|A|GA|GH|
|---|---:|---:|---:|---:|---:|---:|
|B16|10.884 / 127.76|13.866 / 145.05|11.185 / 124.23|16.423 / 151.53|18.559 / 182.85|18.325 / 179.60|
|C16|72.990 / 561.11|70.821 / 530.09|80.402 / 626.79|88.019 / 710.61|95.755 / 742.39|89.140 / 710.60|
|B4|28.155 / 108.69|31.509 / 118.46|27.724 / 106.19|46.011 / 175.09|41.241 / 157.28|40.066 / 151.10|
|C4|148.492 / 544.71|137.487 / 534.94|121.809 / 473.88|188.891 / 728.81|182.864 / 697.90|183.862 / 710.35|

Paired wall differences in round order, seconds (negative faster); percentages in JSON are ratios of medians minus one, not median paired changes.

|Cell|G−F|GA−A|GH−A|GH−GA|
|---|---|---|---|---|
|B16|−11.081, −1.152, −1.626|+4.968, +0.422, +0.337|+1.903, +0.893, +1.809|−3.065, +0.470, +1.472|
|C16|+21.661, −14.019, +15.180|+31.301, +16.979, −5.019|+1.121, +20.289, −24.362|−30.180, +3.310, −19.343|
|B4|−0.121, −9.602, −1.182|+0.361, +0.982, −7.636|+0.740, +4.055, −8.811|+0.380, +3.073, −1.175|
|C4|−13.409, −6.777, −19.019|+5.405, −6.027, −4.148|+17.492, −4.909, −17.461|+12.088, +1.117, −13.313|

## Diagnostics and limits

53,774 `[build-us]` markers. Times below in seconds except handoff median/p95 in µs (sorted index floor(0.95 n)). Start→committed sums per action double-count overlapping group members; group interval is cas_group→stage_tx_end once per transaction, not exact lock hold. File and directory counts are staged FDs and deduplicated directories, not physical flushes.

|Trace|Prepare→enqueue sum|Median / p95|<200 µs|Start→committed|Transactions / singles|Files / dirs|Group|Tx|Coverage|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|B16F|.076|153.5 / 1682|117/188|6.579|188 / 188|—|—|2.552|.299|
|B16G|.135|398.5 / 2831|18/188|16.325|112 / 78|1316 / 1479|7.479|3.578|.298|
|C16F|.140|201.5 / 1270|151/306|13.282|306 / 306|—|—|4.772|1.065|
|C16G|.241|405 / 2266|17/306|5.209|288 / 275|1862 / 2407|4.808|1.499|.968|
|B4G|.108|271.5 / 2299|51/188|1.511|184 / 180|1316 / 1660|1.457|.415|.274|
|C4G|.395|400.5 / 6280|33/306|3.732|303 / 300|1862 / 2437|3.698|.881|1.144|

Handoff missed 200 µs. A07 C16's 38.527 s fell to .241 s on a different VM; F also changed substantially. C16G had little batching: 95.5% singleton groups, at most five actions, largest 13,037,291 bytes, far below 48 MiB. File-wave marker to transaction request took 2.748 s, directory wave to installed .890 s (includes validation). Six fresh sync threads per typical singleton can compete with compiler work; test persistent bounded lanes. C4 had even more singletons and improved, so batch size alone cannot explain the reversal.

**M2:** JSON dispatch and cas_prepare arrays give count, total duration, transaction overlap and group overlap for consecutive gaps >100 ms, in µs (group inapplicable for F). C16G dispatch gaps 81.111 s intersected groups for 4.087 s and transactions for 1.227 s; prepare gaps 68.934 s intersected them for 3.169 and .884 s. C16F dispatch gaps 82.304 s included 4.534 s of staging transactions. B16G dispatch gaps 9.422 s overlapped groups for 4.959 s. Gaps include compiler execution, not just scheduler idle time. Fast local publication does not take the trusted ingest guard. No audit timelines or direct lock wait markers were captured; audit contention cannot be inferred from these fast traces.

C16 primary CPU deltas +158.23, −112.85, +130.26 s are predominantly user time (+140.69, −101.59, +118.88 s); a simple blocked writer does not account for that. The diagnostic actually reverses wall order (F 87.436 vs G 85.566 s) and F primary spans 65.222–89.687 s. No unique causal attribution to SQLite, CPU starvation or storage is supported. Instrument waits and reduce repeated thread creation before retesting.

**Gates:** All 78 exited zero; all 66 Turbo runs matched Lake compiler path sets, zero cached/reused. B: 189 compiled, audited runs 189 replay / 189 audit / 188 trusted. C: 362 compiled (38 upstream), 362 replay / 324 audit / 306 trusted. Fast: zero auth rows, same publication counts local. Checked module names and 64-hex MAC format, not MAC recomputation. All six traces matched publication keys through completion, zero skips and outstanding at drain. No memory events in sampled job cgroup.

Before default: M1 classify in-read stamp/lock and missing/symlink open races without hiding I/O failures; M2 remove synchronous acceptance-path writes and measure remaining waits; L1 bound staging FDs to 128; L2 join all lanes before reporting errors. Accepted queued jobs may finish after another build failure; duplicate group action keys fail closed.
