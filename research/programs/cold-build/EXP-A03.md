# EXP-A03 — Policy indexing and cold-build parity

Program A, Epoch 3. Frozen E2 `01113e59221470d55528137652f5f8eaf24407ee` → experimental `0c40dd32c1ca94520918916108ac9b91ba7e3372`.

## Questions and comparisons

**H-A5.** E2 four-job control had 3.75 CPU-s of policy import and 11.31 CPU-s of policy checks versus 5.56 CPU-s of kernel replay. These are separate interval medians, not an estimate of removable work. Compare E3 default to E2 default for indexing, then E3 policy chunk floors 16 and 32 to E3 default (8) for amortization. Disable queue holdback throughout. Report phase coverage, dispatch and launch counts: a floor is not the observed batch size. Check total CPU and wall at both widths before recommending any default. Any loss of rejection or replay coverage stops promotion.

The worker records scoped entries in module order during the existing extension traversal. It checks owner provenance, theorem shape, replacement pair and policy once per scoped entry, retaining the owner index for the per-target exclusion. Index construction is linear in modules plus entries apart from predicate costs. Applying disallowed candidates to callers can still scale with targets × candidates. Arrays preserve encounter order; hash sets deduplicate imports and tokens without determining output order. Map-only callers skip graph construction and empty extensions. The full graph query still classifies modules and imports via canonical paths. No cross-process sysroot cache. The Rust chunk experiment only changes trusted, automatically sized policy work after replay.

**H-A6.** Compare stock Lake against all four combinations of default vs one Lean thread and byte-weighted vs unit-weight cold critical paths. Turbo already caps configured threads by `ceil(available cores / estimated active workers)`; a width of 16 does not imply 16 threads per compiler. The estimate changes during dispatch. `TURBO_LEAN_COLD_DEPTH=1` substitutes unit weight only when duration history is absent, retaining DAG admission. Examine compiler arguments, actual concurrency and CPU separately from timing. Evaluate parity against same-round Lake at each width; a best-of-four observation alone is exploratory.

## Local checks

`SANDBOXED_ALLOW_RAW_LAKE=1 LEAN_NUM_THREADS=1 lake build` in `lean/` rebuilt `turbo-zygote` on Lean 4.36.0. The first run exposed E2's missing `auditTicks` and `auditSample` inventory entries. E3 pins both private and mangled names; all 156 jobs passed, including the two-way inventory (273 public, 70 private). Six focused Rust tests passed with `TURBO_LEAN_POLICY_CHUNK=32 TURBO_LEAN_COLD_DEPTH=1`: uncovered project CSimp, ancestor rollback, FFI policy, thread budget, critical-path dispatch and axiom/sorry rejection. The ignored `imported_local_csimp_compiler_audit_regressions` also passed against the rebuilt worker.

## Protocol and evidence

One lean.ci xlarge, 16 vCPU, 64 GiB nominal. Follow [E2's commands and target discovery](EXP-A02.md#batteries-protocol) with Rust 1.100.1, locked release builds, Batteries `66e469188fe07963e5cf666c7d4433f45b8131c5` on Lean 4.35.0. Prewarm each revision in a separate TMPDIR. Worker SHA-256 E2 `90b11b900095ad642e7d638249a159f07f99d7c166faae225796d38684b54492`, E3 `dd715c920ed19c43ebed13937e3602cbc99161d5e96045e2869081c247865df1`. Pin to CPUs 0–3 or 0–15; set `TURBO_LEAN_JOBS` and `LEAN_NUM_THREADS` to width except T/DT. Fresh stores and clean module outputs, OS caches retained. Three interleaved rounds per width; exclude three pilots and six traces.

L = Lake; F = E3 fast; T = F with `LEAN_NUM_THREADS=1`; D = F with `TURBO_LEAN_COLD_DEPTH=1`; DT = both. A2/A3 = respective default audits; A16/A32 = A3 with `TURBO_LEAN_POLICY_CHUNK=16`/`32`. Set `TURBO_LEAN_PROFILE_PHASES=1 TURBO_LEAN_AUDIT_CPU=1` on audits; unset `TURBO_LEAN_COALESCE_COLD_AUDITS` and `TURBO_LEAN_AUDIT_BATCH_SIZE` throughout.

All 54 timed builds succeeded with 189 compiled, zero cached and 189 oleans. Each of 24 audits returned `audited: true`, matching all 189 target names in authenticated audit and replay records and covering 189 in every phase. Policy digest `fe48c0d1359d5b090678e7f2454479ec5e1989776702aabd0ffa9fe7d843e5dd`. Fast builds had zero authenticated records. Both modes published 188 module entries (trusted vs local_unaudited); `Batteries.Lean.IO.Process` remained excluded.

### Timed observations

Triples in round order, seconds and wait4 peak process KiB. Median CPU is the median of user + system per trial. Values rounded independently.

```text
jobs arm wall                   user                      sys                   RSS                   medWall medCPU
4    L   26.364/24.042/28.104   91.932/83.194/95.273      10.681/10.197/11.881  666588/662884/667920  26.364 102.612
4    F   28.323/24.646/24.617   96.065/84.575/84.489      11.723/10.596/10.590  664324/665140/660992  24.646  95.171
4    T   26.420/24.693/24.757   91.200/84.670/84.963      10.927/10.646/10.601  665124/667784/660844  24.757  95.565
4    D   25.254/24.799/24.931   85.403/84.513/85.033      10.578/10.693/10.678  667416/672044/661020  24.931  95.712
4    DT  28.247/25.144/24.942   96.018/85.283/85.157      11.753/10.713/10.727  665856/665884/670112  25.144  95.996
4    A2  34.686/32.036/34.870  117.356/108.150/116.352     16.230/15.160/16.425  817356/801408/817532  34.686 132.777
4    A3  37.099/32.635/35.498  122.932/109.338/116.716     17.504/15.608/16.704  805748/802444/798168  35.498 133.420
4    A16 33.996/31.095/31.397  114.659/104.718/105.721     15.316/14.472/14.575  826612/805296/815908  31.397 120.297
4    A32 32.905/30.636/30.617  110.847/102.730/102.760     14.704/13.951/14.072  836632/838768/838880  30.636 116.832
16   L    9.666/9.780/10.561   101.754/101.600/110.095     12.932/12.931/14.194  664208/668776/664172   9.780 114.686
16   F   10.433/10.341/10.388  106.009/105.194/105.289     13.854/13.876/13.995  669264/665816/663156  10.388 119.284
16   T   10.304/10.519/10.573  104.734/106.015/106.673     13.882/14.067/13.738  659452/664952/659560  10.519 120.082
16   D   10.330/10.245/10.327  104.640/105.725/104.986     13.957/13.892/13.871  665572/662284/670820  10.327 118.857
16   DT  10.312/10.347/11.681  105.187/104.630/113.163     13.872/13.872/15.132  664404/661068/662488  10.347 119.059
16   A2  15.543/14.550/16.157  125.774/123.702/126.137     17.754/17.593/17.626  820332/812328/823768  15.543 143.528
16   A3  14.669/16.707/14.256  123.872/123.566/124.626     17.314/17.893/17.098  822024/810912/814000  14.669 141.459
16   A16 15.133/14.420/15.490  121.669/122.440/120.703     16.983/17.083/16.755  813156/807668/822928  15.133 138.652
16   A32 15.249/15.113/14.449  120.114/119.503/121.046     16.612/16.635/16.778  831312/829152/834264  15.113 136.726
```

### H-A5 — PARTIAL; keep larger chunks opt-in

Frontier/kernel/policy-import/policy CPU ticks (100/s), then dispatches/policy launches/kernel samples. Process-local intervals exclude children and do not cover the whole build.

```text
jobs arm round1                       round2                       round3
4    A2  237/591/386/1243/15/30/22    206/548/350/1163/15/29/20    223/590/388/1291/15/30/21
4    A3  260/616/425/1147/15/30/22    235/558/393/1078/17/33/24    234/575/417/1188/17/33/23
4    A16 224/590/282/917/16/21/21     206/548/262/875/16/21/21     216/546/267/899/16/22/22
4    A32 202/593/191/731/14/15/20     197/547/194/707/15/15/20     203/554/185/683/15/15/20
16   A2  157/557/293/984/8/21/14      160/571/247/898/7/18/14      152/560/295/1021/8/21/13
16   A3  180/561/255/831/7/19/15      175/551/302/845/10/23/15      166/562/246/840/7/18/15
16   A16 168/551/212/725/8/15/15      172/566/193/754/7/14/15      183/569/171/627/7/12/14
16   A32 162/530/138/601/8/10/14      165/537/137/573/8/10/14      163/565/140/548/7/10/15
```

Median per-run policy import + policy CPU-s (4/16 jobs): A2 16.29/12.77, A3 15.72/10.86, A16 11.66/9.37, A32 9.01/7.10. A3 vs A2 wall +2.34%/−5.62%; launch counts also moved, so this does not isolate a per-entry speedup. A32 vs A3 reduced launches 33→15 and 19→10, with kernel medians 5.75→5.54 and 5.61→5.37 CPU-s. Aggregate CPU fell 12.43%/3.35%; median wall changed −13.70%/+3.03%. Paired A32 minus A3 walls: −4.194/−1.999/−4.881 s and +0.580/−1.594/+0.193 s. A16 also split (−11.55%/+3.16%). Queue holdback is unnecessary for the CPU benefit and cannot alone explain the sixteen-job regression. Reduced policy parallelism is plausible; measure the final audit tail before changing defaults.

### H-A6 — no consistent parity; reject blanket thread cap

F vs L median wall −6.52%/+6.22%, but F lost two of three rounds at **both** widths. Paired median differences were +0.604/+0.561 s. D vs F +1.16%/−0.58%; neither T nor DT beat F consistently. Small sample and large Lake spread preclude a four-job win claim.

Separate Linux ptrace/wait4 diagnostics, 189 compiler leaders each. Columns: compiler CPU-s, peak/mean active compiler processes, peak live OS threads, maximum threads per process, child `LEAN_NUM_THREADS` value:count. Live threads include sleepers.

```text
4  L 94.0134  4/3.945   77 33 4:189
4  F 94.7775  4/3.906   87 32 1:189
4  T 94.3181  4/3.910   80 35 1:189
16 L 115.0656 16/10.202 192 40 16:189
16 F 117.2199 16/9.749  164 33 1:163 2:7 3:4 4:6 6:4 8:4 16:1
16 D 117.5793 16/10.136 190 33 1:161 2:8 3:5 4:8 6:2 8:4 16:1
```

Lake used `-o -i -c --setup --json`; Turbo used `--json -Dwarn.sorry=true -Ddebug.skipKernelTC=false -R -o -i --setup`. Neither forced `-j`. The proposed 16×16 Turbo budget was absent. The E2 compiler CPU gap of 10.7 s narrowed to 2.15 s here. Different output requests, process occupancy and scheduling remain confounded; retain warning and kernel checks.

### Evidence boundary

Executor `6325c422-a988-4aa9-a5ba-4eb00490806a`, transcript sequence 4122, supplied these tables and verified the 214,625-byte archive against originals on the VM (SHA-256 `ebc0fc0c7f5713f1b8daa76d7084a51804ffcb0828661cf7dcaa73b65ffb5043`). Harvest returned `harvest_provider_output_missing` for both relative `exp-a03-receipt.tar.gz` and work-root `<work-root>/exp-a03-receipt.tar.gz`. The work-root location did not resolve the failure. No local raw archive or harness recovered. Sole VM destroyed, ledger closed at $0.27, zero active machines confirmed.
