# EXP-A09 — Grouped authority and persistent sync lanes · PARTIAL

Tested `5b39eb4b2486e3ee281eb905aea83c734bf35ba0` (tree `87c52b62b866863b5fb0ec4904a16fdede10f3dd`), release SHA-256 `3852a18fe8be7d028cdb0c9672882a3a8912c076bf03c4403203d2e5f10eba35`. Receipt SHA-256 `c866fcb8071fb621a62251b92a18789f05cdcbe99c2fd2c5c3b28790dd722e83`. [Raw runs](../../../benchmarks/cold-build/EXP-A09.csv) · [paired differences and traces](../../../benchmarks/cold-build/EXP-A09.json).

One fresh 16-vCPU, 32 GB Linux VM. Three interleaved rounds per cell, then medians by arm; the eight separate 16-job traces ran between rounds two and three. Same [A08](EXP-A08.md) corpus pins, targets, policy and C output parity contract. Batteries (B, Lean 4.35.0) 189 modules; Cedar (C, Lean 4.36.0) 324 root + 38 upstream. CPU affinity and job budget 4 or 16. Fresh store, project and dependency outputs removed, worker prewarmed, OS page cache uncontrolled. Lake artifact cache disabled. No daemon or telemetry. L = Lake (Cedar:irArts on Cedar); F = synchronous Turbo fast; G = fast with `TURBO_LEAN_ASYNC_CAS=1`; A and GA are their respective `--audit` variants with phase and audit CPU logging. Joined audit off.

## Paired observations

Each cell is elapsed / user+system CPU seconds. Percent changes below use ratios of arm medians, not medians of differences. The CSV separates user and system time.

| Cell | Round | L | F | G | A | GA |
|---|---|---:|---:|---:|---:|---:|
| B4 | 1 | 32.338 / 126.269 | 36.479 / 140.518 | 34.133 / 129.818 | 68.111 / 260.230 | 53.108 / 205.140 |
| B4 | 2 | 37.445 / 145.553 | 52.002 / 197.641 | 40.225 / 154.562 | 76.372 / 273.837 | 97.721 / 378.199 |
| B4 | 3 | 54.642 / 212.211 | 47.370 / 183.615 | 53.120 / 205.824 | 65.503 / 247.906 | 67.351 / 259.371 |
| B4 | Median | 37.445 / 145.553 | 47.370 / 183.615 | 40.225 / 154.562 | 68.111 / 260.230 | 67.351 / 259.371 |
| B16 | 1 | 16.035 / 188.388 | 15.873 / 183.224 | 15.822 / 187.451 | 24.754 / 229.380 | 19.699 / 198.443 |
| B16 | 2 | 20.268 / 234.264 | 18.051 / 198.372 | 20.857 / 230.109 | 32.602 / 303.820 | 32.520 / 313.663 |
| B16 | 3 | 29.988 / 353.947 | 24.569 / 246.613 | 21.837 / 247.919 | 26.592 / 252.073 | 26.080 / 257.937 |
| B16 | Median | 20.268 / 234.264 | 18.051 / 198.372 | 20.857 / 230.109 | 26.592 / 252.073 | 26.080 / 257.937 |
| C4 | 1 | 191.390 / 709.675 | 169.364 / 657.592 | 140.358 / 546.140 | 216.223 / 822.891 | 213.820 / 833.398 |
| C4 | 2 | 251.153 / 932.210 | 335.130 / 1302.474 | 232.920 / 903.762 | 343.472 / 1313.876 | 270.627 / 1046.379 |
| C4 | 3 | 239.594 / 885.271 | 218.963 / 853.736 | 181.623 / 711.374 | 357.058 / 1380.260 | 279.186 / 1075.454 |
| C4 | Median | 239.594 / 885.271 | 218.963 / 853.736 | 181.623 / 711.374 | 343.472 / 1313.876 | 270.627 / 1046.379 |
| C16 | 1 | 91.121 / 689.797 | 151.719 / 1120.943 | 106.109 / 811.794 | 109.980 / 883.603 | 100.790 / 850.868 |
| C16 | 2 | 120.088 / 899.629 | 129.992 / 948.681 | 166.930 / 1262.807 | 181.432 / 1410.914 | 161.610 / 1268.749 |
| C16 | 3 | 144.984 / 1092.196 | 176.167 / 1321.128 | 148.704 / 1126.257 | 138.255 / 1104.880 | 163.855 / 1318.503 |
| C16 | Median | 120.088 / 899.629 | 151.719 / 1120.943 | 148.704 / 1126.257 | 138.255 / 1104.880 | 161.610 / 1268.749 |

| Cell | G−F wall / CPU % | GA−A wall / CPU % |
|---|---:|---:|
| B4 | -15.08 / -15.82 | -1.12 / -0.33 |
| B16 | +15.55 / +16.00 | -1.92 / +2.33 |
| C4 | -17.05 / -16.68 | -21.21 / -20.36 |
| C16 | -1.99 / +0.47 | +16.89 / +14.83 |

Both comparisons win 9/12 elapsed pairs, but all four 16-job CPU medians increase. B16 fast CPU rises in all three pairs. C16 audited wins two elapsed pairs despite a worse median. C16 Lake spans 91–145 s; with N=3, neither the host drift nor a causal saturation penalty is isolated. Keep async **off by default**. B4 audit is nearly flat, unlike C4 audit.

## `[build-us]` diagnostics

Acquisition sums, coalescing and drain in ms. S = scheduler, W = writer. Staging transactions count `stage_tx_begin`, not all SQLite calls. Singleton counts refer to attempted groups; C16GA includes five metadata-only groups. JSON wait tuples are [count, sum µs, max µs].

| Trace | Wall s | Markers | Staging tx | Singletons | Lanes | Thread | SQLite | Ingest | Coalesce | Drain |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| C16At | 156.128 | 16621 | 668 | — | 0 | S | 35.414 | 3.724 | — | 0.180 |
| C16GAt | 206.491 | 10791 | 47 | 4 | 4 | W | 3.018 | 0.001 | 251.813 | 13.514 |
| B16At | 40.914 | 9764 | 377 | — | 0 | S | 23.940 | 0.601 | — | 672.525 |
| B16GAt | 30.634 | 6289 | 19 | 1 | 4 | W | 1.927 | 0.001 | 41.482 | 163.614 |
| C16Ft | 160.658 | 11835 | 306 | — | 0 | S | 23.786 | — | — | 0.158 |
| C16Gt | 122.493 | 12810 | 266 | 235 | 4 | W | 13.995 | — | 3264.832 | 0.124 |
| B16Ft | 16.725 | 7353 | 188 | — | 0 | S | 11.473 | — | — | 9.203 |
| B16Gt | 19.331 | 7206 | 110 | 68 | 4 | W | 6.519 | — | 1377.993 | 4.962 |

Acquisitions move to the writer. Synchronous audited guard waits total under 4 ms per trace; they cannot explain multi-second differences. Fast local publication does not acquire the trusted ingest guard. Coalescing overlaps other work; C16G still has 235/266 singleton groups. Drain is measured to zero outstanding jobs, not bounded by the 12 ms collection window.

All 68 exited successfully. All 56 Turbo runs compiled cold with zero reuse and matched Lake compiler artifact paths (not byte identity or bookkeeping trees). Audited B/C: 189/324 audit and 189/362 replay names with 64-hex MAC format, not independent MAC verification. Fast: no authenticated rows. Completed module publications 188/306 in the expected domain. No cgroup memory events, traced skips or failed transaction acquisitions; all eight traces matched publication keys through completion and drained to zero.
