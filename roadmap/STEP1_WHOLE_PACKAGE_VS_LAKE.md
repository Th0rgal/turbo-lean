# Whole-Package Builds vs Lake (Batteries N=5 Receipt — Fast-Local Default vs `--audit`)

Measured on a clean `lean.ci` VM (`orb-managed`, AMD Ryzen 9 9950X, 4 vCPU, 15 GiB RAM) at `main` commit `456d55e033b76c37b6b6932ada1d2ebc2660959e` (including [#743](https://github.com/Th0rgal/turbo-lean/pull/743), [#744](https://github.com/Th0rgal/turbo-lean/pull/744), and [#751](https://github.com/Th0rgal/turbo-lean/pull/751)), against `leanprover-community/batteries@66e469188fe07963e5cf666c7d4433f45b8131c5` (189 modules, `leanprover/lean4:v4.35.0`, `--jobs 4`, `N = 5` interleaved Latin-square trials).

Validated receipts (`python3 scripts/bench_cold_build_vs_lake.py --check` OK on both):
- **Fast-local default (`turbo-lean build`)**: [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) (`audited: false`, `audit_mode: "fast_local"`, isolated `"local_unaudited"` CAS)
- **Full kernel replay (`turbo-lean build --audit`)**: [`benchmarks/p5_cold_build_vs_lake_audited.json`](../benchmarks/p5_cold_build_vs_lake_audited.json) (`audited: true`, `audit_mode: "kernel_replay"`, full `Kernel.Environment.replay` + `KernelGate` + HMAC replay stamps)

## Side-by-Side Medians (N = 5, `--jobs 4`)

| Scenario | `lake_default` | `lake_artifact_cache` | `turbo-lean build` (fast-local default) | `turbo-lean build --audit` (full kernel replay) | Fast-local vs `lake_default` | `--audit` vs `lake_default` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `cold_build` | 24.06 s (92.8 s CPU, 652 MiB) | 24.28 s (93.3 s CPU, 655 MiB) | **25.13 s** (95.3 s CPU, **652 MiB**) | 36.84 s (135.8 s CPU, 1,578 MiB) | **`0.96×`** (+1.07 s) | `0.65×` |
| `clean_worktree_warm_cas` | 24.19 s (92.9 s CPU, 654 MiB) | **0.12 s** (0.06 s CPU, 117 MiB) | **0.93 s** (0.91 s CPU, **85 MiB**) | **1.05 s** (1.03 s CPU, **85 MiB**) | **25.89×** | **22.84×** |
| `large_rebuild_touch_foundational` | 10.28 s (33.7 s CPU, 601 MiB) | 10.26 s (33.6 s CPU, 600 MiB) | **1.80 s** (3.4 s CPU, **472 MiB**) | **5.73 s** (10.7 s CPU, 767 MiB) | **5.72× faster** | **1.77× faster** |
| `large_rebuild_revert_warm_cas` | 10.28 s (33.6 s CPU, 601 MiB) | **0.12 s** (0.06 s CPU, 118 MiB) | **0.60 s** (0.58 s CPU, **85 MiB**) | **0.62 s** (0.60 s CPU, **85 MiB**) | **17.19×** | **16.56×** |

*(CAS hit rate total: `0.0%` / `100.0%` / `74.6%` / `100.0%` in both arms. In the `--audit` arm, `lake_default` medians were `23.94 s / 24.06 s / 10.17 s / 10.27 s`.)*

## What Shipped
1. **PR #743 (`fa737ff`)**: Stopped `ensure_blob_uncompressed` from rewriting + `fsync`ing every cross-process uncompressed CAS blob for sidecar destinations, removed advisory `shm_cache` `sync_all`, and memoized warm fast-auth digests (`clean_worktree_warm_cas` 27.6 s → 0.93 s).
2. **PR #744 (`53f2fe6`, −17 net LOC)**: Removed the 24-module audit hold so kernel replay overlaps compilation and capped per-worker `LEAN_NUM_THREADS` to `div_ceil(cores, pool)`.
3. **PR #751 (`456d55e`)**: Made `turbo-lean build` **fast-local by default** (matching `lake build`'s local trust model, isolating local builds under `"local_unaudited"` CAS with 0 HMAC stamps and 0 `"trusted"` CAS writes) while keeping `--audit`, `ci-verify`, `pr-verify`, `audit-spec --kernel`, and `cache push` strictly kernel-replayed and fail-closed.
   - Cold build dropped from **36.84 s → 25.13 s** (within 1.07 s of `lake_default`, identical 652 MiB peak RSS).
   - Incremental touched-foundational rebuild jumped to **5.72× faster than Lake** (**1.80 s vs 10.28 s**; **1.77× faster** even with full `--audit` kernel replay).

## Remaining Architectural Floors
1. **Warm clean worktree (`0.93 s` vs `lake_artifact_cache` `0.12 s`)**: `lake_artifact_cache` hardlinks directly from `LAKE_CACHE_DIR` with zero BLAKE3 re-verification, while `turbo-lean`'s `db.rs` security boundary (`is_non_package_lake_build_path`) copies + BLAKE3-verifies ~122 MiB of restored root `.lake/build/` artifacts.
2. **Full-audit cold build (`36.84 s` vs `25.13 s` fast-local)**: The +11.7 s delta is the genuine cost of independent `Kernel.Environment.replay` + `KernelGate` over 189 modules — which is why `turbo-lean build` is fast-local by default and CI/verified paths (`build --audit`, `ci-verify`, `pr-verify`) pay it explicitly.
