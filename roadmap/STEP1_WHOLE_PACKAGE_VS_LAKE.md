# Step 1 Closeout: Whole-Package Builds vs Lake (Batteries N=5 Receipt)

Measured on a clean `lean.ci` VM (`boost-vm`, AMD Ryzen 9 9950X3D, 4 vCPU, 15 GiB RAM, `Linux 7.0.0-38`) at `main` commit `53f2fe6c02dec01967ae6cea390f8bb5d0548c38` (including [#743](https://github.com/Th0rgal/turbo-lean/pull/743) and [#744](https://github.com/Th0rgal/turbo-lean/pull/744)), against `leanprover-community/batteries@66e469188fe07963e5cf666c7d4433f45b8131c5` (189 modules, `leanprover/lean4:v4.35.0`, `--jobs 4`, `N = 5` interleaved Latin-square trials). Full validated receipt: [`benchmarks/p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) (`python3 scripts/bench_cold_build_vs_lake.py --check` OK).

## Measured Results (N = 5 Medians)

| Scenario | `lake_default` | `lake_artifact_cache` | `turbo_lean` (`53f2fe6`) | `turbo` vs `lake_default` | `turbo` vs `lake_cache` | Prior receipt (`998c298`) |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `cold_build` | 26.26 s (101.1 s CPU) | 27.75 s (105.2 s CPU) | **37.50 s** (141.4 s CPU, 787 MiB) | `0.70×` | `0.74×` | `0.489×` vs lake (**+43% rel.**) |
| `clean_worktree_warm_cas` | 26.00 s (99.0 s CPU) | **0.13 s** (0.08 s CPU) | **1.09 s** (1.07 s CPU, 32 MiB) | **23.84×** | `0.12×` | `0.0057×` vs cache (**25× rel.**; 27.6 s → 1.09 s) |
| `large_rebuild_touch_foundational` | 10.98 s (35.4 s CPU) | 12.33 s (39.7 s CPU) | **6.42 s** (11.6 s CPU, 758 MiB) | **1.71×** | **1.92×** | **1.28× → 1.71×** |
| `large_rebuild_revert_warm_cas` | 11.68 s (37.8 s CPU) | **0.13 s** (0.07 s CPU) | **0.63 s** (0.62 s CPU, 27 MiB) | **18.41×** | `0.20×` | `0.0404×` vs cache (**5× rel.**; 3.96 s → 0.63 s) |

## What Shipped
1. **PR #743 (`fa737ff`)**: Stopped `ensure_blob_uncompressed` from rewriting + `fsync`ing every cross-process uncompressed CAS blob for sidecar destinations, removed advisory `shm_cache` `sync_all`, and memoized warm fast-auth digests (`clean_worktree_warm_cas` 27.6 s → 1.09 s on clean VM; 7.69 s → 2.85 s on `ashur`).
2. **PR #744 (`53f2fe6`, −17 net LOC)**: Removed the 24-module audit hold so kernel replay overlaps compilation and capped per-worker `LEAN_NUM_THREADS` to `div_ceil(cores, pool)` (`cold_build` ratio vs `lake_default` improved `0.489× → 0.70×`; peak RSS cut ~2×).

## Why the Remaining Gaps Are Soundness/Security Floors (Not Unfixed Overhead)
After eliminating the cross-process blob rewrite storm, advisory `fsync`s, O(N²) fast-auth re-hashing, audit barrier stalls, and thread oversubscription, two structural floors remain between `turbo-lean` and stock `lake`:

1. **Cold build (`37.50 s` vs `lake_default` `26.26 s`, +11.2 s wall / +40.3 s CPU)**:
   - Stock `lake build` trusts `lean` compiler output without replaying or auditing `.olean`s.
   - `turbo-lean` enforces a full `Kernel.Environment.replay` + `KernelGate` (`sorryAx`, axiom allowlist, `unsafe`/`implemented_by`/`extern`/`csimp`, nested inductives, `StatementHash`) on every compiled module before stamping verified CAS authority. Skipping replay on local `lean` compiles was explicitly rejected during PR #744 review because `lean` is not a kernel check and a forged/swapped `.olean` would receive an HMAC replay stamp.
   - Closing this remaining ~11 s replay floor soundly requires a faster external kernel (Step 3: optional `alien` kernel for CI/full re-checks).
2. **Warm clean worktree (`1.09 s` vs `lake_artifact_cache` `0.13 s`, +0.96 s)**:
   - `lake_artifact_cache` hardlinks directly from `LAKE_CACHE_DIR` with zero BLAKE3 re-verification (0.13 s).
   - `turbo-lean`'s `db.rs` security boundary (`is_non_package_lake_build_path`) isolates root `.lake/build/` outputs from shared CAS inodes by copying + BLAKE3-verifying all ~122 MiB of restored artifacts and running `audit_fast_store_hit` + Lake sidecar hydration (~1.09 s). Parallelizing the copy regressed warm wall time (measured `2.85 s → 3.73 s` on `ashur`, not shipped).

With both major bottlenecks fixed and the remaining gaps accounted for by sound kernel replay and CAS isolation, we advance to **Step 2 (G2 proof-term & tactic-result caching)** and **Step 3 (`alien` optional kernel)**.
