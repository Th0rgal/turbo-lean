# Step 2B: Untrusted Tactic-Result Certificate Caching Measurement Note

**Date**: 2026-12-12
**Baseline**: `c28f382` (Lean `v4.36.0`, Batteries `v4.36.0`, `ashur`)
**Decision**: **DO-NOT-SHIP** on Batteries (net wall-clock slowdown even under a zero-overhead `simp?` oracle).

## What Was Built and Measured

We implemented an untrusted in-place warm-worker `simp` → `simp only [...]` certificate rewriter (per-declaration constant extraction in `ZygoteWorker`, cache in `shm_cache.rs`, in-place substitution inside the same warm Zygote worker / coalesced batch with fail-closed fallback on elaboration or kernel rejection, `0` kernel rejections, `0` statement changes) and also evaluated a **zero-overhead, zero-fallback exact `simp?` oracle** (`N = 3` medians, Lean `v4.36.0`):

### 1. Batteries (`Batteries/Data/Fin/Lemmas.lean` — 102 shards, 78 `simp` / 18 `simp only` / 42 `grind`)
- Warm no-op rebuild: **26 ms** (`all_shards_cached`, `102/102` shard hits).
- One-file prefix edit (102 shard misses, coalesced batch in warm Zygote worker):

| Metric (N = 3 medians) | BEFORE (`orig simp`) | AFTER (Exact `simp?` Oracle `simp only [...]`) | Delta |
|---|---:|---:|---:|
| **Total wall-clock** | **4,279 ms** *(4273, 4279, 4396)* | **4,491 ms** *(4473, 4521, 4491)* | **+212 ms (+5.0% slower)** |
| **Elaboration phase** | **3,383.9 ms** *(3353.9, 3383.9, 3473.3)* | **3,535.2 ms** *(3514.8, 3535.2, 3564.9)* | **+151.3 ms (+4.5% slower)** |
| **Heartbeats** | **14,284,727** | **13,965,498** | **−319,229 (−2.23%)** |
| Kernel rejections / Statement changes | 0 / 0 | 0 / 0 | 0 / 0 |

### 2. Synthetic Noisy `simp` Cone (`HeavySimp.lean` — 60 `@[simp]` noise lemmas + 25 `simp` theorems, 0 `grind`)
| Metric (N = 3 medians, 25 shard misses) | BEFORE (`orig simp`) | AFTER (Oracle `simp only [...]`) | Delta |
|---|---:|---:|---:|
| **Total wall-clock** | **3,035 ms** | **2,618 ms** | **−417 ms (−13.7% faster)** |
| **Elaboration phase** | **1,818.2 ms** | **1,417.0 ms** | **−401.2 ms (−22.1% faster)** |
| **Heartbeats** | **331,618** | **294,376** | **−37,242 (−11.2%)** |

## Why It Lost on Batteries

1. **`simp` search is only ~2.2% of Batteries elaboration heartbeats**: Replacing all 30 eligible `simp` calls in `Batteries/Data/Fin/Lemmas.lean` with Lean 4.36's own `simp?` oracle only cuts total heartbeats by **2.23%** (`14.28M → 13.97M`); the remaining ~97.8% is `grind` (42 calls), `induction`, statement elaboration, and kernel replay.
2. **`simp only [...]` rebuilds a fresh `SimpTheorems` `DiscrTree` per call**: Plain `simp` probes the pre-built cached global `SimpTheorems` tree from `simpExtension`. On moderate simp sets (Batteries), resolving 6–12 lemma names and constructing a fresh `SimpTheorems` tree for every `simp only [...]` call costs **+4.5% more elaboration wall-clock time** than probing the cached global tree.
3. **`Expr.getUsedConstants` misses definitional/`rfl` `@[simp]` lemmas**: Lean 4 erases `rfl` simp lemmas (e.g. `Nat.add_zero`, `Option.map_none`) from final kernel proof terms, causing 11 fail-closed fallbacks on `Fin/Lemmas.lean` (`3,869 ms → 6,340 ms`) unless `Simp.UsedSimps` tracing is enabled on the first pass.
4. **`bv_decide` and `omega` applicability**: `Batteries/` has **0** `bv_decide` occurrences (and `bv_check` requires external `.lrat` files on disk); `omega` (124 occurrences) builds direct kernel proof terms without a standalone Farkas witness replay syntax (`c_abi.rs:checkFarkasNat` is a specialized linear-bound helper, not a general `omega` replayer).

## Next Action

Per project policy (no change merges without a measured speedup), we closed Step 2B without merging code and proceed directly to **Step 3: optional `tani/alien` kernel (`--kernel alien|both`)** for CI/full re-checks.
