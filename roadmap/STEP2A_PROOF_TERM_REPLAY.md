# Step 2A: Proof-Term CAS Replay (`addDecl`) Measurement Note

**Date**: 2026-12-11
**Baseline**: `53f2fe6` (Lean 4.36.0, Batteries `v4.36.0`, `ashur`)
**Decision**: **DO-NOT-SHIP** on local warm builds (net slowdown vs existing `TheoremProofCAS`).

## What Was Built and Measured

We implemented an untrusted proof-term CAS + Lean kernel `addDecl` replay prototype (split into a Zygote worker replay path and host CAS lookup/replay path, all proof terms re-checked by the Lean kernel on every replay with fail-closed fallback to full elaboration):

1. **Per-theorem Zygote replay** (`mini2`, 2 trivial theorems):
   - Baseline `53f2fe6` warm no-op: **0.51s**
   - Unbatched `addDecl` replay warm: **1.83s** (one Zygote startup per theorem)
2. **Batched single-Zygote replay** (`mini2`, all cached theorems replayed in one warm Zygote process):
   - Warm no-op: **0.83s** (`hits=2`, `0` kernel rejections, `0` statement changes)
   - Adversarial tamper test (corrupt `miniB` proof term): cleanly rejected by kernel, fell back to elaboration (`hits=1`, `misses=1`, `0` false accepts)
3. **Real Batteries file** (`Batteries/Data/Nat/Lemmas.lean`, `v4.36.0`, 34 shards, `0` statement changes):

| Configuration | Cold | Warm No-Op | Hits |
|---|---:|---:|---:|
| Baseline `53f2fe6` (`TheoremProofCAS`) | 2.5s | **0.70s** | 34/34 |
| Batched `addDecl` proof-term replay | 3.5s | 9.2s (1 miss fallback) | 33/34 |

## Why It Lost to Baseline

1. **Local warm no-op is already solved by `TheoremProofCAS`**: `turbo-lean` already validates unchanged shards via HMAC-attested SQLite receipts in **0.70s** for all 34 shards without spinning up Lean/Zygote to re-elaborate headers or unpickle proof terms.
2. **Header elaboration + pickling overhead**: Even when batched into a single Zygote process, re-checking 33 serialized proof terms requires importing the environment, elaborating each theorem's `sorry`-stubbed header to pin its expected type, unfolding earlier file-local theorems, and running `addDeclCore`, plus +1.0s cold-path serialization overhead.
3. **File-local theorem dependencies & auto-`sorry` split headers**: `Nat.recDiagAux_zero_right` (`by cases m; exact h; rfl`) produced a split-header elaborated term containing `sorryAx`, so it was excluded from proof-term storage and forced a fallback shard re-elaboration (9.2s).

## Next Action

Per project policy (no change merges without a measured speedup), we closed Step 2A without merging code and moved directly to **Step 2B: untrusted tactic-result certificate caching** (`simp only [...]` lemma lists, `omega` Farkas witnesses, `bv_decide` LRAT), which accelerates **cache-miss re-elaboration** (e.g., one-file edits and downstream re-checks) where `TheoremProofCAS` cannot skip elaboration.
