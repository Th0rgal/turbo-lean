# Matched Multi-Agent Edit-Trace Contract (`Program B`, Stage 1)

`scripts/bench_agent_trace.py` implements **Stage 1** of the Program B matched multi-agent benchmark contract: deterministic trace freezing (`freeze`) and canonical trace verification (`verify-trace`) for the `1/4/8/16/32/64`-worker ladder across `stock_lake`, `turbo_isolated`, and `turbo_shared`.

Offline replay/scoring and live execution are intentionally excluded from this PR (prior draft preserved in git history at `72f5000` for separate reviewed follow-up PRs); this module makes **no** performance or promotion claims.

## Workload & Corpus Binding
- **Canonical workload (`program_b_batteries_matched_v1`)**: default `4` waves × (`10` independent + `3` `overlap-A` `Vector` + `2` `overlap-B` `UnionFind` valid edits + `1` `BinomialHeap` `broken_proof` + `1` paired same-module `repaired_control`) + `1` `Range` `pollution_probe` = `69` slots (`>= 64` to saturate `N=64`), default `min_rounds = 5`, overlap-first `dispatch_order`.
- **Pinned real corpus mode (`--corpus-dir DIR`, `digest_mode: "corpus_files"`, `corpus_bound: true`)**: validates a clean Git checkout of `leanprover-community/batteries` at commit `66e469188fe07963e5cf666c7d4433f45b8131c5` (root tree `8b834e0208f1bc8eb66f1816519aef3982e7fb8b`), clean `git status --porcelain`, non-symlink regular files, exact `lean-toolchain` (`leanprover/lean4:v4.35.0`, blob `a6aff065...`), and exact Git blob SHA-1 + on-disk byte equality + SHA-256 for all `13` pinned `.lean` files.
- **Explicit synthetic unbound mode (`--synthetic-unbound`, `digest_mode: "synthetic_unbound"`, `corpus_bound: false`)**: explicitly marked unbound with `tree_sha: null` and `git_blob_sha1: null`; never accepted without `--allow-synthetic` and cannot be bound to `--corpus-dir`.
- **Canonical reconstruction (`verify-trace`)**: reconstructs the entire trace from pinned definitions and independently checked corpus bytes (or `--allow-synthetic` for unbound traces), enforcing strict type-aware deep equality (`_strict_eq`) and `trace_sha256` match. Rejects fake `corpus_files` without `--corpus-dir`, dropped/duplicated slots, copied control bytes, dispatch drift, bool-for-int traps, extra keys, and pin drift.

## CLI
```sh
# Real pinned Batteries checkout (read-only):
python3 scripts/bench_agent_trace.py freeze --corpus-dir /path/to/batteries-b35 --out /tmp/trace.json
python3 scripts/bench_agent_trace.py verify-trace --trace /tmp/trace.json --corpus-dir /path/to/batteries-b35

# Explicit synthetic unbound fixture (schema/test tooling only):
python3 scripts/bench_agent_trace.py freeze --synthetic-unbound --out /tmp/synth.json
python3 scripts/bench_agent_trace.py verify-trace --trace /tmp/synth.json --allow-synthetic

# Unit tests:
python3 -m unittest -v scripts/test_bench_agent_trace.py
```

## Follow-Up Stage 2 Scoring API Contract
The Stage 2 repaired scoring module will consume a trace validated by `verify_trace(trace, corpus_dir=..., allow_synthetic=...)` and enforce:
1. Worker-coverage accounting (`distinct_workers_active`, failing when workers sit unused on saturated queues).
2. Single canonical host/provenance source of truth (no silent per-cell host overrides concealing provenance contradictions; top-level `provenance_ok` reflects cell-level binary/policy pin checks).
3. Positive allowlist for `broken_proof` rejection reasons (never accepting `lock_error`/`infra_error` as proof rejection) and explicit per-check vs per-arm failure accounting.
4. Finite unrounded arithmetic (`math.isfinite` guard, no rounding-induced `ZeroDivisionError` or overflow to `inf`), typed JSON/numeric equality (`60 == 60.0` without false drift), and per-check latency bounds (`latency_s <= timeout_s`, bounded vs round wall).
5. Promotion claims gated separately on `corpus_bound == true`, independent live-runner artifact binding, `rounds >= 5`, and paired A/A noise-band verification.
