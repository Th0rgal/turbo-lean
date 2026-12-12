# Matched Multi-Agent Edit-Trace Contract (`Program B`)

`scripts/bench_agent_trace.py` freezes a deterministic, SHA-256-sealed Batteries edit trace (`69` slots across `4` waves: `60` valid edits covering `#770`'s `10` independent + `overlap-A`/`overlap-B` modules, `4` broken-proof negative controls paired with `4` same-module repaired controls, and `1` pollution probe; default `min_rounds = 5`) and scores raw per-round/per-edit logs across `1/4/8/16/32/64` workers against `stock_lake`, `turbo_isolated`, and `turbo_shared`.

## Offline Diagnostics vs. Promotion Claims
- **Promotion claims unconditionally disabled**: `promotion_claims_enabled` and every comparison's `can_claim_win` are unconditionally `false` in this offline contract (`verdict` is `diagnostic_faster`/`diagnostic_slower`/`diagnostic_tie` rather than `win`), pending independent live-process/artifact binding, paired A/A noise-band gating, and live control execution. `promotion_blocked_reasons` also flags `synthetic_spec_stub` and `fewer_than_5_rounds`.
- **Fail-closed gates & pin-drift rejection**: Rejects corpus/toolchain/module/`base_tree_sha256` pin drift, non-distinct binary SHA-256 pins, cross-ladder (`1..64`) host/setting/policy drift, `policy_refused` (including policy-refused or mislabelled broken proofs), `lock_error`/`SQLITE_BUSY`, omitted/unapplied edits, wrong/unsound answers, failed controls, dirty resets, or isolation leaks.
- **Metrics**: Recomputes `successes_per_machine_hour`, `successes_per_cpu_hour`, failure buckets + `failed_slots_stable`, latency tail (`p50`/`p95`/`p99`/`max`), resources, provenance, isolation, and reset from raw records.

## CLI & Explicit Deferral
```sh
python3 scripts/bench_agent_trace.py freeze [--corpus-dir DIR] --out /tmp/trace.json
python3 scripts/bench_agent_trace.py verify-trace --trace /tmp/trace.json
python3 scripts/bench_agent_trace.py replay --trace /tmp/trace.json --run /tmp/run.json
python3 -m unittest -v scripts/test_bench_agent_trace.py
```
- **Deferred**: Live Lean/Lake/Turbo process execution (`run`, exits `2`), independent artifact binding, and paired A/A noise gating are deferred to the live-runner follow-up PR; zero measurements are invented here.
