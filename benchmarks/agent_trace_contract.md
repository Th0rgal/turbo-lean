# Matched Multi-Agent Edit-Trace Contract (`Program B`)

`scripts/bench_agent_trace.py` freezes a deterministic, SHA-256-sealed Batteries edit trace (`69` slots across `4` waves: `60` valid edits covering `#770`'s `10` independent + `overlap-A`/`overlap-B` modules, `4` broken-proof negative controls paired with `4` same-module repaired controls, and `1` pollution probe) and scores raw per-round/per-edit logs across `1/4/8/16/32/64` workers against `stock_lake`, `turbo_isolated`, and `turbo_shared`.

## Fail-Closed Scoring Gates
- **Zero false wins**: `can_claim_win` requires both arms present, strictly comparable (`host`, `rounds`, `timeout_s`, `max_memory_mb`, `cold_reset_each_round`, plus Turbo `csimp_policy`/`audit_policy`/`kernel_mode`/`bin_sha256`), and `arm_valid == true`.
- **No refusals/omissions/wrong answers**: `policy_refused`, `lock_error`/`SQLITE_BUSY`, omitted or unapplied edits (`applied_*_sha256`), wrong answers, unsound accepts (`soundness_clean != true`), failed controls (including policy-refused broken proofs or failed repaired controls as seen in `#771` / `program_b_768_summary.json`), dirty tree/edit resets, isolation leaks, or pin mismatches fail closed (`exit 1`).
- **Metrics**: Recomputes `successes_per_machine_hour`, `successes_per_cpu_hour`, failure taxonomy + `failed_slots_stable`, latency tail (`p50`/`p95`/`p99`/`max`), resources (`wall_s`, `cpu_s`, `peak_rss_mib`, `mem_available_min_mib`, `disk_free_min_gib`), provenance, isolation, and reset from raw records.

## CLI & Explicit Deferral
```sh
python3 scripts/bench_agent_trace.py freeze [--corpus-dir DIR] --out /tmp/trace.json
python3 scripts/bench_agent_trace.py verify-trace --trace /tmp/trace.json
python3 scripts/bench_agent_trace.py replay --trace /tmp/trace.json --run /tmp/run.json
python3 -m unittest -v scripts/test_bench_agent_trace.py
```
- **Deferred**: The live Lean/Lake/Turbo process execution adapter (`run` subcommand, exits `2`) is explicitly deferred to a follow-up PR so the contract, producer, and oracle stay within `+400` net LOC with zero invented measurements.
