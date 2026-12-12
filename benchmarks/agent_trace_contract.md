# Matched Multi-Agent Edit-Trace Contract (`Program B`)

`scripts/bench_agent_trace.py` implements **Stage 1** of the Program B matched multi-agent benchmark contract: deterministic trace freezing (`freeze`) and canonical trace verification (`verify-trace`) for the `1/4/8/16/32/64`-worker ladder across `stock_lake`, `turbo_isolated`, and `turbo_shared`.

`scripts/score_agent_trace.py` implements **Stage 2** offline diagnostics for recorded runs. Neither script executes the workload or authorizes performance claims.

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

## Stage 2 offline replay

Supply a frozen trace and a separately recorded run. The scorer writes a JSON report to stdout. Exit code 0 means the records satisfy the diagnostic contract, 1 means evidence failed a gate, and 2 means invalid input, verification failure or usage error.

```sh
python3 -B scripts/score_agent_trace.py --trace /tmp/trace.json --run /tmp/run.json \
  --corpus-dir /path/to/batteries-b35 > /tmp/score.json

# Explicitly unbound test fixture with its own matching run
python3 -B scripts/score_agent_trace.py --trace /tmp/synth.json --run /tmp/synth-run.json \
  --allow-synthetic > /tmp/synth-score.json

python3 -B -m unittest -v scripts.test_score_agent_trace scripts.test_bench_agent_trace scripts.test_score_agent_trace_extended
```

**Independently verify the trace before scoring.** The CLI loads strict JSON, calls the producer's `verify_trace` to reconstruct the workload, and checks the run's trace digest. Duplicate keys, non-finite numbers and non-object roots fail. Direct Python callers must perform the same verification on the unchanged trace. A matching digest alone cannot establish the workload. For synthetic fixtures only, omit `corpus_dir` and pass `allow_synthetic=True` to both functions.

```python
import json
from pathlib import Path
from scripts.bench_agent_trace import load_json_strict, verify_trace
from scripts.score_agent_trace import score_run

trace = load_json_strict(Path("/tmp/trace.json"))
verify_trace(trace, corpus_dir=Path("/path/to/batteries-b35"))
run = load_json_strict(Path("/tmp/run.json"))
json.dumps(run, allow_nan=False)  # Reject overflow such as 1e999 even in unused fields.
report = score_run(trace, run)
```

### Run schema

See [the smoke fixture](../scripts/test_score_agent_trace.py) for a complete example. Use lowercase hexadecimal digests, integer IDs and JSON booleans. The root contains `schema` equal to `turbo_lean_agent_run_v1`, `trace_sha256`, `provenance` and a `runs` array.

| Record | Required evidence |
| --- | --- |
| Provenance | 40-digit `turbo_lean_rev`, `turbo_lean_tree_sha` and `corpus_rev`, matching `lean_toolchain` and `digest_mode`, distinct `lake_bin_sha256`, `lean_bin_sha256` and `turbo_bin_sha256`, `execution_adapter` and `host`. |
| Host | `arch`, `kernel`, `cpu`, integer `vcpus`, `ram_gib` and `swap_gib`. Any cell host must match this record. |
| Cell | Exactly one entry per `workers` and `arm` combination, with `settings` and ordered `rounds`. All cells must use the same round count at least as large as the trace minimum. |
| Settings | Match positive `timeout_s` and `max_memory_mb` across the ladder. Require `cold_reset_each_round`, `forbid_sorry` and `forbid_native_decide` true and `policy_bypass` false. Pin `bin_sha256` to Lake for stock and Turbo otherwise. Match `csimp_policy`, `audit_policy` and `kernel_mode` across Turbo cells. |
| Cache | Keep `cache_topology` constant per arm. Stock uses `lake_default` or `lake_artifact_cache`, isolated uses `per_worker_isolated`, and shared uses `shared_pool`. |
| Round | Zero-based `round_index`, trace `dispatch_order`, `wall_s`, `cpu_s`, `peak_rss_mib`, `mem_available_min_mib`, `disk_free_min_gib`, `reset`, `isolation` and `checks`. |
| Reset | Both `pre_clean_tree_sha256` and `post_clean_tree_sha256` match the trace's `corpus.base_tree_sha256`, `cache_reset_verified` is true and `stale_artifacts_found` is zero. |
| Isolation | Require zero `cross_worker_leakage`, true `workspace_paths_disjoint` and `pollution_probe_ok`, and true `sqlite_integrity_ok` for Turbo. |
| Check | One per trace `slot`, with zero-based `worker_id`, `latency_s`, `status`, `soundness_clean`, `error_code`, `applied_before_sha256`, `applied_after_sha256` and `post_edit_reset_sha256`. Applied hashes match the edit and reset restores its before hash. |

A passing check requires clean soundness, an empty error code and the expected status. Only a broken proof expects `proof_rejected`. All other roles expect `verified`. Failure statuses include `omitted`, `policy_refused`, `timeout`, `lock_error` and `infra_error`. Each worker must have a non-omitted check in each round.

### Measurements and limits

- `latency_s` measures active check service, excluding queue time. Each worker has one serial slot. Each duration must fit both the timeout and round wall time. Sum non-omitted durations separately per worker per round and require each sum to fit the wall time. Replay sums the decoded decimal representations exactly. Worker coverage and these bounds cannot establish concurrent execution.
- Each round requires positive elapsed `wall_s` and positive consumed CPU seconds `cpu_s`. Zero CPU invalidates the cell and suppresses its CPU rate. Rates divide verified valid edits by total machine or CPU hours, including time spent on controls.
- `peak_rss_mib` is the largest sampled private resident size of **one worker process** during the round, in bytes divided by 2²⁰. Exclude shared pages and swap. The value must be positive and at most `host.ram_gib × 1024`. Summing process RSS can count shared pages multiple times. `max_memory_mb` is a matched per-check configuration value only. Replay cannot establish enforcement, sampling accuracy or unsampled peaks. Available memory and free disk minima are nonnegative observations.

The `turbo_lean_agent_score_v1` report includes `contract_ok`, corpus binding, provenance reasons, missing cells, per-cell resources, latency tails and pairwise diagnostics. `total_failures` counts each failed or missing round-slot pair once. Cause buckets can overlap. Round and cell failures remain visible in `invalid_reasons` without creating slot failures. Latency tails retain non-omitted checks even on invalid arms.

**Promotion is always disabled.** Neither a valid contract nor a diagnostic speedup verifies the run's origin, binaries or live controls. Performance conclusions require independent runner and artifact verification and paired A/A noise measurements.
