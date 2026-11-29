# MCP evaluation corpus (`H2-MCP-2`)

Pinned 60-obligation corpus for `scripts/bench_mcp_eval.py`.

The harness measures, per solve and in aggregate:

- `pass@1` and `pass@k` (unbiased estimator, Chen et al.)
- session LLM tokens (prompt + completion + tool-response bytes, counted with the recorded tokenizer or a deterministic byte estimator)
- wall time per solve (ms)
- tool-call count per solve
- sound-verification status (`sorry_ax = 0` and `native_decide = 0`)

Statistics follow the M1b check-loop bench: median, MAD, IQR, paired bootstrap CI gating for rate metrics (`pass@1`, `sound_pass_rate`), noise-band gating for magnitude metrics, and `--compare-json baseline.json candidate.json` for paired gating of later `H2-MCP-3/4/5` runs.

## Layout

| File | Role |
| --- | --- |
| `obligations.json` | The 60 pinned obligations. Order is canonical. |
| `schema.json` | Field contract checked by `--validate-only`. |

Obligations are 55 real `LeanNative` declarations (scalar, ADT/environment, kernel/refinement) plus five miniF2F-style arithmetic statements whose full text lives in the manifest, so validation never needs Mathlib or a network.

`source.commit` is the `origin/main` revision the line pins were taken from (`a96b1d90cf3f820c37e59a3246342b21123eccb9`). When `--validate-only` runs inside a git checkout, it checks each `repo_theorem` statement and enclosing `namespace` against `git show <source.commit>:<source.path>` at `source.line`. A later edit of a source file does not silently retarget the pin: the statement text pinned at `source.commit` is the contract.

## Offline checks

```sh
python3 scripts/bench_mcp_eval.py --validate-only
python3 scripts/bench_mcp_eval.py --self-test
python3 scripts/bench_mcp_eval.py --self-test --validate-only
python3 scripts/bench_mcp_eval.py --dry-run --mock-runner
```

All four are standard-library only, use no API key, and `--self-test` finishes in well under 2s.

## Live `turbo_auto_close` evaluation (`H2-MCP-4`)

```sh
python3 scripts/bench_mcp_eval.py --auto-close-runner --portfolio default --fail-on-unsound --out /tmp/h2_mcp_4_eval.json
```

Spawns a persistent `turbo-lean mcp` stdio session (direct, `TURBO_LEAN_NO_DAEMON=1`) and evaluates `turbo_auto_close` against temporary `sorry`-stubbed copies of all 60 pinned obligations without modifying any tracked file under `lean/LeanNative/**`, reporting `pass@1`, `p50_wall_ms`, `p95_wall_ms`, `auto_close_summary.winners_by_tactic`, and `unsound_accepts` (strictly gating `0 sorryAx`, `0 native_decide`, `0 ofReduceNat`, `0 trustCompiler`, and `0 custom_axioms`).

## Live `turbo_try_candidates` evaluation (`H2-MCP-5` paired baseline)

```sh
python3 scripts/bench_mcp_eval.py --try-candidates-runner --warmup 2 --fail-on-unsound --out /tmp/h2_mcp_5_tc.json
```

Races `--candidates-json` (a list, or `{obligation_id: list}`; default: the 13 `default` auto-close closers) through `turbo_try_candidates`. A pass requires `applied == true`: only `apply_winner` re-verifies the unstubbed splice (strict progress, preserved `stmt_hash`, transitive `collectAxioms` with 0 disallowed axioms), so scratch copies live under `lean/.lake/` to satisfy path confinement and an un-applied `ok` never counts.

Both live runners record `meta.provenance` (`source_sha`, dirty-path count, `turbo_lean_bin_sha256`) and `meta.cache_state`. `--warmup N` makes `N` unrecorded calls first (`warm`; their wall times are kept in `meta.warmup_calls_ms`); `--warmup 0` records the cold first call (`cold_first_call`). Token metrics remain the deterministic 4-byte estimator over prompt, completion and tool-response text; they are not LLM usage and cannot support a token claim on their own.

Certified baseline: `benchmarks/h2_mcp_5_certified_baseline.json` (12 runs, one identical clean provenance tuple; the gate for any session prototype). `benchmarks/h2_mcp_5_paired_baseline.json` is kept as historical and uncertified (no harness pin). A run only counts toward certification when its own `meta.provenance` shows `source_dirty_paths == 0` and matches the manifest's binary, zygote, corpus and harness hashes.

## Session prototype evaluation (`H2-MCP-5`, frozen spec)

`h2_mcp_5_session_policy.json` fixes, before any outcome was recorded, the deterministic multistep policy, budgets, schedule, certification evidence and analysis for comparing stateless prefix replay (arm A) against a sticky tactic-state session (arm B) under identical candidates, rollback and information. The unit is the distinct obligation (60), repeats are averaged per obligation, and the gate is a paired bootstrap `ci_low > 0` with no lost obligation and full per-pass certification in both arms. Latency and RAM are reported separately; tokens are excluded. The single-call baseline (11/60) is context only.

## Comparison

```sh
python3 scripts/bench_mcp_eval.py --compare-json baseline.json candidate.json
```

Exit `0` when no gated metric regresses past its noise band and `unsound_accepts == 0`, `1` on regression or nonzero unsound accepts, `2` on usage / schema / non-finite errors. Corpus-digest, `meta.runner`, and host mismatches are refused by default (`--allow-host-mismatch` opts out of the host check only). Metrics are always recomputed from `obligations[].attempts`.
