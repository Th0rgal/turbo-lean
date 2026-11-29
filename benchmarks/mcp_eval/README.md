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
python3 scripts/bench_mcp_eval.py --dry-run --mock-runner
```

All three are standard-library only, use no API key, and `--self-test` finishes in well under 2s.

## Comparison

```sh
python3 scripts/bench_mcp_eval.py --compare-json baseline.json candidate.json
```

Exit `0` when no gated metric regresses past its noise band and `unsound_accepts == 0`, `1` on regression or nonzero unsound accepts, `2` on usage / schema / non-finite errors. Corpus-digest, `meta.runner`, and host mismatches are refused by default (`--allow-host-mismatch` opts out of the host check only). Metrics are always recomputed from `obligations[].attempts`.
