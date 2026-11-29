# MCP evaluation corpus (`H2-MCP-2`)

Pinned 60-obligation corpus for `scripts/bench_mcp_eval.py`.

The harness measures, per solve and in aggregate:

- `pass@1` and `pass@k` (unbiased estimator, Chen et al.)
- session LLM tokens (prompt + completion + tool-response bytes, counted with the recorded tokenizer or a deterministic byte estimator)
- wall time per solve (ms)
- tool-call count per solve
- sound-verification status (`sorry_ax = 0` and `native_decide = 0`)

Statistics follow the M1b check-loop bench: median, MAD, IQR, a noise-band verdict, and `--compare-json baseline.json candidate.json` for paired gating of later `H2-MCP-3/4/5` runs.

## Layout

| File | Role |
| --- | --- |
| `obligations.json` | The 60 pinned obligations. Order is canonical. |
| `schema.json` | Field contract checked by `--validate-only`. |
| `examples/` | One mock runner trace per error pattern, used by `--self-test`. |

Obligations are real `LeanNative` declarations (scalar, ADT/environment, kernel/refinement) plus six miniF2F-style arithmetic statements whose full text lives in the manifest, so validation never needs Mathlib or a network.

`source.commit` is the `origin/main` revision the line pins were taken from (`a96b1d90cf3f820c37e59a3246342b21123eccb9`). A later edit of a source file does not silently retarget the pin: the statement text in this file is the contract.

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

Exit `0` when no gated metric regresses past its noise band, `1` on regression, `2` on usage / schema errors. Host and corpus-digest mismatches are refused rather than treated as a pass.
