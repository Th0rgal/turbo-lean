# Step 3 Closeout: Optional `tani/alien` Kernel (`--kernel alien|both-alien`) Corpus Receipt

Measured on a clean `lean.ci` VM (`orb-managed`, AMD Ryzen 9 9950X3D, 4 vCPU, 15 GiB RAM, Ubuntu 26.04, SBCL 2.6.4, Lean `v4.36.0`) at `main` commit `a59b7f4` (PR [#755](https://github.com/Th0rgal/turbo-lean/pull/755), built from `1b44aa64`), with [`tani/alien`](https://github.com/tani/alien) pinned to `13cd627417c91985ff593a705c3945602a09f19d` (`SHA-256: ad3d59d32a05c145eec128b37749ee5ea93005abcf7630e96042a363b98e0caf`).

Full machine-readable receipt: [`benchmarks/alien_corpus_receipt.json`](../benchmarks/alien_corpus_receipt.json).

## Security & Agreement Verification (4/4 Pass)

| Check | Result |
| --- | --- |
| `turbo-lean ci-verify --kernel alien` (trusted path) | **Exit 1** (fail-closed: standalone `alien` forbidden on trusted CI / `pr-verify` paths) |
| `TURBO_ALIEN_SHA256=000…0` + `--kernel both-alien` | **Exit 1** (fail-closed: SHA-256 allowlist mismatch rejected) |
| `turbo-lean ci-verify --kernel both-alien` (28-module `TurboLean` corpus) | **Exit 0**, `VerificationReceipt` with `kernel_engine=both-alien`, `alien_rev=13cd6274…`, `alien_bin_digest=ad3d59d3…`, `verify-receipt` → `receipt_verified` |
| Corrupted NDJSON (`alien`'s `mutate.py`) | **Exit 1** (`declaration type mismatch`, 1/1 rejected) |

## N = 5 Interleaved Corpus Benchmarks

### 1. `TurboLean` Repo Corpus (28 modules, 176,096 decls / 184,589 constants, 773.7 MB NDJSON 3.1.0)
*(Excludes `TurboLean/Orchestrator.lean` because `leanexport` cannot import two `main`-defining modules simultaneously alongside `TurboLean.ZygoteWorker`; identical 28-module scope across all arms.)*

| Configuration | Mean Wall (N=5) | Min–Max | Peak RSS | Speedup vs Official | Agreement |
| --- | ---: | ---: | ---: | ---: | ---: |
| Official kernel replay (`ci-verify --kernel standard`) | **18.03 s** | 17.40–18.75 s | 1,665 MiB | 1.00× | — |
| `tani/alien@13cd6274` (kernel-only) | **10.22 s** | 9.97–10.39 s | 3,159 MiB | **1.76× faster** | **100% (0 disagreements)** |
| `tani/alien@13cd6274` (`leanexport` + check) | 32.72 s | 31.08–34.68 s | 3,159 MiB | 0.55× | **100% (0 disagreements)** |
| Lockstep `ci-verify --kernel both-alien` | 53.40 s | 49.41–59.26 s | 3,159 MiB | — | **100% (0 disagreements)** |

### 2. Lean `v4.36.0` `Init` Corpus (668 modules, 58,547 decls / 59,979 constants, 347.8 MB NDJSON 3.1.0)

| Configuration | Mean Wall (N=5) | Min–Max | Peak RSS | Speedup vs Official | Agreement |
| --- | ---: | ---: | ---: | ---: | ---: |
| Official kernel replay (`leanchecker --fresh Init`) | **28.73 s** | 28.62–28.87 s | 564 MiB | 1.00× | — |
| `tani/alien@13cd6274` (kernel-only) | **4.97 s** | 4.95–5.00 s | 2,559 MiB | **5.77× faster** | **100% (0 disagreements)** |
| `tani/alien@13cd6274` (`leanexport` + check) | **14.18 s** | 14.12–14.24 s | 2,559 MiB | **2.03× faster** | **100% (0 disagreements)** |
