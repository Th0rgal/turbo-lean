# `turbo-lean` Strategic Roadmap (`roadmap/ROADMAP.md`)

> **Canonical Status**: Base commit `559cef1` (PR #761). This document is the canonical **4-Program Strategic Roadmap** and **Step 0 Honest Inventory** for standalone `Th0rgal/turbo-lean`.
> **Companion Artifacts**: [`ARCHITECTURE_DECISIONS.md`](./ARCHITECTURE_DECISIONS.md) (5-layer architecture, subsystem stability, PR #761 `B1`–`B3`), [`OPEN_CHALLENGES.md`](./OPEN_CHALLENGES.md) (`TL-01`..`TL-20`), [`benchmarks/scoreboard.json`](../benchmarks/scoreboard.json) (machine-readable scoreboard), and [`VALIDATION_CONTRACTS.md`](./VALIDATION_CONTRACTS.md) (`V1`–`V5`).
> **Scope Note**: Native compiler/backend work (`LeanNative`, `LCNF → LNIR`, `lean-mlir`/`LNSym`/`sail-riscv-lean` bridges) lives in standalone [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native).

---

## 1. Step 0 Honest Inventory (Baseline `559cef1`)

Every capability and measurement is classified strictly under one of five statuses:
- `ACHIEVED` — Verified on committed receipts with zero open blocking correctness defects.
- `PARTIAL` — Working and measured, but gated by remaining performance floors, incomplete coverage, or trait-extraction debt.
- `NEGATIVE_RESULT` — Measured regression or non-improvement; recorded explicitly so future waves do not repeat dead ends.
- `OPEN_CORRECTNESS_OBLIGATION` — Soundness, provenance, or equivalence defect that blocks promotion out of `Experimental`/`Candidate`.
- `NEXT_MEASURABLE_OPPORTUNITY` — High-leverage, unexploited target backed by concrete bottleneck measurements.

| ID | Program | Status | Honest Assessment & Committed Evidence |
| :--- | :--- | :--- | :--- |
| **INV-01** | **A** | `ACHIEVED` | **Fast-local default build & incremental rebuild speedup**: `turbo-lean build` (`#751`) achieves **5.72× faster** foundational-touch incremental rebuilds than `lake_default` (`1.80 s` vs `10.28 s`, and **1.77×** even with `--audit`) and **25.89×** warm clean-worktree rebuilds vs `lake_default` (`0.93 s` vs `24.19 s`). Evidence: [`p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json), [`p5_cold_build_vs_lake_audited.json`](../benchmarks/p5_cold_build_vs_lake_audited.json). |
| **INV-02** | **A** | `ACHIEVED` | **Import-cone freshness cache & TLCP v1 32 MiB zstd pack shards**: Warm heavy `check` dropped **3.82×** (`436.4 ms → 114.1 ms`), no-op `build` dropped **7.23×** (`438.7 ms → 60.7 ms`), cold check improved **−13.65%** (`1209.5 ms → 1044.5 ms`), and dependency cones bundle into 32 MiB TLCP v1 shards (`#760`). Evidence: [`p4_h3_import_cone_cache.json`](../benchmarks/p4_h3_import_cone_cache.json). |
| **INV-03** | **A** | `PARTIAL` | **Cold build & warm-worktree floors vs Lake**: Fast-local `cold_build` is **0.96×** `lake_default` (`25.13 s` vs `24.06 s`, `+1.07 s` overhead, identical `652 MiB` RSS). Warm clean worktree (`0.93 s`) trails `lake_artifact_cache` (`0.12 s`) because `db.rs` copies and BLAKE3-verifies ~122 MiB instead of safe zero-copy/reflink materialization. Evidence: [`p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json). |
| **INV-04** | **B** | `ACHIEVED` | **Shared-RAM CoW Zygote pool**: `N=4` saves **73.4% RAM** (`warm_fresh_edit` p95 `15.09 ms`) and `N=8` saves **91.0% RAM** (`warm_fresh_edit` p95 `14.86 ms`), well under the `100 ms` p95 target with verified worktree isolation. Evidence: [`p5_cow_zygote_pool.json`](../benchmarks/p5_cow_zygote_pool.json). |
| **INV-05** | **B** | `PARTIAL` | **Untrusted subgoal-cut shard replay**: Sound kernel implication-chain verification landed (`#725`), but isolation still relies on keyword token filtering (`reject_cut_shard_effects`) rather than `bwrap` sandboxing ([#728](https://github.com/Th0rgal/turbo-lean/issues/728)). |
| **INV-06** | **C** | `ACHIEVED` | **Delta `tlpack` CI sync & fail-closed PR hygiene**: Delta `tlpack` cuts archive bytes by **96.97%** (`713.8 KB → 21.6 KB`) and blobs by **96.2%** with `lake --no-build` hydration in `122.3 ms`; negative-control axiom/sorry fixtures landed (`#759`). Evidence: [`p5_delta_tlpack.json`](../benchmarks/p5_delta_tlpack.json). |
| **INV-07** | **C** | `PARTIAL` | **Full-audit cold build overhead**: `turbo-lean build --audit` takes `36.84 s` vs `25.13 s` fast-local (`0.65×` `lake_default`, `1,578 MiB` RSS) due to full `Kernel.Environment.replay` + `KernelGate` cost across 189 modules. Evidence: [`p5_cold_build_vs_lake_audited.json`](../benchmarks/p5_cold_build_vs_lake_audited.json). |
| **INV-08** | **C** | `OPEN_CORRECTNESS_OBLIGATION` | **PR #761 (`559cef1`) Blocking Obligations `B1`, `B2`, `B3`**: (1) `B1`: Cached NDJSON warm hit checks only non-empty regular file (`alien.accepts(cached_ndjson)`), not cryptographic binding to requested snapshot + exporter; (2) `B2`: `winning.entry(rel).or_insert(path)` is not equivalent to Lean package-root search resolution and skips missing/non-UTF-8 entries; (3) `B3`: `VerificationReceipt` omits exporter digest, export format, resolved `.olean` closure digest, NDJSON digest, and partition manifest. |
| **INV-09** | **C** | `OPEN_CORRECTNESS_OBLIGATION` | **Proxy-scalar gap & monolithic Rust coupling**: `PolicyGates.lean`/`Spec.lean` verify Rust-supplied booleans/counts rather than structural data, while `dag.rs`, `freshness.rs`, `publish.rs`, `module_builder.rs`, and `pr_verify.rs` couple policy with host I/O. |
| **INV-10** | **D** | `ACHIEVED` | **Alternative kernel agreement & kernel-only speed**: `tani/alien@13cd6274` achieves **100% agreement (0 disagreements)** with **1.76×** kernel-only speedup on 28-mod `TurboLean` (`10.22 s` vs `18.03 s`) and **5.77×** on 668-mod `Init` (`4.97 s` vs `28.73 s`), with 4/4 security checks passing (`#755`). `con-leche` achieves 100% parity across 160 `Proofs/**` modules (`253,774` decls) and `31` audited bridge theorems. Evidence: [`alien_corpus_receipt.json`](../benchmarks/alien_corpus_receipt.json), [`h3_con_leche_native_receipt.json`](../benchmarks/h3_con_leche_native_receipt.json). |
| **INV-11** | **D** | `ACHIEVED` | **PR #761 (`559cef1`) warm NDJSON export avoidance & 29-mod compatibility**: Streaming + CAS-cached NDJSON delivers **1.68×** warm 28-mod `ci-verify` (`50.44 s` vs `84.83 s`), **2.53×** warm `Spec.lean` (`12.02 s` vs `30.42 s`), and unblocks full 29-mod multi-`main` partitioning (`59.15 s` warm, `88.92 s` cold parallel vs `exit 1` before). Evidence: [`phase1_cached_leanexport.json`](../benchmarks/phase1_cached_leanexport.json). |
| **INV-12** | **D** | `NEGATIVE_RESULT` | **PR #761 (`559cef1`) cold-path regression**: Cold streaming `ci-verify` (28-mod) was **+6.44% slower** (`90.30 s` vs `84.83 s`) and cold streaming `Spec.lean` was **+28.94% slower** (`39.22 s` vs `30.42 s`). **PR #761 is strictly a warm-only speedup, NOT cold acceleration.** Evidence: [`phase1_cached_leanexport.json`](../benchmarks/phase1_cached_leanexport.json). |
| **INV-13** | **D** | `NEGATIVE_RESULT` | **Partial `LeanNative` compilation of `con-leche` (`H3.4`)**: `con-leche-native` (1,388 native symbols / 2.76% of decls) ran at **0.93×** stock `con-leche` (`64.78 s` vs `60.37 s`) because hot kernel loops remained stock-linked. Evidence: [`h3_con_leche_native_receipt.json`](../benchmarks/h3_con_leche_native_receipt.json). |
| **INV-14** | **A / D** | `NEXT_MEASURABLE_OPPORTUNITY` | **Direct `.olean` ingestion & elaboration bypass**: Eliminating `lean4export` NDJSON serialization (`22.5 s`–`30 s` cold tax) via direct `.olean` reading (`TL-17`/`TL-18`/`TL-19`) and cold-path elaboration distillation/replay (`TL-06`) represent the largest uncaptured wall-clock gains. |

---

## 2. Four-Program Strategic Roadmap & Separate Scoreboards

Performance metrics are tracked in **four separate program scoreboards**, never collapsing `cold`, `warm`, `incremental`, `audited`, and `kernel_only` regimes into a single blended number. Full machine-readable data lives in [`benchmarks/scoreboard.json`](../benchmarks/scoreboard.json).

### Program A — Build & Elaboration (`TL-01`..`TL-07`)
**Mission**: Beat `lake` decisively on incremental and warm builds, reach `< 1.00×` parity (faster than `lake`) on cold builds, and replace monolithic build heuristics with certified scheduling and materialization slices.

| Metric / Workload | Regime | Current Champion | Reference Baseline | Ratio / Delta | Status | Receipt |
| :--- | :--- | ---: | ---: | ---: | :--- | :--- |
| Batteries 189-mod `cold_build` (fast-local, `-j4`) | `cold` | `25.13 s` (`652 MiB`) | `24.06 s` (`lake_default`) | `0.96×` (`+1.07 s`) | `PARTIAL` | [`p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| Batteries 189-mod `clean_worktree_warm_cas` | `warm` | `0.93 s` (`85 MiB`) | `24.19 s` (`lake_default`) / `0.12 s` (`lake_artifact_cache`) | `25.89×` vs default / `0.13×` vs artifact cache | `PARTIAL` | [`p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| Batteries 189-mod `large_rebuild_touch_foundational` | `incremental` | `1.80 s` (`472 MiB`) | `10.28 s` (`lake_default`) | **`5.72×` faster** | `ACHIEVED` | [`p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| Batteries 189-mod `large_rebuild_revert_warm_cas` | `warm` | `0.60 s` (`85 MiB`) | `10.28 s` (`lake_default`) / `0.12 s` (`lake_artifact_cache`) | `17.19×` vs default | `ACHIEVED` | [`p5_cold_build_vs_lake.json`](../benchmarks/p5_cold_build_vs_lake.json) |
| Import-cone cache `build_noop_leannative` | `warm` | `60.66 ms` | `438.67 ms` (`2d3e4a97`) | **`7.23×` faster** | `ACHIEVED` | [`p4_h3_import_cone_cache.json`](../benchmarks/p4_h3_import_cone_cache.json) |
| Import-cone cache `check_warm_heavy` | `warm` | `114.09 ms` | `436.38 ms` (`2d3e4a97`) | **`3.82×` faster** | `ACHIEVED` | [`p4_h3_import_cone_cache.json`](../benchmarks/p4_h3_import_cone_cache.json) |
| Import-cone cache `cold_path` check | `cold` | `1,044.48 ms` | `1,209.54 ms` (`2d3e4a97`) | **`-13.65%`** | `ACHIEVED` | [`p4_h3_import_cone_cache.json`](../benchmarks/p4_h3_import_cone_cache.json) |

**Key Next Challenges**: `TL-01` (cold build `< 23.0 s`), `TL-02` (invalidation closure), `TL-04` (certified DAG scheduler), `TL-05` (warm materialization `< 0.25 s`), `TL-06` (elaboration distillation), `TL-07` (verified CAS materialization).

---

### Program B — Multi-Agent Development (`TL-08`..`TL-11`)
**Mission**: Enable 8–32 concurrent autonomous proving/coding agents on a single workstation with `< 15 ms` warm edit-check latency, `> 90%` RAM sharing, sandboxed subgoal-cut fission, and token-minimal proof-state diagnostics.

| Metric / Workload | Regime | Current Champion | Reference Baseline | Ratio / Delta | Status | Receipt |
| :--- | :--- | ---: | ---: | ---: | :--- | :--- |
| CoW Zygote Pool `N=4` RAM savings | `warm` | `518 MiB` PSS (`73.4%` saved) | `1,951 MiB` unshared est. | **`3.76×` less RAM** | `ACHIEVED` | [`p5_cow_zygote_pool.json`](../benchmarks/p5_cow_zygote_pool.json) |
| CoW Zygote Pool `N=8` RAM savings | `warm` | `353 MiB` PSS (`91.0%` saved) | `3,902 MiB` unshared est. | **`11.06×` less RAM** | `ACHIEVED` | [`p5_cow_zygote_pool.json`](../benchmarks/p5_cow_zygote_pool.json) |
| CoW Zygote Pool `N=8` `warm_fresh_edit` p95 | `warm` | `14.86 ms` | `100.0 ms` target | **`6.73×` under budget** | `ACHIEVED` | [`p5_cow_zygote_pool.json`](../benchmarks/p5_cow_zygote_pool.json) |
| Untrusted subgoal-cut shard replay isolation | `audited` | Keyword gate + kernel replay (`#725`) | `bwrap` sandbox ([#728](https://github.com/Th0rgal/turbo-lean/issues/728)) | Sandbox pending | `PARTIAL` | [`ROADMAP.md`](../ROADMAP.md) |

**Key Next Challenges**: `TL-08` (CoW scaling `N=16..32`), `TL-09` (`bwrap` untrusted subgoal-cut fission), `TL-10` (fast counterexample & missing-hypothesis synthesis), `TL-11` (proof-state diff & MCP context compaction).

---

### Program C — Verification & `lean.ci` (`TL-12`..`TL-15`)
**Mission**: Provide cryptographically bound, zero-trust PR and CI verification receipts with minimal audited overhead, pure policy traits, and delta-pack CI cache hydration.

| Metric / Workload | Regime | Current Champion | Reference Baseline | Ratio / Delta | Status | Receipt |
| :--- | :--- | ---: | ---: | ---: | :--- | :--- |
| Batteries 189-mod `cold_build --audit` | `audited` / `cold` | `36.84 s` (`1,578 MiB`) | `23.94 s` (`lake_default`) | `0.65×` (`+11.71 s` vs fast-local) | `PARTIAL` | [`p5_cold_build_vs_lake_audited.json`](../benchmarks/p5_cold_build_vs_lake_audited.json) |
| Batteries 189-mod `large_rebuild_touch_foundational --audit` | `audited` / `incremental` | `5.73 s` (`767 MiB`) | `10.17 s` (`lake_default`) | **`1.77×` faster** | `ACHIEVED` | [`p5_cold_build_vs_lake_audited.json`](../benchmarks/p5_cold_build_vs_lake_audited.json) |
| Delta `tlpack` 1-file edit archive size | `incremental` | `21.6 KB` (`3` blobs) | `713.8 KB` (`79` blobs) | **`-96.97%` bytes** | `ACHIEVED` | [`p5_delta_tlpack.json`](../benchmarks/p5_delta_tlpack.json) |
| `lake --no-build` trace hydration (20 mods) | `warm` | `122.34 ms` hydrate / `174.78 ms` verify | Full rebuild | `exit 0` | `ACHIEVED` | [`p5_delta_tlpack.json`](../benchmarks/p5_delta_tlpack.json) |
| PR #761 `B1`/`B2`/`B3` NDJSON binding & receipt provenance | `audited` | 3 open defects (`B1`–`B3`) | Full cryptographic binding | Blocking Gate `G1` | `OPEN_CORRECTNESS_OBLIGATION` | [`ARCHITECTURE_DECISIONS.md`](./ARCHITECTURE_DECISIONS.md#adr-006-pr-761-559cef1-blocking-correctness-obligations-b1b3) |

**Key Next Challenges**: `TL-12` (close `B1`–`B3` fail-closed), `TL-13` (pure policy traits & structural `PolicyGates`), `TL-14` (reduce `--audit` cold replay overhead), `TL-15` (delta `tlpack` CI sync & transitive `@[csimp]` attestation).

---

### Program D — Alternative Kernel (`TL-16`..`TL-20`)
**Mission**: Deliver independent, fast, toolchain-compatible second-kernel verification (`con-leche` and `tani/alien`) with zero TCB expansion, direct `.olean` ingestion, and proved kernel primitives.

| Metric / Workload | Regime | Current Champion | Reference Baseline | Ratio / Delta | Status | Receipt |
| :--- | :--- | ---: | ---: | ---: | :--- | :--- |
| `Init` 668-mod `tani/alien@13cd6274` | `kernel_only` | `4.98 s` (`2,559 MiB`) | `28.73 s` (`leanchecker`) | **`5.77×` faster** (`0` disagreements) | `ACHIEVED` | [`alien_corpus_receipt.json`](../benchmarks/alien_corpus_receipt.json) |
| `Init` 668-mod `tani/alien` (`leanexport` + check) | `cold` | `14.18 s` | `28.73 s` (`leanchecker`) | **`2.03×` faster** | `ACHIEVED` | [`alien_corpus_receipt.json`](../benchmarks/alien_corpus_receipt.json) |
| `TurboLean` 28-mod `tani/alien` | `kernel_only` | `10.22 s` (`3,159 MiB`) | `18.03 s` (`ci-verify standard`) | **`1.76×` faster** (`0` disagreements) | `ACHIEVED` | [`alien_corpus_receipt.json`](../benchmarks/alien_corpus_receipt.json) |
| `TurboLean` 28-mod `ci-verify --kernel both-alien` (warm cached) | `warm` / `audited` | `50.44 s` (`1,694 MiB`) | `84.83 s` (pre-#761 buffered) | **`1.68×` faster** *(blocked by `B1`–`B3`)* | `PARTIAL` | [`phase1_cached_leanexport.json`](../benchmarks/phase1_cached_leanexport.json) |
| `TurboLean` 28-mod `ci-verify --kernel both-alien` (cold streaming) | `cold` / `audited` | `90.30 s` (`2,234 MiB`) | `84.83 s` (pre-#761 buffered) | **`+6.44%` slower** | `NEGATIVE_RESULT` | [`phase1_cached_leanexport.json`](../benchmarks/phase1_cached_leanexport.json) |
| `Spec.lean` `check --emit-olean --kernel alien` (warm cached) | `warm` | `12.02 s` (`851 MiB`) | `30.42 s` (pre-#761 buffered) | **`2.53×` faster** *(blocked by `B1`–`B3`)* | `PARTIAL` | [`phase1_cached_leanexport.json`](../benchmarks/phase1_cached_leanexport.json) |
| `Spec.lean` `check --emit-olean --kernel alien` (cold streaming) | `cold` | `39.22 s` (`981 MiB`) | `30.42 s` (pre-#761 buffered) | **`+28.94%` slower** | `NEGATIVE_RESULT` | [`phase1_cached_leanexport.json`](../benchmarks/phase1_cached_leanexport.json) |
| `TurboLean` 29-mod full multi-`main` `ci-verify --kernel both-alien` | `warm` / `cold` | `59.15 s` warm / `88.92 s` cold | `exit 1` (duplicate `main`) | Unblocked (`exit 0`) | `ACHIEVED` | [`phase1_cached_leanexport.json`](../benchmarks/phase1_cached_leanexport.json) |
| `con-leche --olean --verified --jobs=8` (160 `Proofs/**` mods) | `kernel_only` | `60.37 s` stock / `64.78 s` native (`0.93×`) | `leanchecker` timeout (`>1800 s` on 117 mods) | `0` mismatches (`253,774` decls); native `-7%` | `NEGATIVE_RESULT` *(native)* / `ACHIEVED` *(stock parity)* | [`h3_con_leche_native_receipt.json`](../benchmarks/h3_con_leche_native_receipt.json) |

**Key Next Challenges**: `TL-16` & `TL-17` (proved kernel primitives), `TL-18` (direct `.olean` reader for `alien` to eliminate cold `leanexport` regression), `TL-19` (live `con-leche` runtime integration), `TL-20` (differential kernel fuzzing & lockstep overhead).

---

## 3. Measurable Promotion Gates (`G0`–`G7`)

No subsystem or challenge candidate may be promoted from `Experimental → Candidate → Stable` without clearing its gate with committed, reproducible receipts:

| Gate | Name | Program(s) | Mechanical Exit Criteria |
| :--- | :--- | :--- | :--- |
| **`G0`** | **Step 0 Honesty & Baseline Lock** | All | Canonical `ROADMAP.md`, `ARCHITECTURE_DECISIONS.md`, `OPEN_CHALLENGES.md` (`TL-01`..`TL-20`), and `benchmarks/scoreboard.json` committed; `sync_docs_inventory.py --check` green; cold/warm/audited/kernel-only regimes strictly separated. *(Satisfied by this PR.)* |
| **`G1`** | **PR #761 Correctness Closure (`B1`–`B3`)** | C, D | `B1` (cryptographic snapshot+exporter binding on cached NDJSON), `B2` (exact Lean package-root resolution, fail-closed on missing/non-UTF-8), and `B3` (full `VerificationReceipt` provenance for `exporter_digest`, `export_format`, `resolved_olean_closure_digest`, `ndjson_digest`, `partition_manifest`) closed with negative/tamper tests (`TL-12`). |
| **`G2`** | **Policy Trait Extraction & Structural Gates** | A, C | Pure side-effect-free traits extracted from `dag.rs`, `freshness.rs`, `publish.rs`, and `pr_verify.rs`; zero new boolean-proxy `MetaGateSpec` theorems; structural Lean gates covering at least DAG step validity and cache-key canonicalization (`TL-13`). |
| **`G3`** | **Whole-Package Build Dominance vs Lake** | A | N=5 Latin-square Batteries receipt showing fast-local `cold_build <= 0.98×` `lake_default` (`< 23.6 s`), `clean_worktree_warm_cas <= 0.25 s`, and `large_rebuild_touch_foundational >= 6.0×` faster than `lake_default`, with `0` CAS integrity regressions (`TL-01`, `TL-05`). |
| **`G4`** | **Multi-Agent CoW & Sandboxed Fission** | B | `bwrap` shard replay replaces keyword gate (`#728`, `TL-09`); `N=16` CoW Zygote pool maintains `>= 90%` RAM savings and `warm_fresh_edit` p95 `<= 20 ms` (`TL-08`); `0` cross-worktree leakage. |
| **`G5`** | **`lean.ci` Audited Speed & Hygiene Sovereignty** | C | Audited `cold_build --audit` overhead reduced by `>= 30%` relative to `36.84 s` baseline (`<= 33.3 s`, `TL-14`); transitive `@[csimp]` attestation bound into CAS keys & `VerificationReceipt` (`TL-15`); delta `tlpack` CI sync passing end-to-end negative tests. |
| **`G6`** | **Alternative Kernel Cold/Warm End-to-End Parity** | D | Direct `.olean` ingestion eliminates the cold `+6.44%` / `+28.94%` `leanexport` tax (`cold <= 1.00×` standard on 28-mod `TurboLean`, `TL-18`); live `--kernel con-leche|both` runs over real mmap'd `.olean` with `0` disagreements and `>= 31` audited bridge theorems (`TL-19`). |
| **`G7`** | **Certified Vertical Slices Promoted to `Stable`** | A, C, D | All 3 certified vertical slices — `TL-04` (certified DAG scheduler), `TL-07` (verified CAS materialization) or `TL-02` (invalidation closure), and `TL-16`/`TL-17` (proved kernel primitive) — discharged with `0 sorryAx`, `0` nonstandard axioms, `audit-spec --policy strict-proofs`, and `>= 1` mutant-kill regression per slice. |
