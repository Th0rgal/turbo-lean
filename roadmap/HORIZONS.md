# Sequencing and work graph (`roadmap/HORIZONS.md`)

> **Scope**: the order in which the goals in [`GOALS.md`](./GOALS.md) are worked, as a dependency graph of leaf items that agents can take in parallel. It adds no theorem contract and changes none in [`VALIDATION_CONTRACTS.md`](./VALIDATION_CONTRACTS.md). Facts are from `main` at `94dbd70` (2026-11-15), reconciled to `main` at `fddf22c` (2026-11-16) by R0, then to `main` at `33810f5` (2026-11-16) by R0d (graph–table reconciliation, S3a/HY1/C4x marked done, unresolved parent splits encoded), and from sources linked inline; they are point-in-time.

Source: Thomas's roadmap note of 2026-11-14 (prove Lean → IR first; build faster, hypothesis: pure-Lean kernel compiled by `LeanNative`, GPU if it pays; accelerator plugins last), then a feasibility review of the code and of published results on 2026-11-15. The review changed two of the three ideas; what changed is said where it applies.

| Horizon | Outcome | Status of the original idea |
| :--- | :--- | :--- |
| **H1** | One proven path from `LCNF` to `LNIR` for first-order code with calls and recursion, with a measured coverage number. | Kept, with a smaller exit. Compiling the pure-Lean kernel moves to H3. |
| **H2** | Faster agent loop and builds, measured end to end. | Kept. The native kernel and the GPU are no longer the levers. |
| **H3** | Runtime objects, closures, a native kernel as benchmark, accelerator plugins, remaining backends. | Kept; `con-leche-native -O3` hybrid binary built (`1,179` LNIR symbols, `0/253,133` mismatches). |
| **H4** | Sub-second MCP agent loop, `lean-native` >93% coverage & certified-opt runtime gate, per-release `proved` vs `compiled` TCB accounting, and multi-arch / Lean Sys / Lean UI scope expansion. | Added (Phase 4 big-picture milestones; every target carries an explicit exit gate or honest closeout rule). |

---

## What the review found

### The compiler (read from the code)

- **What is proved.** `lowerRealLCNFDecl_sound` (`Proofs/RealLCNFBridgeProofs.lean`): if lowering succeeds and the source evaluation succeeds, the `LNIR` evaluation gives the same result at the same fuel. It is about the function the driver calls, not a model of it.
- **What that covers.** One declaration at a time, no user calls, no recursion, scalars, flat tuples and small non-recursive inductives. A call to another user function is lowered, but the source semantics returns `unsupportedCall`, so the theorem says nothing about any declaration that makes one.
- **What surrounds it unproved.** About 1,100 LOC of `BridgeHelpers.lean` run before and after the proved function (context building, type lowering, an `LCNF` rewrite, post-passes). A second lowering (`lowerPureCode`, a `partial def`) was taken when a declaration had no impure form and had no proof at all; rung L1 deleted it, so `lowerRealLCNFDecl` is now the only lowering callee (the matrix's `lowered_unproved` constructs fell from 4 to 2). About 250 LOC of helpers were dead.
- **The source semantics is not independent.** `RealLCNFSemantics` imports the lowerer's file and shares its layout and type-lowering definitions.
- **The IR lacks the concepts, not only the lowering.** `evalCode` has no function environment; `Val` has no closure, big `Nat`, string or array of objects; `LNIRCode` has no join point or general loop. The LLVM driver refuses any reference-counted inductive.
- **Consequence.** `con-leche` uses recursive inductives, big `Nat`, arrays, hash maps, strings and `IO`. None of its declarations would lower today (its sources are pinned, not vendored, so this is inferred from its README).

### Build time (from published numbers)

- **The kernel is a small share.** The one full-Mathlib profile found gives typeclass inference 36.5%, `simp` 15.4%, kernel checking 4.7% ([Zulip, undated](https://leanprover-community.github.io/archive/stream/287929-mathlib4/topic/Ways.20to.20speed.20up.20Mathlib.html)). No authoritative 2026 breakdown was found.
- **Fast kernels already exist and ship.** Lean v4.35 bundles `con-leche`, `lean4lean` and `nanoda` behind `lake check --paranoid`. On Mathlib, `con-leche` reports 0.69× the official kernel's instructions and 100 s wall on 8 workers ([PERF.md](https://github.com/leanprover/con-leche/blob/master/PERF.md)).
- **Upstream already parallelizes.** Proof bodies, kernel checks and compilation run in parallel within a file; the module system stops private changes at the file boundary; Lake has a content-addressed remote cache ([FRO talk, 2026-04-24](https://lean-lang.org/presentations/20260424_INRIA/)). Still open upstream: incremental elaboration state on disk, starting downstream builds early.
- **GPU.** No result was found for GPU type checking or proof checking. The credible GPU results nearby are in optimization search (e-graph extraction), not checking.

### Verified compilers (from the literature)

- No mechanized semantics of `LCNF` exists upstream, and the code generator still changes every release. The source semantics is ours to define and to test.
- No verified compiler from a functional language with closures and reference counting to LLVM was found. Mechanized soundness of Lean-style reference counting (`reset`/`reuse`) appears to be open; the published proofs are on paper.
- Single-pass semantic-preservation proofs written by agents are demonstrated at the scale of one pass (CertiCoq ANF, about 7,800 lines, [arXiv 2602.20082](https://arxiv.org/abs/2602.20082)).

---

## H1 — One proven path, first-order code

```
LCNF.Decl ──lowerRealLCNFDecl──► Except Unsupported LNIRDecl      (one function)
                    │
                    └─ Unsupported ─► stock Lean backend for that declaration
```

Rules: one lowering function; what the proof does not cover returns `Unsupported` and is compiled by the stock backend; a helper the proved path does not need is deleted in the same PR; backends other than LLVM are an *unverified tier* and get no features until H3.

| Rung | Outcome | Why it is a rung |
| :--- | :--- | :--- |
| **L1 Single path** | The pure lowering and dead helpers are gone. The theorem is stated for the context the driver builds, with no unproved post-pass (each one is proved, validated by a proved checker, or removed). | Today's theorem holds under hypotheses nobody checks. |
| **L2 Calls** | Both semantics take a function environment. Non-recursive calls between declarations are proved. | Without it the theorem is empty for almost all real code. |
| **L3 Recursion and loops** | Fuel-indexed calls; `LNIR` gets a join-point / loop construct that replaces inlining a join point at every jump. Self and mutual recursion proved. | Needs the theorem statement redesigned, not one more case. |

**Exit of H1**: L1–L3 merged, the statement hash-pinned, and a generated coverage number (share of `Batteries` declarations that lower through the proved path, and the rejection that stops each of the rest).

**Status (W2-Compiler-H1, 2026-11-28)**: `H1.1`, `H1.F`, `L1`, `L2`, `L3` and `H1.4` are implemented on the W2 branch stack. `SpecLocked.lean` is pinned at sha256 `1139c286dd53ddd9aa63f599f24c6d286836f88e2c2f27fa96d5ce4ec7a93970`; ten lowerer mutants are kernel-refuted (`*_killed` in `Proofs/H1/`) and gated by `scripts/contract.d/35_h1_mutant_matrix.sh`; the coverage ratchet (`H1_COVERAGE_RATCHET` in `scripts/lcnf_coverage.py`) is published as `benchmarks/h1_coverage_ratchet.json`. These gate scripts and artifacts were removed from this repository in the `lean-native` split cleanup (`#665`). The exit still waits on the external `Batteries` corpus (`H1.0b`), which stays `unknown`.

Reliability measures that go with it:

- **A written trusted base** (`docs/TRUSTED_BASE.md`): Lean's kernel, the `LCNF` semantics, the `LNIR` semantics, the LLVM printer, LLVM, the Lean runtime.
- **The source semantics is tested against Lean itself** (differential interpreter test) and its definitions are separated from the lowerer's.
- **The theorem's shape is stated honestly**: forward simulation on successful runs. A second statement (a source error is never turned into a result) is a later leaf.
- **Mutants** of the lowerer and of the statement must be killed by the proof or by the differential test.

---

## H2 — Faster, measured

Turbo-lean's users are agents running `check` on one declaration thousands of times. That loop, not a cold Mathlib build, is the number to move.

| Order | Work | Basis |
| :-- | :--- | :--- |
| 1 | **Make timing true** (`#408`: phases cover ≥ 90% of wall) and pin a benchmark. Re-measure the open performance issues; several may be fixed already. | Nothing below can be judged without it. |
| 2 | **Stop redoing work**: host-effect taint, import rebuilds, closure purges, tree copies (`#407`, `#433`, `#434`, `#438`–`#442`). | Diagnosed waste on every call. |
| 3 | **One resource budget that reaches every worker** (`#435`, `#437`, `#443`), then parallel replay under it. | Parallelism is bounded by RAM. |
| 4 | **Skip elaboration on warm hits** with CAS proof replay (`#452`), after measuring its hit rate on real edit sequences. | Elaboration is the dominant phase. |
| 5 | **Use the bundled kernels** for `--kernel both` and `auto`, with `--jobs`. | Replaces "compile our own kernel for speed". |
| 6 | Elaboration reuse upstream has not shipped (on-disk incremental state, early downstream start). | Only after 1 shows where cold time goes. |

**Changed from the note**: a native `con-leche` is not a speed lever (kernel ≈ 5% of build time, and faster kernels already ship). It stays in H3 as a compiler benchmark. **GPU** is reduced to one measurement (H2.G): the share of loop time in batched hashing or closed decidable evaluation. Under 10% and it closes.

Every H2 leaf carries a before/after on the pinned benchmark; a change that does not move it is reverted.

**H2 / MCP5 status (DO-NOT-SHIP, measured).** The persistent MCP session-pool experiment (`origin/h2-mcp-5-sessions`) was measured against the benchmark gate and recorded `ci_low = 0.0`, `gate.pass = false`; per the H2 non-regression rule, no PR was shipped.

---

## H3 — Later

In dependency order: recursive inductives with real reference counting, enabled in LLVM (a mechanized soundness proof of `reset`/`reuse` on a core calculus would be a result of its own); runtime objects (`Nat`, `Array`, `String`, external `Init` calls), where the trusted base is really decided; closures and partial application; `IO`. Then `con-leche` compiled natively, as the standing benchmark and as a second kernel that re-checks the compiler's proofs.

**H3.1 Slice 1 status (`#568`, recursive inductives on stock Lean's expanded path).** Recursive and mutual heap ADTs (`List`-shaped, binary trees, a `ConLeche.Expr`-style ADT, a mutual pair) now lower from the real `expandResetReuse` output (`isShared`, `oset`/`sset`/`setTag`, `del`) through `eval-lcnf` and the opt-in LLVM gate (`--allow-rc-adt-llvm`). Evidence: `verification/h31-recursive-corpus/H31Rec.lean` (19 decls, 0 mismatches in `eval-lcnf`, a caller-side ownership-balance check, 3 heap mutants killed) and `scripts/h31_native_differential.py --self-test` (native vs stock Lean under ASan/UBSan/LSan, 3 seeded LLVM mutants killed). Only self-call-only declarations count as proved (`lowerRealLCNFDecl_sound_rt`); in-group calls to other declarations stay `lowered_unproved` and the c1 cap stays at 2582. Deferred to Slice 2: whole-module shared-context lowering, raw `reset`/`reuse`, and the atomic-RC release path (the opt-in LLVM release `lean_native_dec_obj` is single-threaded only).

**H3.1–H3.3 merged leaves (7 leaves + RC helper fix).** Landed on `main`: `H3.1` (`#568`, recursive inductives RC bridge, LLVM `rc-adt` gate & ASan/UBSan/LSan differential), `H3.2-A2` (`#539`, partial `HashMap` lowering refining `Std` `Raw₀`), `H3.2-N2` (`#556`, `Nat`-to-`UInt64`/`USize` runtime conversions & soundness proofs), `H3.2-S2` (`#558`, `String` UTF-8 position ops, soundness proofs & native/LNIR differential gate), `H3.2-X` (`#564`, total fail-closed `Init` external call classifier, bridge wiring & `con-leche` census), `H3.3-C2` (`#565`, closure/PAP arity & `apply_m` completion, soundness proofs & 6 mutant kills), `H3.3-IO2` (`#561`, `IO` error handling, exit codes & soundness proofs), plus `#567` (disambiguating `rcAfter` between `StringPos` and `ArrayRuntime`). Wiring the proved H3.2/H3.3 runtime-table fragments into `RealLCNFBridge` remains open.

**H3.4 status (con-leche: `#538` scalar differential gate + `#575` lowering benchmark & second-kernel self-check).**
- *Scalar differential oracle & CI gate (`#538`, `scripts/h3_con_leche_native_diff.py`, `docs/H3_RUNTIME_OBJECTS.md` §6)*: pinned `con-leche@501589f5` scalar slice passes `eval-lcnf` on `ConLeche/Frontend/Scan/Fast.lean` (3/3 decls) and `ConLeche/Kernel/Expr.lean` (7/7 decls) with 0 mismatches, matches stock Lean on 198/198 native LLVM lines, and kills 10/10 emitted-LLVM mutants (with `EvalLCNFCLI` explicitly rejecting builtin `Nat`/`Int` from `rcAdt`).
- *Full `exe_closure` lowering benchmark & second-kernel self-check (`#575`, `benchmarks/h3_con_leche_lowering.json`, `scripts/h3_con_leche_lowering.py`, `docs/H3_RUNTIME_OBJECTS.md` §6.1)*: across all 124 `exe_closure` modules, 41,578 LCNF declarations (14,415 without generated `NatOpPins` → 106 proved, 1,175 `lowered_unproved`, 13,036 rejected, 96 `mutual_cycle`, 2 timeout; 42 of 1,875 source declarations fully lowered). Native build: **blocked** (`build-exe` fails closed on `unsupported string literal`; the H3.2 family lowerings are not yet wired into `RealLCNFBridge`). Second kernel: stock `con-leche --verified` accepts all 117 `Proofs/` `.olean`s (244,764 decls, 45.5 s); truncated-`.olean` and `debug.skipKernelTC` false-theorem mutants killed (`benchmarks/h3_con_leche_native_receipt.json`).

Accelerator plugins start once there is a benchmark to rank them: untrusted search proposes a rewrite together with a certificate (a rewrite sequence, as proof-producing e-graphs do), a proved checker disposes, telemetry picks what to write, and a pass that does not move the benchmark is deleted. The remaining backends and upstream bridges (`G3.3`, `G4`) follow, in the order telemetry says they are used.

**H3.5 status (`#571`, certified accelerator runner; 0 passes kept).** `runAccelCode` (`Transform/AccelCatalog.lean`) gates every scalar `letBind`, `customScalar` kernel and `seqFor` loop-body site through the proved `checkClaim`; `runAccelCode_sound` holds for every proposer, including a lying one, and `mkAccelPass` wraps it as a `.verifiedKernelProof` pass. Six tampered-certificate mutants (out of range, swapped, truncated, wrong rule, forged target, forged shift) are rejected inside a loop body (`H3AccelRewriteTests`). Measured after the default pipeline (`scripts/bench_h35_accelerators.py`, 21 paired trials, A/A control): only `fma_split`/`deep_local` fire, at 2 sites; they change 14 LLVM IR lines and no machine code, and every kernel stays inside the A/A band (±1.85%). Neither is added to `defaultPasses` (`benchmarks/h3_5_accelerators.json`).

---

## H4 — Big-Picture Milestones (MCP, `lean-native` Coverage & Speed, TCB Reduction, Scope Expansion)

Phase 4 elevates the measured H1–H3 foundations into four explicit release-gated milestones:

| Milestone | Target | Measured Baseline | Exit Gate / Honest Closeout Rule |
| :--- | :--- | :--- | :--- |
| **H4.1 — MCP Sub-Second Agent Loop** | `turbo-lean` MCP server (`crates/turbo-lean/src/mcp.rs`) delivers `< 100 ms` warm `check`/feedback loops on light and heavy cones. | **P4-H1** (`benchmarks/p4_h1_setup_git_cache.json`, pending P4-H1 merge): warm `check_warm_ir_types` `575.5 ms → 79.6 ms` (`7.23×`, 95% CI `[7.21×, 7.28×]`, Wilcoxon `p = 1.91e-6`, `0` `lake query`/`lean --githash` spawns, `100%` parity); `check_warm_heavy` `916.0 ms → 416.7 ms` (`2.20×`); `build_noop_leannative` `934.9 ms → 435.7 ms` (`2.15×`). `MCP5` session-pool experiment remains closed DO-NOT-SHIP (`ci_low = 0.0`). | Land **P4-H3** heavy-cone freshness/shared-memory cache (`shm_cache.rs` + `freshness.rs`) and wire P4-H1/P4-H3 caches behind MCP `turbo_check` / `turbo_agent_step` / `turbo_audit_spec` with paired A/B benchmarks (`p < 0.01`, `100%` output parity, fail-closed invalidation). |
| **H4.2 — `lean-native` Coverage (>93%) & Certified Optimization Runtime Gate** | Push `con-leche` source declaration coverage past `95%` (beyond `92.9%`) and either demonstrate a statistically significant runtime speedup from certified optimizations or publish an evidence-backed closeout receipt explaining why not. | **Coverage** (`benchmarks/h3_con_leche_lowering.json`): `1,742 / 1,875` (`92.9%`) source computational decls `fully_lowered` (`41,431 / 41,578` LCNF decls; `14,268 / 14,415` ex-pin-tables; `0` `mutual_cycle`, `0` `timeout`, `147` rejected: `erased_arg` 97, `non_scalar_object` 36, `external_call` 7, `other` 4, `closure_pap` 3). **Native binary** (`benchmarks/h3_con_leche_native_receipt.json`): `1,179` LNIR native symbols (`6.59%` of non-pin decls), `0/253,133` parity mismatches (`0.99×` wall parity vs stock). **H3.5-P1b** (`benchmarks/h3_5_code_rewrite.json`): certified `pairCancel` (`CodeRefinesRc` via `HeapState.RcEquiv`) fired on `8` real sites across `7` functions (`-197` x86_64 insns at `-O3`, `-776` B, `0/254,607` mismatches), but wall delta (`+0.285%` `@1`, `-0.178%` `@8`) stayed inside the `3.072%` A/A noise band (`defaultPasses` kept clean). | 1. Clear remaining lowering rejections (`147` decls) past `95%` source coverage.<br>2. Clear the **top-4 native-emission CPU/ABI blockers** (`untagged_scalar_to_ptr_coercion`: `1,816`, `abi_param_mismatch`: `1,698`, `ctor_scalar_layout_abi`: `544`, `lnir_code_size_budget`: `117`) and enable **H2 Bitcode-LTO** across LNIR + runtime shim + stock objects so hot kernel loops run in LNIR with cross-module inlining.<br>3. Re-measure certified RC/allocation passes under A/A + paired A/B: wire into `defaultPasses` only if speedup exceeds the A/A noise band; otherwise publish a documented closeout receipt quantifying the LLVM `-O3` + runtime parity ceiling. |
| **H4.3 — TCB Reduction & Per-Release Proof Accounting** | Report `proved` (`fully_proved`) vs `compiled` (`lowered` / `native_symbols`) on every release (aligned with `#608`), while shrinking unverified string emitters and shim surface. | On `con-leche`: `1,742 / 1,875` (`92.9%`) source decls are `fully_lowered` (`compiled`), whereas only `112 / 1,875` (`6.0%`) are pure-leaf `fully_proved` and `273 / 1,875` (`14.6%`) are `fully_proved_with_lib` (`35,344 / 41,578` LCNF decls are `lowered_unproved` due to cross-declaration calls). `Backend/LLVM.lean` remains an unverified string emitter; `CertChecker` now enforces elaboration-checked `Lean.Name` theorem refs. | Release CI publishes both `compiled` and `proved` (`fully_proved` + strict transitive closure once whole-module `FuncsRel` lands) counts with fail-closed ratchets in `benchmarks/` and `docs/TRUSTED_BASE.md` §9; no release may report `compiled` coverage without its paired `proved` share. |
| **H4.4 — Scope Expansion (Multi-Arch `LeanNative`, Lean Sys, Lean UI)** | Expand beyond Linux `x86_64` compiler benchmarks to multi-architecture native targets and verified systems/UI stacks. | Linux `x86_64` is the only end-to-end native CI target today; upstream ISA bridges exist in `verification/lnsym-bridge/` (ARM64) and `verification/sail-riscv-bridge/` (RV64), and `LeanSys.*` C-ABI gates (`26 leansys_*` exports) are partially wired. | 1. **Multi-arch `LeanNative`**: `arm64`/macOS Apple Silicon and `RISC-V` RV64 builds + 3-way differential conformance (building on the `awsmadi` portability PRs and `LNSym` / `sail-riscv-lean` bridges).<br>2. **Lean Sys**: `Th0rgal/lean-sys` (`Mmap`, `Store`, `Http`, `Scan`, `Par`) compiled and conformance-checked as a first-class `C2` target.<br>3. **Lean UI**: verified reactive/native UI primitives and cross-platform layout/rendering runtime compiled via `LeanNative` with zero-TCB platform backends and differential parity gates. |

---

## Work graph

Leaves are sized to one PR and one owner; the table below is the count of record: 47 rows — 44 leaves plus the three unresolved split parents `H1.0`, `M1` and `S3b`, which are umbrellas over their child leaves and are not takeable as single PRs. *RO* means a read-only measurement or feasibility step comes first.

```mermaid
flowchart LR
  subgraph Unblock
    R0[R0 roadmap truth pass]
    S1[S1 split module_builder.rs]
    S2[S2 split zygote.rs + lake_build.rs]
    S3a[S3a split BridgeHelpers.lean]
    S3b[S3b split ZygoteWorker.lean + Rust embed]
    S3bE[S3b-E embed tests + pin]
    S3bM[S3b-M pure Lean move]
    HY1[HY1 contract script fragments]
    P8[P8 Git fails loudly]
    A1[A1 strict audit_spec TOML]
    A1 --> A2[A2 kernel-backed witness]
    A1 --> A1j[A1j strict audit_spec JSON]
    S1 --> L299[L299 lakefile parser fixtures]
    G1b[G1b OLEN model theorems]
    C2x[C2x nightly C2 conformance]
    C4x[C4x nightly alias fuzzing]
  end
  subgraph H2
    M0[M0 true phase timings] --> M1[M1 pinned bench + re-triage]
    M0 --> M1a[M1a provenance schema]
    M1a --> M1c[M1c PFR failure classes]
    M1c --> M1
    M1 --> M1b[M1b noise narrowing]
    M1 --> P1[P1 no redone work]
    S1 --> P1
    S2 --> P1
    S2 --> P2[P2 standalone re-check]
    S2 --> P3[P3 one budget]
    S2 --> P5[P5 daemon eval identity]
    S2 --> P6[P6 snapshot leases]
    S1 --> P7[P7 build scope]
    S1 --> P10[P10 content-hash freshness]
    M1 --> P4[P4 identity probe]
    P3 --> H23[H2.3 parallel replay]
    M1 --> G2a[G2a replay hit rate] --> G2b[G2b replay on by default]
    S2 --> G2b
    M1 --> H2G[H2.G GPU share]
    P9[P9 land csimp scan + policy first] --> G1a[G1a csimp in cache keys]
    P9 --> G1c[G1c auto selects bundled kernel]
  end
  subgraph H1
    H10[H1.0 coverage matrix]
    H10aV[H1.0a-V results schema gate] --> H10aS[H1.0a-S IR-failure honesty]
    H10aS --> H10b[H1.0b external corpus]
    H10b --> H10
    H10 --> HF[H1.F freeze statement]
    H11[H1.1 semantics vs Lean] --> L1[L1 single path]
    S3a --> L1
    H10 --> L1
    H10 --> C1x[C1x corpus to 250]
    L1 --> L2[L2 calls]
    HF --> L2
    L2 --> L3[L3 recursion + loops]
    L3 --> H14[H1.4 mutants + pin]
  end
  H14 --> H3[H3 ladder]
  S2 --> S3b
  S2 --> S3bE
  S3bE --> S3bM
  S3bM --> S3b
  S3b --> P9
```

| id | Outcome | Owns | Needs | Accept | Size |
| :-- | :--- | :--- | :--- | :--- | :-- |
| **R0** | Roadmap says what is true (stale items below); `docs/TRUSTED_BASE.md` | `roadmap/*.md` | – | `sync_docs_inventory.py --check` | S |
| **HY1** *(done `#471` `33810f5`)* | Contract script split into per-milestone fragments, so proof PRs stop colliding. Done: the gates were split into `scripts/contract.d/` (11 per-gate fragments); the runner kept the preamble and final summary line verbatim, and `scripts/test_contract_script_shape.py` pinned the shape; these scripts were later removed from this repository in the `lean-native` split cleanup (`#665`) | `scripts/contract.d/` | – | `verify_roadmap_contract.sh` output unchanged | S |
| **S1** *(done `#463` `fddf22c`)* | `module_builder.rs` (43k LOC) split: dag / freshness / host-effects / publish. Done: the code now lives in `crates/turbo-lean/src/module_builder/{dag,freshness,host_effects,publish}.rs` | that file | – | `cargo test --locked`, no public API diff | L |
| **S2** *(done `#464` `74fd8e9`)* | `zygote.rs` (17k) and `lake_build.rs` (15k) split by concern. Done: the code now lives in `crates/turbo-lean/src/zygote/{audit,budget,closure,daemon,dispatch,worker}.rs` and `crates/turbo-lean/src/lake_build/{build,cache,env,freshness,impact}.rs` | those files | – | same | L |
| **S3a** *(done `#468` `af3ae66`)* | `BridgeHelpers.lean` split by construct / command. Done: the helpers were split into `lean/LeanNative/IR/BridgeHelpers/{TypesAndSigs,RealBridgeCtxAndSlices,DeclIngestAndValidation,ScalarDagAndJoinPoints,StateAndIntrinsics,HeapAndConstructors}.lean`, pinned by `lean/LeanNative/Tests/BridgeHelpersSplitPin.lean`; this module was later removed from this repository in the `lean-native` split cleanup (`#665`) | `lean/LeanNative/IR/BridgeHelpers.lean`, new files under `lean/LeanNative/IR/BridgeHelpers/` | – | contract script; axiom-audit counts unchanged | M |
| **S3b** | `ZygoteWorker.lean` split by construct / command. Unresolved split parent, encoded as `S3b-E` → `S3b-M` (sequential, same paths; embed tests before any move). `#473` (`9e398713`, merged) landed the pin and the first by-command split — `ZygoteWorker/{Env,KernelAudit,Wire}.lean` — `#535` (`1d75247f`, merged) added `ZygoteWorker/NearMiss.lean`, `#681` (`c0dc9d3c`, merged) added `ZygoteWorker/ProvedRuns.lean`, and the remaining command moves are `S3b-M` | `lean/TurboLean/ZygoteWorker.lean`, its new submodule files, `zygote/worker.rs` (embed + compile list; shared with H2.3 — do not run in parallel) | S2 S3b-M | contract script; axiom-audit counts unchanged; test that the zygote binary builds from the embedded sources | M |
| **S3b-E** | Embed-side split contract before any move: the embed manifest, cache-key hash inputs, scratch writes and `lean -c` compile list in `zygote/worker.rs` are tested against the embedded sources on the unsplit file; the `#473` pin (`lean/TurboLean/Tests/ZygoteWorkerSplitPin.lean`) is the starting point, not completion | `crates/turbo-lean/src/zygote/worker.rs`, `lean/TurboLean/Tests/ZygoteWorkerSplitPin.lean` | S2 | embed manifest / cache-key / hash-input / scratch-write / compile-list tests green on the unsplit file; the `#473` pin kept | M |
| **S3b-M** | The pure Lean command move into submodules, with the embeds kept synchronized (same paths as `S3b-E` plus the new Lean submodule files) | `lean/TurboLean/ZygoteWorker.lean`, its new submodule files, plus the `S3b-E` paths | S3b-E | the `S3b` parent's accept: contract script; axiom-audit counts unchanged; the zygote binary builds from the embedded sources | M |
| **M0** *(done `#461` `8a1d67d`)* | `#408`: phase timings cover ≥ 90% of wall | `phase_timing.rs` (new) | – | test asserts the sum | M |
| **M1** *RO* | Pinned benchmark (`Batteries`, `PFR`), baseline JSON; re-triage `#407`–`#443`; close `#371`. Decision recorded here and on P1: M1 is accepted on the `Batteries` workload alone, and the `PFR` workload is turned on by P1. Unresolved split parent: provenance schema hardening (`M1a`) then PFR failure-class hardening (`M1c`), sequential child leaves on the same paths; `M1b` (statistical noise narrowing) stays after complete `M1` — do not conflate. `M1` resolves only when both `M1a` and `M1c` are reviewed and green | `scripts/bench_check_loop.py` | M0 M1c | script exits 0, JSON committed | M |
| **M1a** *(done `#465` `f390df0c`)* | Provenance schema hardening, landed in `#465`: the baseline must state `turbo_lean_dirty` as an explicit boolean `false` — missing, null or a string fails — and a malformed baseline is never compared against | `scripts/bench_check_loop.py`, `scripts/test_bench_check_loop.py` | M0 | the 114 tests stay green plus malformed-marker regressions: `--validate-only` fails on a missing, null or non-boolean `turbo_lean_dirty` | S |
| **M1c** | PFR failure-class hardening, same paths, strictly after `M1a`: a stale lock must not be reported as a stale-import block; expected-vs-actual import errors are narrowed; the full stub check reports an unrelated failure as exit 4 | `scripts/bench_check_loop.py`, `scripts/test_bench_check_loop.py` | M1a | a regression per class: stale lock ≠ stale-import block, narrowed expected/actual import errors, unrelated full-stub failure exits 4 | M |
| **M1b** | Statistical noise narrowing on the pinned benchmark; stays after complete `M1` (both `M1a` and `M1c` reviewed and green), not part of `M1a`/`M1c`. Landed in `#518` `d6876d4`; gated on complete `M1`, so not marked done while `M1c` is open. Landed: per-cell robust bands (median/MAD/IQR) narrow the paired verdict from the flat per-mode tolerances (`MIN_REL_TOLERANCE`: 20% cold, 10% warm) — a delta is significant only when its magnitude relative to the baseline median exceeds max(1.0%, 2 × the larger rel MAD), with ≥ 3 runs per side (else `insufficient_samples`, exit 1, never a pass). Narrowed bands, derived offline by `--noise-report` from the committed baseline's measured runs (host `uruk`, 5 trials × 15 cells, no re-measurement), max/median `noise_band_pct` per mode: `cold_no_daemon` ±1.0% / ±1.0%, `warm_cache_hit_daemon` ±7.129% / ±2.923%, `warm_edited_proof_daemon` ±4.903% / ±1.494%. Evidence: `benchmarks/h2_m1b_noise_band.json` (per-cell median/MAD/Q1/Q3/IQR and bands), pinned to the baseline by `test_committed_noise_band_artifact_matches_baseline`; `--compare-json` applies the rule and `compare_run` carries an informational `noise` sub-verdict. The bands are within-run noise only: between-run drift (up to ~13% cold) stays covered by the M1 gate's `MIN_REL_TOLERANCE`, which remains authoritative for exit codes | `scripts/bench_check_loop.py` | M1 | narrowed bands recorded here with their evidence | S |
| **P1** | No redone work on a warm hit (`#407` `#433` `#434` `#438`). Decision recorded here and on M1: M1 is accepted on the `Batteries` workload alone, and the `PFR` workload is turned on by P1 | `module_builder/host_effects.rs` | S1 S2 M1 | bench: zero `lake --no-cache` on warm hit | L |
| **P2** *(done `#488` `ee22e5f3`)* | Standalone re-check: no tree copy, budgeted timeout, `.ir` included (`#440`–`#442`). Done: same-FS staging, the module-timeout budget and `.ir` merge landed in `#488` with per-clause regression tests | `lake_build/freshness.rs` | S2 | three regression tests | M |
| **P3** *(done `#485` `25e38772`)* | One budget object reaches all workers (`#435` `#437` `#443`). Done: the budget object, its env export and the `eval --timeout-ms 0` fix landed in `#485`; per-worker rlimit enforcement, cap-keyed pooling and memory-kill attribution completed in `#584` `#587` `#588` | `zygote/budget.rs` | S2 | rlimit test; `eval --timeout-ms 0` passes | M |
| **P4** *RO* | Declaration identity probe in O(declaration) (`#409`) | `splitter.rs` | M1 | bench < 200 ms | M |
| **P5** | Daemon `/eval` identity fix (`#432`) | `server.rs`, `zygote/daemon.rs` | S2 | HTTP test returns 200 | S |
| **P6** | Snapshot leases (`#439`) | `zygote/closure.rs` | S2 | two-run test | S |
| **P7** | `build <Lib>` scope (`#436`) | `module_builder/dag.rs` (shared with L299 — do not run in parallel) | S1 | fixture | M |
| **P8** *(done `#459` `ae16815`)* | Git < 2.46 fails loudly (`#415`) | `trusted_tools.rs` | – | unit test | S |
| **P9** | Land `#455`; import policy for `csimp` / `unsafe` decided before expensive work (`#411` `#412`). `#455` (`c47e46d5`, merged) landed the transitive compiled-import `csimp` posture scan and its canonical digest, and `#675` (`3ee2dad9`, merged) exempted derived `ctorIdx` pairs in the worker import-audit closure walk, keeping a fail-closed control | `kernel.rs`, worker audit | full `S3b` (`S3b-E` and `S3b-M`) | 140 Batteries calls pass | M |
| **P10** | Content-hash freshness, `--frozen-cone` (`#339`) | `module_builder/freshness.rs` | S1 | hardlinked-cone fixture, 0 rebuilds | M |
| **G1a** | `csimp` digest in action and cache keys — `#455` (`c47e46d5`, merged) landed the transitive compiled-import `csimp` posture scan and its canonical digest, and `#668` (`b0780e19`, merged) closed the G1 transitive `csimp` attestation with `tests/p5_g1_csimp_posture.rs` | `db.rs` keys | P9 | key-diff test | S |
| **G1b** *RO* *(done `#460` `ad54090`, model only)* | The M2 theorems hold over real `.olean`, or the docs say they are about a model. The `#460` proof covers the documented OLEN v1 model only, and `#503` (`c98df1f2`, merged) added a kernel-checked real v4.36.0 `.olean` header and root-bounds validator in `ConLeche.lean`, re-pinned to v4.36.0 by `#652`; the M2-theorem proof against real `.olean` files beyond that validator is still open, so this leaf is not finished | `ConLeche.lean` | – | contract script | L |
| **G1c** *(done)* | `--kernel auto` selects the bundled `con-leche` when the toolchain matches, with bounded `--help` capability probe, SHA-256 allowlist/TOCTOU exec verification, and anti-poisoning CAS/CI keys (`turbo-lean-kernel-audit-v2`) | `kernel.rs`, `check.rs`, `pr_verify.rs`, `receipt.rs` | P9 | T1–T9 + M1–M8 | S |
| **G2a** *RO* *(DONE: "G2a scout measurement")* | CAS replay hit rate on recorded edit sequences: build-only replay ran after Lake, skipped no work, and added 6 ms median (125 ms vs 119 ms) | bench script | M1 | number recorded | S |
| **G2b** *(DONE)* | Replay on by default for warm `check`, or deleted: deleted only the dead build-only `--replay-cas-expr` flag (its replay path, telemetry and tests); `build --seed-shards` stays, as `action.yml` and `README.md` use it | `lake_build/build.rs` | G2a S2 | bench delta: +6 ms, so deleted | M |
| **H2.3** | Parallel replay under the RAM budget | `zygote/worker.rs` (pool; partly `dispatch.rs`; shared with `S3b-E`/`S3b-M` — do not run in parallel) | P3 | bench scaling | M |
| **H2.G** *RO* *(CLOSED)* | GPU track closed: `perf -g` on Batteries measured hashing at 5.2% (146 ms / 2792 ms) and closed decidable evaluation at 0% (0–0.5 ms), below the 10% line | doc only | M1 | 5.2% < 10%; closed | S |
| **A1** *(done `#462` `4e2ba1c`; TOML wrapper sibling keys hardened in `#469` `4b67076d`)* | `#367`: strict `[audit_spec]` TOML | `audit_spec.rs` parser | – | typo-key test fails closed | S |
| **A2** *RO* *(done, branch `a2-audit-spec-kernel`)* | `#367`: kernel-backed witness. `audit-spec --kernel` (or `kernel = true`) replays each file's compiled `.olean` through the in-kernel `--audit-modules` reader and admits it only through `verifyKernelAuditAdmission` (fresh `.olean`, reader ok, every expected module audited, zero violations); a missing, stale or tampered `.olean` fails closed | `PolicyGates.lean`, `audit_spec.rs` | A1 | `audit-spec` JSON `kernel_audit` / `kernel_violations` | L |
| **A1j** *(done `#469` `4b67076d`)* | Strict `[audit_spec]` JSON: a misspelled top-level key beside the `audit_spec` / `audit-spec` object fails closed (A1 closed this for TOML only). Done: `audit_spec_json_sibling_top_level_keys_fail_closed` is the committed acceptance test | `audit_spec.rs` (JSON path) | A1 | test: JSON config with a misspelled top-level key fails closed | S |
| **L299** | `#299`, one fixture per bullet | `module_builder/dag.rs` (lakefile parser; shared with P7 — do not run in parallel) | S1 | Lake-parity fixtures | M |
| **H1.0** *RO* | Generated `LCNF` coverage matrix on `Batteries` and C1. Unresolved split parent, encoded as `H1.0a-V` → `H1.0a-S` (same paths, sequential) plus `H1.0b`; it resolves only through `H1.0b`. Existing draft `#458` (`fd8d618a`) covers the first half and is **blocked**: it must not merge before the defects `H1.0a-V`/`H1.0a-S` harden are fixed | `scripts/lcnf_coverage.py` | H1.0b | CI job emits JSON | M |
| **H1.0a-V** | Results schema gate for the coverage matrix: `scripts/lcnf_coverage.py` and the committed results reject altered, missing or extra subcorpora and invalid count sums | `scripts/lcnf_coverage.py`, `scripts/lcnf_coverage_results.json` | – | self-test plus `--check`, and mutations proving every committed nested field is checked | M |
| **H1.0a-S** | Same paths, after `V`: fail closed on silently dropped module IR failures; investigate the cross-module proof classification and the misleading compiler-aux expansion scope; report honest proof coverage numbers | `scripts/lcnf_coverage.py`, `scripts/lcnf_coverage_results.json` | H1.0a-V | an explicit failure reproduction and honest proof coverage numbers | M |
| **H1.0b** *RO* | External `Batteries` corpus measurement; remains after the corrected inventory (not part of `H1.0a`); stays blocked while the external corpus is unmeasured | `scripts/lcnf_coverage.py` (external corpus) | H1.0a-S | the external corpus counted in the matrix; while it is unmeasured, `H1.0b` and `H1.0` with its downstream stay blocked — a recorded blocker does not close them | M |
| **H1.1** | `RealLCNFSemantics` as interpreter vs stock Lean; shared definitions separated from the lowerer. Stays one leaf; do not split | `Driver/EvalLCNFCLI.lean` (new) | – | `mismatch_count == 0` | M |
| **H1.F** | Statement of the H1 theorem frozen and pinned; unverified backends labelled in `--help` | `SpecLocked.lean`, `CoreCLI.lean` | H1.0 | hash pin | S |
| **L1** | Single path (rung L1) | `Bridge.lean`, helper split | S3a H1.0 H1.1 | one lowering callee; `ΔLOC < 0` | L |
| **L2** | Calls (rung L2) | `Semantics/Eval.lean`, `Proofs/LowerCalls.lean` | L1 H1.F | leaf `0 sorryAx`; matrix moves | L |
| **L3** | Recursion and loops (rung L3) | `IR/AST.lean`, `Proofs/LowerRec.lean` | L2 | same | L |
| **H1.4** *(implemented, W2)* | Mutant kill matrix; coverage number published. Done: `scripts/h1_mutant_matrix.py` (gate `35_h1_mutant_matrix.sh`) checks the `SpecLocked.lean` pin and that ≥ 10 `*_killed` mutants are kernel-clean in the axiom audit; `lcnf_coverage.py --check` enforces the coverage ratchet and `benchmarks/h1_coverage_ratchet.json` (these files were removed from this repository in the `lean-native` split cleanup, `#665`) | `scripts/h1_mutant_matrix.py`, `scripts/lcnf_coverage.py`, `benchmarks/h1_coverage_ratchet.json` | L3 | mutants in CI | M |
| **C2x** | `Batteries` as nightly C2 conformance | workflow, packages dir | – | `--tier C2` green | M |
| **C4x** *(done `#472` `64d63bd`)* | 10k-seed nightly alias fuzzing; the fuzzer was removed from this repository in the `lean-native` split cleanup (`#665`) | `fuzz_lcnf_conformance.py` | – | nightly green | M |
| **C1x** | C1 corpus to 250 programs, chosen by the matrix | corpus manifest | H1.0 | `--tier C1` | L |

**Start width**: R0, H1.0a-V, S3b-E, P5, P6, P7, P10, L299, H1.1, C2x have no unmet dependency and disjoint files (P7 and L299 share `module_builder/dag.rs` — do not run in parallel): ten leaves, about eight at once per machine because several need Lean builds. M1a, A1j, P2 and P3 have landed (`#465`, `#469`, `#488`, `#485`) and left this list.

**Critical path**: H1.0a-V → H1.0a-S → H1.0b → H1.0 → L1 → L2 → L3 → H1.4, with H1.1 in parallel into L1. Three large proof items in series; nothing shortens it except starting H1.0a-V and H1.1 now.

**The three splits pay first.** Seven open issues need the module builder, nine need `zygote.rs` or `lake_build.rs`, and every H1 rung needs `BridgeHelpers.lean`. S1, S2 and S3a have landed, so those items are unblocked (`module_builder/{dag,freshness,host_effects,publish}.rs`; `zygote/{audit,budget,closure,daemon,dispatch,worker}.rs`; `lake_build/{build,cache,env,freshness,impact}.rs`; `BridgeHelpers/{TypesAndSigs,RealBridgeCtxAndSlices,DeclIngestAndValidation,ScalarDagAndJoinPoints,StateAndIntrinsics,HeapAndConstructors}.lean`).

---

## Cleanup this implies (R0)

**One owner per kind of fact.** Remaining work: one GitHub issue per leaf, and the "Remaining Open Roadmap Items" section of `GOALS.md` is deleted. Order of work: this file. Theorem signatures: the contract script, with docs linking to it. Coverage status: JSON generated by the conformance runner. Pre-PR commands: `AGENTS.md` (fold `MAXWELL_STRATEGIES.md` into it).

**Stale statements to fix.** *(R0b: the file rows below are fixed on `main` — `GOALS.md` G2 Stage B, G1, "Priority 0", G5; `OPEN_CHALLENGES` B2 gate; `roadmap/README.md` principle 3. `OPEN_CHALLENGES` B1 already stated this on `main`. The `#407`/`#409`/`#411` row is a re-measure note that stays with M1.)*

| Where | Says | Is |
| :--- | :--- | :--- |
| `GOALS.md` G2 Stage B | queued | landed in `#451`, `#452` |
| `GOALS.md` G1, `OPEN_CHALLENGES` B1 | wiring `con-leche` into `--kernel` remains | wired as an external binary (`#448`, `#449`) and completed in **G1c**: `--kernel auto` probes exact `v4.35.0` toolchain, checkout boundary, SHA-256 pin/TOCTOU digest, and bounded `--help` capabilities, binding `con_leche_bin_digest` into `turbo-lean-kernel-audit-v2` CAS keys, CI action keys, and `schema_version = 2` receipts (zero TCB expansion) |
| `OPEN_CHALLENGES` B1, B2 gates | the M2 / M3 theorems are discharged | they hold over the in-repo `"OLEN"` model, not real `.olean` (the root `README` says so) |
| `GOALS.md` "Priority 0" | remaining | describes landed behaviour |
| `GOALS.md` G5 | `CAbiEmit.lean` removed | file exists, 1,275 LOC |
| `roadmap/README.md` principle 3 | 7,500+ lines of string interpolation in `CoreCLI.lean` | 995 LOC |
| Issues `#407`, `#409`, `#411` | open, data of 2026-11-10 | verified-import stamps landed since; re-measure in M1 |

**Park, with a note saying why.** `BENDRT_EXPLORATION.md` (529 lines; BRT2–BRT5 contradict the backend freeze; keep BRT0 as input to L3). Track A accelerators until H3. Further theorems on the `"OLEN"` model: either G1b makes them real or they stop. `G4`'s "≥ 50% LOC compression" and `G1`'s "< 0.65× instructions": targets with no consumer and no gate.
