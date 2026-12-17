# Program A — Cold Build Performance

**Mission**: Make `turbo-lean` the fastest practical way to build Lean 4 projects from scratch, without compromising correctness.

---

## 1. Scope & Research Agenda

Program A investigates the complete end-to-end cold build pipeline—from configuration and DAG discovery through elaboration, `.olean`/`.ilean`/`.c` emission, linking, I/O, memory footprint, optional `--audit` kernel replay, and clean-slate architectural alternatives—comparing directly against stock `lake build` across small, medium (`batteries`, `cedar-spec`, `verity`), and Mathlib-scale (`teorth/analysis`, `riemann-hypothesis`) repositories.

Key technical axes:
- **Zero-Overhead Pre-Scan & DAG Discovery**: O(1)/memoized package/module ownership indexes, parallel header import scanning, zero redundant filesystem traversals or hashing before the first `lean` worker spawns.
- **Critical-Path Scheduling & Parallelism**: Fine-grained CPU/thread budgeting (`--jobs` vs `LEAN_NUM_THREADS`), critical-path-first scheduling, memory-aware admission control so 16–32 core builds saturate cores without swap/OOM thrash.
- **Process & Runtime Amortization**: Persistent Lean worker pools / Zygote-prefixed batch elaboration vs. one-process-per-module `lean` invocation; minimizing dynamic-linking and stdlib/Init mapping overhead.
- **Serialization & Filesystem I/O**: Direct content-addressed staging without double-copying multi-gigabyte `.olean`/`.c` outputs; minimizing `fsync`/SQLite transaction contention on critical build paths.
- **Pipelined Kernel Auditing (`build --audit`)**: Overlapping independent `Kernel.Environment.replay` (and optional `con-leche` native checking) asynchronously behind elaboration so audited cold builds approach unaudited wall time.

---

## 2. Current Frontier & Dominant Bottlenecks (`14edbd36`)

1. **`A1` — Unmemoized `pkg_libs_claim_module_prefix` Walk (`crates/turbo-lean/src/module_builder/freshness.rs:828`)**: Calls `expand_lib_configured_modules` on disk per import shadow check, causing `> 95 min` pre-scan on 15,020-module Mathlib/TauCeti workspaces (`EXP-004`).
2. **`A2` — Cold `batteries` & Single-Cone Startup Gap**: `turbo-lean build` is `25.13 s` vs `lake build` `24.06 s` (`0.96×`) on 189-module `batteries`, `build --audit` is `36.84 s` (`+11.7 s` synchronous replay tax), and cold `--no-daemon` `check --decl` on `RBTree/Lemmas` is `8.7–12.4 s` vs `lake env lean` `7.1–7.4 s` (`EXP-002`).

---

## 3. Epoch 1 Bounded Objective (`EXP-A01`)

1. **Profile & Eliminate Pre-Scan Amplification**: Audit every filesystem walk and stat/hash loop executed prior to first module compilation in `module_builder/{freshness,dag}.rs` and `lake_build/build.rs`. Prototype memoized package prefix/module indexes on `exp/cold-build/prescan-memo` and verify `15,020`-module pre-scan drops below `3 s` with bit-identical shadow-detection semantics.
2. **Decompose the Cold `batteries` & `--audit` Gap**: Produce an exact stage-by-stage wall/CPU breakdown of `turbo-lean build` (`25.13 s`) and `build --audit` (`36.84 s`) vs `lake build` (`24.06 s`) (DAG discovery, worker spawn, `lean` elaboration, CAS seal/SQLite commit, kernel replay), and formulate ranked Epoch 2 hypotheses (e.g., async pipelined `--audit` replay, zero-copy CAS hardlink seal, persistent worker elaboration) with Amdahl ceilings.

### Context Recovery
On session start or resumption, read: (1) your mission board, (2) [`../../CHARTER.md`](../../CHARTER.md), [`../../FRONTIER.md`](../../FRONTIER.md), and [`../../EXPERIMENTS.md`](../../EXPERIMENTS.md), and (3) your active `exp/cold-build/*` branch state.
