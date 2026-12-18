# Research & Production Architecture

This document defines how the three autonomous research programs compose onto `turbo-lean`'s single production architecture without diverging into competing implementations. For TCB boundaries, trust domains, and C-ABI specification contracts, see [`AGENTS.md`](../AGENTS.md), [`docs/ARCHITECTURE_AND_TCB.md`](../docs/ARCHITECTURE_AND_TCB.md), and [`docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md).

---

## 1. Unified Production Spine

All three programs share one verification and build engine organized into four layers:

```
┌────────────────────────────────────────────────────────────────────────────┐
│ Layer 3: Workflow Surfaces                                                 │
│   • Program A: `turbo-lean build [--audit]` (cold DAG & batch compilation) │
│   • Program B: `check`, `impact`, `pr-verify`, `ci-verify`, `cache`        │
│   • Program C: `mcp` (`turbo_check_decl`, `pool.*`, CoW Zygote pool)       │
├────────────────────────────────────────────────────────────────────────────┤
│ Layer 2: Shared Orchestration & Persistent Environments (`crates/`)        │
│   • `module_builder/` (Lake config/manifest DAG, freshness, cone slicing)  │
│   • `lake_build/`     (workspace output ownership, parallel job scheduler) │
│   • `zygote/`         (warm `Command.State` workers, CoW fork pool, audit) │
│   • `check/`          (declaration identity, sub-proof cuts, fast-fail)    │
├────────────────────────────────────────────────────────────────────────────┤
│ Layer 1: Content-Addressed Store & Authority Ledger (`db/`, `cache_sync/`) │
│   • Anchored `O_NOFOLLOW` blob CAS, `.tlpack` / `TLCP` cone packs          │
│   • HMAC-bound SQLite replay/audit authority (`local_unaudited` vs `trusted`)│
├────────────────────────────────────────────────────────────────────────────┤
│ Layer 0: In-Kernel Gate & Zero-Gap C-ABI Spec (`lean/TurboLean/`)          │
│   • `Spec.lean` / `PolicyGates.lean` (`libturbo_spec_cabi.a`)              │
│   • `ZygoteWorker.lean` / `Inspector.lean` (`0 sorryAx`, statement pin)    │
└────────────────────────────────────────────────────────────────────────────┘
```

### Cross-Program Synergy Rules
1. **One DAG & Config Resolver (`module_builder`)**: Fixes or speedups to `lakefile.{lean,toml}` parsing, `lake-manifest.json` resolution, import-cone slicing, and freshness memoization (`H-A1`, `H-B1`) must serve `build`, `check`, `pr-verify`, and `pool.attach` through one shared code path.
2. **One Authority & CAS Store (`db`)**: Cold builds, incremental CI restores, and multi-agent pools share the same content-addressed store and `local_unaudited` vs. `"trusted"` epistemic lattice. Multi-agent caches must never introduce a parallel unauthenticated artifact store.
3. **Shared Persistent Environment Primitives (`zygote`)**: Warm `Command.State` snapshots, CoW fork workers, and parallel two-phase kernel replay/audit serve both single-developer `check --decl` (Program B) and `1..32+` agent Maxwell swarms (Program C).

---

## 2. Isolated Architectural Prototyping (`exp/*`)

Incremental tuning of existing code paths eventually hits structural ceilings (e.g., per-module process spawning, full `.olean` unpickling, coarse file-level invalidation). Leaders are explicitly authorized to prototype ambitious architectural alternatives on isolated branches (`exp/cold-build/<slug>`, `exp/incremental-ci/<slug>`, `exp/multi-agent/<slug>`), including:

- **Persistent Lean Compilation Workers / Batch Elaboration**: Amortizing runtime initialization and shared import regions across many modules in cold and large-cone builds (Program A).
- **Pipelined / Off-Critical-Path Kernel Replay & Native `con-leche` Sharding**: Overlapping kernel checking with downstream elaboration while fencing `"trusted"` CAS promotion until replay completes (Programs A & B).
- **Declaration-Level Dependency Graphs & Direct CAS Hardlink/Reflink Staging**: Bypassing file-granularity rebuilds when private proofs or unrelated declarations change, and approaching `LAKE_ARTIFACT_CACHE` restore latency with stronger content addressing (Program B).
- **Hierarchical CoW Zygote Trees, Batch Tactic/Decl Scheduling & Speculative Fast-Fail**: Forking shared `Command.State` checkpoints at high-fanout import prefix boundaries, deduplicating concurrent cone checks across agents, and rejecting broken tactics in milliseconds before full kernel replay (Program C).

---

## 3. Production Integration Gate (Director-Owned)

An experimental prototype transitions from `exp/<program>/<slug>` into `main` only when:

1. **Reproduced Win**: Stage-2 benchmark receipt ($N \ge 3$ clean trials against stock `lake` and current `main`) confirms a material improvement on target workloads.
2. **Cross-Program Non-Regression**: Shared-layer changes do not regress the other two programs' frontier metrics or memory ceilings.
3. **Soundness & TCB Audit**: Zero weakening of `AGENTS.md` / `TRUSTED_BASE.md` invariants; any protected-path or `.lean` spec delta carries a `## Spec Brief` (`spec:bug-gap` | `spec:simplify` | `spec:relax-constraint`), mutant/regression tests, and independent multi-family review.
4. **Architectural Simplicity**: Cleanly replaces rather than layers atop obsolete paths; passes all `6/6` Rust CI shards, Lean `AxiomAudit`, `pr-verify`, and `x86_64` + `arm64` gates.
