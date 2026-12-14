# TL-04 — DAG schedule admission

Repository: `Th0rgal/turbo-lean`. Integration base (`sync_commit`):
`a12eab728b13933fe64d055145c47074330ed6ba`. Covered files in this change:
`lean/TurboLean/Contracts/DagSchedule.lean`, `crates/turbo-lean/src/dag_scheduler.rs`
and `crates/turbo-lean/src/module_builder/publish.rs`.

- **Proved:** `validateSchedulePlan_sound` gives duplicate freedom, both directions
  of ID membership and strict index order for every internal dependency. Weights
  do not affect admission. `strictlyBefore_iff` covers the scalar Lean gate for
  machine positions and the natural-number comparison beyond that range.
- **Executable witnesses:** with `1` importing external `0` and `2` importing `1`,
  `[1, 2]` passes. Lean guards reject `[2, 1]`, `[1]` and `[1, 2, 2]`. Rust also
  rejects phantom IDs and checks all six orders on all 512 three-node graphs.
- **Trusted, not proved:** Rust extracts module and shared-library edges, indexes
  positions and checks coverage and uniqueness. It calls the compiled Lean
  `verifyDagScheduleStep` for each internal edge, not the whole Lean list function.
  The Rust traversal, FFI and equivalence to the list model remain unchecked by Lean.
  A rejected proposal triggers independent validation of the lexicographic fallback.
- **Outside scope:** worker completion order, artifact validity and speedup. The
  plan prioritizes ready work; existing readiness checks still control dispatch.
  The four-worker simulation compares against lexicographic order, not main's
  existing bottom-level heuristic or a measured cold build.
