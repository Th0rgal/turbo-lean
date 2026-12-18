# EXP-B06 — riemann exit 0 path, analysis D9 roots, multi-site `include_str` (pre-VM, local)

- **Program / Epoch**: Program B, Epoch 6. Branch `exp/incremental-ci/epoch6-analysis-5of5-complete`, stacked on
  EXP-B05's `dc6fbdb3` (EXP-B05 docs `9a1b05fc` preserved on the epoch5 branch). No VM yet (pre-VM review first).
- **Status**: parts 3 and 1 implemented and pushed as signed checkpoints; part 2 bounded attempt failed (residual below);
  `H-B4'''` deferred.

## Checkpoints

| Part | Commit | What |
| --- | --- | --- |
| 3 (riemann) | `296e7683`, `546f374b`, repair delta | Cause isolated: rh's `[[lean_exe]] cache` (`srcDir = ".."`, refused by the gate) was seeded into the Lake-input refresh DAG, resolved to a wrong path, and TauCeti's `lean_lib DocRoles` (`scripts.DocRoles`) claims the `scripts` prefix, so `other_pkg_shadows_exe_prefix` refused the DAG (dag.rs:13218) and the fallback hit the same refusal in replay hygiene (host_effects.rs:2137). The collision is real under Lean's root-component search rule, so the refusal is kept. Refused-`srcDir` root targets are no longer seeds; their files are judged from their headers (`refused_target_files_seeing_lake_inputs`; affected or unresolved ones are deferred). The repeated ~5 min warm refresh came from #813 cone deferral never recording the inputs digest: a store-attested cone refresh (`546f374b`, refined after review B06-01/02: a `verified_import_cones` row MAC'd under the store's replay key, binding an input snapshot taken before the refresh - Lake-inputs digest, policy identity, Lean githash, project config, manifest, the exact refreshed set, sources and embedded-file bytes of every module the refreshed set reaches, external import names - and the outputs after it; recorded only if the snapshot is unchanged by the refresh) lets a repeated check skip Lake build, purge and replays. Stale Git hint fixed (Git 2.39–2.45 works through the shadow repository). |
| 1 (analysis) | `8c2758ce` | Seven audited entries at exact digests (mathlib `fc4f59e5`: Header, UnusedTactic, Says, ValidatePRTitle, FindDeprecations, NormNum.Ineq; batteries `b4b25a38`: `Batteries.Tactic.Lint.Frontend`). Global `says` taint unchanged; NormNum.Ineq admitted as a Prop-only user (both sites inside theorem proofs; kernel replay; local-only; auxiliary-declaration and build-success caveats recorded). Static analysis closure now refuses only StringDiagram, CommDiag, HtmlDisplay (plus single-site ProofWidgets modules that Mechanism A admitted on the EXP-B05 VM). |

## Part 2 residual (multi-site `include_str`): bounded attempt failed, split to a follow-up

Requirement: per-declaration and same-declaration argument correspondence, with swap, duplicate and stale negative controls.

Attempt (not committed; patch kept as `$HOME/tl-exp/b06-part2-wip.patch`): map each site to its enclosing `def` (strict scope
tracking), read that constant's value from the `.olean` (`ModuleData.constants`), and require the first-occurrence pre-order
of asset literals in it to equal the site order; pairwise-distinct contents; the lexical three-`..` estimate deferred to
Mechanism A's exact walk.

Why it does not reach the real modules (measured on Lean v4.36 fixtures):
- All three blocking modules (`Mathlib.Tactic.Widget.StringDiagram`, `.CommDiag`, `ProofWidgets.Component.HtmlDisplay`) are
  module-system files whose definitions sit in `public meta section`. In such a module the public `.olean` stores those
  definitions as `axiomInfo` (no value); the include strings live only in the compiled IR (`.ir` and IR extension
  entries of the public `.olean`), and `.olean.private` holds no value for them. The `.olean.private`/`.olean.server` parts
  are a region chain whose pointers reach into the public part.
- Correspondence would therefore have to be read from IR (`Lean.IR.Decl` bodies), where literal placement depends on
  compiler passes (closed-term extraction into `_closed_N` declarations, let ordering) rather than on source structure.
  That is not something a bounded change can make review-proof. Equal literals are also shared as one object across
  declarations.

Follow-up proposal (separate experiment): an IR-level correspondence reader for module-system `meta` definitions (map
`_closed_N` terms back to their parent declaration, fix the literal order per declaration from the IR `FnBody`), with the
same negative controls. Alternatively, an upstream fix (Lake tracing `include_str` inputs) removes the need altogether.
Until then these three modules stay refused, and so does analysis (`import Mathlib.Tactic`).
