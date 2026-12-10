import Lean
import TurboLean.ConLeche
import TurboLean.ElabAudit
import TurboLean.ProvedRuns
import TurboLean.FastCheckCore
import TurboLean.Proofs.KernelElabProofs
import TurboLean.Proofs.ProvedRunsProofs

/-
  TurboLean.Proofs.AxiomAudit:
  In-kernel transitive axiom audit gate for `TurboLean` kernel/elaboration proofs
  (`ConLeche.*`, `TurboLean.Kernel.ConLeche.*`, `TurboLean.ElabAudit.*`, and
  `TurboLean.Proofs.*`), enforcing `0 sorryAx`, `0 native_decide`, and `0 trustCompiler`.
-/

namespace TurboLean.Proofs

open Lean

/-- Standard mathematical axioms permitted in Lean 4 kernel proofs. -/
def allowedStandardAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

/-- Explicitly forbidden axioms / soundness bypasses rejected by the in-kernel gate. -/
def forbiddenAxioms : List Name :=
  [ Name.mkSimple ("sor" ++ "ryAx")
  , Name.mkStr2 "Lean" ("ofReduce" ++ "Bool")
  , Name.mkStr2 "Lean" ("ofReduce" ++ "Nat")
  , Name.mkStr2 "Lean" ("trust" ++ "Compiler") ]

/-- Complete list of `TurboLean` kernel & elaboration soundness theorems audited in-kernel. -/
def auditedTheoremNames : List Name :=
  [ ``ConLeche.inferType_sound
  , ``ConLeche.con_leche_verify_decl_sound
  , ``ConLeche.olean_mmap_bridge_sound
  , ``TurboLean.Kernel.ConLeche.verifyDeclsPrefix_append_singleton
  , ``TurboLean.Kernel.ConLeche.olean_mmap_bridge_sound
  , ``TurboLean.Kernel.ConLeche.con_leche_verify_decl_sound
  , ``TurboLean.Kernel.ConLeche.typecheck_rejects_ill_typed_app
  , ``TurboLean.Kernel.ConLeche.parseRealOleanHeader_iff
  , ``TurboLean.Kernel.ConLeche.olen_shard_not_real_olean
  , ``TurboLean.Kernel.ConLeche.real_olean_bridge_sound
  , ``TurboLean.Kernel.ConLeche.real_olean_checkDecl_sound
  , ``TurboLean.ElabAudit.header_pin_prevents_statement_spoofing
  , ``TurboLean.ElabAudit.header_pin_spec_prevents_statement_spoofing
  , ``TurboLean.ElabAudit.verifyHeaderPin_rejects_statement_spoof
  , ``TurboLean.ElabAudit.verifyHeaderPinSurface_sound
  , ``TurboLean.ElabAudit.cas_proof_replay_sound
  , ``TurboLean.ElabAudit.replayCASProofBlob_sound
  , ``TurboLean.ElabAudit.replayPinnedCASDecl_sound
  , ``TurboLean.ElabAudit.mutant_header_pin_skip_round_trip_killed
  , ``TurboLean.ElabAudit.mutant_header_pin_skip_binder_count_killed
  , ``TurboLean.ElabAudit.mutant_cas_skip_decode_checks_killed
  , ``TurboLean.Proofs.conLeche_verify_decl_sound_bridge
  , ``TurboLean.Proofs.olean_mmap_bridge_sound_bridge
  , ``TurboLean.Proofs.kernel_conLeche_olean_mmap_bridge_sound_bridge
  , ``TurboLean.Proofs.kernel_conLeche_verify_decl_sound_bridge
  , ``TurboLean.Proofs.kernel_conLeche_typecheck_rejects_ill_typed_app_bridge
  , ``TurboLean.Proofs.header_pin_prevents_statement_spoofing_bridge
  , ``TurboLean.Proofs.cas_proof_replay_sound_bridge
  , ``TurboLean.FastCheckCore.certifyCounterexample_no_false_positive
  , ``TurboLean.ProvedRuns.execReachable_mem_certificate
  , ``TurboLean.ProvedRuns.verifyProvedRunsCertificate_sound
  , ``TurboLean.ProvedRuns.pinMatchesDecl_rejects_line_or_hash_drift
  , ``TurboLean.ProvedRuns.mutant_ignore_csimp_killed
  , ``TurboLean.ProvedRuns.mutant_ignore_lcnf_impl_killed
  , ``TurboLean.ProvedRuns.mutant_unlocked_pin_killed
  , ``TurboLean.ProvedRuns.mutant_ignore_twins_killed
  , ``TurboLean.Proofs.provedRuns_certificate_sound_bridge
  , ``TurboLean.Proofs.provedRuns_line_lock_rejects_drift_bridge
  , ``TurboLean.Proofs.provedRuns_mutant_ignore_csimp_killed_bridge
  , ``TurboLean.Proofs.provedRuns_mutant_ignore_lcnf_impl_killed_bridge
  , ``TurboLean.Proofs.provedRuns_mutant_unlocked_pin_killed_bridge
  , ``TurboLean.Proofs.provedRuns_mutant_ignore_twins_killed_bridge
  ]

#guard auditedTheoremNames.length == 42
#guard auditedTheoremNames.eraseDups.length == auditedTheoremNames.length

/-- Per-theorem transitive axiom audit result from `Lean.collectAxioms`. -/
structure TheoremAxiomAudit where
  (theoremName : String)
  (existsInEnv : Bool)
  (axiomsUsed forbiddenFound nonStandardFound : List String)
  (passed : Bool)
  deriving Repr, DecidableEq, Inhabited, BEq, ToExpr

/-- Aggregate report of the in-kernel transitive axiom audit. -/
structure AxiomAuditReport where
  (passed : Bool)
  (theoremsAudited : Nat)
  (results : List TheoremAxiomAudit)
  (forbiddenAxiomsFound : List String)
  deriving Repr, DecidableEq, Inhabited, BEq, ToExpr

/-- Inspect a single theorem in `CoreM` using `Lean.collectAxioms`. -/
def auditTheoremInCoreM (declName : Name) : CoreM TheoremAxiomAudit := do
  let env ← getEnv
  if !env.contains declName then
    return { theoremName := declName.toString, existsInEnv := false, axiomsUsed := [],
             forbiddenFound := ["missing_declaration"], nonStandardFound := ["missing_declaration"], passed := false }
  let axList := (← Lean.collectAxioms declName).toList
  let forbidden := axList.filter (forbiddenAxioms.contains ·)
  let nonStd := axList.filter (!allowedStandardAxioms.contains ·)
  return { theoremName := declName.toString, existsInEnv := true, axiomsUsed := axList.map Name.toString,
           forbiddenFound := forbidden.map Name.toString, nonStandardFound := nonStd.map Name.toString,
           passed := forbidden.isEmpty && nonStd.isEmpty }

/-- Audit all `TurboLean` kernel & elaboration soundness theorems in `CoreM`. -/
def auditAllProofsCoreM (names : List Name := auditedTheoremNames) : CoreM AxiomAuditReport := do
  let mut results : List TheoremAxiomAudit := []
  let mut allForbidden : List String := []
  for name in names do
    let res ← auditTheoremInCoreM name
    results := results ++ [res]
    for f in res.forbiddenFound ++ res.nonStandardFound do
      if !allForbidden.contains f then allForbidden := allForbidden ++ [f]
  return { passed := results.all (·.passed), theoremsAudited := results.length,
           results := results, forbiddenAxiomsFound := allForbidden }

/-- Elaboration-time kernel gate: runs `auditAllProofsCoreM` during compilation of `AxiomAudit.lean`,
    fails the build if any theorem depends on `sorryAx`, `native_decide`, `trustCompiler`, or
    non-standard axioms, and binds `TurboLean.Proofs.verifiedAxiomAuditReport`. -/
elab "#verify_turbo_lean_axioms" : command => do
  Elab.Command.liftCoreM do
    let report ← auditAllProofsCoreM auditedTheoremNames
    if !report.passed then
      throwError s!"[TurboLean.Proofs.AxiomAudit] Kernel axiom audit FAILED! Forbidden/non-standard axioms found: {report.forbiddenAxiomsFound}"
    let reportExpr := mkApp4 (mkConst ``AxiomAuditReport.mk) (toExpr report.passed)
      (toExpr report.theoremsAudited) (toExpr report.results) (toExpr report.forbiddenAxiomsFound)
    addAndCompile (Declaration.defnDecl {
      name := `TurboLean.Proofs.verifiedAxiomAuditReport
      levelParams := []
      type := mkConst ``AxiomAuditReport
      value := reportExpr
      hints := ReducibilityHints.abbrev
      safety := DefinitionSafety.safe
    })

#verify_turbo_lean_axioms

#guard verifiedAxiomAuditReport.passed == true
#guard verifiedAxiomAuditReport.theoremsAudited == 42
#guard verifiedAxiomAuditReport.forbiddenAxiomsFound.isEmpty

end TurboLean.Proofs
