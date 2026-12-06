import Lean
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.AxiomAudit
import LeanNative.Transform.Pass
import LeanNative.Transform.EqSat
import LeanNative.Transform.LoopSchedule
import LeanNative.Transform.OwnershipRC
import LeanNative.Transform.AlgebraicOpt
import LeanNative.Transform.UnboxTupleSROA
import LeanNative.Transform.HoistExclusivity
import LeanNative.Transform.AsyncStateMachine
import LeanNative.Transform.LoopVectorizeOpt
import LeanNative.Transform.KernelFusion
import LeanNative.Transform.AccelPass
import LeanNative.Transform.StochasticCertPass
import LeanNative.Transform.Plugins

/-!
# Phase 3 Slice 4 (`G4-T1`): Typed `CertChecker` Theorem Resolution & Mutant-Kill Suite

In-kernel meta-verification and mutant kills proving that:
1. 100% of `LeanNative.Proofs.verifiedTheoremRegistry` (1,319 unique `Name`s) exist in the Lean
   `Environment` specifically as `ConstantInfo.thmInfo` declarations (0 dangling names, 0 `def`s).
2. 100% of `verifiedTheoremRegistry` is covered by `LeanNative.Proofs.auditedTheoremNames`
   (which `AxiomAudit.#verify_lean_native_axioms` verifies via `Lean.collectAxioms` with `0 sorryAx`).
3. 100% of `verifiedValidatorRegistry` exist in the Lean `Environment` as `ConstantInfo.defnInfo`
   and are disjoint from `verifiedTheoremRegistry`.
4. Every production `TransformPass` and `Verified*Contract` carries a `theoremRef` that resolves to
   a `thmInfo` in the Lean `Environment` and is registered in `verifiedTheoremRegistry`.
5. Mutants M1–M4 are killed fail-closed:
   - M1: Old dangling prefixes (`SymbolicTVRefinesSoundness.symbolicValidatedDeclOpt_sound`,
     `SymbolicTV.validateTranslationDecl`, `PeepholeProofs.uint64_two_mul`,
     `LeanNative.Proofs.lowerRealLCNFDecl_sound_str`) are absent from the Lean `Environment`
     (so double-backtick literals fail to elaborate) and rejected by `isRegisteredTheorem` / `verifySingleCert`.
   - M2: `.verifiedKernelProof` citing any `def` / `abbrev` (non-theorem) is rejected.
   - M3: `.translationValidated` citing an empty or unknown validator ref is rejected fail-closed.
   - M4: JSON certificate deserialized via `OptimizationCert.parseJson` with a dangling, unregistered,
     or non-theorem `theoremRef` string fails closed.
-/

namespace LeanNative.Tests.TheoremRefResolveTests

open Lean
open LeanNative.IR
open LeanNative.Proofs
open LeanNative.Transform

/-- Collect all production pass & contract `theoremRef` names to verify against the Lean environment. -/
def productionPassTheoremRefs : List (String × Name) :=
  [ ("verifiedAlgebraicPeepholeContract", verifiedAlgebraicPeepholeContract.theoremRef)
  , ("verifiedAlgebraicTVContract", verifiedAlgebraicTVContract.theoremRef)
  , ("verifiedHoistExclusivityTVContract", verifiedHoistExclusivityTVContract.theoremRef)
  , ("verifiedUnboxTupleSROATVContract", verifiedUnboxTupleSROATVContract.theoremRef)
  , ("verifiedLoopVectorizeTVContract", verifiedLoopVectorizeTVContract.theoremRef)
  , ("verifiedEqSatContract", (verifiedEqSatContract []).theoremRef)
  , ("verifiedLoopScheduleContract", (verifiedLoopScheduleContract { tileSize := 4, unrollFactor := 1 }).theoremRef)
  , ("verifiedOwnershipRCContract", verifiedOwnershipRCContract.theoremRef)
  , ("verifiedThreadLocalRCContract", verifiedThreadLocalRCContract.theoremRef)
  , ("verifiedAsyncStateMachineContract", verifiedAsyncStateMachineContract.theoremRef)
  , ("verifiedKernelSpecializeContract", verifiedKernelSpecializeContract.theoremRef)
  , ("proofRetentionContract", proofRetentionContract.theoremRef)
  , ("costAutotuneContract", costAutotuneContract.theoremRef)
  , ("accelPassContract", (accelPassContract (fun _ => none)).theoremRef)
  , ("verifiedStochasticCertContract", (verifiedStochasticCertContract).theoremRef)
  , ("algebraicOptPass", algebraicOptPass.theoremRef)
  , ("unboxTupleSROAPass", unboxTupleSROAPass.theoremRef)
  , ("hoistExclusivityPass", hoistExclusivityPass.theoremRef)
  , ("loopVectorizeOptPass", loopVectorizeOptPass.theoremRef)
  , ("kernelFusionPass", kernelFusionPass.theoremRef)
  ] ++
  (defaultPasses.map fun p => (s!"defaultPasses:{p.name}", p.theoremRef)) ++
  (verifiedKernelPasses.map fun p => (s!"verifiedKernelPasses:{p.name}", p.theoremRef)) ++
  (extendedTVPasses.map fun p => (s!"extendedTVPasses:{p.name}", p.theoremRef))

/-- Elaboration-time in-kernel gate: fails `lake build` if ANY entry in `verifiedTheoremRegistry`,
    `verifiedValidatorRegistry`, or `productionPassTheoremRefs` fails resolution, kind check,
    uniqueness, or `AxiomAudit` coverage. -/
elab "#verify_cert_theorem_refs" : command => do
  Elab.Command.liftCoreM do
    let env ← getEnv
    -- 1. Registry uniqueness & 100% ConstantInfo.thmInfo resolution
    let mut seen : Std.HashSet Name := {}
    for n in verifiedTheoremRegistry do
      if seen.contains n then
        throwError s!"[G4-T1] Duplicate theorem Name in verifiedTheoremRegistry: {n}"
      seen := seen.insert n
      match env.find? n with
      | some (.thmInfo _) => pure ()
      | some _ =>
        throwError s!"[G4-T1] Non-theorem declaration in verifiedTheoremRegistry (must be thmInfo): {n}"
      | none =>
        throwError s!"[G4-T1] Dangling Name in verifiedTheoremRegistry (not in Environment): {n}"

    -- 2. 100% AxiomAudit coverage (0 sorryAx, 0 non-standard axioms)
    let mut auditedSet : Std.HashSet Name := {}
    for a in auditedTheoremNames do
      auditedSet := auditedSet.insert a
    for n in verifiedTheoremRegistry do
      unless auditedSet.contains n do
        throwError s!"[G4-T1] Registered theorem {n} is missing from AxiomAudit.auditedTheoremNames"
    unless verifiedAxiomAuditReport.passed && verifiedAxiomAuditReport.forbiddenAxiomsFound.isEmpty do
      throwError "[G4-T1] verifiedAxiomAuditReport did not pass with 0 forbidden axioms"

    -- 3. Validator registry resolves to ConstantInfo.defnInfo and is disjoint from verifiedTheoremRegistry
    for v in verifiedValidatorRegistry do
      match env.find? v with
      | some (.defnInfo _) => pure ()
      | some _ => throwError s!"[G4-T1] Validator {v} is not a ConstantInfo.defnInfo"
      | none => throwError s!"[G4-T1] Dangling validator Name in verifiedValidatorRegistry: {v}"
      if seen.contains v then
        throwError s!"[G4-T1] Non-theorem validator {v} must not appear in verifiedTheoremRegistry"

    -- 4. All production passes and contracts resolve to registered theorems
    for (label, ref) in productionPassTheoremRefs do
      match env.find? ref with
      | some (.thmInfo _) =>
        unless seen.contains ref do
          throwError s!"[G4-T1] Production pass/contract `{label}` theoremRef `{ref}` is not in verifiedTheoremRegistry"
      | some _ =>
        throwError s!"[G4-T1] Production pass/contract `{label}` theoremRef `{ref}` is not a theorem (thmInfo)"
      | none =>
        throwError s!"[G4-T1] Production pass/contract `{label}` theoremRef `{ref}` does not exist in Environment"

    -- 5. M1 elaboration check: confirm old dangling strings truly do NOT exist in Lean's Environment
    let danglingNames : List Name :=
      [ `LeanNative.Proofs.SymbolicTVRefinesSoundness.symbolicValidatedDeclOpt_sound
      , `LeanNative.Proofs.SymbolicTV.validateTranslationDecl
      , `LeanNative.Proofs.PeepholeProofs.uint64_two_mul
      , `LeanNative.Proofs.lowerRealLCNFDecl_sound_str
      ]
    for d in danglingNames do
      if (env.find? d).isSome then
        throwError s!"[G4-T1] Expected dangling mutant name {d} to be absent from Environment"

    -- 6. M2 kind check: confirm abbrev/def targets exist as defnInfo (not thmInfo) and are rejected
    let nonTheoremNames : List Name :=
      [ ``LeanNative.Proofs.validateTranslationDecl
      , ``LeanNative.Proofs.PeepholeProofs.rewriteScalarPeephole_sound
      , ``LeanNative.Proofs.LoopOptProofs.hoistExclusivity_sound
      , ``LeanNative.Proofs.elideAndMutateRC_sound
      ]
    for d in nonTheoremNames do
      match env.find? d with
      | some (.defnInfo _) =>
        if seen.contains d then
          throwError s!"[G4-T1] Non-theorem def/abbrev {d} must NOT be in verifiedTheoremRegistry"
      | _ =>
        throwError s!"[G4-T1] Expected {d} to be a defnInfo for M2 mutant kill"

#verify_cert_theorem_refs

/-! ## Exact Registry Counts & Canonical Fixes -/

#guard verifiedTheoremRegistry.length == 1321
#guard verifiedTheoremRegistry.eraseDups.length == 1321
#guard isRegisteredTheoremName ``LeanNative.Proofs.H3.StrLit.lowerRealLCNFDecl_sound_str == true
#guard isRegisteredTheoremName ``LeanNative.Proofs.symbolicValidatedDeclOpt_sound == true
#guard isRegisteredTheoremName ``LeanNative.Proofs.rewriteCodeVerified_refines == true
#guard isRegisteredTheoremName ``LeanNative.Proofs.hoistExclusivity_sound == true
#guard isRegisteredTheoremName ``LeanNative.Proofs.unboxTupleProj_sound == true
#guard isRegisteredTheoremName ``LeanNative.Transform.elideAndMutateRC_sound == true
#guard isRegisteredTheoremName ``LeanNative.Transform.scheduleStructuredLoop_sound == true
#guard isRegisteredTheoremName ``LeanNative.Transform.optimizeThreadLocalOwnershipRC_sound == true
#guard isRegisteredTheoremName ``LeanNative.Transform.optimizeAsyncStateMachine_refines == true

/-! ## Mutant Kills M1–M4 -/

private def mkTestCert (assur : AssuranceLevel) (ref : Name) : OptimizationCert :=
  { passName := "G4T1Test"
  , declName := "sample_decl"
  , inputHash := "h_in"
  , outputHash := "h_out"
  , changed := true
  , assurance := assur
  , theoremRef := ref
  , notes := "g4-t1 test" }

-- M1: Old dangling prefixes rejected by `isRegisteredTheorem`, `parseVerifiedTheoremRef`, and `verifySingleCert`
#guard isRegisteredTheorem "LeanNative.Proofs.SymbolicTVRefinesSoundness.symbolicValidatedDeclOpt_sound" == false
#guard isRegisteredTheorem "LeanNative.Proofs.SymbolicTV.validateTranslationDecl" == false
#guard isRegisteredTheorem "LeanNative.Proofs.PeepholeProofs.uint64_two_mul" == false
#guard isRegisteredTheorem "LeanNative.Proofs.lowerRealLCNFDecl_sound_str" == false
#guard (parseVerifiedTheoremRef "LeanNative.Proofs.SymbolicTVRefinesSoundness.symbolicValidatedDeclOpt_sound").isNone == true
#guard !(verifySingleCert (mkTestCert .verifiedKernelProof `LeanNative.Proofs.SymbolicTVRefinesSoundness.symbolicValidatedDeclOpt_sound)).1

-- M1 (compile-time elaboration kill): double-backtick reference to old dangling prefix fails to elaborate
/-- error: Unknown constant `LeanNative.Proofs.SymbolicTVRefinesSoundness.symbolicValidatedDeclOpt_sound` -/
#guard_msgs in
#check ``LeanNative.Proofs.SymbolicTVRefinesSoundness.symbolicValidatedDeclOpt_sound

-- M2: `.verifiedKernelProof` citing a `def` or `abbrev` (non-theorem) is rejected fail-closed
#guard isRegisteredTheoremName ``LeanNative.Proofs.validateTranslationDecl == false
#guard isRegisteredTheoremName ``LeanNative.Proofs.PeepholeProofs.rewriteScalarPeephole_sound == false
#guard isRegisteredTheoremName ``LeanNative.Proofs.LoopOptProofs.hoistExclusivity_sound == false
#guard isRegisteredTheoremName ``LeanNative.Proofs.elideAndMutateRC_sound == false
#guard !(verifySingleCert (mkTestCert .verifiedKernelProof ``LeanNative.Proofs.validateTranslationDecl)).1
#guard !(verifySingleCert (mkTestCert .verifiedKernelProof ``LeanNative.Proofs.PeepholeProofs.rewriteScalarPeephole_sound)).1
#guard !(verifySingleCert (mkTestCert .verifiedKernelProof ``LeanNative.Proofs.LoopOptProofs.hoistExclusivity_sound)).1
#guard !(verifySingleCert (mkTestCert .verifiedKernelProof ``LeanNative.Proofs.elideAndMutateRC_sound)).1

-- M3: Empty, anonymous, dangling, or unknown `.translationValidated` ref is rejected fail-closed
#guard !(verifySingleCert (mkTestCert .translationValidated Name.anonymous)).1
#guard !(verifySingleCert (mkTestCert .translationValidated `unknown.validator)).1
#guard !(verifySingleCert (mkTestCert .translationValidated `LeanNative.Proofs.SymbolicTV.validateTranslationDecl)).1
#guard isRegisteredValidator "" == false
#guard isRegisteredValidator "LeanNative.Proofs.SymbolicTV.validateTranslationDecl" == false
#guard isRegisteredValidator "unknown.validator" == false
-- Valid registered TV validator and TV theorem refs are accepted
#guard (verifySingleCert (mkTestCert .translationValidated ``LeanNative.Proofs.validateTranslationDecl)).1
#guard (verifySingleCert (mkTestCert .translationValidated ``LeanNative.Proofs.symbolicValidatedDeclOpt_sound)).1
#guard isRegisteredValidator "LeanNative.Proofs.validateTranslationDecl" == true

-- M4: JSON certificate deserialization fails closed on dangling, unregistered, non-theorem, or empty theoremRef
private def validKernelCert : OptimizationCert :=
  mkTestCert .verifiedKernelProof ``LeanNative.Proofs.rewriteCodeVerified_refines

private def validTVCert : OptimizationCert :=
  mkTestCert .translationValidated ``LeanNative.Proofs.validateTranslationDecl

#guard (match OptimizationCert.parseJson validKernelCert.toJson with | .ok c => c == validKernelCert | .error _ => false)
#guard (match OptimizationCert.parseJson validTVCert.toJson with | .ok c => c == validTVCert | .error _ => false)

private def mkRawCertJson (assurance : String) (theoremRef : String) : String :=
  "{\"passName\":\"P\",\"declName\":\"d\",\"inputHash\":\"a\",\"outputHash\":\"b\"," ++
  s!"\"changed\":true,\"assurance\":\"{assurance}\",\"theoremRef\":\"{theoremRef}\",\"notes\":\"\"}}"

-- M4a: Dangling old prefix in VerifiedKernelProof JSON fails closed
#guard (OptimizationCert.parseJson (mkRawCertJson "VerifiedKernelProof" "LeanNative.Proofs.SymbolicTVRefinesSoundness.symbolicValidatedDeclOpt_sound")).isOk == false
-- M4b: Non-theorem def in VerifiedKernelProof JSON fails closed
#guard (OptimizationCert.parseJson (mkRawCertJson "VerifiedKernelProof" "LeanNative.Proofs.validateTranslationDecl")).isOk == false
-- M4c: Non-theorem abbrev alias in VerifiedKernelProof JSON fails closed
#guard (OptimizationCert.parseJson (mkRawCertJson "VerifiedKernelProof" "LeanNative.Proofs.PeepholeProofs.rewriteScalarPeephole_sound")).isOk == false
-- M4d: Empty theoremRef in VerifiedKernelProof JSON fails closed
#guard (OptimizationCert.parseJson (mkRawCertJson "VerifiedKernelProof" "")).isOk == false
-- M4e: Old dangling SymbolicTV.validateTranslationDecl in TranslationValidated JSON fails closed
#guard (OptimizationCert.parseJson (mkRawCertJson "TranslationValidated" "LeanNative.Proofs.SymbolicTV.validateTranslationDecl")).isOk == false
-- M4f: Unknown validator string in TranslationValidated JSON fails closed
#guard (OptimizationCert.parseJson (mkRawCertJson "TranslationValidated" "forged.validator")).isOk == false
-- M4g: Empty validator string in TranslationValidated JSON fails closed
#guard (OptimizationCert.parseJson (mkRawCertJson "TranslationValidated" "")).isOk == false
-- M4h: Unsupported assurance level JSON fails closed
#guard (OptimizationCert.parseJson (mkRawCertJson "Unsupported" "LeanNative.Proofs.rewriteCodeVerified_refines")).isOk == false

end LeanNative.Tests.TheoremRefResolveTests
