import LeanNative.Transform.AccelPass
import LeanNative.Proofs.CertChecker

/-!
# H3.5 Step 2 accelerator rewrite tests

Kernel-checked (`decide`) acceptance of honest accelerator claims and rejection of tampered
certificates (out-of-range index, swapped rule, truncated or extended sequence, forged target),
plus end-to-end refinement witnesses obtained from `checkClaim_sound`.
-/

namespace LeanNative.Tests.H3AccelRewriteTests

open LeanNative.IR LeanNative.Semantics LeanNative.Proofs
open LeanNative.Transform LeanNative.Transform.Accel LeanNative.Proofs.H3.AccelCertSoundness

private abbrev x : ScalarExpr := .var 0
private abbrev k (n : UInt64) : ScalarExpr := .constU64 n
private abbrev bin (op : BinOp) (a b : ScalarExpr) : ScalarExpr := .binOp op a b

theorem catalog_size : accelCatalog.length = 36 := by decide

/-- Indices used by the tests, resolved by name so a catalog reorder cannot silently shift them. -/
theorem idx_values :
    accelIdx "add_zero_r" = 0 ∧ accelIdx "mul_one_r" = 3 ∧ accelIdx "mul_8_shl" = 14 ∧
    accelIdx "add_assoc_const" = 22 ∧ accelIdx "const_fold" = 28 ∧
    accelIdx "select_same" = 31 ∧ accelIdx "deep_local" = 34 := by decide

/-! ## Honest claims (accepted) -/

/-- `(x * 1) + 0 ⟶ x` by `add_zero_r` then `mul_one_r`. -/
def claimIdChain : AccelClaim := ⟨bin .add (bin .mul x (k 1)) (k 0), x, ⟨[0, 3]⟩⟩

/-- `x * 8 ⟶ x << 3` (strength reduction). -/
def claimMul8 : AccelClaim := ⟨bin .mul x (k 8), bin .shl x (k 3), ⟨[14]⟩⟩

/-- `(x + 3) + 4 ⟶ x + 7` (constant reassociation). -/
def claimAssoc : AccelClaim := ⟨bin .add (bin .add x (k 3)) (k 4), bin .add x (k 7), ⟨[22]⟩⟩

/-- `select c y y ⟶ y`. -/
def claimSelSame : AccelClaim := ⟨.select (.var 1) x x, x, ⟨[31]⟩⟩

/-- Deep: `select c (x*1) (2+3) ⟶ select c x 5` in one bottom-up pass. -/
def claimDeep : AccelClaim :=
  ⟨.select (.var 1) (bin .mul x (k 1)) (bin .add (k 2) (k 3)), .select (.var 1) x (k 5), ⟨[34]⟩⟩

theorem accept_idChain : checkClaim claimIdChain = true := by decide
theorem accept_mul8 : checkClaim claimMul8 = true := by decide
theorem accept_assoc : checkClaim claimAssoc = true := by decide
theorem accept_selSame : checkClaim claimSelSame = true := by decide
theorem accept_deep : checkClaim claimDeep = true := by decide

/-- Non-vacuity of the end-to-end theorem: concrete refinements produced by the checker. -/
theorem idChain_refines : ExprRefines (.scalar claimIdChain.src) (.scalar x) :=
  checkClaim_sound _ accept_idChain
theorem assoc_refines : ExprRefines (.scalar claimAssoc.src) (.scalar claimAssoc.tgt) :=
  checkClaim_sound _ accept_assoc
theorem deep_refines : ExprRefines (.scalar claimDeep.src) (.scalar claimDeep.tgt) :=
  checkClaim_sound _ accept_deep

/-- Wiring witness: the accepted certificate is also accepted by the Step 1 replay. -/
theorem idChain_step1 :
    replayCert accelRules claimIdChain.cert (.scalar claimIdChain.src) = some (.scalar x) :=
  checkClaim_replayCert _ accept_idChain

/-! ## Tampered certificates (rejected) -/

/-- Out-of-range index. -/
theorem reject_oob : checkClaim { claimIdChain with cert := ⟨[0, 36]⟩ } = false :=
  checkClaim_false_of_oob _ 36 (by decide) (by decide)

/-- Steps swapped: `mul_one_r` does not fire on the outer `+ 0`. -/
theorem reject_swapped : checkClaim { claimIdChain with cert := ⟨[3, 0]⟩ } = false := by decide

/-- Truncated sequence: stops at `x * 1`, not the claimed `x`. -/
theorem reject_truncated : checkClaim { claimIdChain with cert := ⟨[0]⟩ } = false := by decide

/-- Extended sequence: the extra step does not fire on `x`. -/
theorem reject_extended : checkClaim { claimIdChain with cert := ⟨[0, 3, 0]⟩ } = false := by decide

/-- Wrong strength reduction: `x * 8` is not `x << 2`. -/
theorem reject_forged_shift : checkClaim { claimMul8 with tgt := bin .shl x (k 2) } = false := by
  decide

/-- Forged reassociation constant: `(x + 3) + 4` is not `x + 12`. -/
theorem reject_forged_assoc : checkClaim { claimAssoc with tgt := bin .add x (k 12) } = false := by
  decide

/-- Wrong rule family: `x * 8` claimed by `const_fold`, which does not fire on a variable. -/
theorem reject_wrong_rule : checkClaim { claimMul8 with cert := ⟨[28]⟩ } = false := by decide

/-- `select c y z` with `y ≠ z` is not collapsed. -/
theorem reject_select_distinct :
    checkClaim ⟨.select (.var 1) x (.var 2), x, ⟨[31]⟩⟩ = false := by decide

/-- Empty certificate accepts only the identity claim. -/
theorem reject_empty : checkClaim { claimMul8 with cert := ⟨[]⟩ } = false := by decide
theorem accept_empty_refl : checkClaim ⟨x, x, ⟨[]⟩⟩ = true := by decide

/-- Fail-closed acceptance keeps the source on a tampered claim. -/
theorem acceptClaim_tampered :
    acceptClaim { claimMul8 with tgt := bin .shl x (k 2) } = claimMul8.src := by decide

/-! ## Strict `const_fold` -/

/-- `const_fold` does not fire on operators it cannot fold (`sar`, checked 256-bit ops). -/
theorem constFold_sar_none : constFold (bin .sar (k 8) (k 1)) = none := by decide
theorem constFold_addChecked256_none : constFold (bin .addChecked256 (k 1) (k 2)) = none := by
  decide
theorem constFold_add_fires : constFold (bin .add (k 2) (k 3)) = some (k 5) := by decide
theorem reject_constFold_sar_noop : checkClaim ⟨bin .sar (k 8) (k 1), bin .sar (k 8) (k 1), ⟨[28]⟩⟩
    = false := by decide

/-! ## Fail-closed code lift -/

private def code0 : LNIRCode := .letBind 1 .i64 (.scalar claimIdChain.src) (.ret 1)

#guard match applyCheckedClaimCode claimIdChain code0 with
  | some (.letBind _ _ v _) => v == .scalar x
  | _ => false

theorem idChain_code_refines :
    CodeRefines code0 (applyRewriteCertCode accelRules claimIdChain.cert code0) :=
  (checkClaim_code_sound _ accept_idChain code0).2

theorem tampered_code_rejected :
    applyCheckedClaimCode { claimIdChain with cert := ⟨[3, 0]⟩ } code0 = none :=
  applyCheckedClaimCode_eq_none _ reject_swapped code0

/-! ## Certified pass runner: honest search and tampered-certificate mutants

`loopCode` puts one site in a `seqFor` loop body and one in a `customScalar` kernel. The honest
proposer rewrites both; each mutant corrupts the certificate or the target, and the proved
checker rejects it, so the runner returns the code unchanged. -/

private def loopCode : LNIRCode :=
  .seqFor 3 1 2 4 0 .i64 (.letBind 5 .i64 (.scalar claimIdChain.src) (.ret 5))
    (.parFor 6 2 [0] .i64 (.customScalar 7 [0] claimMul8.src) (.ret 6))

private def loopCodeOpt : LNIRCode :=
  .seqFor 3 1 2 4 0 .i64 (.letBind 5 .i64 (.scalar x) (.ret 5))
    (.parFor 6 2 [0] .i64 (.customScalar 7 [0] claimMul8.tgt) (.ret 6))

/-- Honest search: the catalogued certificate for each known site. -/
private def honest : AccelProposer := fun s =>
  if s = claimIdChain.src then some (claimIdChain.tgt, claimIdChain.cert)
  else if s = claimMul8.src then some (claimMul8.tgt, claimMul8.cert) else none

/-- Tampered-certificate mutants of `honest`, each a different corruption. -/
private def mutate (f : AccelClaim → AccelClaim) : AccelProposer := fun s =>
  (honest s).map fun (t, c) => let m := f ⟨s, t, c⟩; (m.tgt, m.cert)

private def mutOob : AccelProposer := mutate fun c => { c with cert := ⟨c.cert.steps ++ [36]⟩ }
private def mutSwap : AccelProposer := mutate fun c => { c with cert := ⟨c.cert.steps.reverse ++ [0]⟩ }
private def mutTrunc : AccelProposer := mutate fun c => { c with cert := ⟨c.cert.steps.dropLast⟩ }
private def mutWrongRule : AccelProposer := mutate fun c => { c with cert := ⟨c.cert.steps.map (· + 1)⟩ }
private def mutForgedTgt : AccelProposer := mutate fun c => { c with tgt := .constU64 0 }
private def mutForgedShift : AccelProposer :=
  mutate fun c => { c with tgt := bin .shl x (k 2), cert := ⟨[14]⟩ }

theorem runner_honest_rewrites_loop : runAccelCode honest loopCode = loopCodeOpt := rfl
theorem runner_honest_refines : CodeRefines loopCode (runAccelCode honest loopCode) :=
  runAccelCode_sound honest loopCode

theorem kill_oob : runAccelCode mutOob loopCode = loopCode := rfl
theorem kill_swap : runAccelCode mutSwap loopCode = loopCode := rfl
theorem kill_trunc : runAccelCode mutTrunc loopCode = loopCode := rfl
theorem kill_wrongRule : runAccelCode mutWrongRule loopCode = loopCode := rfl
theorem kill_forgedTgt : runAccelCode mutForgedTgt loopCode = loopCode := rfl
theorem kill_forgedShift : runAccelCode mutForgedShift loopCode = loopCode := rfl

/-- Non-vacuity of the mutant matrix: every mutant differs from the honest proposal. -/
theorem mutants_nonvacuous : [mutOob, mutSwap, mutTrunc, mutWrongRule, mutForgedTgt,
    mutForgedShift].all (fun m => m claimIdChain.src != honest claimIdChain.src) = true := by decide

/-- Generic kill: a proposer whose every claim is rejected cannot change any code. -/
theorem forgedTgt_rejected_everywhere (code : LNIRCode) :
    runAccelCode (fun _ => some (.constU64 0, ⟨[36]⟩)) code = code :=
  runAccelCode_rejected_id _ (fun _ _ _ h => by
    cases h; exact checkClaim_false_of_oob _ 36 (by simp) (by decide)) code

-- Reference single-rule search (`ruleProposer`) on the post-pipeline `fma` site shape.
#guard runAccelCode (ruleProposer (accelIdx "fma_split"))
    (.parFor 4 3 [0, 1, 2] .i64 (.customScalar 10 [0, 1, 2] (.fma (.var 0) (.var 1) (.var 2))) (.ret 4))
  == .parFor 4 3 [0, 1, 2] .i64
    (.customScalar 10 [0, 1, 2] (bin .add (bin .mul (.var 0) (.var 1)) (.var 2))) (.ret 4)

/-! ## Registry names resolve to the declared theorems -/

/-- Elaboration-checked names (a double-backtick literal fails on an undeclared constant) of the
20 H3.5 Step 2/3 registry entries; every one is registered under its exact fully-qualified name. -/
def accelRegistryNames : List Lean.Name :=
  [ ``LeanNative.Proofs.H3.AccelCertSoundness.strictSteps_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.strictSteps_replaySteps
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_replayCert
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.acceptClaim_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_code_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.applyCheckedClaimCode_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.applyCheckedClaimCode_eq_none
  , ``LeanNative.Proofs.H3.AccelCertSoundness.strictSteps_eq_none_of_oob
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_false_of_oob
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_false_of_noFire
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_false_of_tgt
  , ``LeanNative.Proofs.H3.AccelCertSoundness.checkClaim_iff
  , ``LeanNative.Proofs.H3.AccelCertSoundness.gateProposal_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.gateProposal_changed
  , ``LeanNative.Proofs.H3.AccelCertSoundness.runAccelCode_sound
  , ``LeanNative.Proofs.H3.AccelCertSoundness.runAccelCode_rejected_id
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.deepRewrite_sound
  , ``LeanNative.Proofs.H3.AccelRuleSoundness.deep_sound
  , ``LeanNative.Transform.Accel.firstMatch_sound ]

#guard accelRegistryNames.length == 20
#guard accelRegistryNames.all (isRegisteredTheorem ·.toString)
#guard (verifiedTheoremRegistry.filter fun n => n.toString.startsWith "LeanNative.Proofs.H3.Accel" ||
  n.toString.startsWith "LeanNative.Transform.Accel.").length == 20
#guard !isRegisteredTheorem "LeanNative.Proofs.checkClaim_sound"

end LeanNative.Tests.H3AccelRewriteTests
