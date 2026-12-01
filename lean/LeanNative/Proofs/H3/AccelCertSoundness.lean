import LeanNative.Transform.AccelCatalog
import LeanNative.Proofs.SuperoptSoundness

/-!
# H3.5 Step 2: end-to-end soundness of the accelerator certificate checker

An accelerator claim `src ⟶ tgt` accepted by `checkClaim` is a refinement, and the accepted
certificate replays through the Step 1 checker (`replayCert accelRules`) to exactly `tgt`, so the
Step 1 soundness theorem `replayCert_sound` is the one that discharges it. Rejection is fail-closed:
an out-of-range index, a named rule that does not fire, or a wrong claimed target each reject.
-/

namespace LeanNative.Proofs.H3.AccelCertSoundness

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Proofs
open LeanNative.Transform.Accel

theorem strictSteps_sound (cat : List AccelRule) (steps : List Nat) (e e' : ScalarExpr)
    (h : strictSteps cat steps e = some e') : ExprRefines (.scalar e) (.scalar e') := by
  induction steps generalizing e with
  | nil => cases h; exact ExprRefines.refl _
  | cons i is ih =>
    simp only [strictSteps] at h
    split at h
    · contradiction
    · rename_i r _
      split at h
      · contradiction
      · rename_i s hs; exact ExprRefines.trans (r.sound e s hs) (ih s h)

/-- A strict replay is also a Step 1 replay over the lifted alphabet. -/
theorem strictSteps_replaySteps (cat : List AccelRule) (steps : List Nat) (e e' : ScalarExpr)
    (h : strictSteps cat steps e = some e') :
    replaySteps (cat.map AccelRule.toVerified) steps (.scalar e) = some (.scalar e') := by
  induction steps generalizing e with
  | nil => cases h; rfl
  | cons i is ih =>
    simp only [strictSteps] at h
    split at h
    · contradiction
    · rename_i r hr
      split at h
      · contradiction
      · rename_i s hs
        simp only [replaySteps, List.getElem?_map, hr, Option.map_some]
        simpa [AccelRule.toVerified, AccelRule.applyExpr, hs] using ih s h

/-- Wiring: an accepted claim replays through the Step 1 checker to exactly the claimed target. -/
theorem checkClaim_replayCert (c : AccelClaim) (h : checkClaim c = true) :
    replayCert accelRules c.cert (.scalar c.src) = some (.scalar c.tgt) :=
  strictSteps_replaySteps accelCatalog c.cert.steps c.src c.tgt (by simpa [checkClaim, checkClaimIn] using h)

/-- End-to-end soundness, discharged by the Step 1 theorem `replayCert_sound`. -/
theorem checkClaim_sound (c : AccelClaim) (h : checkClaim c = true) :
    ExprRefines (.scalar c.src) (.scalar c.tgt) :=
  replayCert_sound (checkClaim_replayCert c h)

/-- Fail-closed acceptance always refines the source. -/
theorem acceptClaim_sound (c : AccelClaim) : ExprRefines (.scalar c.src) (.scalar (acceptClaim c)) := by
  unfold acceptClaim
  split
  · exact checkClaim_sound c ‹_›
  · exact ExprRefines.refl _

/-- Code-level soundness of the fail-closed lift: any produced code was gated by an accepted claim
and refines the input (Step 1 lift `applyRewriteCertCode_sound`). -/
theorem applyCheckedClaimCode_sound (c : AccelClaim) (code code' : LNIRCode)
    (h : applyCheckedClaimCode c code = some code') :
    checkClaim c = true ∧ CodeRefines code code' := by
  unfold applyCheckedClaimCode at h
  split at h
  · cases h; exact ⟨‹_›, applyRewriteCertCode_sound accelRules c.cert code⟩
  · contradiction

/-- Code-level: an accepted claim (`checkClaim c = true`) rewrites every `letBind` RHS soundly. -/
theorem checkClaim_code_sound (c : AccelClaim) (h : checkClaim c = true) (code : LNIRCode) :
    applyCheckedClaimCode c code = some (applyRewriteCertCode accelRules c.cert code) ∧
      CodeRefines code (applyRewriteCertCode accelRules c.cert code) :=
  ⟨by simp [applyCheckedClaimCode, h], applyRewriteCertCode_sound accelRules c.cert code⟩

/-- Fail-closed: a rejected claim (`checkClaim c = false`) rewrites no code. -/
theorem applyCheckedClaimCode_eq_none (c : AccelClaim) (h : checkClaim c = false)
    (code : LNIRCode) : applyCheckedClaimCode c code = none := by
  simp [applyCheckedClaimCode, h]

/-! ## Certified accelerator pass runner -/

/-- One gated site refines, whatever the (untrusted) proposer returns. -/
theorem gateProposal_sound (p : AccelProposer) (s : ScalarExpr) :
    ExprRefines (.scalar s) (.scalar (gateProposal p s)) := by
  unfold gateProposal
  split
  · exact acceptClaim_sound ⟨s, _, _⟩
  · exact ExprRefines.refl _

/-- A site changes only through a claim that the proved checker accepted. -/
theorem gateProposal_changed (p : AccelProposer) (s : ScalarExpr) (h : gateProposal p s ≠ s) :
    ∃ tgt cert, p s = some (tgt, cert) ∧ checkClaim ⟨s, tgt, cert⟩ = true ∧ gateProposal p s = tgt := by
  cases hp : p s with
  | none => simp [gateProposal, hp] at h
  | some pr =>
    obtain ⟨tgt, cert⟩ := pr
    cases hc : checkClaim ⟨s, tgt, cert⟩ with
    | false => simp [gateProposal, hp, acceptClaim, hc] at h
    | true => exact ⟨tgt, cert, rfl, hc, by simp [gateProposal, hp, acceptClaim, hc]⟩

/-- Soundness of the certified accelerator pass: for every proposer, including a lying one, the
output refines the input. Covers `letBind` RHSs, `customScalar` kernels and `seqFor` loop bodies. -/
theorem runAccelCode_sound (p : AccelProposer) (code : LNIRCode) :
    CodeRefines code (runAccelCode p code) := by
  induction code with
  | letBind d ty v k ih =>
    cases v with
    | scalar s => exact CodeRefines.letBind_congr (gateProposal_sound p s) ih
    | _ => exact CodeRefines.letBind_congr (ExprRefines.refl _) ih
  | rawStore _ _ _ _ _ ih => exact CodeRefines.rawStore_congr ih
  | incRef _ _ _ ih => exact CodeRefines.incRef_congr ih
  | decRef _ _ _ ih => exact CodeRefines.decRef_congr ih
  | ite _ _ _ iht ihe => exact CodeRefines.ite_congr iht ihe
  | seqFor _ _ _ _ _ _ _ _ ihs ihk => exact CodeRefines.seqFor_congr ihs ihk
  | parFor ov lv ins ty kern k ih =>
    cases kern with
    | customScalar iv vs body =>
      intro fuel env st v st' hsrc
      simp only [runAccelCode, evalCode] at hsrc ⊢
      cases hp : evalParFor fuel env st lv ins (.customScalar iv vs body) ty with
      | error err => simp [hp] at hsrc
      | ok pair =>
        rw [hp] at hsrc
        rw [evalParFor_customScalar_refines fuel env st lv ins iv vs body _ pair ty
          (gateProposal_sound p body) hp]
        exact ih fuel (env.bind ov pair.1) pair.2 v st' hsrc
    | _ => exact CodeRefines.parFor_congr ih
  | ret _ | unreachable => exact CodeRefines.refl _

/-- A proposer that only ever lies (every claim rejected) leaves the code unchanged. -/
theorem runAccelCode_rejected_id (p : AccelProposer)
    (hp : ∀ s tgt cert, p s = some (tgt, cert) → checkClaim ⟨s, tgt, cert⟩ = false)
    (code : LNIRCode) : runAccelCode p code = code := by
  have hg : ∀ s, gateProposal p s = s := fun s => by
    unfold gateProposal
    split
    · rename_i tgt cert h; simp [acceptClaim, hp s tgt cert h]
    · rfl
  induction code with
  | letBind d ty v k ih => cases v <;> simp [runAccelCode, hg, ih]
  | parFor _ _ _ _ kern _ ih => cases kern <;> simp [runAccelCode, hg, ih]
  | _ => simp_all [runAccelCode]

/-! ## Fail-closed rejection -/

theorem strictSteps_eq_none_of_oob (cat : List AccelRule) (steps : List Nat) (i : Nat)
    (hi : i ∈ steps) (hoob : cat.length ≤ i) (e : ScalarExpr) : strictSteps cat steps e = none := by
  induction steps generalizing e with
  | nil => contradiction
  | cons j js ih =>
    simp only [strictSteps]
    rcases List.mem_cons.mp hi with rfl | hj
    · rw [List.getElem?_eq_none hoob]
    · split
      · rfl
      · split
        · rfl
        · exact ih hj _

/-- Any out-of-range step index rejects the claim, whatever `src` and `tgt` are. -/
theorem checkClaim_false_of_oob (c : AccelClaim) (i : Nat) (hi : i ∈ c.cert.steps)
    (hoob : accelCatalog.length ≤ i) : checkClaim c = false := by
  simp [checkClaim, checkClaimIn, strictSteps_eq_none_of_oob _ _ i hi hoob]

/-- A first step whose rule does not fire on `src` rejects the claim. -/
theorem checkClaim_false_of_noFire (c : AccelClaim) (i : Nat) (is : List Nat) (r : AccelRule)
    (hs : c.cert.steps = i :: is) (hr : accelCatalog[i]? = some r) (hn : r.step c.src = none) :
    checkClaim c = false := by
  simp [checkClaim, checkClaimIn, hs, strictSteps, hr, hn]

/-- A wrong claimed target rejects the claim. -/
theorem checkClaim_false_of_tgt (c : AccelClaim) (e : ScalarExpr)
    (hr : strictSteps accelCatalog c.cert.steps c.src = some e) (hne : e ≠ c.tgt) :
    checkClaim c = false := by
  simp [checkClaim, checkClaimIn, hr, hne]

/-- Accepted claims are exactly those whose strict replay reaches the claimed target. -/
theorem checkClaim_iff (c : AccelClaim) :
    checkClaim c = true ↔ strictSteps accelCatalog c.cert.steps c.src = some c.tgt := by
  simp [checkClaim, checkClaimIn]

end LeanNative.Proofs.H3.AccelCertSoundness
