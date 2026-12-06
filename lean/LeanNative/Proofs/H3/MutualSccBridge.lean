import LeanNative.IR.BridgeHelpers.MutualScc
import LeanNative.Proofs.H3.LibClosure

/-!
# H3.4-MUTUAL-SCC (Slice 40C-1) Proofs (`MutualSccBridge.lean`)

Kernel-checked invariants for SCC-atomic mutual recursion lowering (`LeanNative.IR.MutualScc`):

1. **Pre-flight SCC-atomic admission (C1 & C4)**:
   - `sccMemberAdmissible` holds iff `initReason = .leanBody`, `hasCodeBody = true`,
     `isPureIntr = false`, and `isGfSimd = false`.
   - `sccAtomicPrecheck` succeeds iff the SCC is non-empty and EVERY member satisfies
     `sccMemberAdmissible`. Any single `extern`, `implemented_by`, non-code, pure-intrinsic,
     or `gfSimd` member rejects the entire SCC atomically.
   - Links to `InitCalls.initClassOf_leanBody_noForeign` on a real `Lean.Environment`.
2. **All-or-nothing lowering commit & atomic rollback (C1)**:
   - `sccAtomicFinalize` succeeds iff the SCC is non-empty and EVERY member returned `.ok`.
   - Any single `.error` member causes `sccAtomicFinalize` to return `.error` (zero partial
     emissions, zero dangling sibling references).
   - On `.ok outs`, `outs` preserves exact length and exact member names in order.
   - `buildSccMemberCallees` includes every SCC sibling name (pre-declaring all siblings in
     `localCallees`).
3. **Honest bucket accounting (C2)**:
   - `mutualSccOutcomeStatus (.ok outs) = "lowered_unproved"` (strictly `≠ "proved"`).
   - `mutualSccOutcomeStatus (.error r) = "rejected"` (strictly `≠ "mutual_cycle"` and `≠ "proved"`).
4. **Non-vacuous witnesses (C3)**:
   - Concrete 2-node and 3-node SCC admission + finalization witnesses, plus C1/C4 extern-member
     and single-member-failure atomic rollback witnesses.
-/

namespace LeanNative.Proofs.H3.MutualSccBridge

open Lean
open LeanNative.IR.MutualScc
open LeanNative.Runtime

/-! ## 1. Per-member admission invariants (C1 & C4) -/

theorem sccMemberAdmissible_iff (m : SccMemberSpec) :
    sccMemberAdmissible m = true ↔
      m.initReason = .leanBody ∧ m.hasCodeBody = true ∧
      m.isPureIntr = false ∧ m.isGfSimd = false := by
  cases m with
  | mk name r hc pi gs =>
    cases r <;> cases hc
    all_goals cases pi <;> cases gs
    all_goals simp [sccMemberAdmissible, libCalleeAdmit]

theorem sccMemberAdmissible_rejects_extern (n : Name) (s : String) (hc pi gs : Bool) :
    sccMemberAdmissible ⟨n, .externNotInTable s, hc, pi, gs⟩ = false ∧
    sccMemberAdmissible ⟨n, .externNoCSymbol, hc, pi, gs⟩ = false ∧
    sccMemberAdmissible ⟨n, .runtimeTable s, hc, pi, gs⟩ = false := by
  simp [sccMemberAdmissible, libCalleeAdmit]

theorem sccMemberAdmissible_rejects_implementedBy (n impl : Name) (hc pi gs : Bool) :
    sccMemberAdmissible ⟨n, .implementedBy impl, hc, pi, gs⟩ = false := by
  simp [sccMemberAdmissible, libCalleeAdmit]

theorem sccMemberAdmissible_rejects_nonCode (n : Name) (r : InitReason) (pi gs : Bool) :
    sccMemberAdmissible ⟨n, r, false, pi, gs⟩ = false := by
  simp [sccMemberAdmissible]

theorem sccMemberAdmissible_rejects_pureIntr_and_gfSimd (n : Name) (r : InitReason)
    (hc b : Bool) :
    sccMemberAdmissible ⟨n, r, hc, true, b⟩ = false ∧
    sccMemberAdmissible ⟨n, r, hc, b, true⟩ = false := by
  simp [sccMemberAdmissible]

theorem sccMemberCheck_ok_iff (m : SccMemberSpec) :
    sccMemberCheck m = .ok () ↔ sccMemberAdmissible m = true := by
  cases m with
  | mk name r hc pi gs =>
    cases r <;> cases hc
    all_goals cases pi <;> cases gs
    all_goals simp [sccMemberCheck, sccMemberAdmissible, libCalleeAdmit]

theorem sccMemberAdmissible_noForeign (env : Environment) (c : Name) (hc pi gs : Bool)
    (h : sccMemberAdmissible ⟨c, initReasonOf env c, hc, pi, gs⟩ = true) :
    hasForeignImpl env c = false := by
  have hAdm := (sccMemberAdmissible_iff _).1 h
  have hReason : initReasonOf env c = .leanBody := hAdm.1
  have hCls : initClassOf env c = .leanBody := by
    simp [initClassOf, hReason, InitReason.cls]
  exact initClassOf_leanBody_noForeign env c hCls

/-! ## 2. SCC-atomic pre-flight gate (C1 & C4) -/

theorem sccPrecheckList_ok_iff (ms : List SccMemberSpec) :
    sccPrecheckList ms = .ok () ↔ ∀ m ∈ ms, sccMemberAdmissible m = true := by
  induction ms with
  | nil =>
    simp [sccPrecheckList]
  | cons m rest ih =>
    simp only [sccPrecheckList]
    cases hchk : sccMemberCheck m with
    | error r =>
      have hNot : sccMemberAdmissible m ≠ true := by
        intro ht
        have hOk := (sccMemberCheck_ok_iff m).2 ht
        rw [hOk] at hchk
        cases hchk
      constructor
      · intro h
        cases h
      · intro hall
        exact False.elim (hNot (hall m (List.Mem.head rest)))
    | ok u =>
      cases u
      have hm : sccMemberAdmissible m = true := (sccMemberCheck_ok_iff m).1 hchk
      rw [ih]
      constructor
      · intro hrest x hx
        cases hx with
        | head => exact hm
        | tail _ hx' => exact hrest x hx'
      · intro hall x hx
        exact hall x (List.Mem.tail m hx)

theorem sccAtomicPrecheck_empty :
    sccAtomicPrecheck [] = .error .emptyScc := rfl

theorem sccAtomicPrecheck_ok_iff (ms : List SccMemberSpec) :
    sccAtomicPrecheck ms = .ok () ↔ ms ≠ [] ∧ ∀ m ∈ ms, sccMemberAdmissible m = true := by
  cases ms with
  | nil =>
    simp [sccAtomicPrecheck]
  | cons m rest =>
    simp [sccAtomicPrecheck, sccPrecheckList_ok_iff]

theorem sccAtomicPrecheck_rejects_nonLeanBody_member (ms : List SccMemberSpec)
    {m : SccMemberSpec} (hmem : m ∈ ms) (hne : m.initReason ≠ .leanBody) :
    ∃ r : SccRejectReason, sccAtomicPrecheck ms = .error r := by
  cases h : sccAtomicPrecheck ms with
  | error r => exact ⟨r, rfl⟩
  | ok u =>
    cases u
    have hall := ((sccAtomicPrecheck_ok_iff ms).1 h).2
    have hlb := ((sccMemberAdmissible_iff m).1 (hall m hmem)).1
    exact False.elim (hne hlb)

theorem sccAtomicPrecheck_rejects_intrinsic_or_simd_member (ms : List SccMemberSpec)
    {m : SccMemberSpec} (hmem : m ∈ ms)
    (hbad : m.hasCodeBody = false ∨ m.isPureIntr = true ∨ m.isGfSimd = true) :
    ∃ r : SccRejectReason, sccAtomicPrecheck ms = .error r := by
  cases h : sccAtomicPrecheck ms with
  | error r => exact ⟨r, rfl⟩
  | ok u =>
    cases u
    have hall := ((sccAtomicPrecheck_ok_iff ms).1 h).2
    have ⟨_, hcode, hpi, hgs⟩ := (sccMemberAdmissible_iff m).1 (hall m hmem)
    rcases hbad with hnc | hpi' | hgs'
    · rw [hnc] at hcode
      cases hcode
    · rw [hpi'] at hpi
      cases hpi
    · rw [hgs'] at hgs
      cases hgs

/-! ## 3. Atomic all-or-nothing commit & rollback (C1) -/

theorem sccFinalizeList_preserves_names {α : Type}
    (rs : List (Name × Except String α)) {outs : List (Name × α)}
    (h : sccFinalizeList rs = .ok outs) :
    outs.length = rs.length ∧ outs.map Prod.fst = rs.map Prod.fst := by
  induction rs generalizing outs with
  | nil =>
    simp [sccFinalizeList] at h
    subst h
    simp
  | cons p rest ih =>
    rcases p with ⟨n, r⟩
    cases r with
    | error err =>
      simp [sccFinalizeList] at h
    | ok v =>
      simp only [sccFinalizeList] at h
      cases hrest : sccFinalizeList rest with
      | error e =>
        rw [hrest] at h
        cases h
      | ok outs' =>
        rw [hrest] at h
        injection h with hEq
        subst hEq
        have ⟨hlen, hmap⟩ := ih hrest
        simp [hlen, hmap]

theorem sccFinalizeList_atomic_rollback {α : Type}
    (rs : List (Name × Except String α)) {n : Name} {err : String}
    (hmem : (n, .error err) ∈ rs) :
    ∃ n' err', sccFinalizeList rs = .error (.memberLoweringFailed n' err') := by
  induction rs with
  | nil =>
    cases hmem
  | cons p rest ih =>
    rcases p with ⟨m, r⟩
    cases r with
    | error e =>
      exact ⟨m, e, by simp [sccFinalizeList]⟩
    | ok v =>
      cases hmem with
      | tail _ hmem' =>
        obtain ⟨n', err', hres⟩ := ih hmem'
        exact ⟨n', err', by simp [sccFinalizeList, hres]⟩

theorem sccAtomicFinalize_empty {α : Type} :
    sccAtomicFinalize ([] : List (Name × Except String α)) = .error .emptyScc := rfl

theorem sccAtomicFinalize_atomic_rollback {α : Type}
    (rs : List (Name × Except String α)) {n : Name} {err : String}
    (hmem : (n, .error err) ∈ rs) :
    ∃ n' err', sccAtomicFinalize rs = .error (.memberLoweringFailed n' err') := by
  cases rs with
  | nil =>
    cases hmem
  | cons p rest =>
    exact sccFinalizeList_atomic_rollback (p :: rest) hmem

theorem sccAtomicFinalize_preserves_length_and_names {α : Type}
    (rs : List (Name × Except String α)) {outs : List (Name × α)}
    (h : sccAtomicFinalize rs = .ok outs) :
    rs ≠ [] ∧ outs.length = rs.length ∧ outs.map Prod.fst = rs.map Prod.fst := by
  cases rs with
  | nil =>
    simp [sccAtomicFinalize] at h
  | cons p rest =>
    have ⟨hlen, hmap⟩ := sccFinalizeList_preserves_names (p :: rest) h
    exact ⟨List.cons_ne_nil p rest, hlen, hmap⟩

theorem sccAtomicFinalize_all_members_ok {α : Type}
    (rs : List (Name × Except String α)) {outs : List (Name × α)}
    (h : sccAtomicFinalize rs = .ok outs) {n : Name} {r : Except String α}
    (hmem : (n, r) ∈ rs) :
    ∃ v : α, r = .ok v := by
  cases r with
  | ok v => exact ⟨v, rfl⟩
  | error err =>
    obtain ⟨n', err', herr⟩ := sccAtomicFinalize_atomic_rollback rs hmem
    rw [herr] at h
    cases h

/-! ## 4. Honest bucket accounting (C2) & sibling pre-declaration -/

theorem mutualSccOutcomeStatus_ok_lowered_unproved {α : Type} (outs : List (Name × α)) :
    mutualSccOutcomeStatus (.ok outs) = "lowered_unproved" ∧
    mutualSccOutcomeStatus (.ok outs) ≠ "proved" := by
  simp [mutualSccOutcomeStatus, sccLoweredBucket]

theorem mutualSccOutcomeStatus_err_rejected {α : Type} (r : SccRejectReason) :
    mutualSccOutcomeStatus (.error r : Except SccRejectReason (List (Name × α))) = "rejected" ∧
    mutualSccOutcomeStatus (.error r : Except SccRejectReason (List (Name × α))) ≠ "mutual_cycle" ∧
    mutualSccOutcomeStatus (.error r : Except SccRejectReason (List (Name × α))) ≠ "proved" := by
  simp [mutualSccOutcomeStatus]

private theorem dedupPush_subset (xs : List Name) (acc : Array Name) :
    ∀ x ∈ acc.toList,
      x ∈ (xs.foldl (fun cur n => if cur.contains n then cur else cur.push n) acc).toList := by
  induction xs generalizing acc with
  | nil =>
    intro x hx
    exact hx
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl]
    apply ih
    split
    · exact hx
    · exact Array.mem_toList_iff.2 (Array.mem_push.2 (Or.inl (Array.mem_toList_iff.1 hx)))

private theorem dedupPush_mem_input (xs : List Name) (acc : Array Name) :
    ∀ x ∈ xs,
      x ∈ (xs.foldl (fun cur n => if cur.contains n then cur else cur.push n) acc).toList := by
  induction xs generalizing acc with
  | nil =>
    intro x hx
    cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl]
    cases hx with
    | head =>
      apply dedupPush_subset ys
      split
      · rename_i hc
        exact Array.mem_toList_iff.2 (Array.contains_iff_mem.1 hc)
      · exact Array.mem_toList_iff.2 (Array.mem_push_self)
    | tail _ hx' =>
      exact ih _ x hx'

theorem buildSccMemberCallees_mem_scc (sccNames extra : Array Name) {s : Name}
    (hs : s ∈ sccNames.toList) :
    s ∈ (buildSccMemberCallees sccNames extra).toList := by
  unfold buildSccMemberCallees
  simp only [← Array.foldl_toList]
  apply dedupPush_subset extra.toList
  exact dedupPush_mem_input sccNames.toList #[] s hs

/-! ## 5. Non-vacuous concrete 2-node, 3-node & mutant witnesses (C3) -/

theorem mutualScc_twoNode_and_threeNode_witness :
    let twoSpecs : List SccMemberSpec :=
      [⟨`even, .leanBody, true, false, false⟩, ⟨`odd, .leanBody, true, false, false⟩]
    let threeSpecs : List SccMemberSpec :=
      [⟨`cA, .leanBody, true, false, false⟩, ⟨`cB, .leanBody, true, false, false⟩,
       ⟨`cC, .leanBody, true, false, false⟩]
    let twoRes : List (Name × Except String Nat) := [(`even, .ok 1), (`odd, .ok 2)]
    let threeRes : List (Name × Except String Nat) := [(`cA, .ok 1), (`cB, .ok 2), (`cC, .ok 3)]
    sccAtomicPrecheck twoSpecs = .ok () ∧
    sccAtomicPrecheck threeSpecs = .ok () ∧
    mutualSccOutcomeStatus (sccAtomicFinalize twoRes) = "lowered_unproved" ∧
    mutualSccOutcomeStatus (sccAtomicFinalize threeRes) = "lowered_unproved" :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem mutualScc_mutants_killed_witness :
    let externScc : List SccMemberSpec :=
      [⟨`goodA, .leanBody, true, false, false⟩,
       ⟨`extB, .externNotInTable "c_ext", true, false, false⟩]
    let implByScc : List SccMemberSpec :=
      [⟨`goodA, .leanBody, true, false, false⟩,
       ⟨`impB, .implementedBy `impBImpl, true, false, false⟩]
    let gfSimdScc : List SccMemberSpec :=
      [⟨`goodA, .leanBody, true, false, false⟩,
       ⟨`simdB, .leanBody, true, false, true⟩]
    let partialFailRes : List (Name × Except String Nat) :=
      [(`goodA, .ok 1), (`failB, .error "unsupported call")]
    sccAtomicPrecheck externScc = .error (.nonLeanBodyMember `extB (.externNotInTable "c_ext")) ∧
    sccAtomicPrecheck implByScc = .error (.nonLeanBodyMember `impB (.implementedBy `impBImpl)) ∧
    sccAtomicPrecheck gfSimdScc = .error (.intrinsicOrSimdMember `simdB) ∧
    sccAtomicFinalize partialFailRes = .error (.memberLoweringFailed `failB "unsupported call") ∧
    mutualSccOutcomeStatus (sccAtomicFinalize partialFailRes) = "rejected" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end LeanNative.Proofs.H3.MutualSccBridge
