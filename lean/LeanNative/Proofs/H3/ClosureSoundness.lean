import LeanNative.Runtime.ClosureLowering

/-!
# H3.3 Step 1: Closure & Partial Application (`PAP`) Soundness Proofs (`ClosureSoundness.lean`)

Mechanized soundness proofs for Lean 4's closure & partial application runtime (`lean.h` v4.35.0,
`docs/H3_RUNTIME_OBJECTS.md` §3.5):
1. Closure ABI layout (`LeanClosure = 245` disjoint from constructors `≤ 243` and `LeanMPZ = 250`,
   LP64/ILP32 `lean_closure_byte_size`, `ClosureRtSym` closure/distinctness/ABI agreement with
   H3.2-0 `RuntimeTable.lean`, `lean_apply_m` `n > 16` precondition).
2. Heap framing (`HeapExtends`, `HeapLiveExtends`, `HeapPreservesOther`, `HeapIdsBounded`,
   `HeapAcyclic`) and RC primitives (`incRefObj`, `incRefVals`, shared `decRefObj`, exclusive
   `delObjShell`, exact `incRef`/`decRef` cancellation).
3. Two-phase C ABI closure initialization (`lean_alloc_closure` + `lean_closure_set` loop)
   refining atomic `allocClosureWithFixed`, exclusive write guard on `lean_closure_set`,
   and borrowed read invariance on `lean_closure_get`.
4. Exclusive (`rc = 1` shell transfer) vs shared (`rc > 1` fixed-arg `incRef` + closure `decRef`)
   closure release, plus `mkBoxedWrapper` (CC1) ownership accounting.
5. `applyClosure` under-application (`m_num_fixed' = m_num_fixed + k < m_arity`), exact-application
   (invoking `m_fun` with `fixed ++ args`, and direct-call equivalence when `fixed = []`), and
   over-application (saturating first `m_arity - m_num_fixed` args then applying remaining args).
6. End-to-end forward simulation `lowerClosureCode_sound` over `closureRuntimeTableFull`,
   positive non-vacuity witness `closureLowering_posWitness`, and 5 kernel-refuted mutants
   (`mutantArityOffByOne_killed`, `mutantWrongArgOrder_killed`, `mutantDropOverAppArgs_killed`,
   `mutantNoIncFixedOnShared_killed`, `mutantLowerSkipIncRef_killed`).

Zero `inductive`, `structure`, or spec `def` declarations live in this file so
`audit-spec --policy strict-proofs` passes with `0 forbidden_scope_decls`.
-/

namespace LeanNative.Proofs.H3.Closure

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime

/-! ## 1. Closure layout & closed `ClosureRtSym` ABI table theorems -/

theorem leanClosureTag_disjoint_ctor : leanMaxCtorTag < leanClosureTag := by decide

theorem leanClosureTag_disjoint_mpz : leanClosureTag ≠ leanMPZTag := by decide

theorem closureHeaderBytes_lp64 {arch : TargetArch} (h : arch.isILP32 = false) :
    closureHeaderBytes arch = 24 := by
  simp [closureHeaderBytes, h]

theorem closureHeaderBytes_ilp32 {arch : TargetArch} (h : arch.isILP32 = true) :
    closureHeaderBytes arch = 16 := by
  simp [closureHeaderBytes, h]

theorem closureByteSize_mono (arch : TargetArch) {k1 k2 : Nat} (h : k1 ≤ k2) :
    closureByteSize arch k1 ≤ closureByteSize arch k2 := by
  unfold closureByteSize
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem closureRtSym_count : ClosureRtSym.all.length = 21 := by decide

theorem closureRtSym_mem_all (r : ClosureRtSym) : r ∈ ClosureRtSym.all := by
  cases r <;> decide

theorem closureRtSym_all_sym_nodup : (ClosureRtSym.all.map ClosureRtSym.sym).Nodup := by
  decide

theorem closureRtSym_ofSym?_sym (r : ClosureRtSym) : ClosureRtSym.ofSym? r.sym = some r := by
  cases r <;> decide

theorem closureRtSym_ofSym?_eq_some {s : String} {r : ClosureRtSym}
    (h : ClosureRtSym.ofSym? s = some r) : r.sym = s := by
  simpa [ClosureRtSym.ofSym?] using List.find?_some h

theorem closureRtSym_sym_injective {r s : ClosureRtSym} (h : r.sym = s.sym) : r = s :=
  Option.some.inj ((closureRtSym_ofSym?_sym r).symm.trans (h ▸ closureRtSym_ofSym?_sym s))

theorem closureRuntimeTable_sym (fuel : Nat) (fns : ClosureFnTable) (r : ClosureRtSym) :
    closureRuntimeTable fuel fns r.sym = some (r.entry fuel fns) := by
  simp [closureRuntimeTable, closureRtSym_ofSym?_sym]

theorem closureRuntimeTableFull_sym (fuel : Nat) (fns : ClosureFnTable) (r : ClosureRtSym) :
    closureRuntimeTableFull fuel fns r.sym = some (r.entry fuel fns) := by
  simp [closureRuntimeTableFull, closureRuntimeTable_sym]

theorem closureRuntimeTable_closed {fuel : Nat} {fns : ClosureFnTable}
    {s : String} {e : RuntimeEntry} (h : closureRuntimeTable fuel fns s = some e) :
    ∃ r : ClosureRtSym, r.entry fuel fns = e ∧ r.sym = s := by
  simp only [closureRuntimeTable, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rfl, closureRtSym_ofSym?_eq_some hr⟩

theorem closureRuntimeTable_key {fuel : Nat} {fns : ClosureFnTable}
    {s : String} {e : RuntimeEntry} (h : closureRuntimeTable fuel fns s = some e) :
    e.sym = s := by
  obtain ⟨r, rfl, hs⟩ := closureRuntimeTable_closed h
  exact hs

theorem closureRuntimeTable_shim {fuel : Nat} {fns : ClosureFnTable}
    {s : String} {e : RuntimeEntry} (h : closureRuntimeTable fuel fns s = some e) :
    ∃ t, s = "lean_" ++ t ∧ e.shim = "lean_native_rt_" ++ t := by
  obtain ⟨r, rfl, rfl⟩ := closureRuntimeTable_closed h
  exact ⟨r.stem, rfl, rfl⟩

/-- Exact ABI signature agreement between H3.3 `ClosureRtSym` and H3.2-0 `RuntimeTable.lean`. -/
theorem closureRtSym_h320_sig_agreement :
    ClosureRtSym.allocClosure.sig = RtSym.allocClosure.sig ∧
    ClosureRtSym.closureSet.sig = RtSym.closureSet.sig :=
  ⟨rfl, rfl⟩

/-- Every `lean_apply_1..16` takes `k + 1` owned `lean_obj_arg`s and returns an owned `lean_obj_res`. -/
theorem closureRtSym_applyK_all_owned (r : ClosureRtSym) {k : Nat}
    (h : r.fixedApplyArity? = some k) :
    r.sig = ⟨List.replicate (k + 1) .owned, .owned⟩ := by
  cases r
  all_goals simp [ClosureRtSym.fixedApplyArity?] at h
  all_goals
    subst h
    rfl

/-- `lean_closure_set` is the unique closure entry taking a `u_lean_obj_arg` (`.unique`). -/
theorem closureRtSym_unique_only_closureSet (r : ClosureRtSym) (h : .unique ∈ r.sig.args) :
    r = .closureSet := by
  cases r <;> simp_all [ClosureRtSym.sig]

/-- `lean_closure_get` is the unique closure entry borrowing its closure (`b_lean_obj_arg`). -/
theorem closureRtSym_borrowed_only_closureGet (r : ClosureRtSym) (h : .borrowed ∈ r.sig.args) :
    r = .closureGet := by
  cases r <;> simp_all [ClosureRtSym.sig]

/-- `applyOfArity?` and `fixedApplyArity?` form an exact bijection on `1..16`. -/
theorem applyOfArity?_fixedApplyArity? {k : Nat} (h1 : 1 ≤ k) (h16 : k ≤ 16) :
    ∃ r, ClosureRtSym.applyOfArity? k = some r ∧ r.fixedApplyArity? = some k := by
  match k with
  | 1  => exact ⟨.apply1, rfl, rfl⟩  | 2  => exact ⟨.apply2, rfl, rfl⟩
  | 3  => exact ⟨.apply3, rfl, rfl⟩  | 4  => exact ⟨.apply4, rfl, rfl⟩
  | 5  => exact ⟨.apply5, rfl, rfl⟩  | 6  => exact ⟨.apply6, rfl, rfl⟩
  | 7  => exact ⟨.apply7, rfl, rfl⟩  | 8  => exact ⟨.apply8, rfl, rfl⟩
  | 9  => exact ⟨.apply9, rfl, rfl⟩  | 10 => exact ⟨.apply10, rfl, rfl⟩
  | 11 => exact ⟨.apply11, rfl, rfl⟩ | 12 => exact ⟨.apply12, rfl, rfl⟩
  | 13 => exact ⟨.apply13, rfl, rfl⟩ | 14 => exact ⟨.apply14, rfl, rfl⟩
  | 15 => exact ⟨.apply15, rfl, rfl⟩ | 16 => exact ⟨.apply16, rfl, rfl⟩
  | 0 => omega
  | _ + 17 => omega

/-- `lean_apply_m` enforces `lean.h:1000` precondition `n > 16`. -/
theorem rtApplyM_rejects_le_16 (fuel : Nat) (fns : ClosureFnTable) (st : HeapState)
    (clVal : Val) (args : List Val) (hle : args.length ≤ leanClosureMaxArgs) :
    rtApplyM fuel fns (clVal :: args) st =
      .error (.typeError "lean_apply_m requires n > 16 arguments (lean.h precondition)") := by
  unfold rtApplyM
  have hnot : ¬ args.length > leanClosureMaxArgs := by omega
  simp [hnot]

/-! ## 2. Heap framing (`HeapExtends`, `HeapLiveExtends`, `HeapPreservesOther`) & RC lemmas -/

theorem heapLiveExtends_refl (st : HeapState) : HeapLiveExtends st st :=
  ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ h => h⟩

theorem heapLiveExtends_trans {s1 s2 s3 : HeapState}
    (h12 : HeapLiveExtends s1 s2) (h23 : HeapLiveExtends s2 s3) : HeapLiveExtends s1 s3 :=
  ⟨Nat.le_trans h12.1 h23.1,
   fun id => Nat.le_trans (h12.2.1 id) (h23.2.1 id),
   fun id o h => h23.2.2 id o (h12.2.2 id o h)⟩

theorem heapExtends_imp_heapLiveExtends {s1 s2 : HeapState} (h : HeapExtends s1 s2) :
    HeapLiveExtends s1 s2 := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro id
  by_cases hrc : s1.getObjRefCount id = 0
  · rw [hrc]; exact Nat.zero_le _
  · rw [h.2.1 id hrc]; exact Nat.le_refl _

theorem heapExtends_trans_cl {s1 s2 s3 : HeapState}
    (h12 : HeapExtends s1 s2) (h23 : HeapExtends s2 s3) : HeapExtends s1 s3 := by
  refine ⟨Nat.le_trans h12.1 h23.1, ?_, fun id o h => h23.2.2 id o (h12.2.2 id o h)⟩
  intro id hne
  have hrc2 := h12.2.1 id hne
  rw [h23.2.1 id (by rw [hrc2]; exact hne), hrc2]

theorem heapIdsBounded_empty_cl : HeapIdsBounded HeapState.empty := by
  constructor
  · intro _ _ _ h _; cases h
  · intro _ h; cases h

theorem heapAcyclic_empty : HeapAcyclic HeapState.empty := by
  intro o hmem; cases hmem

private theorem getObjRefCount_le_nextId_cl {st : HeapState} (hb : HeapIdsBounded st) {id : Nat}
    (hne : st.getObjRefCount id ≠ 0) : id ≤ st.nextId := by
  unfold HeapState.getObjRefCount at hne
  cases hfind : st.refCounts.find? (fun (isObj, id', _) => isObj && id' == id) with
  | none => rw [hfind] at hne; exact absurd rfl hne
  | some p =>
    obtain ⟨isObj, id', rc⟩ := p
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨rfl, rfl⟩
    exact hb.1 true id' rc hmem rfl

private theorem getObjRefCount_zero_of_gt_nextId {st : HeapState} (hb : HeapIdsBounded st)
    {id : Nat} (hgt : st.nextId < id) : st.getObjRefCount id = 0 := by
  cases hrc : st.getObjRefCount id with
  | zero => rfl
  | succ k =>
    have hle := getObjRefCount_le_nextId_cl hb (by rw [hrc]; exact Nat.succ_ne_zero k)
    omega

theorem liveHeapObj_rc_ne_zero_cl {st : HeapState} {id : Nat} {o : HeapObj}
    (h : st.liveHeapObj id = .ok o) : st.getObjRefCount id ≠ 0 := by
  unfold HeapState.liveHeapObj at h
  split at h
  · cases h
  · next hne => simpa using hne

theorem liveHeapObj_mem_heapObjs {st : HeapState} {id : Nat} {o : HeapObj}
    (h : st.liveHeapObj id = .ok o) : o ∈ st.heapObjs ∧ o.id = id := by
  unfold HeapState.liveHeapObj at h
  split at h
  · cases h
  · cases hfind : st.findHeapObj id with
    | none => rw [hfind] at h; cases h
    | some o' =>
      rw [hfind] at h; cases h
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [beq_iff_eq] at hpred
      exact ⟨hmem, hpred⟩

theorem liveHeapObj_id_le_nextId {st : HeapState} (hb : HeapIdsBounded st) {id : Nat} {o : HeapObj}
    (h : st.liveHeapObj id = .ok o) : id ≤ st.nextId :=
  getObjRefCount_le_nextId_cl hb (liveHeapObj_rc_ne_zero_cl h)

private theorem mem_of_mem_set {α : Type} {xs : List α} {idx : Nat} {a x : α}
    (h : x ∈ xs.set idx a) : x = a ∨ x ∈ xs := by
  induction xs generalizing idx with
  | nil => cases h
  | cons hd tl ih =>
    cases idx with
    | zero =>
      rcases List.mem_cons.mp h with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem hd htl)
    | succ i =>
      rcases List.mem_cons.mp h with rfl | htl
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih htl with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem hd hmem)

private theorem filter_refCounts_fresh_cl {st : HeapState} (hb : HeapIdsBounded st) :
    st.refCounts.filter (fun (isObj, id, _) => !isObj || id != st.nextId + 1) = st.refCounts := by
  rw [List.filter_eq_self]
  intro ⟨isObj, id, rc⟩ hmem
  cases isObj with
  | false => simp
  | true =>
    have hle := hb.1 true id rc hmem rfl
    have hne : id ≠ st.nextId + 1 := by omega
    simp [hne]

private theorem filter_heapObjs_fresh_cl {st : HeapState} (hb : HeapIdsBounded st) :
    st.heapObjs.filter (fun o => o.id != st.nextId + 1) = st.heapObjs := by
  rw [List.filter_eq_self]
  intro o hmem
  have hle := hb.2 o hmem
  have hne : o.id ≠ st.nextId + 1 := by omega
  simp [hne]

private theorem find?_filter_ne_ref {refs : List (Bool × Nat × Nat)} {targetId id : Nat}
    (hne : id ≠ targetId) :
    (refs.filter (fun (isObj, id', _) => !isObj || id' != targetId)).find?
      (fun (isObj, id', _) => isObj && id' == id) =
    refs.find? (fun (isObj, id', _) => isObj && id' == id) := by
  induction refs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨isObj, id', rc⟩
    cases isObj with
    | false => simp [List.filter, List.find?, ih]
    | true =>
      by_cases h1 : id' = targetId
      · subst h1
        have hne' : (id' == id) = false := beq_false_of_ne (Ne.symm hne)
        simp [List.filter, List.find?, hne', ih]
      · have hkeep : (!true || (id' != targetId)) = true := by simp [bne_iff_ne, h1]
        simp only [List.filter, hkeep, List.find?, Bool.true_and]
        cases id' == id
        · exact ih
        · rfl

private theorem find?_filter_ne_obj {objs : List HeapObj} {targetId id : Nat}
    (hne : id ≠ targetId) :
    (objs.filter (fun o => o.id != targetId)).find? (fun o => o.id == id) =
    objs.find? (fun o => o.id == id) := by
  induction objs with
  | nil => rfl
  | cons o tl ih =>
    by_cases h1 : o.id = targetId
    · have hne' : (targetId == id) = false := beq_false_of_ne (Ne.symm hne)
      simp [List.filter, List.find?, h1, hne', ih]
    · have hkeep : (o.id != targetId) = true := by simp [bne_iff_ne, h1]
      simp only [List.filter, hkeep, List.find?]
      cases o.id == id
      · exact ih
      · rfl

theorem allocHeapCtor_preserves_bounded_cl {st : HeapState} (hb : HeapIdsBounded st)
    (tag : Nat) (objFields scalarFields : List Val) :
    HeapIdsBounded (st.allocHeapCtor tag objFields scalarFields).2 := by
  simp only [HeapState.allocHeapCtor, filter_refCounts_fresh_cl hb, filter_heapObjs_fresh_cl hb]
  refine ⟨?_, ?_⟩
  · intro isObj id rc hmem his
    dsimp only at hmem ⊢
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; omega
    · have := hb.1 isObj id rc htail his; omega
  · intro o hmem
    dsimp only at hmem ⊢
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp
    · have := hb.2 o htail; omega

theorem allocHeapCtor_preserves_acyclic {st : HeapState} (hb : HeapIdsBounded st)
    (ha : HeapAcyclic st) (tag : Nat) (objFields scalarFields : List Val)
    (hfields : ∀ id, (.objPtr id) ∈ objFields → id ≤ st.nextId) :
    HeapAcyclic (st.allocHeapCtor tag objFields scalarFields).2 := by
  simp only [HeapState.allocHeapCtor, filter_heapObjs_fresh_cl hb]
  intro o hmem id hid
  dsimp only at hmem
  rcases List.mem_cons.mp hmem with rfl | htail
  · have hle := hfields id hid
    dsimp only
    omega
  · exact ha o htail id hid

theorem allocHeapCtor_extends_cl {st : HeapState} (hb : HeapIdsBounded st)
    (tag : Nat) (objFields scalarFields : List Val) :
    HeapExtends st (st.allocHeapCtor tag objFields scalarFields).2 := by
  simp only [HeapState.allocHeapCtor, filter_refCounts_fresh_cl hb, filter_heapObjs_fresh_cl hb]
  refine ⟨by dsimp only; omega, ?_, ?_⟩
  · intro id hne
    have hle := getObjRefCount_le_nextId_cl hb hne
    have hneId : (st.nextId + 1 == id) = false := beq_false_of_ne (by omega)
    simp [HeapState.getObjRefCount, hneId]
  · intro id o ho
    have hne := liveHeapObj_rc_ne_zero_cl ho
    have hle := getObjRefCount_le_nextId_cl hb hne
    have hneId : (st.nextId + 1 == id) = false := beq_false_of_ne (by omega)
    unfold HeapState.liveHeapObj at ho ⊢
    let newObj : HeapObj := { id := st.nextId + 1, tag, objFields, scalarFields }
    let st' : HeapState := { st with
      nextId := st.nextId + 1
      refCounts := (true, st.nextId + 1, 1) :: st.refCounts
      heapObjs := newObj :: st.heapObjs }
    have hrc : st'.getObjRefCount id = st.getObjRefCount id := by
      simp [st', HeapState.getObjRefCount, hneId]
    have hfind : st'.findHeapObj id = st.findHeapObj id := by
      simp [st', newObj, HeapState.findHeapObj, hneId]
    change st'.liveHeapObj id = Except.ok o
    unfold HeapState.liveHeapObj
    rw [hrc, hfind]
    exact ho

theorem allocHeapCtor_live_cl {st : HeapState} (hb : HeapIdsBounded st)
    (tag : Nat) (objFields scalarFields : List Val) :
    let res := st.allocHeapCtor tag objFields scalarFields
    res.2.liveHeapObj res.1 = .ok { id := res.1, tag, objFields, scalarFields } ∧
    res.2.getObjRefCount res.1 = 1 := by
  simp [HeapState.allocHeapCtor, filter_refCounts_fresh_cl hb, filter_heapObjs_fresh_cl hb,
        HeapState.liveHeapObj, HeapState.getObjRefCount, HeapState.findHeapObj]

theorem incRefObj_ok_of_rc_ne_zero {st : HeapState} {objId : Nat}
    (hne : st.getObjRefCount objId ≠ 0) :
    ∃ st', st.incRefObj objId 1 = .ok st' ∧
      st'.nextId = st.nextId ∧
      st'.heapObjs = st.heapObjs ∧
      st'.buffers = st.buffers ∧
      st'.getObjRefCount objId = st.getObjRefCount objId + 1 ∧
      (∀ id, id ≠ objId → st'.getObjRefCount id = st.getObjRefCount id) := by
  unfold HeapState.incRefObj
  have h0 : (st.getObjRefCount objId == 0) = false := beq_false_of_ne hne
  simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, beq_iff_eq]
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [HeapState.getObjRefCount]
  · intro id hneId
    have hbeq : (objId == id) = false := beq_false_of_ne (Ne.symm hneId)
    simp only [HeapState.getObjRefCount, List.find?, Bool.true_and, hbeq]
    exact congrArg (fun x => match x with | some (_, _, rc) => rc | none => 0)
      (find?_filter_ne_ref hneId)

theorem incRefObj_properties {st st' : HeapState} {objId : Nat}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (h : st.incRefObj objId 1 = .ok st') :
    HeapLiveExtends st st' ∧
    HeapIdsBounded st' ∧
    HeapAcyclic st' ∧
    st'.getObjRefCount objId = st.getObjRefCount objId + 1 ∧
    (∀ id, id ≠ objId → st'.getObjRefCount id = st.getObjRefCount id) := by
  have hne : st.getObjRefCount objId ≠ 0 := by
    intro h0; simp [HeapState.incRefObj, h0] at h
  obtain ⟨st1, h1, hnid, hobjs, _, hself, hother⟩ := incRefObj_ok_of_rc_ne_zero hne
  rw [h1] at h; cases h
  have hleId : objId ≤ st.nextId := getObjRefCount_le_nextId_cl hb hne
  refine ⟨?_, ?_, ?_, hself, hother⟩
  · refine ⟨by omega, ?_, ?_⟩
    · intro id
      by_cases heq : id = objId
      · subst heq; omega
      · rw [hother id heq]; exact Nat.le_refl _
    · intro id o ho
      have hrc0 := liveHeapObj_rc_ne_zero_cl ho
      have hrc1 : st'.getObjRefCount id ≠ 0 := by
        by_cases heq : id = objId
        · subst heq; omega
        · rw [hother id heq]; exact hrc0
      unfold HeapState.liveHeapObj at ho ⊢
      have h0 : (st.getObjRefCount id == 0) = false := beq_false_of_ne hrc0
      have h0' : (st'.getObjRefCount id == 0) = false := beq_false_of_ne hrc1
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at ho
      simp only [h0', Bool.false_eq_true, ↓reduceIte]
      have hf : st'.findHeapObj id = st.findHeapObj id := by
        simp [HeapState.findHeapObj, hobjs]
      rw [hf]
      exact ho
  · unfold HeapState.incRefObj at h1
    have h0 : (st.getObjRefCount objId == 0) = false := beq_false_of_ne hne
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, beq_iff_eq] at h1
    cases h1
    refine ⟨?_, hb.2⟩
    intro isObj id rc hmem his
    dsimp only at hmem ⊢
    rcases List.mem_cons.mp hmem with hhd | htl
    · cases hhd; exact hleId
    · exact hb.1 isObj id rc (List.mem_filter.mp htl).1 his
  · intro o ho; rw [hobjs] at ho; exact ha o ho

theorem decRefObj_shared_properties {st : HeapState} {objId : Nat}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hgt : 1 < st.getObjRefCount objId) :
    ∃ st', st.decRefObj objId 1 = .ok st' ∧
      st'.nextId = st.nextId ∧
      st'.heapObjs = st.heapObjs ∧
      st'.getObjRefCount objId = st.getObjRefCount objId - 1 ∧
      (∀ id, id ≠ objId → st'.getObjRefCount id = st.getObjRefCount id) ∧
      (∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' := by
  have hrc0 : (st.getObjRefCount objId == 0) = false := beq_false_of_ne (by omega)
  have hnotgt : ¬ (1 > st.getObjRefCount objId) := by omega
  have hsub0 : (st.getObjRefCount objId - 1 == 0) = false := beq_false_of_ne (by omega)
  have hleId : objId ≤ st.nextId := getObjRefCount_le_nextId_cl hb (by omega)
  let st' := st.setObjRc objId (st.getObjRefCount objId - 1)
  have hdec : st.decRefObj objId 1 = .ok st' := by
    unfold HeapState.decRefObj HeapState.decRefObjFuel
    simp [st', hrc0, hnotgt, hgt]
  have hst'Eq : st' = { st with
      refCounts := (true, objId, st.getObjRefCount objId - 1) ::
        st.refCounts.filter (fun (isObj, id, _) => !isObj || id != objId) } := by
    simp [st', HeapState.setObjRc, hsub0]
  have hself : st'.getObjRefCount objId = st.getObjRefCount objId - 1 := by
    rw [hst'Eq]; simp [HeapState.getObjRefCount]
  have hother : ∀ id, id ≠ objId → st'.getObjRefCount id = st.getObjRefCount id := by
    intro id hneId
    have hbeq : (objId == id) = false := beq_false_of_ne (Ne.symm hneId)
    rw [hst'Eq]
    simp only [HeapState.getObjRefCount, List.find?, Bool.true_and, hbeq]
    exact congrArg (fun x => match x with | some (_, _, rc) => rc | none => 0)
      (find?_filter_ne_ref hneId)
  refine ⟨st', hdec, by rw [hst'Eq], by rw [hst'Eq], hself, hother, ?_, ?_, ?_⟩
  · intro id o ho
    have hrc_id : st.getObjRefCount id ≠ 0 := liveHeapObj_rc_ne_zero_cl ho
    have hrc_id' : st'.getObjRefCount id ≠ 0 := by
      by_cases heq : id = objId
      · subst heq; rw [hself]; omega
      · rw [hother id heq]; exact hrc_id
    unfold HeapState.liveHeapObj at ho ⊢
    have h0 : (st.getObjRefCount id == 0) = false := beq_false_of_ne hrc_id
    have h0' : (st'.getObjRefCount id == 0) = false := beq_false_of_ne hrc_id'
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at ho
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    have hf : st'.findHeapObj id = st.findHeapObj id := by
      rw [hst'Eq]; rfl
    rw [hf]
    exact ho
  · rw [hst'Eq]
    refine ⟨?_, hb.2⟩
    intro isObj id rc hmem his
    dsimp only at hmem ⊢
    rcases List.mem_cons.mp hmem with hhd | htl
    · cases hhd; exact hleId
    · exact hb.1 isObj id rc (List.mem_filter.mp htl).1 his
  · rw [hst'Eq]; exact ha

/-- Exact RC cancellation: incrementing a live object by 1 then decrementing by 1 restores
    the exact reference count and liveness of every object in `HeapState`. -/
theorem incRefObj_decRefObj_exact_cancel {st : HeapState} {objId : Nat}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hne : st.getObjRefCount objId ≠ 0) :
    ∃ st1 st2,
      st.incRefObj objId 1 = .ok st1 ∧
      st1.decRefObj objId 1 = .ok st2 ∧
      (∀ id, st2.getObjRefCount id = st.getObjRefCount id) ∧
      (∀ id o, st.liveHeapObj id = .ok o → st2.liveHeapObj id = .ok o) ∧
      HeapExtends st st2 := by
  obtain ⟨st1, hinc, hnid1, _, _, hself1, hother1⟩ := incRefObj_ok_of_rc_ne_zero hne
  have hincProp := incRefObj_properties hb ha hinc
  have hgt : 1 < st1.getObjRefCount objId := by omega
  obtain ⟨st2, hdec, hnid2, _, hself2, hother2, hlive2, _, _⟩ :=
    decRefObj_shared_properties hincProp.2.1 hincProp.2.2.1 hgt
  have hrcEq : ∀ id, st2.getObjRefCount id = st.getObjRefCount id := by
    intro id
    by_cases heq : id = objId
    · subst heq; omega
    · rw [hother2 id heq, hother1 id heq]
  have hliveAll : ∀ id o, st.liveHeapObj id = .ok o → st2.liveHeapObj id = .ok o :=
    fun id o ho => hlive2 id o (hincProp.1.2.2 id o ho)
  exact ⟨st1, st2, hinc, hdec, hrcEq, hliveAll,
         ⟨by omega, fun id _ => hrcEq id, hliveAll⟩⟩

theorem delObjShell_exclusive_properties {st : HeapState} {objId : Nat} {o : HeapObj}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hlive : st.liveHeapObj objId = .ok o) (hrc1 : st.getObjRefCount objId = 1) :
    ∃ st', st.delObjShell objId = .ok st' ∧
      st'.getObjRefCount objId = 0 ∧
      HeapPreservesOther objId st st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' := by
  have hdel : st.delObjShell objId = .ok
      { st with
        refCounts := st.refCounts.filter (fun (isObj, id, _) => !isObj || id != objId)
        heapObjs := st.heapObjs.filter (fun o => o.id != objId) } := by
    simp [HeapState.delObjShell, HeapState.mutateHeapObjExclusive, hlive, hrc1,
          Except.bind, bind, pure, Except.pure]
  refine ⟨_, hdel, ?_, ?_, ?_, ?_⟩
  · unfold HeapState.getObjRefCount
    dsimp only
    have hnone : (st.refCounts.filter (fun (isObj, id, _) => !isObj || id != objId)).find?
        (fun (isObj, id, _) => isObj && id == objId) = none := by
      rw [List.find?_eq_none]
      intro ⟨isObj, id, rc⟩ hmem
      have hp := (List.mem_filter.mp hmem).2
      cases isObj with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_or, bne_iff_ne] at hp
        simp [hp]
    rw [hnone]
  · refine ⟨Nat.le_refl _, ?_, ?_⟩
    · intro id hne _
      unfold HeapState.getObjRefCount
      dsimp only
      rw [find?_filter_ne_ref hne]
    · intro id o' hne ho'
      unfold HeapState.liveHeapObj HeapState.getObjRefCount HeapState.findHeapObj at ho' ⊢
      dsimp only
      rw [find?_filter_ne_ref hne, find?_filter_ne_obj hne]
      exact ho'
  · refine ⟨?_, ?_⟩
    · intro isObj id rc hmem his
      exact hb.1 isObj id rc (List.mem_filter.mp hmem).1 his
    · intro o' hmem
      exact hb.2 o' (List.mem_filter.mp hmem).1
  · intro o' hmem id hid
    exact ha o' (List.mem_filter.mp hmem).1 id hid

theorem incRefVal_scalar_noop (st : HeapState) (w : UInt64) :
    incRefVal st (.u64 w) = .ok st := rfl

theorem incRefVal_bool_noop (st : HeapState) (b : Bool) :
    incRefVal st (.bool b) = .ok st := rfl

private theorem find?_filter_buf_obj {refs : List (Bool × Nat × Nat)} (bufId id : Nat) :
    (refs.filter (fun (isObj, id', _) => isObj || id' != bufId)).find?
      (fun (isObj, id', _) => isObj && id' == id) =
    refs.find? (fun (isObj, id', _) => isObj && id' == id) := by
  induction refs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨isObj, id', rc⟩
    cases isObj with
    | true =>
      simp only [List.filter, Bool.true_or, List.find?, Bool.true_and]
      cases id' == id
      · exact ih
      · rfl
    | false =>
      simp only [List.filter, Bool.false_or]
      cases id' != bufId
      · simp [List.find?, ih]
      · simp [List.find?, ih]

theorem incRefVal_live_ok {st : HeapState} {v : Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st) (hlive : ValLiveIn st v) :
    ∃ st', incRefVal st v = .ok st' ∧
      HeapLiveExtends st st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      OwnedAbove st st' v := by
  cases v with
  | objPtr objId =>
    obtain ⟨o, ho⟩ := hlive
    have hne := liveHeapObj_rc_ne_zero_cl ho
    obtain ⟨st', hinc, _, _, _, hself, _⟩ := incRefObj_ok_of_rc_ne_zero hne
    have hp := incRefObj_properties hb ha hinc
    exact ⟨st', hinc, hp.1, hp.2.1, hp.2.2.1, by simp [OwnedAbove, hself]⟩
  | sarrayId bufId =>
    obtain ⟨buf, hbuf⟩ := hlive
    let st' : HeapState :=
      { st with
        buffers := HeapState.setBufferExclusive st.buffers bufId false
        refCounts :=
          let rc' := st.getBufRefCount buf + 1
          let refs' := st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId)
          if rc' <= 2 then refs' else (false, bufId, rc') :: refs' }
    have hinc : incRefVal st (.sarrayId bufId) = .ok st' := by
      simp [incRefVal, HeapState.incRefBuf, hbuf, st']
    have hrcEq : ∀ id, st'.getObjRefCount id = st.getObjRefCount id := by
      intro id
      unfold HeapState.getObjRefCount
      dsimp only [st']
      by_cases hrc2 : st.getBufRefCount buf + 1 ≤ 2
      · simp only [hrc2, ↓reduceIte]; rw [find?_filter_buf_obj]
      · simp only [hrc2, ↓reduceIte, List.find?, Bool.false_and]; rw [find?_filter_buf_obj]
    refine ⟨st', hinc, ?_, ?_, ?_, trivial⟩
    · refine ⟨Nat.le_refl _, ?_, ?_⟩
      · intro id; rw [hrcEq id]; exact Nat.le_refl _
      · intro id o ho
        unfold HeapState.liveHeapObj at ho ⊢
        rw [hrcEq id]
        exact ho
    · refine ⟨?_, hb.2⟩
      intro isObj id rc hmem his
      dsimp only [st'] at hmem ⊢
      split at hmem
      · exact hb.1 isObj id rc (List.mem_filter.mp hmem).1 his
      · rcases List.mem_cons.mp hmem with hhd | htl
        · cases hhd; cases his
        · exact hb.1 isObj id rc (List.mem_filter.mp htl).1 his
    · exact ha
  | tuple vs =>
    simp only [ValLiveIn] at hlive
    exact ⟨st, by simp [incRefVal, hlive], heapLiveExtends_refl st, hb, ha, trivial⟩
  | u64 _ | u256 _ | bool _ | rawPtrId _ | storageMapId _ | unit =>
    exact ⟨st, rfl, heapLiveExtends_refl st, hb, ha, trivial⟩

private theorem valLiveIn_mono {st st' : HeapState} {v : Val}
    (hext : HeapLiveExtends st st') (hbuf : st'.buffers = st.buffers)
    (hlive : ValLiveIn st v) : ValLiveIn st' v := by
  cases v with
  | objPtr objId =>
    obtain ⟨o, ho⟩ := hlive
    exact ⟨o, hext.2.2 objId o ho⟩
  | sarrayId bufId =>
    simpa [ValLiveIn, HeapState.findBuffer, hbuf] using hlive
  | tuple vs => exact hlive
  | u64 _ | u256 _ | bool _ | rawPtrId _ | storageMapId _ | unit => trivial

/-- Value-level `incRef` on non-sarray live values (such as all closure-fragment values)
    never modifies `buffers`, always succeeds, and preserves `HeapLiveExtends`,
    `HeapIdsBounded`, and `HeapAcyclic`. -/
theorem incRefVals_objOrImm_ok {st : HeapState} {vs : List Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hlive : ∀ v, v ∈ vs → (∀ b, v ≠ .sarrayId b) ∧ ValLiveIn st v) :
    ∃ st', incRefVals st vs = .ok st' ∧
      st'.buffers = st.buffers ∧
      HeapLiveExtends st st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' := by
  induction vs generalizing st with
  | nil => exact ⟨st, rfl, rfl, heapLiveExtends_refl st, hb, ha⟩
  | cons v rest ih =>
    have hv := hlive v (List.mem_cons_self ..)
    have hbuf1 : ∀ st1, incRefVal st v = .ok st1 → st1.buffers = st.buffers := by
      intro st1 h1
      cases v with
      | objPtr objId =>
        have hne : st.getObjRefCount objId ≠ 0 := by
          obtain ⟨o, ho⟩ := hv.2; exact liveHeapObj_rc_ne_zero_cl ho
        obtain ⟨st0, h0, _, _, hbuf, _, _⟩ := incRefObj_ok_of_rc_ne_zero hne
        dsimp only [incRefVal] at h1
        rw [h0] at h1; cases h1; exact hbuf
      | sarrayId b => exact absurd rfl (hv.1 b)
      | tuple xs =>
        simp only [ValLiveIn] at hv
        simp [incRefVal, hv.2] at h1; subst h1; rfl
      | u64 _ | u256 _ | bool _ | rawPtrId _ | storageMapId _ | unit =>
        cases h1; rfl
    obtain ⟨st1, h1, hext1, hb1, ha1, _⟩ := incRefVal_live_ok hb ha hv.2
    have hbuf1eq := hbuf1 st1 h1
    have hrest : ∀ u, u ∈ rest → (∀ b, u ≠ .sarrayId b) ∧ ValLiveIn st1 u := by
      intro u hu
      have hlu := hlive u (List.mem_cons_of_mem v hu)
      exact ⟨hlu.1, valLiveIn_mono hext1 hbuf1eq hlu.2⟩
    obtain ⟨st2, h2, hbuf2, hext2, hb2, ha2⟩ := ih hb1 ha1 hrest
    exact ⟨st2, by simp [incRefVals, h1, h2], hbuf2.trans hbuf1eq,
           heapLiveExtends_trans hext1 hext2, hb2, ha2⟩

/-! ## 3. Closure layout, `decodeClosure`, two-phase `lean_alloc_closure` + `lean_closure_set` -/

private theorem u64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem decodeClosure_of_represents_ptr {st : HeapState} {objId funId arity : Nat}
    {fixed : List Val} (hrep : ValRepresentsClosure st (.objPtr objId) funId arity fixed) :
    decodeClosure st (.objPtr objId) = .ok ⟨objId, funId, arity, fixed.length, fixed⟩ := by
  obtain ⟨hpos, hmax, hlt, hfun, hwf, objId', o, hv, hlive, htag, hobj, hscal⟩ := hrep
  have hidEq : objId = objId' := Val.objPtr.inj hv
  subst hidEq
  have hfunNat : funId.toUInt64.toNat = funId := u64_toNat_of_lt hfun
  have harityNat : arity.toUInt64.toNat = arity :=
    u64_toNat_of_lt (by unfold leanClosureMaxArity at hmax; omega)
  have hfixNat : fixed.length.toUInt64.toNat = fixed.length :=
    u64_toNat_of_lt (by unfold leanClosureMaxArity at hmax; omega)
  have har0 : (arity == 0) = false := beq_false_of_ne (by omega)
  have hnotgt : ¬ (arity > leanClosureMaxArity) := by omega
  have hnotge : ¬ (fixed.length ≥ arity) := by omega
  simp [decodeClosure, hlive, htag, hobj, hscal, encodeClosureScalars,
        hfunNat, harityNat, hfixNat, har0, hnotgt, hnotge, hwf]

theorem decodeClosure_of_represents {st : HeapState} {v : Val} {funId arity : Nat}
    {fixed : List Val} (hrep : ValRepresentsClosure st v funId arity fixed) :
    ∃ objId, v = .objPtr objId ∧
      decodeClosure st v = .ok ⟨objId, funId, arity, fixed.length, fixed⟩ := by
  obtain ⟨hpos, hmax, hlt, hfun, hwf, objId, o, rfl, hlive, htag, hobj, hscal⟩ := hrep
  exact ⟨objId, rfl, decodeClosure_of_represents_ptr
    ⟨hpos, hmax, hlt, hfun, hwf, objId, o, rfl, hlive, htag, hobj, hscal⟩⟩

theorem valRepresentsClosure_mono {st st' : HeapState} {v : Val} {funId arity : Nat}
    {fixed : List Val} (hext : HeapLiveExtends st st')
    (hrep : ValRepresentsClosure st v funId arity fixed) :
    ValRepresentsClosure st' v funId arity fixed := by
  obtain ⟨hpos, hmax, hlt, hfun, hwf, objId, o, rfl, hlive, htag, hobj, hscal⟩ := hrep
  exact ⟨hpos, hmax, hlt, hfun, hwf, objId, o, rfl, hext.2.2 objId o hlive, htag, hobj, hscal⟩

theorem allocClosureWithFixed_sound {st : HeapState} (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    {funId arity : Nat} {fixed : List Val}
    (hpos : 0 < arity) (hmax : arity ≤ leanClosureMaxArity) (hlt : fixed.length < arity)
    (hfun : funId < 2 ^ 64) (hwf : fixed.all Val.wfField = true)
    (hids : ∀ id, (.objPtr id) ∈ fixed → id ≤ st.nextId) :
    ∃ objId st',
      allocClosureWithFixed st funId arity fixed = .ok (objId, st') ∧
      objId = st.nextId + 1 ∧
      ValRepresentsClosure st' (.objPtr objId) funId arity fixed ∧
      st'.getObjRefCount objId = 1 ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' := by
  have har0 : (arity == 0) = false := beq_false_of_ne (by omega)
  have hnotgt : ¬ (arity > leanClosureMaxArity) := by omega
  have hnotge : ¬ (fixed.length ≥ arity) := by omega
  have hnotfun : ¬ (funId ≥ 2 ^ 64) := by omega
  let res := st.allocHeapCtor leanClosureTag fixed (encodeClosureScalars funId arity fixed.length)
  have hlive := allocHeapCtor_live_cl hb leanClosureTag fixed
    (encodeClosureScalars funId arity fixed.length)
  have hext := allocHeapCtor_extends_cl hb leanClosureTag fixed
    (encodeClosureScalars funId arity fixed.length)
  have hb' := allocHeapCtor_preserves_bounded_cl hb leanClosureTag fixed
    (encodeClosureScalars funId arity fixed.length)
  have ha' := allocHeapCtor_preserves_acyclic hb ha leanClosureTag fixed
    (encodeClosureScalars funId arity fixed.length) hids
  refine ⟨res.1, res.2, ?_, rfl, ?_, hlive.2, hext, hb', ha'⟩
  · simp [allocClosureWithFixed, har0, hnotgt, hnotge, hnotfun, hwf, res]
  · exact ⟨hpos, hmax, hlt, hfun, hwf, res.1, _, rfl, hlive.1, rfl, rfl, rfl⟩

/-- `lean_closure_get` (`closureGetSlot`) borrows the closure without modifying `HeapState`
    and returns the exact `i`-th fixed argument. -/
theorem closureGetSlot_borrowed_eq {st : HeapState} {v : Val} {funId arity idx : Nat}
    {fixed : List Val} {arg : Val}
    (hrep : ValRepresentsClosure st v funId arity fixed)
    (hget : fixed[idx]? = some arg) :
    closureGetSlot st v idx = .ok arg ∧
    (idx < 2 ^ 64 → rtClosureGet [v, .u64 idx.toUInt64] st = .ok (arg, st)) := by
  obtain ⟨objId, rfl, hdec⟩ := decodeClosure_of_represents hrep
  have hslot : closureGetSlot st (.objPtr objId) idx = .ok arg := by
    simp [closureGetSlot, hdec, hget]
  exact ⟨hslot, fun hlt => by simp [rtClosureGet, u64_toNat_of_lt hlt, hslot]⟩

/-- `lean_closure_set` (`closureSetSlot`) rejects any shared (`rc > 1`) closure with
    `.nonExclusiveWrite`, enforcing `u_lean_obj_arg` exclusivity (`lean.h:971`). -/
theorem closureSetSlot_rejects_shared {st : HeapState} {objId funId arity idx : Nat}
    {fixed : List Val} {arg : Val}
    (hrep : ValRepresentsClosure st (.objPtr objId) funId arity fixed)
    (hidx : idx < fixed.length)
    (hne1 : st.getObjRefCount objId ≠ 1) :
    closureSetSlot st (.objPtr objId) idx arg = .error (.nonExclusiveWrite objId) := by
  have hdec := decodeClosure_of_represents_ptr hrep
  obtain ⟨_, _, _, _, _, objId', o, hv, hlive, _, _, _⟩ := hrep
  have hidEq : objId = objId' := Val.objPtr.inj hv
  subst hidEq
  have hbne : (st.getObjRefCount objId != 1) = true := by simp [bne_iff_ne, hne1]
  unfold closureSetSlot HeapState.writeHeapObjFieldExclusive HeapState.mutateHeapObjExclusive
  simp [hdec, hidx, hlive, hbne, Except.bind, bind, throw, throwThe, MonadExceptOf.throw]

/-- One step of `lean_closure_set` on an exclusive (`rc = 1`) closure updates `m_objs[idx]`
    in place, keeps `rc = 1`, preserves `HeapPreservesOther objId`, `HeapIdsBounded`, and
    `HeapAcyclic`. -/
theorem closureSetSlot_exclusive_updates {st : HeapState} {objId funId arity idx : Nat}
    {fixed : List Val} {arg : Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hrep : ValRepresentsClosure st (.objPtr objId) funId arity fixed)
    (hrc1 : st.getObjRefCount objId = 1)
    (hidx : idx < fixed.length) (hwf : arg.wfField = true)
    (hargId : ∀ id, arg = .objPtr id → id < objId)
    (huniq : ∀ o, o ∈ st.heapObjs → o.id = objId →
      o.tag = leanClosureTag ∧ o.objFields = fixed ∧
      o.scalarFields = encodeClosureScalars funId arity fixed.length) :
    ∃ st',
      closureSetSlot st (.objPtr objId) idx arg = .ok st' ∧
      ValRepresentsClosure st' (.objPtr objId) funId arity (fixed.set idx arg) ∧
      st'.getObjRefCount objId = 1 ∧
      HeapPreservesOther objId st st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      (∀ o, o ∈ st'.heapObjs → o.id = objId →
        o.tag = leanClosureTag ∧ o.objFields = fixed.set idx arg ∧
        o.scalarFields = encodeClosureScalars funId arity (fixed.set idx arg).length) := by
  have hdec := decodeClosure_of_represents_ptr hrep
  obtain ⟨hpos, hmax, hlt, hfun, hfwf, objId', o, hv, hlive, htag, hobj, hscal⟩ := hrep
  have hidEq : objId = objId' := Val.objPtr.inj hv
  subst hidEq
  let o' : HeapObj := { o with objFields := fixed.set idx arg }
  let st' : HeapState := { st with heapObjs := st.heapObjs.map fun x =>
    if x.id == objId then { x with objFields := fixed.set idx arg } else x }
  have hsetOk' : closureSetSlot st (.objPtr objId) idx arg = .ok st' := by
    have h1 : closureSetSlot st (.objPtr objId) idx arg =
        .ok { st with heapObjs := st.heapObjs.map fun x =>
          if x.id == objId then { o with objFields := fixed.set idx arg } else x } := by
      simp [closureSetSlot, hdec, hidx, HeapState.writeHeapObjFieldExclusive,
            HeapState.mutateHeapObjExclusive, hlive, hrc1, hwf, hobj,
            Except.bind, bind, pure, Except.pure]
    rw [h1]
    congr 1
    simp only [st']
    congr 1
    apply List.map_congr_left
    intro x hx
    by_cases hxeq : x.id = objId
    · have hxu := huniq x hx hxeq
      have hoid := (liveHeapObj_mem_heapObjs hlive).2
      have hxeqo : x = o := by
        cases x; cases o
        simp only [HeapObj.mk.injEq] at hxeq hoid hxu htag hobj hscal ⊢
        exact ⟨hxeq.trans hoid.symm, hxu.1.trans htag.symm, hxu.2.1.trans hobj.symm,
               hxu.2.2.trans hscal.symm⟩
      simp [hxeqo]
    · have hxF : (x.id == objId) = false := beq_false_of_ne hxeq
      simp [hxF]
  have hfind_st' : ∀ k, st'.findHeapObj k =
      (st.findHeapObj k).map fun x =>
        if x.id == objId then { x with objFields := fixed.set idx arg } else x := by
    intro k
    unfold HeapState.findHeapObj
    dsimp only [st']
    induction st.heapObjs with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [List.map, List.find?]
      by_cases hx : x.id = objId
      · simp only [hx, beq_self_eq_true, ↓reduceIte]
        cases hok : objId == k
        · simpa [hx, hok] using ih
        · simp [hx]
      · have hxF : (x.id == objId) = false := beq_false_of_ne hx
        simp only [hxF, Bool.false_eq_true, ↓reduceIte]
        cases hxk : x.id == k
        · simpa [hxk] using ih
        · simp; exact fun h => absurd h hx
  have hfind_self : st.findHeapObj objId = some o := by
    unfold HeapState.liveHeapObj at hlive
    simp only [hrc1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hlive
    cases hf : st.findHeapObj objId with
    | none => rw [hf] at hlive; cases hlive
    | some ox => rw [hf] at hlive; cases hlive; rfl
  have hoid : o.id = objId := (liveHeapObj_mem_heapObjs hlive).2
  have hlive' : st'.liveHeapObj objId = .ok o' := by
    unfold HeapState.liveHeapObj
    have hrc' : st'.getObjRefCount objId = 1 := hrc1
    simp only [hrc', Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hfind_st', hfind_self,
               Option.map_some, hoid]
    simp [o', hoid]
  have hwf_set : (fixed.set idx arg).all Val.wfField = true := by
    rw [List.all_eq_true]
    intro x hx
    rcases mem_of_mem_set hx with rfl | hprev
    · exact hwf
    · exact (List.all_eq_true.mp hfwf) x hprev
  have hlen_set : (fixed.set idx arg).length = fixed.length := List.length_set
  refine ⟨st', hsetOk', ?_, hrc1, ?_, ?_, ?_, ?_⟩
  · exact ⟨hpos, hmax, by omega, hfun, hwf_set, objId, o', rfl, hlive', htag, rfl,
           by rw [hlen_set]; exact hscal⟩
  · refine ⟨Nat.le_refl _, fun _ _ _ => rfl, ?_⟩
    intro id x hne hx
    unfold HeapState.liveHeapObj at hx ⊢
    have hrcx := liveHeapObj_rc_ne_zero_cl hx
    have h0 : (st.getObjRefCount id == 0) = false := beq_false_of_ne hrcx
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hx
    have hrcx' : (st'.getObjRefCount id == 0) = false := h0
    simp only [hrcx', Bool.false_eq_true, ↓reduceIte, hfind_st']
    cases hf : st.findHeapObj id with
    | none => rw [hf] at hx; cases hx
    | some ox =>
      rw [hf] at hx; cases hx
      have hoxid : x.id = id := by simpa using List.find?_some hf
      have hneO : (x.id == objId) = false := beq_false_of_ne (by omega)
      simp only [Option.map_some, hneO, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨hb.1, ?_⟩
    intro x hx
    dsimp only [st'] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split
    · exact hb.2 y hy
    · exact hb.2 y hy
  · intro x hx id hid
    dsimp only [st'] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hyEq : y.id = objId
    · simp only [hyEq, beq_self_eq_true, ↓reduceIte] at hid ⊢
      rcases mem_of_mem_set hid with hEqArg | hInFixed
      · exact hargId id hEqArg.symm
      · have hyFixed := (huniq y hy hyEq).2.1
        have := ha y hy id (hyFixed.symm ▸ hInFixed)
        omega
    · have hyF : (y.id == objId) = false := beq_false_of_ne hyEq
      simp only [hyF, Bool.false_eq_true, ↓reduceIte] at hid ⊢
      exact ha y hy id hid
  · intro x hx hxid
    dsimp only [st'] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hyEq : y.id = objId
    · simp only [hyEq, beq_self_eq_true, ↓reduceIte] at hxid ⊢
      have hu := huniq y hy hyEq
      exact ⟨hu.1, trivial, by rw [hlen_set]; exact hu.2.2⟩
    · have hyF : (y.id == objId) = false := beq_false_of_ne hyEq
      simp only [hyF, Bool.false_eq_true, ↓reduceIte] at hxid
      exact absurd hxid hyEq

private theorem set_loop_helper {st : HeapState} {objId funId arity : Nat}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (pref rest : List Val)
    (hrep : ValRepresentsClosure st (.objPtr objId) funId arity
      (pref ++ List.replicate rest.length Val.unit))
    (hrc1 : st.getObjRefCount objId = 1)
    (hwf : rest.all Val.wfField = true)
    (hargIds : ∀ v, v ∈ rest → ∀ id, v = .objPtr id → id < objId)
    (huniq : ∀ o, o ∈ st.heapObjs → o.id = objId →
      o.tag = leanClosureTag ∧ o.objFields = pref ++ List.replicate rest.length Val.unit ∧
      o.scalarFields = encodeClosureScalars funId arity
        (pref ++ List.replicate rest.length Val.unit).length) :
    ∃ st',
      closureSetLoop st (.objPtr objId) pref.length rest = .ok st' ∧
      ValRepresentsClosure st' (.objPtr objId) funId arity (pref ++ rest) ∧
      st'.getObjRefCount objId = 1 ∧
      HeapPreservesOther objId st st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' := by
  induction rest generalizing st pref with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, List.append_nil] at hrep ⊢
    exact ⟨st, rfl, hrep, hrc1, ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ _ h => h⟩, hb, ha⟩
  | cons a tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    have hidx : pref.length < (pref ++ List.replicate (a :: tl).length Val.unit).length := by
      simp
    have hargA : ∀ id, a = .objPtr id → id < objId := hargIds a (List.mem_cons_self ..)
    obtain ⟨st1, hset1, hrep1, hrc1', hpres1, hb1, ha1, huniq1⟩ :=
      closureSetSlot_exclusive_updates hb ha hrep hrc1 hidx hwf.1 hargA huniq
    have hsetEq : (pref ++ List.replicate (a :: tl).length Val.unit).set pref.length a =
        (pref ++ [a]) ++ List.replicate tl.length Val.unit := by
      simp [List.replicate_succ, List.set_append_right]
    rw [hsetEq] at hrep1 huniq1
    have hargTl : ∀ v, v ∈ tl → ∀ id, v = .objPtr id → id < objId :=
      fun v hv => hargIds v (List.mem_cons_of_mem a hv)
    obtain ⟨st2, hloop2, hrep2, hrc2, hpres2, hb2, ha2⟩ :=
      ih hb1 ha1 (pref ++ [a]) hrep1 hrc1' hwf.2 hargTl huniq1
    have hlen : (pref ++ [a]).length = pref.length + 1 := by simp
    rw [hlen] at hloop2
    refine ⟨st2, by simp [closureSetLoop, hset1, hloop2], ?_, hrc2, ?_, hb2, ha2⟩
    · simpa [List.append_assoc] using hrep2
    · exact ⟨Nat.le_trans hpres1.1 hpres2.1,
             fun id hne hrc => by
               have h1 := hpres1.2.1 id hne hrc
               rw [hpres2.2.1 id hne (by rw [h1]; exact hrc), h1],
             fun id o hne ho => hpres2.2.2 id o hne (hpres1.2.2 id o hne ho)⟩

/-- Two-phase C ABI initialization equivalence (`lean_alloc_closure` followed by
    `lean_closure_set` for slots `0 .. fixed.length - 1`) produces a fresh exclusive
    `ValRepresentsClosure` with `HeapExtends st st'`, `HeapIdsBounded st'`, and `HeapAcyclic st'`,
    matching `allocClosureWithFixed`. -/
theorem allocClosureRaw_setLoop_sound {st : HeapState}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    {funId arity : Nat} {fixed : List Val}
    (hpos : 0 < arity) (hmax : arity ≤ leanClosureMaxArity) (hlt : fixed.length < arity)
    (hfun : funId < 2 ^ 64) (hwf : fixed.all Val.wfField = true)
    (hids : ∀ id, (.objPtr id) ∈ fixed → id ≤ st.nextId) :
    ∃ objId st1 st2,
      allocClosureRaw st funId arity fixed.length = .ok (objId, st1) ∧
      closureSetLoop st1 (.objPtr objId) 0 fixed = .ok st2 ∧
      objId = st.nextId + 1 ∧
      ValRepresentsClosure st2 (.objPtr objId) funId arity fixed ∧
      st2.getObjRefCount objId = 1 ∧
      HeapExtends st st2 ∧
      HeapIdsBounded st2 ∧
      HeapAcyclic st2 := by
  have har0 : (arity == 0) = false := beq_false_of_ne (by omega)
  have hnotgt : ¬ (arity > leanClosureMaxArity) := by omega
  have hnotge : ¬ (fixed.length ≥ arity) := by omega
  have hnotfun : ¬ (funId ≥ 2 ^ 64) := by omega
  let res := st.allocHeapCtor leanClosureTag (List.replicate fixed.length Val.unit)
    (encodeClosureScalars funId arity fixed.length)
  have hraw : allocClosureRaw st funId arity fixed.length = .ok (res.1, res.2) := by
    simp [allocClosureRaw, har0, hnotgt, hnotge, hnotfun, res]
  have hlive1 := allocHeapCtor_live_cl hb leanClosureTag (List.replicate fixed.length Val.unit)
    (encodeClosureScalars funId arity fixed.length)
  have hext1 := allocHeapCtor_extends_cl hb leanClosureTag (List.replicate fixed.length Val.unit)
    (encodeClosureScalars funId arity fixed.length)
  have hb1 := allocHeapCtor_preserves_bounded_cl hb leanClosureTag
    (List.replicate fixed.length Val.unit) (encodeClosureScalars funId arity fixed.length)
  have hrepUnitWf : (List.replicate fixed.length Val.unit).all Val.wfField = true := by
    rw [List.all_eq_true]
    intro v hv
    have := List.eq_of_mem_replicate hv
    subst this; rfl
  have hrepUnitIds : ∀ id, (.objPtr id) ∈ List.replicate fixed.length Val.unit → id ≤ st.nextId := by
    intro id hid
    have := List.eq_of_mem_replicate hid
    cases this
  have ha1 := allocHeapCtor_preserves_acyclic hb ha leanClosureTag
    (List.replicate fixed.length Val.unit) (encodeClosureScalars funId arity fixed.length) hrepUnitIds
  have hrep1 : ValRepresentsClosure res.2 (.objPtr res.1) funId arity
      ([] ++ List.replicate fixed.length Val.unit) :=
    ⟨hpos, hmax, by simp [hlt], hfun, by simpa using hrepUnitWf, res.1, _, rfl,
     hlive1.1, rfl, by simp, by simp⟩
  have hargIds : ∀ v, v ∈ fixed → ∀ id, v = .objPtr id → id < res.1 := by
    intro v hv id hveq
    subst hveq
    have := hids id hv
    change id < st.nextId + 1
    omega
  have huniq1 : ∀ o, o ∈ res.2.heapObjs → o.id = res.1 →
      o.tag = leanClosureTag ∧ o.objFields = [] ++ List.replicate fixed.length Val.unit ∧
      o.scalarFields = encodeClosureScalars funId arity
        ([] ++ List.replicate fixed.length Val.unit).length := by
    intro o ho hoid
    simp only [res, HeapState.allocHeapCtor, filter_heapObjs_fresh_cl hb] at ho hoid
    rcases List.mem_cons.mp ho with rfl | htail
    · simp
    · have hle := hb.2 o htail
      omega
  obtain ⟨st2, hloop, hrep2, hrc2, hpres2, hb2, ha2⟩ :=
    set_loop_helper hb1 ha1 [] fixed hrep1 hlive1.2 hwf hargIds huniq1
  refine ⟨res.1, res.2, st2, hraw, hloop, rfl, by simpa using hrep2, hrc2, ?_, hb2, ha2⟩
  refine ⟨Nat.le_trans hext1.1 hpres2.1, ?_, ?_⟩
  · intro id hne
    have hle := getObjRefCount_le_nextId_cl hb hne
    have hneId : id ≠ res.1 := by change id ≠ st.nextId + 1; omega
    have h1 := hext1.2.1 id hne
    rw [hpres2.2.1 id hneId (by rw [h1]; exact hne), h1]
  · intro id o ho
    have hle := liveHeapObj_id_le_nextId hb ho
    have hneId : id ≠ res.1 := by change id ≠ st.nextId + 1; omega
    exact hpres2.2.2 id o hneId (hext1.2.2 id o ho)

/-! ## 4. Exclusive vs shared closure release & `mkBoxedWrapper` (CC1) -/

/-- Exclusive closure release (`rc = 1`): frees the closure shell in place (`rc' = 0`),
    transfers ownership of `fixed` without touching other live objects (`HeapPreservesOther`),
    and preserves `HeapIdsBounded` and `HeapAcyclic`. -/
theorem releaseClosureForApply_exclusive {st : HeapState} {objId : Nat} {o : HeapObj}
    {fixed : List Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hlive : st.liveHeapObj objId = .ok o) (hrc1 : st.getObjRefCount objId = 1) :
    ∃ st',
      releaseClosureForApply st objId fixed = .ok st' ∧
      st'.getObjRefCount objId = 0 ∧
      HeapPreservesOther objId st st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' := by
  obtain ⟨st', hdel, hrc0, hpres, hb', ha'⟩ := delObjShell_exclusive_properties hb ha hlive hrc1
  refine ⟨st', ?_, hrc0, hpres, hb', ha'⟩
  simp [releaseClosureForApply, hrc1, hdel]

/-- Shared closure release (`rc > 1`): increments all owning `fixed` edges, then decrements
    `objId`'s `rc` by 1 (`rc' ≥ rc - 1 ≥ 1`), keeping the shared closure live and intact while
    preserving `HeapIdsBounded` and `HeapAcyclic`. -/
theorem releaseClosureForApply_shared {st : HeapState} {objId : Nat} {fixed : List Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hgt : 1 < st.getObjRefCount objId)
    (hfixedLive : ∀ v, v ∈ fixed → (∀ b, v ≠ .sarrayId b) ∧ ValLiveIn st v) :
    ∃ st',
      releaseClosureForApply st objId fixed = .ok st' ∧
      st.getObjRefCount objId - 1 ≤ st'.getObjRefCount objId ∧
      (∀ id, id ≠ objId → st.getObjRefCount id ≤ st'.getObjRefCount id) ∧
      (∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      st.nextId ≤ st'.nextId ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' := by
  obtain ⟨st1, hinc, _, hext1, hb1, ha1⟩ := incRefVals_objOrImm_ok hb ha hfixedLive
  have hgt1 : 1 < st1.getObjRefCount objId := Nat.lt_of_lt_of_le hgt (hext1.2.1 objId)
  obtain ⟨st2, hdec, hnid2, _, hself2, hother2, hlive2, hb2, ha2⟩ :=
    decRefObj_shared_properties hb1 ha1 hgt1
  have hrc0 : (st.getObjRefCount objId == 0) = false := beq_false_of_ne (by omega)
  have hrc1 : (st.getObjRefCount objId == 1) = false := beq_false_of_ne (by omega)
  have hnid1 : st.nextId ≤ st1.nextId := hext1.1
  refine ⟨st2, by simp [releaseClosureForApply, hrc0, hrc1, hinc, hdec], ?_, ?_, ?_, ?_, hb2, ha2⟩
  · have hle := hext1.2.1 objId; omega
  · intro id hne
    rw [hother2 id hne]
    exact hext1.2.1 id
  · intro id o ho
    exact hlive2 id o (hext1.2.2 id o ho)
  · omega

/-- Key unified release theorem under `OwnedAbove st0 st (.objPtr objId)`:
    whether `objId` is exclusive (`rc = 1`, hence fresh wrt `st0`) or shared (`rc > 1`),
    `releaseClosureForApply` always succeeds and preserves `HeapLiveExtends st0 st'`,
    `HeapIdsBounded st'`, and `HeapAcyclic st'`. -/
theorem releaseClosureForApply_ownedAbove {st0 st : HeapState} {objId : Nat} {o : HeapObj}
    {fixed : List Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hext0 : HeapLiveExtends st0 st)
    (hown : OwnedAbove st0 st (.objPtr objId))
    (hlive : st.liveHeapObj objId = .ok o)
    (hfixedLive : ∀ v, v ∈ fixed → (∀ b, v ≠ .sarrayId b) ∧ ValLiveIn st v) :
    ∃ st',
      releaseClosureForApply st objId fixed = .ok st' ∧
      st.nextId ≤ st'.nextId ∧
      HeapLiveExtends st0 st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      ((st.getObjRefCount objId = 1 ∧ HeapPreservesOther objId st st') ∨
       (1 < st.getObjRefCount objId ∧
        ∀ id o', st.liveHeapObj id = .ok o' → st'.liveHeapObj id = .ok o')) := by
  have hrc0 : st.getObjRefCount objId ≠ 0 := liveHeapObj_rc_ne_zero_cl hlive
  by_cases hrc1 : st.getObjRefCount objId = 1
  · obtain ⟨st', hrel, _, hpres, hb', ha'⟩ :=
      releaseClosureForApply_exclusive hb ha hlive hrc1
    have h0zero : st0.getObjRefCount objId = 0 := by
      simp only [OwnedAbove] at hown; omega
    refine ⟨st', hrel, hpres.1, ?_, hb', ha', Or.inl ⟨hrc1, hpres⟩⟩
    refine ⟨Nat.le_trans hext0.1 hpres.1, ?_, ?_⟩
    · intro id
      by_cases heq : id = objId
      · subst heq; rw [h0zero]; exact Nat.zero_le _
      · by_cases hst : st.getObjRefCount id = 0
        · have hst0 : st0.getObjRefCount id = 0 := by
            have := hext0.2.1 id; omega
          rw [hst0]; exact Nat.zero_le _
        · rw [hpres.2.1 id heq hst]; exact hext0.2.1 id
    · intro id o' ho0
      have hrc0id : st0.getObjRefCount id ≠ 0 := liveHeapObj_rc_ne_zero_cl ho0
      have hne : id ≠ objId := by intro heq; subst heq; exact hrc0id h0zero
      exact hpres.2.2 id o' hne (hext0.2.2 id o' ho0)
  · have hgt : 1 < st.getObjRefCount objId := by omega
    obtain ⟨st', hrel, hself, hother, hlive', hnid', hb', ha'⟩ :=
      releaseClosureForApply_shared hb ha hgt hfixedLive
    refine ⟨st', hrel, hnid', ?_, hb', ha', Or.inr ⟨hgt, hlive'⟩⟩
    refine ⟨Nat.le_trans hext0.1 hnid', ?_, ?_⟩
    · intro id
      by_cases heq : id = objId
      · subst heq; simp only [OwnedAbove] at hown; omega
      · exact Nat.le_trans (hext0.2.1 id) (hother id heq)
    · intro id o' ho0
      exact hlive' id o' (hext0.2.2 id o' ho0)

/-- `mkBoxedWrapper` (CC1) on non-owning scalar/bool arguments acts as an identity on `HeapState`
    when `nativeSem` returns a scalar/fresh result, consuming owned scalar args cleanly. -/
theorem mkBoxedWrapper_scalars_eq {nativeSem : FnSem} {args : List Val} {st st1 : HeapState}
    {res : Val}
    (hnat : nativeSem args st = .ok (res, st1))
    (hscal : ∀ v, v ∈ args → (∃ w, v = .u64 w) ∨ (∃ b, v = .bool b)) :
    mkBoxedWrapper nativeSem args st = .ok (res, st1) := by
  have hdec : decRefVals st1 args = .ok st1 := by
    clear hnat
    induction args with
    | nil => rfl
    | cons v vs ih =>
      have hv := hscal v (List.mem_cons_self ..)
      have hdv : decRefVal st1 v = .ok st1 := by
        rcases hv with ⟨w, rfl⟩ | ⟨b, rfl⟩ <;> rfl
      simp [decRefVals, hdv, ih (fun u hu => hscal u (List.mem_cons_of_mem v hu))]
  simp [mkBoxedWrapper, hnat, hdec]

/-! ## 5. `applyClosure` Under-App / Exact-App / Over-App & Direct-Call Equivalence -/

/-- Under-application (`m_num_fixed + n < m_arity`): allocates an extended PAP with
    `m_num_fixed' = m_num_fixed + n < m_arity` and `m_objs' = fixed ++ args`. -/
theorem applyClosure_underApp {fuel : Nat} {fns : ClosureFnTable} {st0 st : HeapState}
    {objId funId arity : Nat} {fixed args : List Val}
    (hb0 : HeapIdsBounded st0) (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hext0 : HeapLiveExtends st0 st)
    (hown : OwnedAbove st0 st (.objPtr objId))
    (hrep : ValRepresentsClosure st (.objPtr objId) funId arity fixed)
    (hne : args ≠ []) (hwfArgs : args.all Val.wfField = true)
    (hunder : fixed.length + args.length < arity)
    (hfixedLive : ∀ v, v ∈ fixed → (∀ b, v ≠ .sarrayId b) ∧ ValLiveIn st v)
    (hargsIds : ∀ id, (.objPtr id) ∈ args → id ≤ st.nextId) :
    ∃ newId st',
      applyClosure fuel fns st (.objPtr objId) args = .ok (.objPtr newId, st') ∧
      ValRepresentsClosure st' (.objPtr newId) funId arity (fixed ++ args) ∧
      st'.getObjRefCount newId = 1 ∧
      OwnedAbove st0 st' (.objPtr newId) ∧
      HeapLiveExtends st0 st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' := by
  have hdec := decodeClosure_of_represents_ptr hrep
  obtain ⟨hpos, hmax, hlt, hfun, hfwf, objId', o, hv, hlive, htag, hobj, hscal⟩ := hrep
  have hidEq : objId = objId' := Val.objPtr.inj hv
  subst hidEq
  obtain ⟨st1, hrel, hnext1, hext1, hb1, ha1, _⟩ :=
    releaseClosureForApply_ownedAbove hb ha hext0 hown hlive hfixedLive
  have hwfAll : (fixed ++ args).all Val.wfField = true := by
    simp [List.all_append, hfwf, hwfArgs]
  have hidsAll : ∀ id, (.objPtr id) ∈ fixed ++ args → id ≤ st1.nextId := by
    intro id hid
    rcases List.mem_append.mp hid with hf | ha_mem
    · obtain ⟨of, hof⟩ := (hfixedLive (.objPtr id) hf).2
      have hle := liveHeapObj_id_le_nextId hb hof
      omega
    · have hle := hargsIds id ha_mem
      omega
  have hlenUnder : (fixed ++ args).length < arity := by simp [hunder]
  obtain ⟨newId, st2, halloc, hnewIdEq, hrep2, hrc2, hext2, hb2, ha2⟩ :=
    allocClosureWithFixed_sound hb1 ha1 hpos hmax hlenUnder hfun hwfAll hidsAll
  have hneBool : args.isEmpty = false := by
    cases args with | nil => exact absurd rfl hne | cons _ _ => rfl
  have hownNew : OwnedAbove st0 st2 (.objPtr newId) := by
    simp only [OwnedAbove]
    have h0zero : st0.getObjRefCount newId = 0 :=
      getObjRefCount_zero_of_gt_nextId hb0 (by have := hext1.1; omega)
    omega
  exact ⟨newId, st2,
    by simp [applyClosure, hneBool, hwfArgs, hdec, hrel, hunder, halloc],
    hrep2, hrc2, hownNew,
    heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2), hb2, ha2⟩

/-- Exact-application (`m_num_fixed + n = m_arity`): invokes `fnEntry.sem (fixed ++ args)`
    after releasing the closure shell/reference. -/
theorem applyClosure_exactApp {fuel : Nat} {fns : ClosureFnTable} {st : HeapState}
    {objId funId arity : Nat} {fixed args : List Val} {fnEntry : ClosureFnEntry}
    (hrep : ValRepresentsClosure st (.objPtr objId) funId arity fixed)
    (hne : args ≠ []) (hwfArgs : args.all Val.wfField = true)
    (hexact : fixed.length + args.length = arity)
    (hfn : fns funId = some fnEntry) (hfnArity : fnEntry.arity = arity)
    {st1 : HeapState}
    (hrel : releaseClosureForApply st objId fixed = .ok st1) :
    applyClosure fuel fns st (.objPtr objId) args = fnEntry.sem (fixed ++ args) st1 := by
  have hdec := decodeClosure_of_represents_ptr hrep
  have hneBool : args.isEmpty = false := by
    cases args with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp [applyClosure, hneBool, hwfArgs, hdec, hrel, hexact, hfn, hfnArity]

/-- Direct-call equivalence (`docs/H3_RUNTIME_OBJECTS.md` §3.5, linking H3.3 to L2):
    applying an exclusive zero-fixed closure (`fixed = []`) with exact arity `args.length = arity`
    frees the temporary closure shell and equals directly calling `fnEntry.sem args`. -/
theorem applyClosure_exactApp_zeroFixed_eq_direct {fuel : Nat} {fns : ClosureFnTable}
    {st : HeapState} {funId arity : Nat} {args : List Val} {fnEntry : ClosureFnEntry}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hpos : 0 < arity) (hmax : arity ≤ leanClosureMaxArity) (hfun : funId < 2 ^ 64)
    (hne : args ≠ []) (hwfArgs : args.all Val.wfField = true)
    (hexact : args.length = arity)
    (hfn : fns funId = some fnEntry) (hfnArity : fnEntry.arity = arity) :
    ∃ objId stAlloc stFreed,
      allocClosureWithFixed st funId arity [] = .ok (objId, stAlloc) ∧
      stAlloc.delObjShell objId = .ok stFreed ∧
      applyClosure fuel fns stAlloc (.objPtr objId) args = fnEntry.sem args stFreed ∧
      HeapExtends st stFreed := by
  obtain ⟨objId, stAlloc, halloc, hobjId, hrep, hrc1, hextAlloc, hbAlloc, haAlloc⟩ :=
    allocClosureWithFixed_sound hb ha (funId := funId) (arity := arity) (fixed := [])
      hpos hmax (by simpa using hpos) hfun rfl (by intro _ h; cases h)
  have hrepKeep := hrep
  obtain ⟨_, _, _, _, _, objId', o, hv', hliveAlloc, _, _, _⟩ := hrep
  have hidEq : objId = objId' := Val.objPtr.inj hv'
  subst hidEq
  obtain ⟨stFreed, hdel, _, hpres, _, _⟩ :=
    delObjShell_exclusive_properties hbAlloc haAlloc hliveAlloc hrc1
  have hrel : releaseClosureForApply stAlloc objId [] = .ok stFreed := by
    simp [releaseClosureForApply, hrc1, hdel]
  have happ := applyClosure_exactApp (fuel := fuel) (fns := fns) hrepKeep hne hwfArgs
    (by simp [hexact]) hfn hfnArity hrel
  refine ⟨objId, stAlloc, stFreed, halloc, hdel, by simpa using happ, ?_⟩
  refine ⟨Nat.le_trans hextAlloc.1 hpres.1, ?_, ?_⟩
  · intro id hne0
    have hle := getObjRefCount_le_nextId_cl hb hne0
    have hneId : id ≠ objId := by omega
    have h1 := hextAlloc.2.1 id hne0
    rw [hpres.2.1 id hneId (by rw [h1]; exact hne0), h1]
  · intro id o0 ho0
    have hle := liveHeapObj_id_le_nextId hb ho0
    have hneId : id ≠ objId := by omega
    exact hpres.2.2 id o0 hneId (hextAlloc.2.2 id o0 ho0)

/-- Over-application (`m_num_fixed + n > m_arity`): saturates `m_fun` with `fixed ++ args.take (a - k)`
    and recursively applies the returned closure to `args.drop (a - k)` with `fuel'`. -/
theorem applyClosure_overApp {fuel' : Nat} {fns : ClosureFnTable} {st : HeapState}
    {objId funId arity : Nat} {fixed args : List Val} {fnEntry : ClosureFnEntry}
    {resVal : Val} {st1 st2 : HeapState}
    (hrep : ValRepresentsClosure st (.objPtr objId) funId arity fixed)
    (hne : args ≠ []) (hwfArgs : args.all Val.wfField = true)
    (hover : arity < fixed.length + args.length)
    (hfn : fns funId = some fnEntry) (hfnArity : fnEntry.arity = arity)
    (hrel : releaseClosureForApply st objId fixed = .ok st1)
    (hcall : fnEntry.sem (fixed ++ args.take (arity - fixed.length)) st1 = .ok (resVal, st2)) :
    applyClosure (fuel' + 1) fns st (.objPtr objId) args =
      applyClosure fuel' fns st2 resVal (args.drop (arity - fixed.length)) := by
  have hdec := decodeClosure_of_represents_ptr hrep
  have hneBool : args.isEmpty = false := by
    cases args with | nil => exact absurd rfl hne | cons _ _ => rfl
  have hnotlt : ¬ (fixed.length + args.length < arity) := by omega
  have hnotEq : (fixed.length + args.length == arity) = false := beq_false_of_ne (by omega)
  rw [applyClosure.eq_1]
  simp [hneBool, hwfArgs, hdec, hrel, hnotlt, hnotEq, hfn, hfnArity, hcall]

/-! ## 6. Refinement monotonicity & unified `applyClosure_sound` -/

mutual
  theorem valRefinesClosureSrc_mono {st st' : HeapState} (hext : HeapLiveExtends st st') :
      ∀ {sv : ClosureSrcVal} {v : Val},
        ValRefinesClosureSrc st sv v → ValRefinesClosureSrc st' sv v
    | .u64 _, _, h => h
    | .bool _, _, h => h
    | .pap _ _ _, _, ⟨rfixed, hrep, hfields⟩ =>
      ⟨rfixed, valRepresentsClosure_mono hext hrep, valListRefinesClosureSrc_mono hext hfields⟩

  theorem valListRefinesClosureSrc_mono {st st' : HeapState} (hext : HeapLiveExtends st st') :
      ∀ {svs : List ClosureSrcVal} {vs : List Val},
        ValListRefinesClosureSrc st svs vs → ValListRefinesClosureSrc st' svs vs
    | [], [], _ => trivial
    | _ :: _, _ :: _, ⟨h1, h2⟩ =>
      ⟨valRefinesClosureSrc_mono hext h1, valListRefinesClosureSrc_mono hext h2⟩
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
end

mutual
  private theorem valRefinesClosureSrc_preserves_other {targetId : Nat} {st st' : HeapState}
      (hpres : HeapPreservesOther targetId st st') (ha : HeapAcyclic st) :
      ∀ {sv : ClosureSrcVal} {v : Val},
        ValRefinesClosureSrc st sv v →
        (∀ id, v = .objPtr id → id < targetId) →
        ValRefinesClosureSrc st' sv v
    | .u64 _, _, h, _ => h
    | .bool _, _, h, _ => h
    | .pap funId arity fixed, v, ⟨rfixed, hrep, hfields⟩, hlt => by
      obtain ⟨hpos, hmax, hflen, hfun, hwf, objId, o, rfl, hlive, htag, hobj, hscal⟩ := hrep
      have hidLt : objId < targetId := hlt objId rfl
      have hne : objId ≠ targetId := by omega
      have hmem := liveHeapObj_mem_heapObjs hlive
      have hsubLt : ∀ u, u ∈ rfixed → ∀ id, u = .objPtr id → id < targetId := by
        intro u hu id hueq
        subst hueq
        have hltO := ha o hmem.1 id (hobj.symm ▸ hu)
        omega
      refine ⟨rfixed, ⟨hpos, hmax, hflen, hfun, hwf, objId, o, rfl,
        hpres.2.2 objId o hne hlive, htag, hobj, hscal⟩,
        valListRefinesClosureSrc_preserves_other hpres ha hfields hsubLt⟩

  private theorem valListRefinesClosureSrc_preserves_other {targetId : Nat} {st st' : HeapState}
      (hpres : HeapPreservesOther targetId st st') (ha : HeapAcyclic st) :
      ∀ {svs : List ClosureSrcVal} {vs : List Val},
        ValListRefinesClosureSrc st svs vs →
        (∀ u, u ∈ vs → ∀ id, u = .objPtr id → id < targetId) →
        ValListRefinesClosureSrc st' svs vs
    | [], [], _, _ => trivial
    | _ :: _, _ :: _, ⟨h1, h2⟩, hlt =>
      ⟨valRefinesClosureSrc_preserves_other hpres ha h1 (hlt _ (List.mem_cons_self ..)),
       valListRefinesClosureSrc_preserves_other hpres ha h2
         (fun u hu => hlt u (List.mem_cons_of_mem _ hu))⟩
    | [], _ :: _, h, _ => False.elim h
    | _ :: _, [], h, _ => False.elim h
end

mutual
  private theorem valRefinesClosureSrc_live_only {st st' : HeapState}
      (hlive : ∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) :
      ∀ {sv : ClosureSrcVal} {v : Val},
        ValRefinesClosureSrc st sv v → ValRefinesClosureSrc st' sv v
    | .u64 _, _, h => h
    | .bool _, _, h => h
    | .pap _ _ _, _, ⟨rfixed, ⟨hpos, hmax, hlt, hfun, hwf, objId, o, rfl, ho, htag, hobj, hscal⟩, hfields⟩ =>
      ⟨rfixed, ⟨hpos, hmax, hlt, hfun, hwf, objId, o, rfl, hlive objId o ho, htag, hobj, hscal⟩,
       valListRefinesClosureSrc_live_only hlive hfields⟩

  private theorem valListRefinesClosureSrc_live_only {st st' : HeapState}
      (hlive : ∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) :
      ∀ {svs : List ClosureSrcVal} {vs : List Val},
        ValListRefinesClosureSrc st svs vs → ValListRefinesClosureSrc st' svs vs
    | [], [], _ => trivial
    | _ :: _, _ :: _, ⟨h1, h2⟩ =>
      ⟨valRefinesClosureSrc_live_only hlive h1, valListRefinesClosureSrc_live_only hlive h2⟩
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
end

theorem valRefinesClosureSrc_wfField {st : HeapState} {sv : ClosureSrcVal} {v : Val}
    (h : ValRefinesClosureSrc st sv v) : v.wfField = true := by
  cases sv with
  | u64 _ => subst h; rfl
  | bool _ => subst h; rfl
  | pap _ _ _ =>
    obtain ⟨_, ⟨_, _, _, _, _, objId, _, rfl, _⟩, _⟩ := h
    rfl

theorem valRefinesClosureSrc_liveIn {st : HeapState} {sv : ClosureSrcVal} {v : Val}
    (h : ValRefinesClosureSrc st sv v) : (∀ b, v ≠ .sarrayId b) ∧ ValLiveIn st v := by
  cases sv with
  | u64 _ => subst h; exact ⟨fun _ hc => (by cases hc), trivial⟩
  | bool _ => subst h; exact ⟨fun _ hc => (by cases hc), trivial⟩
  | pap _ _ _ =>
    obtain ⟨_, ⟨_, _, _, _, _, objId, o, rfl, hlive, _⟩, _⟩ := h
    exact ⟨fun _ hc => (by cases hc), ⟨o, hlive⟩⟩

theorem valListRefinesClosureSrc_all_wfField {st : HeapState} :
    ∀ {svs : List ClosureSrcVal} {vs : List Val},
      ValListRefinesClosureSrc st svs vs → vs.all Val.wfField = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h1, h2⟩ => by
    simp [valRefinesClosureSrc_wfField h1, valListRefinesClosureSrc_all_wfField h2]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem valListRefinesClosureSrc_all_liveIn {st : HeapState} :
    ∀ {svs : List ClosureSrcVal} {vs : List Val},
      ValListRefinesClosureSrc st svs vs →
      ∀ v, v ∈ vs → (∀ b, v ≠ .sarrayId b) ∧ ValLiveIn st v
  | [], [], _, _, hv => by cases hv
  | _ :: _, _ :: _, ⟨h1, h2⟩, u, hu => by
    rcases List.mem_cons.mp hu with rfl | htl
    · exact valRefinesClosureSrc_liveIn h1
    · exact valListRefinesClosureSrc_all_liveIn h2 u htl
  | [], _ :: _, h, _, _ => False.elim h
  | _ :: _, [], h, _, _ => False.elim h

theorem valListRefinesClosureSrc_length {st : HeapState} :
    ∀ {svs : List ClosureSrcVal} {vs : List Val},
      ValListRefinesClosureSrc st svs vs → svs.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h2⟩ => congrArg Nat.succ (valListRefinesClosureSrc_length h2)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem valListRefinesClosureSrc_append {st : HeapState} :
    ∀ {s1 s2 : List ClosureSrcVal} {r1 r2 : List Val},
      ValListRefinesClosureSrc st s1 r1 →
      ValListRefinesClosureSrc st s2 r2 →
      ValListRefinesClosureSrc st (s1 ++ s2) (r1 ++ r2)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, ⟨ha, hb⟩, h2 => ⟨ha, valListRefinesClosureSrc_append hb h2⟩
  | [], _, _ :: _, _, h, _ => False.elim h
  | _ :: _, _, [], _, h, _ => False.elim h

theorem valListRefinesClosureSrc_take {st : HeapState} :
    ∀ (k : Nat) {svs : List ClosureSrcVal} {vs : List Val},
      ValListRefinesClosureSrc st svs vs →
      ValListRefinesClosureSrc st (svs.take k) (vs.take k)
  | 0, _, _, _ => trivial
  | _ + 1, [], [], _ => trivial
  | k + 1, _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, valListRefinesClosureSrc_take k h2⟩
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h

theorem valListRefinesClosureSrc_drop {st : HeapState} :
    ∀ (k : Nat) {svs : List ClosureSrcVal} {vs : List Val},
      ValListRefinesClosureSrc st svs vs →
      ValListRefinesClosureSrc st (svs.drop k) (vs.drop k)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | k + 1, _ :: _, _ :: _, ⟨_, h2⟩ => valListRefinesClosureSrc_drop k h2
  | _ + 1, [], _ :: _, h => False.elim h
  | _ + 1, _ :: _, [], h => False.elim h

/-- Unified `applyClosure` soundness theorem: refines `applySrcPap` across under-application,
    exact-application, and arbitrarily nested over-application chains while maintaining
    `OwnedAbove st0`, `HeapLiveExtends st0`, `HeapIdsBounded`, and `HeapAcyclic`. -/
theorem applyClosure_sound {fuel : Nat} {sfns : ClosureSrcFnTable} {rfns : ClosureFnTable}
    (hft : FnTableRefines sfns rfns) :
    ∀ {st0 st : HeapState} {sv : ClosureSrcVal} {clVal : Val}
      {sargs : List ClosureSrcVal} {rargs : List Val} {sres : ClosureSrcVal},
      HeapIdsBounded st0 →
      HeapIdsBounded st →
      HeapAcyclic st →
      HeapLiveExtends st0 st →
      OwnedAbove st0 st clVal →
      ValRefinesClosureSrc st sv clVal →
      ValListRefinesClosureSrc st0 sargs rargs →
      applySrcPap fuel sfns sv sargs = .ok sres →
      ∃ vres st',
        applyClosure fuel rfns st clVal rargs = .ok (vres, st') ∧
        ValRefinesClosureSrc st' sres vres ∧
        OwnedAbove st0 st' vres ∧
        HeapLiveExtends st0 st' ∧
        HeapIdsBounded st' ∧
        HeapAcyclic st' := by
  induction fuel with
  | zero =>
    intro st0 st sv clVal sargs rargs sres hb0 hb ha hext0 hown hrc hra happ
    unfold applySrcPap at happ
    split at happ
    · cases happ
    · next hneS =>
      cases sv with
      | u64 _ | bool _ => cases happ
      | pap funId arity sfixed =>
        dsimp only at happ
        split at happ
        · cases happ
        · split at happ
          · cases happ
          · split at happ
            · cases happ
            · obtain ⟨rfixed, hrep, hrfields⟩ := hrc
              have hlenF := valListRefinesClosureSrc_length hrfields
              have hlenA := valListRefinesClosureSrc_length hra
              have hneR : rargs ≠ [] := by
                intro hnil; subst hnil
                cases sargs with
                | nil => simp at hneS
                | cons _ _ => cases hra
              have hraSt := valListRefinesClosureSrc_mono hext0 hra
              have hwfA := valListRefinesClosureSrc_all_wfField hraSt
              have hfixedLive := valListRefinesClosureSrc_all_liveIn hrfields
              obtain ⟨hpos, hmax, hlt, hfun, hfwf, objId, o, rfl, hlive, htag, hobj, hscal⟩ := hrep
              have hrepPtr : ValRepresentsClosure st (.objPtr objId) funId arity rfixed :=
                ⟨hpos, hmax, hlt, hfun, hfwf, objId, o, rfl, hlive, htag, hobj, hscal⟩
              obtain ⟨st1, hrel, _, hext1, hb1, ha1, hbranch⟩ :=
                releaseClosureForApply_ownedAbove hb ha hext0 hown hlive hfixedLive
              have hrfields1 : ValListRefinesClosureSrc st1 sfixed rfixed := by
                rcases hbranch with ⟨_, hpres⟩ | ⟨_, hlive'⟩
                · have hmemO := liveHeapObj_mem_heapObjs hlive
                  have hltF : ∀ u, u ∈ rfixed → ∀ id, u = .objPtr id → id < objId := by
                    intro u hu id hueq; subst hueq
                    have := ha o hmemO.1 id (hobj.symm ▸ hu); omega
                  exact valListRefinesClosureSrc_preserves_other hpres ha hrfields hltF
                · exact valListRefinesClosureSrc_live_only hlive' hrfields
              have hra1 := valListRefinesClosureSrc_mono hext1 hra
              split at happ
              · next hunder =>
                cases happ
                have hunderR : rfixed.length + rargs.length < arity := by omega
                have hidsAll : ∀ id, (.objPtr id) ∈ rfixed ++ rargs → id ≤ st1.nextId := by
                  intro id hid
                  obtain ⟨ox, hox⟩ := (valListRefinesClosureSrc_all_liveIn
                    (valListRefinesClosureSrc_append hrfields1 hra1) (.objPtr id) hid).2
                  exact liveHeapObj_id_le_nextId hb1 hox
                obtain ⟨newId, st2, halloc, hnewId, hrep2, hrc2, hext2, hb2, ha2⟩ :=
                  allocClosureWithFixed_sound hb1 ha1 hpos hmax (by simp [hunderR]) hfun
                    (by simp [List.all_append, hfwf, hwfA]) hidsAll
                have hownNew : OwnedAbove st0 st2 (.objPtr newId) := by
                  simp only [OwnedAbove]
                  have h0z : st0.getObjRefCount newId = 0 :=
                    getObjRefCount_zero_of_gt_nextId hb0 (by have := hext1.1; omega)
                  omega
                have hext02 := heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2)
                have hdec := decodeClosure_of_represents_ptr hrepPtr
                have hneB : rargs.isEmpty = false := by
                  cases rargs with | nil => exact absurd rfl hneR | cons _ _ => rfl
                refine ⟨.objPtr newId, st2,
                  by simp [applyClosure, hneB, hwfA, hdec, hrel, hunderR, halloc],
                  ⟨rfixed ++ rargs, hrep2,
                   valListRefinesClosureSrc_mono (heapExtends_imp_heapLiveExtends hext2)
                     (valListRefinesClosureSrc_append hrfields1 hra1)⟩,
                  hownNew, hext02, hb2, ha2⟩
              · split at happ
                · next _ hexactS =>
                  have hexactR : rfixed.length + rargs.length = arity := by
                    simp only [beq_iff_eq] at hexactS; omega
                  cases hsf : sfns funId with
                  | none => rw [hsf] at happ; cases happ
                  | some sf =>
                    rw [hsf] at happ
                    dsimp only at happ
                    split at happ
                    · cases happ
                    · next hsfAr =>
                      have hsfArEq : sf.arity = arity := by simpa using hsfAr
                      obtain ⟨rf, hrf, _, hrfAr, hrfSem⟩ := hft funId sf hsf
                      obtain ⟨vres, st2, hsem, hrv, hown2, hext2, hb2, ha2⟩ :=
                        hrfSem st0 st1 (sfixed ++ sargs) (rfixed ++ rargs) sres hb0 hb1 ha1 hext1
                          (valListRefinesClosureSrc_append hrfields1 hra1) happ
                      have happEq := applyClosure_exactApp (fuel := 0) (fns := rfns)
                        hrepPtr hneR hwfA hexactR hrf (hrfAr.trans hsfArEq) hrel
                      exact ⟨vres, st2, happEq.trans hsem, hrv, hown2, hext2, hb2, ha2⟩
                · cases happ
  | succ fuel' ih =>
    intro st0 st sv clVal sargs rargs sres hb0 hb ha hext0 hown hrc hra happ
    unfold applySrcPap at happ
    split at happ
    · cases happ
    · next hneS =>
      cases sv with
      | u64 _ | bool _ => cases happ
      | pap funId arity sfixed =>
        dsimp only at happ
        split at happ
        · cases happ
        · split at happ
          · cases happ
          · split at happ
            · cases happ
            · obtain ⟨rfixed, hrep, hrfields⟩ := hrc
              have hlenF := valListRefinesClosureSrc_length hrfields
              have hlenA := valListRefinesClosureSrc_length hra
              have hneR : rargs ≠ [] := by
                intro hnil; subst hnil
                cases sargs with
                | nil => simp at hneS
                | cons _ _ => cases hra
              have hraSt := valListRefinesClosureSrc_mono hext0 hra
              have hwfA := valListRefinesClosureSrc_all_wfField hraSt
              have hfixedLive := valListRefinesClosureSrc_all_liveIn hrfields
              obtain ⟨hpos, hmax, hlt, hfun, hfwf, objId, o, rfl, hlive, htag, hobj, hscal⟩ := hrep
              have hrepPtr : ValRepresentsClosure st (.objPtr objId) funId arity rfixed :=
                ⟨hpos, hmax, hlt, hfun, hfwf, objId, o, rfl, hlive, htag, hobj, hscal⟩
              obtain ⟨st1, hrel, _, hext1, hb1, ha1, hbranch⟩ :=
                releaseClosureForApply_ownedAbove hb ha hext0 hown hlive hfixedLive
              have hrfields1 : ValListRefinesClosureSrc st1 sfixed rfixed := by
                rcases hbranch with ⟨_, hpres⟩ | ⟨_, hlive'⟩
                · have hmemO := liveHeapObj_mem_heapObjs hlive
                  have hltF : ∀ u, u ∈ rfixed → ∀ id, u = .objPtr id → id < objId := by
                    intro u hu id hueq; subst hueq
                    have := ha o hmemO.1 id (hobj.symm ▸ hu); omega
                  exact valListRefinesClosureSrc_preserves_other hpres ha hrfields hltF
                · exact valListRefinesClosureSrc_live_only hlive' hrfields
              have hra1 := valListRefinesClosureSrc_mono hext1 hra
              split at happ
              · next hunder =>
                cases happ
                have hunderR : rfixed.length + rargs.length < arity := by omega
                have hidsAll : ∀ id, (.objPtr id) ∈ rfixed ++ rargs → id ≤ st1.nextId := by
                  intro id hid
                  obtain ⟨ox, hox⟩ := (valListRefinesClosureSrc_all_liveIn
                    (valListRefinesClosureSrc_append hrfields1 hra1) (.objPtr id) hid).2
                  exact liveHeapObj_id_le_nextId hb1 hox
                obtain ⟨newId, st2, halloc, hnewId, hrep2, hrc2, hext2, hb2, ha2⟩ :=
                  allocClosureWithFixed_sound hb1 ha1 hpos hmax (by simp [hunderR]) hfun
                    (by simp [List.all_append, hfwf, hwfA]) hidsAll
                have hownNew : OwnedAbove st0 st2 (.objPtr newId) := by
                  simp only [OwnedAbove]
                  have h0z : st0.getObjRefCount newId = 0 :=
                    getObjRefCount_zero_of_gt_nextId hb0 (by have := hext1.1; omega)
                  omega
                have hext02 := heapLiveExtends_trans hext1 (heapExtends_imp_heapLiveExtends hext2)
                have hdec := decodeClosure_of_represents_ptr hrepPtr
                have hneB : rargs.isEmpty = false := by
                  cases rargs with | nil => exact absurd rfl hneR | cons _ _ => rfl
                refine ⟨.objPtr newId, st2,
                  by simp [applyClosure, hneB, hwfA, hdec, hrel, hunderR, halloc],
                  ⟨rfixed ++ rargs, hrep2,
                   valListRefinesClosureSrc_mono (heapExtends_imp_heapLiveExtends hext2)
                     (valListRefinesClosureSrc_append hrfields1 hra1)⟩,
                  hownNew, hext02, hb2, ha2⟩
              · split at happ
                · next _ hexactS =>
                  have hexactR : rfixed.length + rargs.length = arity := by
                    simp only [beq_iff_eq] at hexactS; omega
                  cases hsf : sfns funId with
                  | none => rw [hsf] at happ; cases happ
                  | some sf =>
                    rw [hsf] at happ
                    dsimp only at happ
                    split at happ
                    · cases happ
                    · next hsfAr =>
                      have hsfArEq : sf.arity = arity := by simpa using hsfAr
                      obtain ⟨rf, hrf, _, hrfAr, hrfSem⟩ := hft funId sf hsf
                      obtain ⟨vres, st2, hsem, hrv, hown2, hext2, hb2, ha2⟩ :=
                        hrfSem st0 st1 (sfixed ++ sargs) (rfixed ++ rargs) sres hb0 hb1 ha1 hext1
                          (valListRefinesClosureSrc_append hrfields1 hra1) happ
                      have happEq := applyClosure_exactApp (fuel := fuel' + 1) (fns := rfns)
                        hrepPtr hneR hwfA hexactR hrf (hrfAr.trans hsfArEq) hrel
                      exact ⟨vres, st2, happEq.trans hsem, hrv, hown2, hext2, hb2, ha2⟩
                · next hnotUnder hnotExact =>
                  have hoverR : arity < rfixed.length + rargs.length := by
                    simp only [beq_iff_eq] at hnotExact; omega
                  cases hsf : sfns funId with
                  | none => rw [hsf] at happ; cases happ
                  | some sf =>
                    rw [hsf] at happ
                    dsimp only at happ
                    split at happ
                    · cases happ
                    · next hsfAr =>
                      have hsfArEq : sf.arity = arity := by simpa using hsfAr
                      cases hcallS : sf.sem (sfixed ++ sargs.take (arity - sfixed.length)) with
                      | error err => rw [hcallS] at happ; cases happ
                      | ok sres1 =>
                        rw [hcallS] at happ
                        obtain ⟨rf, hrf, _, hrfAr, hrfSem⟩ := hft funId sf hsf
                        have htakeRef : ValListRefinesClosureSrc st1
                            (sfixed ++ sargs.take (arity - sfixed.length))
                            (rfixed ++ rargs.take (arity - rfixed.length)) := by
                          rw [← hlenF]
                          exact valListRefinesClosureSrc_append hrfields1
                            (valListRefinesClosureSrc_take (arity - sfixed.length) hra1)
                        obtain ⟨resVal, st2, hcallR, hrv1, hown2, hext2, hb2, ha2⟩ :=
                          hrfSem st0 st1 _ _ sres1 hb0 hb1 ha1 hext1 htakeRef hcallS
                        have hdropRef : ValListRefinesClosureSrc st0
                            (sargs.drop (arity - sfixed.length))
                            (rargs.drop (arity - rfixed.length)) := by
                          rw [← hlenF]
                          exact valListRefinesClosureSrc_drop (arity - sfixed.length) hra
                        obtain ⟨vres, st3, hrec, hrv2, hown3, hext3, hb3, ha3⟩ :=
                          ih hb0 hb2 ha2 hext2 hown2 hrv1 hdropRef happ
                        have happEq := applyClosure_overApp (fuel' := fuel') (fns := rfns)
                          hrepPtr hneR hwfA hoverR hrf (hrfAr.trans hsfArEq) hrel hcallR
                        exact ⟨vres, st3, happEq.trans hrec, hrv2, hown3, hext3, hb3, ha3⟩

/-! ## 7. Lowering helpers & end-to-end `lowerClosureCode_sound` -/

theorem envRefinesClosureSrc_empty (bound : VarId) (st : HeapState) :
    EnvRefinesClosureSrc bound st ClosureSrcEnv.empty VarEnv.empty := by
  intro x sv _ h; cases h

theorem envRefinesClosureSrc_mono {bound : VarId} {st st' : HeapState}
    {senv : ClosureSrcEnv} {env : VarEnv}
    (hext : HeapLiveExtends st st') (href : EnvRefinesClosureSrc bound st senv env) :
    EnvRefinesClosureSrc bound st' senv env := by
  intro x sv hlt hx
  obtain ⟨v, hv, hrv⟩ := href x sv hlt hx
  exact ⟨v, hv, valRefinesClosureSrc_mono hext hrv⟩

theorem envRefinesClosureSrc_bind_user {bound : VarId} {st : HeapState}
    {senv : ClosureSrcEnv} {env : VarEnv} {x : VarId} {sv : ClosureSrcVal} {v : Val}
    (href : EnvRefinesClosureSrc bound st senv env) (hrv : ValRefinesClosureSrc st sv v) :
    EnvRefinesClosureSrc bound st (senv.bind x sv) (env.bind x v) := by
  intro y sy hlt hy
  simp only [ClosureSrcEnv.bind, VarEnv.bind] at hy ⊢
  by_cases hyx : (y == x) = true
  · simp only [hyx, ↓reduceIte] at hy ⊢; cases hy; exact ⟨v, rfl, hrv⟩
  · simp only [hyx] at hy ⊢; exact href y sy hlt hy

theorem envRefinesClosureSrc_bind_temp {bound : VarId} {st : HeapState}
    {senv : ClosureSrcEnv} {env : VarEnv} {t : VarId} {v : Val}
    (ht : bound ≤ t) (href : EnvRefinesClosureSrc bound st senv env) :
    EnvRefinesClosureSrc bound st senv (env.bind t v) := by
  intro y sy hlt hy
  have hne : (y == t) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt ht))
  simp only [VarEnv.bind, hne, Bool.false_eq_true, ↓reduceIte]
  exact href y sy hlt hy

private theorem evalVarList_length {env : VarEnv} :
    ∀ {xs : List VarId} {vs : List Val}, evalVarList env xs = .ok vs → vs.length = xs.length
  | [], vs, h => by cases h; rfl
  | x :: xs, vs, h => by
    simp only [evalVarList] at h
    cases hx : env x with
    | none => rw [hx] at h; cases h
    | some v =>
      rw [hx] at h
      cases hxs : evalVarList env xs with
      | error _ => rw [hxs] at h; cases h
      | ok vs' => rw [hxs] at h; cases h; simp [evalVarList_length hxs]

private theorem evalVarList_of_agree {bound : VarId} {env1 env2 : VarEnv}
    (hagree : ∀ x, x < bound → env2 x = env1 x) :
    ∀ {xs : List VarId} {vs : List Val},
      varsAllLt bound xs → evalVarList env1 xs = .ok vs → evalVarList env2 xs = .ok vs
  | [], vs, _, h => h
  | x :: xs, vs, ⟨hxLt, hxsLt⟩, h => by
    simp only [evalVarList] at h ⊢
    rw [hagree x hxLt]
    cases hx : env1 x with
    | none => rw [hx] at h; cases h
    | some v =>
      rw [hx] at h
      cases hxs : evalVarList env1 xs with
      | error _ => rw [hxs] at h; cases h
      | ok vs' =>
        rw [hxs] at h; cases h
        rw [evalVarList_of_agree hagree hxsLt hxs]

private theorem evalVarList_of_refines {bound : VarId} {st : HeapState}
    {senv : ClosureSrcEnv} {env : VarEnv}
    (href : EnvRefinesClosureSrc bound st senv env) :
    ∀ {xs : List VarId} {svs : List ClosureSrcVal},
      varsAllLt bound xs →
      evalClosureSrcVarList senv xs = .ok svs →
      ∃ vs, evalVarList env xs = .ok vs ∧ ValListRefinesClosureSrc st svs vs
  | [], svs, _, h => by cases h; exact ⟨[], rfl, trivial⟩
  | x :: xs, svs, ⟨hxl, hxsl⟩, h => by
    simp only [evalClosureSrcVarList] at h
    cases hx : senv x with
    | none => rw [hx] at h; cases h
    | some sv =>
      rw [hx] at h
      cases hxs : evalClosureSrcVarList senv xs with
      | error err => rw [hxs] at h; cases h
      | ok svs' =>
        rw [hxs] at h; cases h
        obtain ⟨v, hv, hrv⟩ := href x sv hxl hx
        obtain ⟨vs, hvs, hrvs⟩ := evalVarList_of_refines href hxsl hxs
        exact ⟨v :: vs, by simp [evalVarList, hv, hvs], ⟨hrv, hrvs⟩⟩

private theorem evalIncRef_of_refines {st : HeapState} {env : VarEnv} {x : VarId}
    {sv : ClosureSrcVal} {v : Val}
    (hb : HeapIdsBounded st) (ha : HeapAcyclic st)
    (hv : env x = some v) (hrv : ValRefinesClosureSrc st sv v) :
    ∃ st', st.evalIncRef env x 1 = .ok st' ∧
      HeapLiveExtends st st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      OwnedAbove st st' v := by
  have hl := valRefinesClosureSrc_liveIn hrv
  obtain ⟨st', hinc, hext, hb', ha', hown⟩ := incRefVal_live_ok hb ha hl.2
  cases sv with
  | u64 _ =>
    subst hrv
    exact ⟨st, by simp [HeapState.evalIncRef, hv], heapLiveExtends_refl st, hb, ha, trivial⟩
  | bool _ =>
    subst hrv
    exact ⟨st, by simp [HeapState.evalIncRef, hv], heapLiveExtends_refl st, hb, ha, trivial⟩
  | pap _ _ _ =>
    obtain ⟨_, ⟨_, _, _, _, _, objId, _, rfl, _⟩, _⟩ := hrv
    exact ⟨st', by simpa [HeapState.evalIncRef, hv, incRefVal] using hinc, hext, hb', ha', hown⟩

private theorem evalCodeRt_incRefVars {rt : RuntimeTable} {fuel : Nat} {funcs : FuncTable}
    {bound : VarId} {senv : ClosureSrcEnv} {env : VarEnv} {k : LNIRCode} :
    ∀ {xs : List VarId} {svs : List ClosureSrcVal} {st : HeapState},
      varsAllLt bound xs →
      HeapIdsBounded st →
      HeapAcyclic st →
      EnvRefinesClosureSrc bound st senv env →
      evalClosureSrcVarList senv xs = .ok svs →
      ∃ st',
        evalCodeRt rt fuel env st (incRefVars xs k) funcs =
          evalCodeRt rt fuel env st' k funcs ∧
        HeapLiveExtends st st' ∧
        HeapIdsBounded st' ∧
        HeapAcyclic st'
  | [], _, st, _, hb, ha, _, _ =>
    ⟨st, rfl, heapLiveExtends_refl st, hb, ha⟩
  | x :: xs, svs, st, ⟨hxl, hxsl⟩, hb, ha, href, hev => by
    simp only [evalClosureSrcVarList] at hev
    cases hx : senv x with
    | none => rw [hx] at hev; cases hev
    | some sv =>
      rw [hx] at hev
      cases hxs : evalClosureSrcVarList senv xs with
      | error err => rw [hxs] at hev; cases hev
      | ok svs' =>
        rw [hxs] at hev; cases hev
        obtain ⟨v, hv, hrv⟩ := href x sv hxl hx
        obtain ⟨st1, hinc, hext1, hb1, ha1, _⟩ := evalIncRef_of_refines hb ha hv hrv
        obtain ⟨st2, hrest, hext2, hb2, ha2⟩ :=
          evalCodeRt_incRefVars hxsl hb1 ha1 (envRefinesClosureSrc_mono hext1 href) hxs
        refine ⟨st2, ?_, heapLiveExtends_trans hext1 hext2, hb2, ha2⟩
        dsimp only [incRefVars, evalCodeRt]
        rw [hinc]
        exact hrest

/-- Helper proving `lowerClosureSetVars` executes `closureSetLoop` step-by-step on scratch
    closure variable `bound + 5`, preserving `bound + 5` and every user variable `< bound`. -/
private theorem evalCodeRt_lowerClosureSetVars_ok {rt : RuntimeTable} {fuel : Nat} {funcs : FuncTable}
    {fns : ClosureFnTable} {bound : VarId} {clVal : Val} {k : LNIRCode}
    (hrtSet : rt ClosureRtSym.closureSet.sym = some (ClosureRtSym.closureSet.entry fuel fns)) :
    ∀ {fvs : List VarId} {vals : List Val} {idx : Nat} {env : VarEnv} {st stFinal : HeapState},
      idx + fvs.length < 2 ^ 64 →
      varsAllLt bound fvs →
      env (bound + 5) = some clVal →
      evalVarList env fvs = .ok vals →
      closureSetLoop st clVal idx vals = .ok stFinal →
      ∃ env',
        env' (bound + 5) = some clVal ∧
        (∀ x, x < bound → env' x = env x) ∧
        evalCodeRt rt fuel env st
          (lowerClosureSetVars (bound + 3) (bound + 4) (bound + 5) idx fvs k) funcs =
        evalCodeRt rt fuel env' stFinal k funcs := by
  intro fvs
  induction fvs with
  | nil =>
    intro vals idx env st stFinal _ _ hcl hvals hloop
    cases hvals; cases hloop
    exact ⟨env, hcl, fun _ _ => rfl, rfl⟩
  | cons fv rest ih =>
    intro vals idx env st stFinal hidxBound ⟨hfvLt, hrestLt⟩ hcl hvals hloop
    simp only [evalVarList] at hvals
    cases hfv : env fv with
    | none => rw [hfv] at hvals; cases hvals
    | some v =>
      rw [hfv] at hvals
      cases hrest : evalVarList env rest with
      | error err => rw [hrest] at hvals; cases hvals
      | ok vs =>
        rw [hrest] at hvals; cases hvals
        simp only [closureSetLoop] at hloop
        cases hstep : closureSetSlot st clVal idx v with
        | error err => rw [hstep] at hloop; cases hloop
        | ok st1 =>
          rw [hstep] at hloop
          let env1 := env.bind (bound + 3) (.u64 idx.toUInt64)
          let env2 := env1.bind (bound + 4) .unit
          have hcl1 : env1 (bound + 5) = some clVal := by
            have hne : (bound + 5 == bound + 3) = false :=
              beq_false_of_ne (by dsimp only [VarId]; omega)
            simp [env1, hne, hcl]
          have hfv1 : env1 fv = some v := by
            have hne : (fv == bound + 3) = false :=
              beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hfvLt (Nat.le_add_right bound 3)))
            simp [env1, hne, hfv]
          have hidx1 : env1 (bound + 3) = some (.u64 idx.toUInt64) := by
            simp [env1]
          have hidxNat : idx.toUInt64.toNat = idx := u64_toNat_of_lt (by simp at hidxBound; omega)
          have hcallSet : evalExprRt rt env1 st
              (.call ClosureRtSym.closureSet.sym [bound + 5, bound + 3, fv] .unit true) funcs =
              .ok (.unit, st1) := by
            simp [evalExprRt, evalVarList, hcl1, hidx1, hfv1, hrtSet, ClosureRtSym.entry,
                  ClosureRtSym.sem, rtClosureSet, hidxNat, hstep]
          have hcl2 : env2 (bound + 5) = some clVal := by
            have hne : (bound + 5 == bound + 4) = false :=
              beq_false_of_ne (by dsimp only [VarId]; omega)
            simp [env2, hne, hcl1]
          have hagree2 : ∀ x, x < bound → env2 x = env x := by
            intro x hx
            have hne4 : (x == bound + 4) = false :=
              beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right bound 4)))
            have hne3 : (x == bound + 3) = false :=
              beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right bound 3)))
            simp [env2, env1, VarEnv.bind, hne4, hne3]
          have hrest2 : evalVarList env2 rest = .ok vs :=
            evalVarList_of_agree hagree2 hrestLt hrest
          obtain ⟨env', hcl', hagree', hev'⟩ :=
            ih (by simp at hidxBound; omega) hrestLt hcl2 hrest2 hloop
          refine ⟨env', hcl', fun x hx => (hagree' x hx).trans (hagree2 x hx), ?_⟩
          have hstepIdx : evalExprRt rt env st (.scalar (.constU64 idx.toUInt64)) funcs =
              .ok (.u64 idx.toUInt64, st) := rfl
          dsimp only [lowerClosureSetVars, evalCodeRt]
          rw [hstepIdx]
          dsimp only
          change (match evalExprRt rt env1 st
              (.call ClosureRtSym.closureSet.sym [bound + 5, bound + 3, fv] .unit true) funcs with
            | .ok (v, st') =>
              evalCodeRt rt fuel (env1.bind (bound + 4) v) st'
                (lowerClosureSetVars (bound + 3) (bound + 4) (bound + 5) (idx + 1) rest k) funcs
            | .error err => .error err) = _
          rw [hcallSet]
          exact hev'

private theorem natToDecChars_no_underscore (n : Nat) :
    ∀ c, c ∈ natToDecChars n → c ≠ '_' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToDecChars
    split
    · intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      unfold decDigitChar
      split <;> decide
    · next hge =>
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) c h1
      · simp only [List.mem_singleton] at h2; subst h2
        unfold decDigitChar
        split <;> decide

private theorem parseDecCharsAcc_append (acc : Nat) (cs1 cs2 : List Char) :
    parseDecCharsAcc acc (cs1 ++ cs2) =
      match parseDecCharsAcc acc cs1 with
      | some a => parseDecCharsAcc a cs2
      | none => none := by
  induction cs1 generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, parseDecCharsAcc]
    cases parseDecDigit? c with
    | none => rfl
    | some d => exact ih (acc * 10 + d)

private theorem parseDecDigit?_decDigitChar {d : Nat} (hd : d < 10) :
    parseDecDigit? (decDigitChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

private theorem parseDecCharsAcc_natToDecChars (acc n : Nat) :
    parseDecCharsAcc acc (natToDecChars n) =
      some (acc * 10 ^ (natToDecChars n).length + n) := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold natToDecChars
    split
    · next hlt =>
      simp [parseDecCharsAcc, parseDecDigit?_decDigitChar hlt]
    · next hge =>
      have hdivlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      have hmodlt : n % 10 < 10 := Nat.mod_lt n (by decide)
      rw [parseDecCharsAcc_append, ih (n / 10) hdivlt acc]
      simp only [parseDecCharsAcc, parseDecDigit?_decDigitChar hmodlt,
                 List.length_append, List.length_singleton, Nat.pow_succ]
      congr 1
      have hdm : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
      rw [← Nat.mul_assoc]
      omega

private theorem decodeNatDec?_encodeNatDec_cl (n : Nat) :
    decodeNatDec? (encodeNatDec n) = some n := by
  unfold decodeNatDec? encodeNatDec
  rw [String.toList_ofList]
  have h0 := parseDecCharsAcc_natToDecChars 0 n
  cases hchars : natToDecChars n with
  | nil =>
    unfold natToDecChars at hchars
    split at hchars <;> simp at hchars
  | cons c cs =>
    rw [hchars] at h0
    simp only [parseDecCharsAcc, Nat.zero_mul, Nat.zero_add] at h0
    cases hd : parseDecDigit? c with
    | none => rw [hd] at h0; cases h0
    | some d => simpa [hd] using h0

private theorem stripPrefixChars_append (p rest : List Char) :
    stripPrefixChars p (p ++ rest) = some rest := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [stripPrefixChars, ih]

private theorem takeWhile_dropWhile_digit_suffix (ds : List Char)
    (hno : ∀ c, c ∈ ds → c ≠ '_') :
    (ds ++ closureBoxedSuffix.toList).takeWhile (· != '_') = ds ∧
    (ds ++ closureBoxedSuffix.toList).dropWhile (· != '_') = closureBoxedSuffix.toList := by
  induction ds with
  | nil =>
    have hhead : closureBoxedSuffix.toList = '_' :: "__boxed".toList := rfl
    simp [hhead]
  | cons c cs ih =>
    have hc : (c != '_') = true := by
      simp [bne_iff_ne, hno c (List.mem_cons_self ..)]
    have hrest := ih (fun x hx => hno x (List.mem_cons_of_mem c hx))
    simp [hc, hrest.1, hrest.2]

theorem decodeClosureBoxedSym?_encode (funId : Nat) :
    decodeClosureBoxedSym? (closureBoxedSym funId) = some funId := by
  unfold decodeClosureBoxedSym? closureBoxedSym
  have hlist : (closureBoxedPrefix ++ encodeNatDec funId ++ closureBoxedSuffix).toList =
      closureBoxedPrefix.toList ++ (natToDecChars funId ++ closureBoxedSuffix.toList) := by
    simp [encodeNatDec, String.toList_append, String.toList_ofList, List.append_assoc]
  rw [hlist, stripPrefixChars_append]
  have hsplit := takeWhile_dropWhile_digit_suffix (natToDecChars funId)
    (natToDecChars_no_underscore funId)
  simp only [hsplit.1, hsplit.2, beq_self_eq_true, ↓reduceIte]
  exact decodeNatDec?_encodeNatDec_cl funId

theorem closureDirectFuncs_sym (fns : ClosureFnTable) (funId : Nat) :
    closureDirectFuncs fns (closureBoxedSym funId) = (fns funId).map ClosureFnEntry.sem := by
  simp [closureDirectFuncs, decodeClosureBoxedSym?_encode]

private theorem applySymForArgCount_lookup (fuel : Nat) (fns : ClosureFnTable)
    {n : Nat} (hpos : 0 < n) :
    ∃ e, closureRuntimeTableFull fuel fns (applySymForArgCount n) = some e ∧
      ∀ clVal args st, args.length = n →
        e.sem (clVal :: args) st = applyClosure fuel fns st clVal args := by
  unfold applySymForArgCount
  by_cases h16 : n ≤ 16
  · obtain ⟨r, hr, har⟩ := applyOfArity?_fixedApplyArity? hpos h16
    rw [hr]
    refine ⟨r.entry fuel fns, closureRuntimeTableFull_sym fuel fns r, ?_⟩
    intro clVal args st hlen
    cases r <;> simp_all [ClosureRtSym.fixedApplyArity?, ClosureRtSym.entry,
                          ClosureRtSym.sem, rtApplyK]
  · have hgt : n > leanClosureMaxArgs := by unfold leanClosureMaxArgs; omega
    have hnone : ClosureRtSym.applyOfArity? n = none := by
      cases n with
      | zero => omega
      | succ m =>
        match m with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => omega
        | _ + 16 => rfl
    rw [hnone]
    simp only [hgt, ↓reduceIte]
    refine ⟨ClosureRtSym.applyM.entry fuel fns, closureRuntimeTableFull_sym fuel fns .applyM, ?_⟩
    intro clVal args st hlen
    simp [ClosureRtSym.entry, ClosureRtSym.sem, rtApplyM, hlen, hgt]

/-- Main H3.3 Step 1 soundness theorem: `lowerClosureCode` refines pure higher-order closure/PAP
    evaluation (`evalClosureCode`) over `closureRuntimeTableFull`, covering `pap` two-phase
    allocation (`lean_alloc_closure` + `lean_closure_set`), `app` (`lean_apply_1..16` and
    `lean_apply_m` for `n > 16`), under-application, exact-application, over-application,
    direct known-closure calls (`directCall`), and `ite` branching. -/
theorem lowerClosureCode_sound {fuel : Nat} {bound : VarId}
    {sfns : ClosureSrcFnTable} {rfns : ClosureFnTable}
    (hft : FnTableRefines sfns rfns) :
    ClosureLoweringSoundSpec fuel bound sfns rfns
      (closureRuntimeTableFull fuel rfns) lowerClosureCode := by
  intro senv env st c sv hvars hb ha href heval
  induction c generalizing senv env st with
  | letBind dst rhs k ih =>
    obtain ⟨hdstLt, hrhsLt, hkLt⟩ := hvars
    simp only [evalClosureCode] at heval
    cases hrhs : evalClosureExpr fuel sfns senv rhs with
    | error err => rw [hrhs] at heval; cases heval
    | ok sv1 =>
      rw [hrhs] at heval
      cases rhs with
      | u64Lit w =>
        cases hrhs
        have href1 := envRefinesClosureSrc_bind_user (x := dst) (sv := .u64 w) (v := .u64 w) href rfl
        obtain ⟨v2, st2, he2, hr2, hext2, hb2, ha2⟩ :=
          ih (senv.bind dst (.u64 w)) (env.bind dst (.u64 w)) st hkLt hb ha href1 heval
        refine ⟨v2, st2, ?_, hr2, hext2, hb2, ha2⟩
        dsimp only [lowerClosureCode, lowerClosureLet, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr]
        exact he2
      | boolLit b =>
        cases hrhs
        have href1 := envRefinesClosureSrc_bind_user (x := dst) (sv := .bool b) (v := .bool b) href rfl
        obtain ⟨v2, st2, he2, hr2, hext2, hb2, ha2⟩ :=
          ih (senv.bind dst (.bool b)) (env.bind dst (.bool b)) st hkLt hb ha href1 heval
        refine ⟨v2, st2, ?_, hr2, hext2, hb2, ha2⟩
        dsimp only [lowerClosureCode, lowerClosureLet, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr]
        exact he2
      | var x =>
        simp only [evalClosureExpr] at hrhs
        cases hx : senv x with
        | none => rw [hx] at hrhs; cases hrhs
        | some svx =>
          rw [hx] at hrhs; cases hrhs
          obtain ⟨vx, hvx, hrvx⟩ := href x sv1 hrhsLt hx
          have href1 := envRefinesClosureSrc_bind_user (x := dst) href hrvx
          obtain ⟨v2, st2, he2, hr2, hext2, hb2, ha2⟩ :=
            ih (senv.bind dst sv1) (env.bind dst vx) st hkLt hb ha href1 heval
          refine ⟨v2, st2, ?_, hr2, hext2, hb2, ha2⟩
          dsimp only [lowerClosureCode, lowerClosureLet, evalCodeRt, evalExprRt, evalExpr, evalScalarExpr]
          rw [hvx]
          exact he2
      | pap funId arity fixedVars =>
        simp only [evalClosureExpr] at hrhs
        split at hrhs
        · cases hrhs
        · split at hrhs
          · cases hrhs
          · split at hrhs
            · cases hrhs
            · next hnotAr hnotGe hnotFun =>
              have hpos : 0 < arity := by
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnotAr; omega
              have hmax : arity ≤ leanClosureMaxArity := by
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnotAr; omega
              have hlt : fixedVars.length < arity := by omega
              have hfun : funId < 2 ^ 64 := by omega
              cases hfvs : evalClosureSrcVarList senv fixedVars with
              | error err => rw [hfvs] at hrhs; cases hrhs
              | ok sfixed =>
                rw [hfvs] at hrhs; cases hrhs
                obtain ⟨stInc, hincCode, hextInc, hbInc, haInc⟩ :=
                  evalCodeRt_incRefVars hrhsLt hb ha href hfvs
                have hrefInc := envRefinesClosureSrc_mono hextInc href
                obtain ⟨rfixed, hrfixedEv, hrfields⟩ := evalVarList_of_refines hrefInc hrhsLt hfvs
                have hlenF : rfixed.length = fixedVars.length := evalVarList_length hrfixedEv
                have hwfFixed := valListRefinesClosureSrc_all_wfField hrfields
                have hidsFixed : ∀ id, (.objPtr id) ∈ rfixed → id ≤ stInc.nextId := by
                  intro id hid
                  obtain ⟨ox, hox⟩ := (valListRefinesClosureSrc_all_liveIn hrfields (.objPtr id) hid).2
                  exact liveHeapObj_id_le_nextId hbInc hox
                obtain ⟨objId, stRaw, stPop, hraw, hloop, _, hrepPop, _, hextPop, hbPop, haPop⟩ :=
                  allocClosureRaw_setLoop_sound hbInc haInc hpos hmax (by omega) hfun hwfFixed hidsFixed
                let env1 := env.bind bound (.u64 funId.toUInt64)
                let env2 := env1.bind (bound + 1) (.u64 arity.toUInt64)
                let env3 := env2.bind (bound + 2) (.u64 fixedVars.length.toUInt64)
                let env4 := env3.bind (bound + 5) (.objPtr objId)
                have hfunNat : funId.toUInt64.toNat = funId := u64_toNat_of_lt hfun
                have harNat : arity.toUInt64.toNat = arity :=
                  u64_toNat_of_lt (by unfold leanClosureMaxArity at hmax; omega)
                have hnfNat : fixedVars.length.toUInt64.toNat = fixedVars.length :=
                  u64_toNat_of_lt (by unfold leanClosureMaxArity at hmax; omega)
                have hallocExpr : evalExprRt (closureRuntimeTableFull fuel rfns) env3 stInc
                    (.call ClosureRtSym.allocClosure.sym [bound, bound + 1, bound + 2] .objPtr true)
                    (closureDirectFuncs rfns) = .ok (.objPtr objId, stRaw) := by
                  have hb0 : env3 bound = some (.u64 funId.toUInt64) := by
                    have hne1 : (bound == bound + 2) = false :=
                      beq_false_of_ne (by dsimp only [VarId]; omega)
                    have hne2 : (bound == bound + 1) = false :=
                      beq_false_of_ne (by dsimp only [VarId]; omega)
                    simp [env3, env2, env1, VarEnv.bind, hne1, hne2]
                  have hb1 : env3 (bound + 1) = some (.u64 arity.toUInt64) := by
                    have hne1 : (bound + 1 == bound + 2) = false :=
                      beq_false_of_ne (by dsimp only [VarId]; omega)
                    simp [env3, env2, VarEnv.bind, hne1]
                  have hb2 : env3 (bound + 2) = some (.u64 fixedVars.length.toUInt64) := by
                    simp [env3]
                  simp only [evalExprRt, evalVarList, hb0, hb1, hb2, closureRuntimeTableFull_sym,
                             ClosureRtSym.entry, ClosureRtSym.sem, rtAllocClosure,
                             hfunNat, harNat, hnfNat]
                  rw [← hlenF, hraw]
                have hagree4 : ∀ x, x < bound → env4 x = env x := by
                  intro x hx
                  have hne5 : (x == bound + 5) = false :=
                    beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right bound 5)))
                  have hne2 : (x == bound + 2) = false :=
                    beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right bound 2)))
                  have hne1 : (x == bound + 1) = false :=
                    beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right bound 1)))
                  have hne0 : (x == bound) = false := beq_false_of_ne (Nat.ne_of_lt hx)
                  simp [env4, env3, env2, env1, VarEnv.bind, hne5, hne2, hne1, hne0]
                have hfv4 : evalVarList env4 fixedVars = .ok rfixed :=
                  evalVarList_of_agree hagree4 hrhsLt hrfixedEv
                have hcl4 : env4 (bound + 5) = some (.objPtr objId) := by
                  simp [env4]
                obtain ⟨env5, hcl5, hagree5, hsetCode⟩ :=
                  evalCodeRt_lowerClosureSetVars_ok
                    (rt := closureRuntimeTableFull fuel rfns) (fuel := fuel)
                    (funcs := closureDirectFuncs rfns) (fns := rfns) (bound := bound)
                    (k := .letBind dst .objPtr (.scalar (.var (bound + 5))) (lowerClosureCode bound k))
                    (closureRuntimeTableFull_sym fuel rfns .closureSet)
                    (by unfold leanClosureMaxArity at hmax; omega)
                    hrhsLt hcl4 hfv4 hloop
                have hextAll : HeapLiveExtends st stPop :=
                  heapLiveExtends_trans hextInc (heapExtends_imp_heapLiveExtends hextPop)
                have hrvPap : ValRefinesClosureSrc stPop (.pap funId arity sfixed) (.objPtr objId) :=
                  ⟨rfixed, hrepPop,
                   valListRefinesClosureSrc_mono (heapExtends_imp_heapLiveExtends hextPop) hrfields⟩
                have href5 : EnvRefinesClosureSrc bound stPop senv env5 := by
                  intro x sx hltX hx
                  rw [hagree5 x hltX, hagree4 x hltX]
                  obtain ⟨v, hv, hrv⟩ := href x sx hltX hx
                  exact ⟨v, hv, valRefinesClosureSrc_mono hextAll hrv⟩
                have hrefDst := envRefinesClosureSrc_bind_user (x := dst) href5 hrvPap
                obtain ⟨v2, st2, he2, hr2, hextK, hb2, ha2⟩ :=
                  ih (senv.bind dst (.pap funId arity sfixed)) (env5.bind dst (.objPtr objId)) stPop
                    hkLt hbPop haPop hrefDst heval
                refine ⟨v2, st2, ?_, hr2, heapLiveExtends_trans hextAll hextK, hb2, ha2⟩
                dsimp only [lowerClosureCode, lowerClosureLet]
                rw [hincCode]
                have hstep0 : evalExprRt (closureRuntimeTableFull fuel rfns) env stInc
                    (.scalar (.constU64 funId.toUInt64)) (closureDirectFuncs rfns) =
                    .ok (.u64 funId.toUInt64, stInc) := rfl
                have hstep1 : evalExprRt (closureRuntimeTableFull fuel rfns) env1 stInc
                    (.scalar (.constU64 arity.toUInt64)) (closureDirectFuncs rfns) =
                    .ok (.u64 arity.toUInt64, stInc) := rfl
                have hstep2 : evalExprRt (closureRuntimeTableFull fuel rfns) env2 stInc
                    (.scalar (.constU64 fixedVars.length.toUInt64)) (closureDirectFuncs rfns) =
                    .ok (.u64 fixedVars.length.toUInt64, stInc) := rfl
                dsimp only [evalCodeRt]
                rw [hstep0]; dsimp only [evalCodeRt]
                change (match evalExprRt (closureRuntimeTableFull fuel rfns) env1 stInc
                    (.scalar (.constU64 arity.toUInt64)) (closureDirectFuncs rfns) with
                  | .ok (v, st') => _ | Except.error err => Except.error err) = _
                rw [hstep1]; dsimp only [evalCodeRt]
                change (match evalExprRt (closureRuntimeTableFull fuel rfns) env2 stInc
                    (.scalar (.constU64 fixedVars.length.toUInt64)) (closureDirectFuncs rfns) with
                  | .ok (v, st') => _ | Except.error err => Except.error err) = _
                rw [hstep2]; dsimp only [evalCodeRt]
                change (match evalExprRt (closureRuntimeTableFull fuel rfns) env3 stInc
                    (.call ClosureRtSym.allocClosure.sym [bound, bound + 1, bound + 2] .objPtr true)
                    (closureDirectFuncs rfns) with
                  | .ok (v, st') => _ | Except.error err => Except.error err) = _
                rw [hallocExpr]; dsimp only
                change evalCodeRt (closureRuntimeTableFull fuel rfns) fuel env4 stRaw
                    (lowerClosureSetVars (bound + 3) (bound + 4) (bound + 5) 0 fixedVars
                      (.letBind dst .objPtr (.scalar (.var (bound + 5))) (lowerClosureCode bound k)))
                    (closureDirectFuncs rfns) = _
                rw [hsetCode]
                dsimp only [evalCodeRt, evalExprRt, evalExpr, evalScalarExpr]
                rw [hcl5]
                exact he2
      | app fnVar argVars =>
        obtain ⟨hfnLt, hargsLt⟩ := hrhsLt
        simp only [evalClosureExpr] at hrhs
        cases hfn : senv fnVar with
        | none => rw [hfn] at hrhs; cases hrhs
        | some sfnVal =>
          rw [hfn] at hrhs
          cases hargs : evalClosureSrcVarList senv argVars with
          | error err => rw [hargs] at hrhs; cases hrhs
          | ok sargs =>
            rw [hargs] at hrhs
            have hneS : sargs ≠ [] := by
              intro hnil
              subst hnil
              unfold applySrcPap at hrhs
              simp at hrhs
            have hposArgs : 0 < argVars.length := by
              cases argVars with
              | nil => cases hargs; exact absurd rfl hneS
              | cons _ _ => exact Nat.zero_lt_succ _
            obtain ⟨rfnVal, hrfnEv, hrfn⟩ := href fnVar sfnVal hfnLt hfn
            obtain ⟨rargs, hrargsEv, hrargs⟩ := evalVarList_of_refines href hargsLt hargs
            obtain ⟨stInc1, hinc1, hext1, hb1, ha1, hownFn⟩ :=
              evalIncRef_of_refines hb ha hrfnEv hrfn
            obtain ⟨stInc2, hincRest, hext2, hb2, ha2⟩ :=
              evalCodeRt_incRefVars hargsLt hb1 ha1 (envRefinesClosureSrc_mono hext1 href) hargs
            have hext12 := heapLiveExtends_trans hext1 hext2
            have hownFn2 : OwnedAbove st stInc2 rfnVal := by
              cases rfnVal with
              | objPtr id =>
                simp only [OwnedAbove] at hownFn ⊢
                exact Nat.lt_of_lt_of_le hownFn (hext2.2.1 id)
              | _ => trivial
            obtain ⟨vres, stApp, happR, hrv, _, hextApp, hbApp, haApp⟩ :=
              applyClosure_sound hft hb hb2 ha2 hext12 hownFn2
                (valRefinesClosureSrc_mono hext12 hrfn) hrargs hrhs
            have hlenR : rargs.length = argVars.length := evalVarList_length hrargsEv
            obtain ⟨eApp, heAppSym, heAppSem⟩ :=
              applySymForArgCount_lookup fuel rfns hposArgs
            have hcallApp : evalExprRt (closureRuntimeTableFull fuel rfns) env stInc2
                (.call (applySymForArgCount argVars.length) (fnVar :: argVars) .objPtr true)
                (closureDirectFuncs rfns) = .ok (vres, stApp) := by
              simp [evalExprRt, evalVarList, hrfnEv, hrargsEv, heAppSym,
                    heAppSem rfnVal rargs stInc2 hlenR, happR]
            have hrefApp := envRefinesClosureSrc_bind_user (x := dst)
              (envRefinesClosureSrc_mono hextApp href) hrv
            obtain ⟨v2, st2, he2, hr2, hext3, hb3, ha3⟩ :=
              ih (senv.bind dst sv1) (env.bind dst vres) stApp hkLt hbApp haApp hrefApp heval
            refine ⟨v2, st2, ?_, hr2, heapLiveExtends_trans hextApp hext3, hb3, ha3⟩
            dsimp only [lowerClosureCode, lowerClosureLet, incRefVars, evalCodeRt]
            rw [hinc1]
            dsimp only
            rw [hincRest]
            dsimp only [evalCodeRt]
            rw [hcallApp]
            exact he2
      | directCall funId argVars =>
        simp only [evalClosureExpr] at hrhs
        cases hsf : sfns funId with
        | none => rw [hsf] at hrhs; cases hrhs
        | some sf =>
          rw [hsf] at hrhs
          dsimp only at hrhs
          cases hargs : evalClosureSrcVarList senv argVars with
          | error err => rw [hargs] at hrhs; cases hrhs
          | ok sargs =>
            rw [hargs] at hrhs
            dsimp only at hrhs
            split at hrhs
            · cases hrhs
            · obtain ⟨stInc, hincCode, hextInc, hbInc, haInc⟩ :=
                evalCodeRt_incRefVars hrhsLt hb ha href hargs
              have hrefInc := envRefinesClosureSrc_mono hextInc href
              obtain ⟨rargs, hrargsEv, hrargs⟩ := evalVarList_of_refines hrefInc hrhsLt hargs
              obtain ⟨rf, hrf, _, _, hrfSem⟩ := hft funId sf hsf
              obtain ⟨vres, stCall, hcallR, hrv, _, hextCall, hbCall, haCall⟩ :=
                hrfSem st stInc sargs rargs sv1 hb hbInc haInc hextInc hrargs hrhs
              have hnotBuiltin : closureBoxedSym funId ∉ builtinCallNames := by
                intro hmem
                have hsome := decodeClosureBoxedSym?_encode funId
                simp only [builtinCallNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with h | h | h | h | h | h | h | h | h | h <;>
                  (rw [h] at hsome; cases hsome)
              have hnotB : ∀ nm ∈ builtinCallNames, (closureBoxedSym funId == nm) = false :=
                fun nm hnm => beq_false_of_ne (fun heq => hnotBuiltin (heq ▸ hnm))
              have hcallDirect : evalExprRt (closureRuntimeTableFull fuel rfns) env stInc
                  (.call (closureBoxedSym funId) argVars .objPtr false)
                  (closureDirectFuncs rfns) = .ok (vres, stCall) := by
                have h0 := hnotB "lean_native_box_u64" (by decide)
                have h1 := hnotB "lean_native_unbox_u64" (by decide)
                have h2 := hnotB "lean_native_ensure_exclusive" (by decide)
                have h3 := hnotB "lean_native_sarray_len" (by decide)
                have h4 := hnotB "lean_mark_mt" (by decide)
                have h5 := hnotB "lean_native_ctor_set" (by decide)
                have h6 := hnotB "lean_native_ctor_set_scalar" (by decide)
                have h7 := hnotB "lean_native_ctor_set_tag" (by decide)
                have h8 := hnotB "lean_native_del_obj" (by decide)
                have h9 := hnotB "lean_native_ctor_tag" (by decide)
                simp only [evalExprRt, evalExpr, hrargsEv, Bool.false_eq_true, ↓reduceIte,
                           h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.false_or,
                           closureDirectFuncs_sym, hrf, Option.map_some, hcallR]
              have hrefCall := envRefinesClosureSrc_bind_user (x := dst)
                (envRefinesClosureSrc_mono hextCall href) hrv
              obtain ⟨v2, st2, he2, hr2, hext3, hb3, ha3⟩ :=
                ih (senv.bind dst sv1) (env.bind dst vres) stCall hkLt hbCall haCall hrefCall heval
              refine ⟨v2, st2, ?_, hr2, heapLiveExtends_trans hextCall hext3, hb3, ha3⟩
              dsimp only [lowerClosureCode, lowerClosureLet]
              rw [hincCode]
              dsimp only [evalCodeRt]
              rw [hcallDirect]
              exact he2
  | ite cond t e iht ihe =>
    obtain ⟨hcondLt, htLt, heLt⟩ := hvars
    simp only [evalClosureCode] at heval
    cases hc : senv cond with
    | none => rw [hc] at heval; cases heval
    | some sc =>
      rw [hc] at heval
      cases sc with
      | bool b =>
        obtain ⟨vc, hvc, hrc⟩ := href cond (.bool b) hcondLt hc
        have hveq : vc = .bool b := hrc
        subst hveq
        cases b with
        | true =>
          obtain ⟨v', st', he', hr', hext', hb', ha'⟩ := iht senv env st htLt hb ha href heval
          refine ⟨v', st', ?_, hr', hext', hb', ha'⟩
          dsimp only [lowerClosureCode, evalCodeRt]; rw [hvc]; exact he'
        | false =>
          obtain ⟨v', st', he', hr', hext', hb', ha'⟩ := ihe senv env st heLt hb ha href heval
          refine ⟨v', st', ?_, hr', hext', hb', ha'⟩
          dsimp only [lowerClosureCode, evalCodeRt]; rw [hvc]; exact he'
      | _ => cases heval
  | ret x =>
    simp only [evalClosureCode] at heval
    cases hx : senv x with
    | none => rw [hx] at heval; cases heval
    | some sx =>
      rw [hx] at heval; cases heval
      obtain ⟨v, hv, hrv⟩ := href x sv hvars hx
      refine ⟨v, st, ?_, hrv, heapLiveExtends_refl st, hb, ha⟩
      dsimp only [lowerClosureCode, evalCodeRt]; rw [hv]

/-! ## 8. Concrete `FnTableRefines`, Positive Witness, & 5 Kernel-Refuted Mutants (`*_killed`) -/

private theorem sumRtU64_of_sumSrcU64 {st : HeapState} :
    ∀ {sargs : List ClosureSrcVal} {rargs : List Val} {w : UInt64},
      ValListRefinesClosureSrc st sargs rargs →
      sumSrcU64 sargs = .ok w →
      sumRtU64 rargs = .ok w ∧ (∀ v, v ∈ rargs → (∃ u, v = .u64 u) ∨ (∃ b, v = .bool b))
  | [], [], w, _, h => by cases h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | .u64 a :: srest, r :: rrest, w, ⟨hr1, hrest⟩, h => by
    subst hr1
    simp only [sumSrcU64] at h
    cases hs : sumSrcU64 srest with
    | error _ => rw [hs] at h; cases h
    | ok w' =>
      rw [hs] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      obtain ⟨hrt, hscal⟩ := sumRtU64_of_sumSrcU64 hrest hs
      refine ⟨by simp [sumRtU64, hrt, Except.map], ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | htl
      · exact Or.inl ⟨a, rfl⟩
      · exact hscal v htl
  | .bool _ :: _, _ :: _, _, _, h | .pap _ _ _ :: _, _ :: _, _, _, h => by
    simp [sumSrcU64] at h
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => False.elim h

/-- `coreRtFnTable` refines `coreSrcFnTable` across all 8 entries (`sub`, `poly3`, `mkAdder`,
    `add`, `mkCurried3`, `mkCurried3Step`, `sum16`, `sum18`), including closure-returning
    entries and `mkBoxedWrapper` (CC1) scalar entries. -/
theorem coreFnTableRefines : FnTableRefines coreSrcFnTable coreRtFnTable := by
  intro funId sf hsf
  match funId with
  | 0 =>
    cases hsf
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro st0 st sargs rargs sres _ hb ha hext0 hra hsem
    cases sargs with
    | nil => cases hsem
    | cons a s1 =>
      cases a with
      | u64 wa =>
        cases s1 with
        | nil => cases hsem
        | cons b s2 =>
          cases b with
          | u64 wb =>
            cases s2 with
            | cons _ _ => cases hsem
            | nil =>
              cases hsem
              cases rargs with
              | nil => cases hra
              | cons ra r1 =>
                cases r1 with
                | nil => cases hra.2
                | cons rb r2 =>
                  cases r2 with
                  | cons _ _ => cases hra.2.2
                  | nil =>
                    obtain ⟨rfl, rfl, _⟩ := hra
                    exact ⟨.u64 (wa - wb), st, rfl, rfl, trivial, hext0, hb, ha⟩
          | bool _ | pap _ _ _ => cases hsem
      | bool _ | pap _ _ _ => cases hsem
  | 1 =>
    cases hsf
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro st0 st sargs rargs sres _ hb ha hext0 hra hsem
    cases sargs with
    | nil => cases hsem
    | cons a s1 =>
      cases a with
      | u64 wa =>
        cases s1 with
        | nil => cases hsem
        | cons b s2 =>
          cases b with
          | u64 wb =>
            cases s2 with
            | nil => cases hsem
            | cons c s3 =>
              cases c with
              | u64 wc =>
                cases s3 with
                | cons _ _ => cases hsem
                | nil =>
                  cases hsem
                  cases rargs with
                  | nil => cases hra
                  | cons ra r1 =>
                    cases r1 with
                    | nil => cases hra.2
                    | cons rb r2 =>
                      cases r2 with
                      | nil => cases hra.2.2
                      | cons rc r3 =>
                        cases r3 with
                        | cons _ _ => cases hra.2.2.2
                        | nil =>
                          obtain ⟨rfl, rfl, rfl, _⟩ := hra
                          exact ⟨.u64 (wa * 100 + wb * 10 + wc), st, rfl, rfl, trivial, hext0, hb, ha⟩
              | bool _ | pap _ _ _ => cases hsem
          | bool _ | pap _ _ _ => cases hsem
      | bool _ | pap _ _ _ => cases hsem
  | 2 =>
    cases hsf
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro st0 st sargs rargs sres hb0 hb ha hext0 hra hsem
    cases sargs with
    | nil => cases hsem
    | cons a s1 =>
      cases a with
      | u64 wx =>
        cases s1 with
        | cons _ _ => cases hsem
        | nil =>
          cases hsem
          cases rargs with
          | nil => cases hra
          | cons ra r1 =>
            cases r1 with
            | cons _ _ => cases hra.2
            | nil =>
              obtain ⟨rfl, _⟩ := hra
              obtain ⟨objId, st', halloc, hobjId, hrep, hrc1, hext', hb', ha'⟩ :=
                allocClosureWithFixed_sound hb ha (funId := 3) (arity := 2) (fixed := [.u64 wx])
                  (by decide) (by decide) (by simp) (by decide) rfl
                  (by intro _ hm; simp at hm)
              have hown : OwnedAbove st0 st' (.objPtr objId) := by
                simp only [OwnedAbove]
                have h0z : st0.getObjRefCount objId = 0 :=
                  getObjRefCount_zero_of_gt_nextId hb0 (by have := hext0.1; omega)
                omega
              exact ⟨.objPtr objId, st', by simp [halloc],
                     ⟨[.u64 wx], hrep, ⟨rfl, trivial⟩⟩, hown,
                     heapLiveExtends_trans hext0 (heapExtends_imp_heapLiveExtends hext'), hb', ha'⟩
      | bool _ | pap _ _ _ => cases hsem
  | 3 =>
    cases hsf
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro st0 st sargs rargs sres _ hb ha hext0 hra hsem
    cases sargs with
    | nil => cases hsem
    | cons a s1 =>
      cases a with
      | u64 wx =>
        cases s1 with
        | nil => cases hsem
        | cons b s2 =>
          cases b with
          | u64 wy =>
            cases s2 with
            | cons _ _ => cases hsem
            | nil =>
              cases hsem
              cases rargs with
              | nil => cases hra
              | cons ra r1 =>
                cases r1 with
                | nil => cases hra.2
                | cons rb r2 =>
                  cases r2 with
                  | cons _ _ => cases hra.2.2
                  | nil =>
                    obtain ⟨rfl, rfl, _⟩ := hra
                    exact ⟨.u64 (wx + wy), st, rfl, rfl, trivial, hext0, hb, ha⟩
          | bool _ | pap _ _ _ => cases hsem
      | bool _ | pap _ _ _ => cases hsem
  | 4 =>
    cases hsf
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro st0 st sargs rargs sres hb0 hb ha hext0 hra hsem
    cases sargs with
    | nil => cases hsem
    | cons a s1 =>
      cases a with
      | u64 wx =>
        cases s1 with
        | cons _ _ => cases hsem
        | nil =>
          cases hsem
          cases rargs with
          | nil => cases hra
          | cons ra r1 =>
            cases r1 with
            | cons _ _ => cases hra.2
            | nil =>
              obtain ⟨rfl, _⟩ := hra
              obtain ⟨objId, st', halloc, hobjId, hrep, hrc1, hext', hb', ha'⟩ :=
                allocClosureWithFixed_sound hb ha (funId := 5) (arity := 2) (fixed := [.u64 wx])
                  (by decide) (by decide) (by simp) (by decide) rfl
                  (by intro _ hm; simp at hm)
              have hown : OwnedAbove st0 st' (.objPtr objId) := by
                simp only [OwnedAbove]
                have h0z : st0.getObjRefCount objId = 0 :=
                  getObjRefCount_zero_of_gt_nextId hb0 (by have := hext0.1; omega)
                omega
              exact ⟨.objPtr objId, st', by simp [halloc],
                     ⟨[.u64 wx], hrep, ⟨rfl, trivial⟩⟩, hown,
                     heapLiveExtends_trans hext0 (heapExtends_imp_heapLiveExtends hext'), hb', ha'⟩
      | bool _ | pap _ _ _ => cases hsem
  | 5 =>
    cases hsf
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro st0 st sargs rargs sres hb0 hb ha hext0 hra hsem
    cases sargs with
    | nil => cases hsem
    | cons a s1 =>
      cases a with
      | u64 wx =>
        cases s1 with
        | nil => cases hsem
        | cons b s2 =>
          cases b with
          | u64 wy =>
            cases s2 with
            | cons _ _ => cases hsem
            | nil =>
              cases hsem
              cases rargs with
              | nil => cases hra
              | cons ra r1 =>
                cases r1 with
                | nil => cases hra.2
                | cons rb r2 =>
                  cases r2 with
                  | cons _ _ => cases hra.2.2
                  | nil =>
                    obtain ⟨rfl, rfl, _⟩ := hra
                    obtain ⟨objId, st', halloc, hobjId, hrep, hrc1, hext', hb', ha'⟩ :=
                      allocClosureWithFixed_sound hb ha (funId := 1) (arity := 3)
                        (fixed := [.u64 wx, .u64 wy])
                        (by decide) (by decide) (by simp) (by decide) rfl
                        (by intro _ hm; simp at hm)
                    have hown : OwnedAbove st0 st' (.objPtr objId) := by
                      simp only [OwnedAbove]
                      have h0z : st0.getObjRefCount objId = 0 :=
                        getObjRefCount_zero_of_gt_nextId hb0 (by have := hext0.1; omega)
                      omega
                    exact ⟨.objPtr objId, st', by simp [halloc],
                           ⟨[.u64 wx, .u64 wy], hrep, ⟨rfl, rfl, trivial⟩⟩, hown,
                           heapLiveExtends_trans hext0 (heapExtends_imp_heapLiveExtends hext'),
                           hb', ha'⟩
          | bool _ | pap _ _ _ => cases hsem
      | bool _ | pap _ _ _ => cases hsem
  | 8 =>
    cases hsf
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro st0 st sargs rargs sres _ hb ha hext0 hra hsem
    dsimp only at hsem
    split at hsem
    · next hlen16 =>
      have hlenR : rargs.length = 16 := by
        have := valListRefinesClosureSrc_length hra
        simp only [beq_iff_eq] at hlen16; omega
      cases hs : sumSrcU64 sargs with
      | error _ => rw [hs] at hsem; cases hsem
      | ok w =>
        rw [hs] at hsem; simp only [Except.map, Except.ok.injEq] at hsem; subst hsem
        obtain ⟨hrt, hscal⟩ := sumRtU64_of_sumSrcU64 hra hs
        refine ⟨.u64 w, st, ?_, rfl, trivial, hext0, hb, ha⟩
        dsimp only
        exact mkBoxedWrapper_scalars_eq (by simp [hlenR, hrt, Except.map]) hscal
    · cases hsem
  | 9 =>
    cases hsf
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro st0 st sargs rargs sres _ hb ha hext0 hra hsem
    dsimp only at hsem
    split at hsem
    · next hlen18 =>
      have hlenR : rargs.length = 18 := by
        have := valListRefinesClosureSrc_length hra
        simp only [beq_iff_eq] at hlen18; omega
      cases hs : sumSrcU64 sargs with
      | error _ => rw [hs] at hsem; cases hsem
      | ok w =>
        rw [hs] at hsem; simp only [Except.map, Except.ok.injEq] at hsem; subst hsem
        obtain ⟨hrt, hscal⟩ := sumRtU64_of_sumSrcU64 hra hs
        refine ⟨.u64 w, st, ?_, rfl, trivial, hext0, hb, ha⟩
        dsimp only
        exact mkBoxedWrapper_scalars_eq (by simp [hlenR, hrt, Except.map]) hscal
    · cases hsem
  | 6 | 7 | _ + 10 => cases hsf

/-- Positive non-vacuity witness: `lowerClosureCode_sound` is inhabited on
    `witnessClosureFullCode`, exercising `pap` creation, under-application, exact-application,
    over-application, and shared closure reuse end-to-end (`poly3 3 4 5 = 345`,
    `mkAdder 345 55 = 400`, shared `mkAdder 400 5 = 405`). -/
theorem closureLowering_posWitness :
    ∃ st',
      evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty witnessClosureFullCode =
        .ok (.u64 405) ∧
      evalCodeRt (closureRuntimeTableFull 8 coreRtFnTable) 8 VarEnv.empty HeapState.empty
        (lowerClosureCode 16 witnessClosureFullCode) (closureDirectFuncs coreRtFnTable) =
        .ok (.u64 405, st') := by
  have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty witnessClosureFullCode =
      .ok (.u64 405) := rfl
  have hvars : witnessClosureFullCode.varsLt 16 := by
    simp [witnessClosureFullCode, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
  obtain ⟨v, st', he, hr, _, _, _⟩ :=
    lowerClosureCode_sound (fuel := 8) (bound := 16) coreFnTableRefines
      ClosureSrcEnv.empty VarEnv.empty HeapState.empty witnessClosureFullCode (.u64 405)
      hvars heapIdsBounded_empty_cl heapAcyclic_empty
      (envRefinesClosureSrc_empty 16 HeapState.empty) heval
  have hveq : v = .u64 405 := hr
  subst hveq
  exact ⟨st', heval, he⟩

/-- Mutant 1 (arity off-by-one: `k + n ≤ a`) is kernel-refuted: misclassifies exact-application
    as under-application and fails on `witnessSubPapCode` where source returns `7`. -/
theorem mutantArityOffByOne_killed :
    ¬ ClosureLoweringSoundSpec 8 16 coreSrcFnTable coreRtFnTable
        (mutantTableArityOffByOne 8 coreRtFnTable) lowerClosureCode := by
  intro hsound
  have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty witnessSubPapCode =
      .ok (.u64 7) := rfl
  have hvars : witnessSubPapCode.varsLt 16 := by
    simp [witnessSubPapCode, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
  obtain ⟨v, st', hrun, _, _, _, _⟩ :=
    hsound ClosureSrcEnv.empty VarEnv.empty HeapState.empty witnessSubPapCode (.u64 7)
      hvars heapIdsBounded_empty_cl heapAcyclic_empty
      (envRefinesClosureSrc_empty 16 HeapState.empty) heval
  have hmut :
      evalCodeRt (mutantTableArityOffByOne 8 coreRtFnTable) 8 VarEnv.empty HeapState.empty
        (lowerClosureCode 16 witnessSubPapCode) (closureDirectFuncs coreRtFnTable) =
      .error (.typeError "allocClosureWithFixed: num_fixed must be strictly less than arity") := rfl
  rw [hmut] at hrun
  cases hrun

/-- Mutant 2 (wrong argument order on PAP extension: `args ++ fixed`) is kernel-refuted:
    computes `3 - 10` (`2^64 - 7`) instead of `10 - 3 = 7` on `witnessSubPapCode`. -/
theorem mutantWrongArgOrder_killed :
    ¬ ClosureLoweringSoundSpec 8 16 coreSrcFnTable coreRtFnTable
        (mutantTableWrongArgOrder 8 coreRtFnTable) lowerClosureCode := by
  intro hsound
  have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty witnessSubPapCode =
      .ok (.u64 7) := rfl
  have hvars : witnessSubPapCode.varsLt 16 := by
    simp [witnessSubPapCode, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
  obtain ⟨v, st', hrun, href, _, _, _⟩ :=
    hsound ClosureSrcEnv.empty VarEnv.empty HeapState.empty witnessSubPapCode (.u64 7)
      hvars heapIdsBounded_empty_cl heapAcyclic_empty
      (envRefinesClosureSrc_empty 16 HeapState.empty) heval
  have hmut :
      (evalCodeRt (mutantTableWrongArgOrder 8 coreRtFnTable) 8 VarEnv.empty HeapState.empty
        (lowerClosureCode 16 witnessSubPapCode) (closureDirectFuncs coreRtFnTable)).map Prod.fst =
      .ok (.u64 ((3 : UInt64) - 10)) := rfl
  rw [hrun] at hmut
  simp only [Except.map, Except.ok.injEq] at hmut
  have hveq : v = .u64 7 := href
  rw [hveq] at hmut
  cases hmut

/-- Mutant 3 (dropped over-application args) is kernel-refuted: returns the unapplied inner
    closure `.objPtr 2` instead of `.u64 15` on `witnessOverAppCode`. -/
theorem mutantDropOverAppArgs_killed :
    ¬ ClosureLoweringSoundSpec 8 16 coreSrcFnTable coreRtFnTable
        (mutantTableDropOverAppArgs 8 coreRtFnTable) lowerClosureCode := by
  intro hsound
  have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty witnessOverAppCode =
      .ok (.u64 15) := rfl
  have hvars : witnessOverAppCode.varsLt 16 := by
    simp [witnessOverAppCode, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
  obtain ⟨v, st', hrun, href, _, _, _⟩ :=
    hsound ClosureSrcEnv.empty VarEnv.empty HeapState.empty witnessOverAppCode (.u64 15)
      hvars heapIdsBounded_empty_cl heapAcyclic_empty
      (envRefinesClosureSrc_empty 16 HeapState.empty) heval
  have hmut :
      (evalCodeRt (mutantTableDropOverAppArgs 8 coreRtFnTable) 8 VarEnv.empty HeapState.empty
        (lowerClosureCode 16 witnessOverAppCode) (closureDirectFuncs coreRtFnTable)).map Prod.fst =
      .ok (.objPtr 2) := rfl
  rw [hrun] at hmut
  simp only [Except.map, Except.ok.injEq] at hmut
  have hveq : v = .u64 15 := href
  rw [hveq] at hmut
  cases hmut

/-- Mutant 4 (missing `incRefVals` of `fixed` on shared closure release) is kernel-refuted:
    starting from `witnessNestedInitHeap` (`outer` owns `add10` at `rc = 1`), the first call
    steals `add10`'s only credit and frees it, so the second call crashes with `.useAfterFree 1`. -/
theorem mutantNoIncFixedOnShared_killed :
    ¬ ClosureLoweringSoundSpec 8 16 (demoSrcFnTable 8) (demoRtFnTable 8)
        (mutantTableNoIncFixedOnShared 8 (demoRtFnTable 8)) lowerClosureCode := by
  intro hsound
  have heval : evalClosureCode 8 (demoSrcFnTable 8) witnessNestedSrcEnv witnessNestedSharedCode =
      .ok (.u64 15) := rfl
  have hvars : witnessNestedSharedCode.varsLt 16 := by
    simp [witnessNestedSharedCode, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
  have hb0 : HeapIdsBounded witnessNestedInitHeap := by
    refine ⟨?_, ?_⟩
    · intro isObj id rc hmem _
      simp only [witnessNestedInitHeap, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> cases h <;> decide
    · intro o hmem
      simp only [witnessNestedInitHeap, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> decide
  have ha0 : HeapAcyclic witnessNestedInitHeap := by
    intro o hmem id hid
    simp only [witnessNestedInitHeap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp only [List.mem_singleton, Val.objPtr.injEq] at hid; subst hid; decide
    · simp only [List.mem_singleton] at hid; cases hid
  have href0 : EnvRefinesClosureSrc 16 witnessNestedInitHeap
      witnessNestedSrcEnv witnessNestedVarEnv := by
    intro x sv _ hx
    simp only [witnessNestedSrcEnv, witnessNestedVarEnv, ClosureSrcEnv.bind, VarEnv.bind,
               ClosureSrcEnv.empty, VarEnv.empty] at hx ⊢
    by_cases h1 : (x == 1) = true
    · simp only [h1, ↓reduceIte] at hx ⊢; cases hx; exact ⟨.u64 5, rfl, rfl⟩
    · simp only [h1] at hx ⊢
      by_cases h0 : (x == 0) = true
      · simp only [h0, ↓reduceIte] at hx ⊢; cases hx
        refine ⟨.objPtr 2, rfl, [.objPtr 1],
          ⟨by decide, by decide, by decide, by decide, rfl, 2, _, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨[.u64 10],
            ⟨by decide, by decide, by decide, by decide, rfl, 1, _, rfl, rfl, rfl, rfl, rfl⟩,
            ⟨rfl, trivial⟩⟩,
          trivial⟩
      · simp only [h0] at hx; cases hx
  obtain ⟨v, st', hrun, _, _, _, _⟩ :=
    hsound witnessNestedSrcEnv witnessNestedVarEnv witnessNestedInitHeap
      witnessNestedSharedCode (.u64 15) hvars hb0 ha0 href0 heval
  have hmut :
      evalCodeRt (mutantTableNoIncFixedOnShared 8 (demoRtFnTable 8)) 8
        witnessNestedVarEnv witnessNestedInitHeap
        (lowerClosureCode 16 witnessNestedSharedCode) (closureDirectFuncs (demoRtFnTable 8)) =
      .error (.useAfterFree 1) := rfl
  rw [hmut] at hrun
  cases hrun

/-- Mutant 5 (lowerer omits caller `incRef` on `.app`) is kernel-refuted: causes `.useAfterFree 1`
    when the same closure variable is applied twice in `witnessSharedReuseCode`. -/
theorem mutantLowerSkipIncRef_killed :
    ¬ ClosureLoweringSoundSpec 8 16 coreSrcFnTable coreRtFnTable
        (closureRuntimeTableFull 8 coreRtFnTable) mutantLowerClosureCodeSkipIncRef := by
  intro hsound
  have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty witnessSharedReuseCode =
      .ok (.u64 30) := rfl
  have hvars : witnessSharedReuseCode.varsLt 16 := by
    simp [witnessSharedReuseCode, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
  obtain ⟨v, st', hrun, _, _, _, _⟩ :=
    hsound ClosureSrcEnv.empty VarEnv.empty HeapState.empty witnessSharedReuseCode (.u64 30)
      hvars heapIdsBounded_empty_cl heapAcyclic_empty
      (envRefinesClosureSrc_empty 16 HeapState.empty) heval
  have hmut :
      evalCodeRt (closureRuntimeTableFull 8 coreRtFnTable) 8 VarEnv.empty HeapState.empty
        (mutantLowerClosureCodeSkipIncRef 16 witnessSharedReuseCode)
        (closureDirectFuncs coreRtFnTable) =
      .error (.useAfterFree 1) := rfl
  rw [hmut] at hrun
  cases hrun

end LeanNative.Proofs.H3.Closure
