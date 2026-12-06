import LeanNative.Transform.CodeRewriteCert
import LeanNative.Proofs.H3.CodeRewriteCertSoundness
import LeanNative.Proofs.H3.HeapRcEquiv

/-!
# H3.5-P1b (Phase 3 Slice 3): Certified `rc_pair_cancel` Soundness under `CodeRefinesRc`

Proves full semantic soundness of Rule 3 (`CodeRule.pairCancel`: cancelling balanced or partial
`incRef v c1 (W (decRef v c2 k))` across a strictly RC-oblivious window `W` with `0 < c2 ≤ c1`)
under `CodeRefinesRc` (`HeapState.RcEquiv` / `HeapRcSim`), without weakening `CodeRefines`:

- **`HeapRcPlus valV delta h1 h2`**: window simulation invariant holding that `h1` carries `+ delta`
  extra reference count on `valV` (for `.objPtr o`, `.sarrayId b`, or immediates) relative to `h2`.
- **`pairCancel_sound_rc`**: exact `CodeRefinesRc` soundness of `applyPairCancel`, covering:
  - `.objPtr` (full `c1 = c2` and partial `c1 > c2`, including aliasing `incRef w` and `allocCtor` in `W`),
  - `.sarrayId` (all RC tiers `rc = 1`, `rc = 2`, `rc ≥ 3`, including exclusivity restoration on `rc = 1`),
  - non-owning immediates (`.u64`, `.u256`, `.bool`, `.unit`, `.rawPtrId`, `.storageMapId`, `.tuple`).
- **`applyAtPath_sound_rc`, `replayCodeCertRc_sound`, `codeRewriteCertPassRcWith_sound`,
  `runCodeRewriteCertCatalogRc_sound`**: end-to-end 4-rule certified pass soundness under `CodeRefinesRc`.
- **Non-vacuous multi-object heap witness + 7 mutant kills** (rejecting `isExclusive`,
  `sarrayEnsureExclusive`, other `decRef y`, `.call`, `c2 > c1`, partial full-cancel, and rebind of `v`).
-/

namespace LeanNative.Proofs.H3.RcPairCancelSoundness

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Transform.CodeRewriteCert
open LeanNative.Proofs.H3.CodeRewriteCertSoundness
open LeanNative.Proofs.H3.HeapRcEquiv

/-! ## `VerifiedCodeRuleRc` & 4-Rule Certificate Replay -/

/-- A kernel-verified single-site `LNIRCode` rewrite rule carrying its `CodeRefinesRc` proof. -/
structure VerifiedCodeRuleRc where
  rule  : CodeRule
  name  : String
  apply : LNIRCode → Option LNIRCode
  sound : ∀ c c', apply c = some c' → CodeRefinesRc c c'

/-- Lift any exact `CodeRefines` verified rule (H3.5-P1a) into a `CodeRefinesRc` rule. -/
def VerifiedCodeRuleRc.ofExact (r : VerifiedCodeRule) : VerifiedCodeRuleRc :=
  { rule := r.rule
    name := r.name
    apply := r.apply
    sound := fun c c' h => codeRefines_to_codeRefinesRc (r.sound c c' h) }

/-- Replay a `CodeRewriteCert` against a `List VerifiedCodeRuleRc` catalog (fail-closed). -/
def replayCodeCertRc (rules : List VerifiedCodeRuleRc) : CodeRewriteCert → LNIRCode → Option LNIRCode
  | [], code => some code
  | (path, ruleId) :: rest, code =>
    match rules[ruleId]? with
    | none => none
    | some r =>
      match applyAtPath path r.apply code with
      | none => none
      | some code' => replayCodeCertRc rules rest code'

/-- Certified H3.5-P1b pass driver under `CodeRefinesRc` (fail-closed to `(src, none)`). -/
def codeRewriteCertPassRcWith (rules : List VerifiedCodeRuleRc)
    (proposer : LNIRCode → LNIRCode × CodeRewriteCert) (src : LNIRCode) :
    LNIRCode × Option CodeRewriteCert :=
  let (proposed, cert) := proposer src
  match replayCodeCertRc rules cert src with
  | some replayed =>
    if replayed == proposed then (replayed, some cert) else (src, none)
  | none => (src, none)

/-! ## Low-Level Buffer & List Helpers -/

private theorem find?_some_mem {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : a ∈ xs := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x tl ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true =>
      simp only [hpx] at h
      injection h with hxa
      subst hxa
      exact List.Mem.head _
    | false =>
      simp only [hpx] at h
      exact List.Mem.tail _ (ih h)

private theorem find?_some_pred {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : p a = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x tl ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true =>
      simp only [hpx] at h
      injection h with hxa
      subst hxa
      exact hpx
    | false =>
      simp only [hpx] at h
      exact ih h

private theorem findBuffer_some_id {st : HeapState} {bid : Nat} {buf : ArrayBuffer}
    (h : st.findBuffer bid = some buf) : buf.id = bid := by
  unfold HeapState.findBuffer at h
  exact beq_iff_eq.mp (find?_some_pred (p := fun b : ArrayBuffer => b.id == bid) h)

private theorem setBufferExclusive_id (bid : Nat) (ex : Bool) :
    ∀ b : ArrayBuffer, (if b.id == bid then { b with exclusive := ex } else b).id = b.id := by
  intro b
  cases (b.id == bid) <;> rfl

private theorem setBufferExclusive_idem (bs : List ArrayBuffer) (bid : Nat) (ex1 ex2 : Bool) :
    HeapState.setBufferExclusive (HeapState.setBufferExclusive bs bid ex1) bid ex2 =
      HeapState.setBufferExclusive bs bid ex2 := by
  unfold HeapState.setBufferExclusive
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map, ih]
    by_cases h : (b.id == bid) = true
    · simp [h]
    · simp [h]

private theorem setBufferExclusive_comm (bs : List ArrayBuffer) (b1 b2 : Nat) (hne : b1 ≠ b2)
    (e1 e2 : Bool) :
    HeapState.setBufferExclusive (HeapState.setBufferExclusive bs b1 e1) b2 e2 =
      HeapState.setBufferExclusive (HeapState.setBufferExclusive bs b2 e2) b1 e1 := by
  unfold HeapState.setBufferExclusive
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map, ih]
    by_cases h1 : (b.id == b1) = true
    · have hb1 : b.id = b1 := beq_iff_eq.mp h1
      have h2 : (b.id == b2) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [h1, h2]
    · by_cases h2 : (b.id == b2) = true
      · simp [h1, h2]
      · simp [h1, h2]

private theorem setBufferExclusive_restore {bs : List ArrayBuffer} {bid : Nat} {buf : ArrayBuffer}
    (hnd : NoDupBufIds bs) (hfb : bs.find? (fun b => b.id == bid) = some buf) :
    HeapState.setBufferExclusive bs bid buf.exclusive = bs := by
  unfold HeapState.setBufferExclusive
  induction bs with
  | nil => simp [List.find?] at hfb
  | cons b tl ih =>
    simp only [List.find?] at hfb
    cases hb : (b.id == bid) with
    | true =>
      simp only [hb] at hfb
      injection hfb with hbeq
      subst hbeq
      have hid : b.id = bid := beq_iff_eq.mp hb
      subst hid
      have hnone : tl.find? (fun x => x.id == b.id) = none := hnd.1
      have htail : tl.map (fun x => if x.id == b.id then { x with exclusive := b.exclusive } else x) = tl := by
        clear hnd hb ih
        induction tl with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.find?] at hnone
          cases hx : (x.id == b.id) with
          | true => simp [hx] at hnone
          | false =>
            simp only [hx] at hnone
            simp only [List.map, hx, Bool.false_eq_true, ↓reduceIte, ihx hnone]
      simp only [List.map, beq_self_eq_true, ↓reduceIte, htail]
    | false =>
      simp only [hb] at hfb
      simp only [List.map, hb, Bool.false_eq_true, ↓reduceIte, ih hnd.2 hfb]

private theorem findBuffer_setBufferExclusive (bs : List ArrayBuffer) (bid exBid : Nat) (ex : Bool) :
    (HeapState.setBufferExclusive bs exBid ex).find? (fun b => b.id == bid) =
      (bs.find? (fun b => b.id == bid)).map (fun b => if b.id == exBid then { b with exclusive := ex } else b) := by
  unfold HeapState.setBufferExclusive
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.map, List.find?]
    have hid := setBufferExclusive_id exBid ex b
    rw [hid]
    cases (b.id == bid) with
    | true => rfl
    | false => exact ih

private theorem mem_setBufferExclusive_imp {bs : List ArrayBuffer} {bid : Nat} {ex : Bool} {b : ArrayBuffer}
    (hb : b ∈ HeapState.setBufferExclusive bs bid ex) :
    (b.id = bid ∧ b.exclusive = ex) ∨ (b.id ≠ bid ∧ b ∈ bs) := by
  unfold HeapState.setBufferExclusive at hb
  rw [List.mem_map] at hb
  rcases hb with ⟨a, ha, rfl⟩
  by_cases heq : (a.id == bid) = true
  · left
    have hid : a.id = bid := beq_iff_eq.mp heq
    simp [hid]
  · right
    simp only [heq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => by subst h; simp at heq, ha⟩

private theorem mem_buffers_eq_of_findBuffer {bs : List ArrayBuffer} {b1 b2 : ArrayBuffer}
    (hnd : NoDupBufIds bs) (hm : b1 ∈ bs) (hfb : bs.find? (fun b => b.id == b1.id) = some b2) :
    b1 = b2 := by
  induction bs with
  | nil => cases hm
  | cons x tl ih =>
    simp only [List.find?] at hfb
    cases hm with
    | head =>
      simp only [beq_self_eq_true] at hfb
      injection hfb with h
    | tail _ hmt =>
      cases hx : (x.id == b1.id) with
      | true =>
        have heq : x.id = b1.id := beq_iff_eq.mp hx
        have hnone : tl.find? (fun y => y.id == x.id) = none := hnd.1
        exfalso
        clear hfb ih hnd hx
        induction tl with
        | nil => cases hmt
        | cons y ys ihy =>
          simp only [List.find?] at hnone
          cases hmt with
          | head =>
            rw [heq, beq_self_eq_true] at hnone
            simp at hnone
          | tail _ hmt' =>
            cases hy : (y.id == x.id) with
            | true => simp [hy] at hnone
            | false =>
              simp only [hy] at hnone
              exact ihy hmt' hnone
      | false =>
        simp only [hx] at hfb
        exact ih hnd.2 hmt hfb

private theorem incRefBuf_wf {st st' : HeapState} (hwf : HeapIdsWF st) (bid cnt : Nat)
    (h : st.incRefBuf bid cnt = .ok st') : HeapIdsWF st' := by
  have hrel := incRefBuf_rcRel_congr (HeapRcRel.refl_of_wf (exactBuf := false) hwf) bid cnt h
  rcases hrel with ⟨st2, h2, hr⟩
  rw [h] at h2
  injection h2 with heq
  subst heq
  exact hr.wf1

private theorem decRefBuf_wf {st st' : HeapState} (hwf : HeapIdsWF st) (bid cnt : Nat)
    (h : st.decRefBuf bid cnt = .ok st') : HeapIdsWF st' := by
  have hrel := decRefBuf_rcRel_congr (HeapRcRel.refl_of_wf (exactBuf := false) hwf) bid cnt h
  rcases hrel with ⟨st2, h2, hr⟩
  rw [h] at h2
  injection h2 with heq
  subst heq
  exact hr.wf1

private theorem incRefObj_wf {st st' : HeapState} (hwf : HeapIdsWF st) (oid cnt : Nat)
    (h : st.incRefObj oid cnt = .ok st') : HeapIdsWF st' := by
  have hrel := incRefObj_rcRel_congr (HeapRcRel.refl_of_wf (exactBuf := false) hwf) oid cnt h
  rcases hrel with ⟨st2, h2, hr⟩
  rw [h] at h2
  injection h2 with heq
  subst heq
  exact hr.wf1

/-! ## Window Simulation Invariant `HeapRcPlus` -/

/-- Object-pointer case of the window simulation invariant: `h1` has `+ delta` extra RC on `objId`
    over `h2` (where `h2.getObjRefCount objId > 0`), while all other objects, buffers, and heap
    structures agree under `HeapRcSim`. -/
structure HeapObjRcPlus (objId delta : Nat) (h1 h2 : HeapState) : Prop where
  buffersEq : h1.buffers = h2.buffers
  nextIdEq : h1.nextId = h2.nextId
  storageMapsEq : h1.storageMaps = h2.storageMaps
  heapObjsEq : h1.heapObjs = h2.heapObjs
  wf1 : HeapIdsWF h1
  wf2 : HeapIdsWF h2
  targetPos : h2.getObjRefCount objId > 0
  targetRc : h1.getObjRefCount objId = h2.getObjRefCount objId + delta
  otherObjRc : ∀ id, id ≠ objId → lookupRc h1.refCounts true id = lookupRc h2.refCounts true id
  bufRcEq : ∀ b ∈ h1.buffers, h1.getBufRefCount b = h2.getBufRefCount b
  bufKeySub : ∀ id, lookupRc h1.refCounts false id ≠ none → lookupRc h2.refCounts false id ≠ none

/-- Buffer-ID case of the window simulation invariant: `h1` has `bufId` marked shared with
    `+ delta` extra RC over `h2`, while all objects, other buffers, and heap structures agree. -/
structure HeapBufRcPlus (bufId delta : Nat) (h1 h2 : HeapState) : Prop where
  buffersEq : h1.buffers = HeapState.setBufferExclusive h2.buffers bufId false
  nextIdEq : h1.nextId = h2.nextId
  storageMapsEq : h1.storageMaps = h2.storageMaps
  heapObjsEq : h1.heapObjs = h2.heapObjs
  wf1 : HeapIdsWF h1
  wf2 : HeapIdsWF h2
  objRcEq : ∀ id, lookupRc h1.refCounts true id = lookupRc h2.refCounts true id
  targetExists : ∃ buf, h2.findBuffer bufId = some buf ∧
    h1.getBufRefCount { buf with exclusive := false } = h2.getBufRefCount buf + delta
  otherBufRc : ∀ b ∈ h2.buffers, b.id ≠ bufId → h1.getBufRefCount b = h2.getBufRefCount b
  otherBufKeySub : ∀ id, id ≠ bufId → lookupRc h1.refCounts false id ≠ none →
    lookupRc h2.refCounts false id ≠ none

/-- Unified window simulation invariant for `pairCancel` (`delta > 0`). -/
def HeapRcPlus (valV : Val) (delta : Nat) (h1 h2 : HeapState) : Prop :=
  match valV with
  | .objPtr oid => HeapObjRcPlus oid delta h1 h2
  | .sarrayId bid => HeapBufRcPlus bid delta h1 h2
  | _ => HeapRcSim h1 h2

private theorem HeapObjRcPlus.liveHeapObj_eq {oid delta : Nat} {h1 h2 : HeapState}
    (h : HeapObjRcPlus oid delta h1 h2) (id : Nat) :
    h1.liveHeapObj id = h2.liveHeapObj id := by
  unfold HeapState.liveHeapObj HeapState.findHeapObj
  rw [h.heapObjsEq]
  by_cases heq : id = oid
  · subst heq
    have h1pos : (h1.getObjRefCount id == 0) = false := by
      rw [beq_eq_false_iff_ne]
      have := h.targetPos
      have := h.targetRc
      omega
    have h2pos : (h2.getObjRefCount id == 0) = false := by
      rw [beq_eq_false_iff_ne]
      have := h.targetPos
      omega
    simp [h1pos, h2pos]
  · have hrc : h1.getObjRefCount id = h2.getObjRefCount id := by
      rw [getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc, h.otherObjRc id heq]
    rw [hrc]

private theorem HeapObjRcPlus.findBuffer_eq {oid delta : Nat} {h1 h2 : HeapState}
    (h : HeapObjRcPlus oid delta h1 h2) (bid : Nat) :
    h1.findBuffer bid = h2.findBuffer bid := by
  unfold HeapState.findBuffer
  rw [h.buffersEq]

private theorem HeapBufRcPlus.liveHeapObj_eq {bid delta : Nat} {h1 h2 : HeapState}
    (h : HeapBufRcPlus bid delta h1 h2) (id : Nat) :
    h1.liveHeapObj id = h2.liveHeapObj id := by
  unfold HeapState.liveHeapObj HeapState.findHeapObj
  rw [h.heapObjsEq, getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc, h.objRcEq id]

private theorem HeapBufRcPlus.findBuffer_eq {bid delta : Nat} {h1 h2 : HeapState}
    (h : HeapBufRcPlus bid delta h1 h2) (id : Nat) :
    h1.findBuffer id =
      (h2.findBuffer id).map (fun b => if b.id == bid then { b with exclusive := false } else b) := by
  unfold HeapState.findBuffer
  rw [h.buffersEq, findBuffer_setBufferExclusive]

/-! ## Entry Lemma: `incRef v c1` vs `incRef v (c1 - c2)` (or noop) Establishes `HeapRcPlus` -/

private theorem incRefObj_lookup_eq {st st' : HeapState} (oid c : Nat)
    (h : st.incRefObj oid c = .ok st') :
    st'.buffers = st.buffers ∧ st'.nextId = st.nextId ∧
    st'.storageMaps = st.storageMaps ∧ st'.heapObjs = st.heapObjs ∧
    st.getObjRefCount oid > 0 ∧
    st'.getObjRefCount oid = st.getObjRefCount oid + c ∧
    (∀ id, id ≠ oid → lookupRc st'.refCounts true id = lookupRc st.refCounts true id) ∧
    (∀ id, lookupRc st'.refCounts false id = lookupRc st.refCounts false id) := by
  unfold HeapState.incRefObj at h
  by_cases hrc0 : (st.getObjRefCount oid == 0) = true
  · simp [hrc0] at h
  · simp only [hrc0, Bool.false_eq_true, ↓reduceIte] at h
    have hpos : st.getObjRefCount oid > 0 := by
      have hne : st.getObjRefCount oid ≠ 0 := by simpa [beq_iff_eq] using hrc0
      omega
    by_cases hc0 : (c == 0) = true
    · have h0 : c = 0 := beq_iff_eq.mp hc0
      subst h0
      simp only [beq_self_eq_true, ↓reduceIte] at h
      injection h with hs
      subst hs
      refine ⟨rfl, rfl, rfl, rfl, hpos, by omega, fun _ _ => rfl, fun _ => rfl⟩
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h
      injection h with hs
      subst hs
      refine ⟨rfl, rfl, rfl, rfl, hpos, ?_, ?_, ?_⟩
      · rw [getObjRefCount_eq_lookupRc, lookupRc_cons]
        simp
      · intro id hne
        have hbeq : (oid == id) = false := beq_eq_false_iff_ne.mpr (fun he => hne he.symm)
        simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and, hbeq, Bool.false_eq_true, ↓reduceIte]
        apply lookupRc_filter_of_pred
        intro ⟨b, i, _⟩ hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        simp [hx.1, hx.2, hne]
      · intro id
        rw [lookupRc_cons_true_false]
        apply lookupRc_filter_of_pred
        intro ⟨b, _, _⟩ hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        simp [hx.1]

private theorem incRefBuf_props {st st' : HeapState} (bid c : Nat) (hc : c > 0)
    (h : st.incRefBuf bid c = .ok st') :
    ∃ buf, st.findBuffer bid = some buf ∧
      st'.buffers = HeapState.setBufferExclusive st.buffers bid false ∧
      st'.nextId = st.nextId ∧ st'.storageMaps = st.storageMaps ∧ st'.heapObjs = st.heapObjs ∧
      st'.getBufRefCount { buf with exclusive := false } = st.getBufRefCount buf + c ∧
      (∀ id, lookupRc st'.refCounts true id = lookupRc st.refCounts true id) ∧
      (∀ id, id ≠ bid → lookupRc st'.refCounts false id = lookupRc st.refCounts false id) := by
  unfold HeapState.incRefBuf at h
  cases hfb : st.findBuffer bid with
  | none => simp [hfb] at h
  | some buf =>
    simp only [hfb] at h
    have hc0 : (c == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h
    have hbid : buf.id = bid := findBuffer_some_id hfb
    have hpos : st.getBufRefCount buf ≥ 1 := getBufRefCount_pos st buf
    have htrueF : ∀ id, lookupRc (st.refCounts.filter (fun x => x.1 || x.2.1 != bid)) true id =
        lookupRc st.refCounts true id := by
      intro id
      apply lookupRc_filter_of_pred
      intro ⟨b, _, _⟩ hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp [hx.1]
    have hfalseF : ∀ id, id ≠ bid →
        lookupRc (st.refCounts.filter (fun x => x.1 || x.2.1 != bid)) false id =
          lookupRc st.refCounts false id := by
      intro id hne
      apply lookupRc_filter_of_pred
      intro ⟨b, i, _⟩ hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp [hx.1, hx.2, hne]
    by_cases hle2 : st.getBufRefCount buf + c ≤ 2
    · simp only [hle2, ↓reduceIte] at h
      injection h with hs
      subst hs
      have hrcEq2 : st.getBufRefCount buf + c = 2 := by omega
      refine ⟨buf, rfl, rfl, rfl, rfl, rfl, ?_, htrueF, hfalseF⟩
      rw [getBufRefCount_eq_lookupRc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnone : lookupRc (st.refCounts.filter (fun x => x.1 || x.2.1 != bid)) false buf.id = none := by
        rw [hbid]
        apply lookupRc_filter_none_of_disjoint
        intro ⟨b, i, _⟩ hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        simp [hx.1, hx.2]
      rw [hnone]
      dsimp only
      omega
    · simp only [hle2, ↓reduceIte] at h
      injection h with hs
      subst hs
      refine ⟨buf, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · rw [getBufRefCount_eq_lookupRc]
        simp only [Bool.false_eq_true, ↓reduceIte, lookupRc_cons, beq_self_eq_true, Bool.true_and,
          hbid, ↓reduceIte]
        exact Nat.max_eq_right (by omega)
      · intro id
        rw [lookupRc_cons_false_true, htrueF]
      · intro id hne
        have hbeq : (bid == id) = false := beq_eq_false_iff_ne.mpr (fun he => hne he.symm)
        simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact hfalseF id hne

private theorem pairCancel_entry {st1 st2 h1 : HeapState} {env : VarEnv} {v : VarId}
    {valV : Val} {c1 c2 : Nat}
    (hsim : HeapRcSim st1 st2) (hv : env v = some valV) (hc2 : c2 > 0) (hle : c2 ≤ c1)
    (hinc1 : st1.evalIncRef env v c1 = .ok h1) :
    if c1 == c2 then
      HeapRcPlus valV c2 h1 st2
    else
      ∃ h2, st2.evalIncRef env v (c1 - c2) = .ok h2 ∧ HeapRcPlus valV c2 h1 h2 := by
  have hc1pos : c1 > 0 := by omega
  unfold HeapState.evalIncRef at hinc1 ⊢
  rw [hv] at hinc1 ⊢
  cases valV with
  | objPtr oid =>
    obtain ⟨hb1, hn1, hsm1, hho1, hpos1, hrc1, hoth1, hbufF1⟩ := incRefObj_lookup_eq oid c1 hinc1
    have hwf1' := incRefObj_wf hsim.wf1 oid c1 hinc1
    have hrcEq : st1.getObjRefCount oid = st2.getObjRefCount oid := hsim.getObjRefCount_eq oid
    by_cases heq : (c1 == c2) = true
    · have hc12 : c1 = c2 := beq_iff_eq.mp heq
      subst hc12
      simp only [beq_self_eq_true, ↓reduceIte, HeapRcPlus]
      refine ⟨by rw [hb1, hsim.buffersEq], by rw [hn1, hsim.nextIdEq],
        by rw [hsm1, hsim.storageMapsEq], by rw [hho1, hsim.heapObjsEq],
        hwf1', hsim.wf2, by omega, by omega, ?_, ?_, ?_⟩
      · intro id hne
        rw [hoth1 id hne, hsim.objRcEq id]
      · intro b hb
        rw [hb1] at hb
        rw [getBufRefCount_eq_lookupRc, hbufF1, ← getBufRefCount_eq_lookupRc]
        exact hsim.bufRcEq b hb
      · intro id hne
        rw [hbufF1] at hne
        exact hsim.bufKeySub id hne
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, HeapRcPlus]
      have hne12 : c1 ≠ c2 := fun h => heq (beq_iff_eq.mpr h)
      have hdiffPos : c1 - c2 > 0 := by omega
      have hst2ne0 : (st2.getObjRefCount oid == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hdiffNe0 : (c1 - c2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hinc2 : st2.incRefObj oid (c1 - c2) = .ok { st2 with
          refCounts := (true, oid, st2.getObjRefCount oid + (c1 - c2)) ::
            st2.refCounts.filter (fun x => !x.1 || x.2.1 != oid) } := by
        unfold HeapState.incRefObj
        simp [hst2ne0, hdiffNe0]
      obtain ⟨hb2, hn2, hsm2, hho2, _, hrc2, hoth2, hbufF2⟩ := incRefObj_lookup_eq oid (c1 - c2) hinc2
      have hwf2' := incRefObj_wf hsim.wf2 oid (c1 - c2) hinc2
      refine ⟨_, hinc2, ⟨by rw [hb1, hb2, hsim.buffersEq], by rw [hn1, hn2, hsim.nextIdEq],
        by rw [hsm1, hsm2, hsim.storageMapsEq], by rw [hho1, hho2, hsim.heapObjsEq],
        hwf1', hwf2', by omega, by omega, ?_, ?_, ?_⟩⟩
      · intro id hne
        rw [hoth1 id hne, hoth2 id hne, hsim.objRcEq id]
      · intro b hb
        rw [hb1] at hb
        rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
          hbufF1, hbufF2, ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
        exact hsim.bufRcEq b hb
      · intro id hne
        rw [hbufF1] at hne
        rw [hbufF2]
        exact hsim.bufKeySub id hne
  | sarrayId bid =>
    obtain ⟨buf, hfb1, hb1, hn1, hsm1, hho1, hrc1, htrue1, hfalse1⟩ := incRefBuf_props bid c1 hc1pos hinc1
    have hwf1' := incRefBuf_wf hsim.wf1 bid c1 hinc1
    have hfb2 : st2.findBuffer bid = some buf := by rw [← hsim.findBuffer_eq bid, hfb1]
    have hbufRcEq : st1.getBufRefCount buf = st2.getBufRefCount buf :=
      hsim.bufRcEq buf (find?_some_mem hfb1)
    by_cases heq : (c1 == c2) = true
    · have hc12 : c1 = c2 := beq_iff_eq.mp heq
      subst hc12
      simp only [beq_self_eq_true, ↓reduceIte, HeapRcPlus]
      refine ⟨by rw [hb1, hsim.buffersEq], by rw [hn1, hsim.nextIdEq],
        by rw [hsm1, hsim.storageMapsEq], by rw [hho1, hsim.heapObjsEq],
        hwf1', hsim.wf2, ?_, ⟨buf, hfb2, by omega⟩, ?_, ?_⟩
      · intro id
        rw [htrue1, hsim.objRcEq]
      · intro b hb hne
        rw [getBufRefCount_eq_lookupRc, hfalse1 b.id hne, ← getBufRefCount_eq_lookupRc]
        rw [← hsim.buffersEq] at hb
        exact hsim.bufRcEq b hb
      · intro id hne hne'
        rw [hfalse1 id hne] at hne'
        exact hsim.bufKeySub id hne'
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, HeapRcPlus]
      have hne12 : c1 ≠ c2 := fun h => heq (beq_iff_eq.mpr h)
      have hdiffPos : c1 - c2 > 0 := by omega
      have hdiffNe0 : (c1 - c2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hinc2Ex : ∃ h2, st2.incRefBuf bid (c1 - c2) = .ok h2 := by
        unfold HeapState.incRefBuf
        simp only [hfb2, hdiffNe0, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl⟩
      rcases hinc2Ex with ⟨h2, hinc2⟩
      obtain ⟨buf2, hfb2', hb2, hn2, hsm2, hho2, hrc2, htrue2, hfalse2⟩ :=
        incRefBuf_props bid (c1 - c2) hdiffPos hinc2
      rw [hfb2] at hfb2'
      injection hfb2' with hbeq
      subst hbeq
      have hwf2' := incRefBuf_wf hsim.wf2 bid (c1 - c2) hinc2
      have hbufId : buf.id = bid := findBuffer_some_id hfb1
      have hfbH2 : h2.findBuffer bid = some { buf with exclusive := false } := by
        unfold HeapState.findBuffer
        rw [hb2, findBuffer_setBufferExclusive]
        have hfb2u : st2.buffers.find? (fun b => b.id == bid) = some buf := hfb2
        rw [hfb2u]
        simp [hbufId]
      refine ⟨h2, hinc2, ⟨by rw [hb1, hb2, hsim.buffersEq, setBufferExclusive_idem],
        by rw [hn1, hn2, hsim.nextIdEq], by rw [hsm1, hsm2, hsim.storageMapsEq],
        by rw [hho1, hho2, hsim.heapObjsEq], hwf1', hwf2', ?_, ?_, ?_, ?_⟩⟩
      · intro id
        rw [htrue1, htrue2, hsim.objRcEq]
      · refine ⟨{ buf with exclusive := false }, hfbH2, ?_⟩
        dsimp only
        omega
      · intro b hb hne
        rw [hb2] at hb
        rcases mem_setBufferExclusive_imp hb with ⟨hid, _⟩ | ⟨_, hm2⟩
        · exact absurd hid hne
        · rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
            hfalse1 b.id hne, hfalse2 b.id hne,
            ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
          rw [← hsim.buffersEq] at hm2
          exact hsim.bufRcEq b hm2
      · intro id hne hne'
        rw [hfalse1 id hne] at hne'
        rw [hfalse2 id hne]
        exact hsim.bufKeySub id hne'
  | u64 _ | u256 _ | bool _ | unit | rawPtrId _ | storageMapId _ | tuple _ =>
    injection hinc1 with hs
    subst hs
    by_cases heq : (c1 == c2) = true
    · simp [heq, HeapRcPlus, hsim]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, HeapRcPlus]
      exact ⟨st2, rfl, hsim⟩

/-! ## Window Preservation Lemmas (`isSafeRcPairWindowExpr` and `incRef w cnt`) -/

private theorem allocHeapCtor_rcPlus {valV : Val} {delta : Nat} {h1 h2 : HeapState}
    (hp : HeapRcPlus valV delta h1 h2) (tag : Nat) (objs scalars : List Val) :
    (h1.allocHeapCtor tag objs scalars).1 = (h2.allocHeapCtor tag objs scalars).1 ∧
    HeapRcPlus valV delta (h1.allocHeapCtor tag objs scalars).2 (h2.allocHeapCtor tag objs scalars).2 := by
  have hwfBump : ∀ (st : HeapState), HeapIdsWF st →
      HeapIdsWF (st.allocHeapCtor tag objs scalars).2 := by
    intro st hwf
    have hrel := allocHeapCtor_rcRel_congr (HeapRcRel.refl_of_wf (exactBuf := false) hwf) tag objs scalars
    exact hrel.2.wf1
  have hfalseSame : ∀ (st : HeapState) (id : Nat),
      lookupRc (st.allocHeapCtor tag objs scalars).2.refCounts false id =
        lookupRc st.refCounts false id := by
    intro st id
    unfold HeapState.allocHeapCtor
    dsimp only
    rw [lookupRc_cons_true_false]
    apply lookupRc_filter_of_pred
    intro ⟨b, _, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1]
  have htrueNe : ∀ (st : HeapState) (id : Nat), id ≠ st.nextId + 1 →
      lookupRc (st.allocHeapCtor tag objs scalars).2.refCounts true id =
        lookupRc st.refCounts true id := by
    intro st id hne
    unfold HeapState.allocHeapCtor
    dsimp only
    have hbeq : (st.nextId + 1 == id) = false := beq_eq_false_iff_ne.mpr (fun he => hne he.symm)
    simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and, hbeq, Bool.false_eq_true, ↓reduceIte]
    apply lookupRc_filter_of_pred
    intro ⟨b, i, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1, hx.2, hne]
  cases valV with
  | objPtr oid =>
    dsimp only [HeapRcPlus] at hp ⊢
    have hnid : h1.nextId + 1 = h2.nextId + 1 := by rw [hp.nextIdEq]
    have hoidLe : oid ≤ h2.nextId := by
      have hpos := hp.targetPos
      rw [getObjRefCount_eq_lookupRc] at hpos
      cases hl : lookupRc h2.refCounts true oid with
      | none => rw [hl] at hpos; simp at hpos
      | some rc => exact hp.wf2.objLeNext oid rc hl
    have hne1 : oid ≠ h1.nextId + 1 := by omega
    have hne2 : oid ≠ h2.nextId + 1 := by omega
    refine ⟨hnid, ⟨hp.buffersEq, hnid, hp.storageMapsEq, by
        unfold HeapState.allocHeapCtor
        dsimp only
        rw [hp.nextIdEq, hp.heapObjsEq],
      hwfBump h1 hp.wf1, hwfBump h2 hp.wf2, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [getObjRefCount_eq_lookupRc, htrueNe h2 oid hne2, ← getObjRefCount_eq_lookupRc]
      exact hp.targetPos
    · rw [getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc,
        htrueNe h1 oid hne1, htrueNe h2 oid hne2,
        ← getObjRefCount_eq_lookupRc, ← getObjRefCount_eq_lookupRc]
      exact hp.targetRc
    · intro id hne
      by_cases hi : id = h1.nextId + 1
      · subst hi
        unfold HeapState.allocHeapCtor
        dsimp only
        rw [← hp.nextIdEq]
        simp [lookupRc_cons]
      · have hi2 : id ≠ h2.nextId + 1 := by omega
        rw [htrueNe h1 id hi, htrueNe h2 id hi2, hp.otherObjRc id hne]
    · intro b hb
      rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
        hfalseSame, hfalseSame, ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
      exact hp.bufRcEq b hb
    · intro id hne
      rw [hfalseSame] at hne ⊢
      exact hp.bufKeySub id hne
  | sarrayId bid =>
    dsimp only [HeapRcPlus] at hp ⊢
    have hnid : h1.nextId + 1 = h2.nextId + 1 := by rw [hp.nextIdEq]
    refine ⟨hnid, ⟨hp.buffersEq, hnid, hp.storageMapsEq, by
        unfold HeapState.allocHeapCtor
        dsimp only
        rw [hp.nextIdEq, hp.heapObjsEq],
      hwfBump h1 hp.wf1, hwfBump h2 hp.wf2, ?_, ?_, ?_, ?_⟩⟩
    · intro id
      by_cases hi : id = h1.nextId + 1
      · subst hi
        unfold HeapState.allocHeapCtor
        dsimp only
        rw [← hp.nextIdEq]
        simp [lookupRc_cons]
      · have hi2 : id ≠ h2.nextId + 1 := by omega
        rw [htrueNe h1 id hi, htrueNe h2 id hi2, hp.objRcEq id]
    · rcases hp.targetExists with ⟨buf, hfb, hrc⟩
      refine ⟨buf, hfb, ?_⟩
      rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
        hfalseSame, hfalseSame, ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
      exact hrc
    · intro b hb hne
      rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
        hfalseSame, hfalseSame, ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
      exact hp.otherBufRc b hb hne
    · intro id hne hne'
      rw [hfalseSame] at hne' ⊢
      exact hp.otherBufKeySub id hne hne'
  | u64 _ | u256 _ | bool _ | unit | rawPtrId _ | storageMapId _ | tuple _ =>
    exact allocHeapCtor_rcRel_congr hp tag objs scalars

private theorem evalSafeWindowExpr_rcPlus {valV : Val} {delta : Nat} {h1 h2 h1' : HeapState}
    (hp : HeapRcPlus valV delta h1 h2) (env : VarEnv) (e : LNIRExpr) (v : Val)
    (hsafe : isSafeRcPairWindowExpr e = true)
    (heval : evalExpr env h1 e = .ok (v, h1')) :
    ∃ h2', evalExpr env h2 e = .ok (v, h2') ∧ HeapRcPlus valV delta h1' h2' := by
  have hsmEq : h1.storageMaps = h2.storageMaps := by
    cases valV with
    | objPtr _ => exact hp.storageMapsEq
    | sarrayId _ => exact hp.storageMapsEq
    | _ => exact hp.storageMapsEq
  have hliveEq : ∀ id, h1.liveHeapObj id = h2.liveHeapObj id := by
    intro id
    cases valV with
    | objPtr _ => exact hp.liveHeapObj_eq id
    | sarrayId _ => exact hp.liveHeapObj_eq id
    | _ => exact hp.liveHeapObj_eq id
  have hreadDataEq : ∀ bid, (h1.findBuffer bid).map (·.data) = (h2.findBuffer bid).map (·.data) := by
    intro bid
    cases valV with
    | objPtr _ => rw [hp.findBuffer_eq bid]
    | sarrayId _ =>
      rw [hp.findBuffer_eq bid]
      cases h2.findBuffer bid with
      | none => rfl
      | some buf =>
        dsimp only [Option.map]
        cases (buf.id == _) <;> rfl
    | _ => rw [hp.findBuffer_eq bid]
  cases e with
  | isExclusive _ | sarrayEnsureExclusive _ _ | sarrayDataPtr _ _
  | sarraySet _ _ _ _ | storageStore _ _ _ | call _ _ _ _ =>
    simp [isSafeRcPairWindowExpr] at hsafe
  | scalar se =>
    simp only [evalExpr] at heval ⊢
    cases hs : evalScalarExpr env se with
    | error _ => simp [hs] at heval
    | ok _ =>
      simp only [hs] at heval ⊢
      injection heval with hp'
      injection hp' with hvw hst
      subst hvw
      subst hst
      exact ⟨h2, rfl, hp⟩
  | constU256 _ =>
    simp only [evalExpr] at heval ⊢
    injection heval with hp'
    injection hp' with hvw hst
    subst hvw
    subst hst
    exact ⟨h2, rfl, hp⟩
  | mulDivDown a b d =>
    simp only [evalExpr] at heval ⊢
    cases ha : env a with
    | none => simp [ha] at heval
    | some va =>
      cases hb : env b with
      | none => simp [ha, hb] at heval
      | some vb =>
        cases hd : env d with
        | none => simp [ha, hb, hd] at heval
        | some vd =>
          simp only [ha, hb, hd] at heval ⊢
          cases hta : va.toU256? with
          | none => simp [hta] at heval
          | some xa =>
            cases htb : vb.toU256? with
            | none => simp [hta, htb] at heval
            | some xb =>
              cases htd : vd.toU256? with
              | none => simp [hta, htb, htd] at heval
              | some xd =>
                simp only [hta, htb, htd] at heval ⊢
                by_cases h0 : (xd == UInt256.zero) = true
                · simp [h0] at heval
                · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                  cases hmd : UInt256.mulDivDown xa xb xd with
                  | none => simp [hmd] at heval
                  | some q =>
                    simp only [hmd] at heval ⊢
                    injection heval with hp'
                    injection hp' with hvw hst
                    subst hvw
                    subst hst
                    exact ⟨h2, rfl, hp⟩
  | mulDivUp a b d =>
    simp only [evalExpr] at heval ⊢
    cases ha : env a with
    | none => simp [ha] at heval
    | some va =>
      cases hb : env b with
      | none => simp [ha, hb] at heval
      | some vb =>
        cases hd : env d with
        | none => simp [ha, hb, hd] at heval
        | some vd =>
          simp only [ha, hb, hd] at heval ⊢
          cases hta : va.toU256? with
          | none => simp [hta] at heval
          | some xa =>
            cases htb : vb.toU256? with
            | none => simp [hta, htb] at heval
            | some xb =>
              cases htd : vd.toU256? with
              | none => simp [hta, htb, htd] at heval
              | some xd =>
                simp only [hta, htb, htd] at heval ⊢
                by_cases h0 : (xd == UInt256.zero) = true
                · simp [h0] at heval
                · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                  cases hmd : UInt256.mulDivUp xa xb xd with
                  | none => simp [hmd] at heval
                  | some q =>
                    simp only [hmd] at heval ⊢
                    injection heval with hp'
                    injection hp' with hvw hst
                    subst hvw
                    subst hst
                    exact ⟨h2, rfl, hp⟩
  | storageLoad m s =>
    simp only [evalExpr] at heval ⊢
    cases hm : env m with
    | none => simp [hm] at heval
    | some vm =>
      cases hs : env s with
      | none => simp [hm, hs] at heval
      | some vs =>
        simp only [hm, hs] at heval ⊢
        cases vm with
        | storageMapId mid =>
          cases hts : vs.toU256? with
          | none => simp [hts] at heval
          | some slot =>
            simp only [hts] at heval ⊢
            unfold HeapState.storageLoad at heval ⊢
            rw [hsmEq] at heval
            injection heval with hp'
            injection hp' with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, hp⟩
        | _ => simp at heval
  | mkTuple fs =>
    simp only [evalExpr] at heval ⊢
    cases hf : evalVarList env fs with
    | error _ => simp [hf] at heval
    | ok _ =>
      simp only [hf] at heval ⊢
      injection heval with hp'
      injection hp' with hvw hst
      subst hvw
      subst hst
      exact ⟨h2, rfl, hp⟩
  | projTuple tv idx =>
    simp only [evalExpr] at heval ⊢
    cases ht : env tv with
    | none => simp [ht] at heval
    | some vt =>
      simp only [ht] at heval ⊢
      cases vt with
      | tuple xs =>
        cases hg : xs[idx]? with
        | none => simp [hg] at heval
        | some _ =>
          simp only [hg] at heval ⊢
          injection heval with hp'
          injection hp' with hvw hst
          subst hvw
          subst hst
          exact ⟨h2, rfl, hp⟩
      | _ => simp at heval
  | allocCtor tag os ss =>
    simp only [evalExpr] at heval ⊢
    cases ho : evalVarList env os with
    | error _ => simp [ho] at heval
    | ok ovs =>
      simp only [ho] at heval ⊢
      cases hs : evalVarList env ss with
      | error _ => simp [hs] at heval
      | ok svs =>
        simp only [hs] at heval ⊢
        by_cases hemp : (ovs.isEmpty && svs.isEmpty) = true
        · simp only [hemp, ↓reduceIte] at heval ⊢
          injection heval with hp'
          injection hp' with hvw hst
          subst hvw
          subst hst
          exact ⟨h2, rfl, hp⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hbad : (!ovs.all Val.wfField) = true
          · simp [hbad] at heval
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            obtain ⟨hid, hsim⟩ := allocHeapCtor_rcPlus hp tag ovs svs
            cases ha1 : h1.allocHeapCtor tag ovs svs with
            | mk oid1 st1' =>
              cases ha2 : h2.allocHeapCtor tag ovs svs with
              | mk oid2 st2' =>
                rw [ha1] at heval hid hsim
                rw [ha2] at hid hsim
                dsimp only at heval hid hsim ⊢
                injection heval with hp'
                injection hp' with hvw hst
                subst hvw
                subst hst
                exact ⟨st2', by rw [hid], hsim⟩
  | ctorGetObj cv idx =>
    simp only [evalExpr, evalCtorGet] at heval ⊢
    cases hc : env cv with
    | none => simp [hc] at heval
    | some vc =>
      simp only [hc] at heval ⊢
      cases vc with
      | objPtr oid =>
        have hloEq := hliveEq oid
        cases hlo : h1.liveHeapObj oid with
        | error _ => simp [hlo, Except.bind] at heval
        | ok o =>
          rw [hlo] at hloEq
          simp only [hlo, ← hloEq, Except.bind, ↓reduceIte] at heval ⊢
          cases hg : o.objFields[idx]? with
          | none => simp [hg] at heval
          | some _ =>
            simp only [hg] at heval ⊢
            injection heval with hp'
            injection hp' with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, hp⟩
      | tuple xs =>
        cases xs with
        | nil => simp at heval
        | cons _ vals =>
          cases hg : vals[idx]? with
          | none => simp [hg] at heval
          | some _ =>
            simp only [hg] at heval ⊢
            injection heval with hp'
            injection hp' with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, hp⟩
      | _ => simp at heval
  | ctorGetScalar cv idx _ =>
    simp only [evalExpr, evalCtorGet] at heval ⊢
    cases hc : env cv with
    | none => simp [hc] at heval
    | some vc =>
      simp only [hc] at heval ⊢
      cases vc with
      | objPtr oid =>
        have hloEq := hliveEq oid
        cases hlo : h1.liveHeapObj oid with
        | error _ => simp [hlo, Except.bind] at heval
        | ok o =>
          rw [hlo] at hloEq
          simp only [hlo, ← hloEq, Except.bind, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          cases hg : o.scalarFields[idx]? with
          | none => simp [hg] at heval
          | some _ =>
            simp only [hg] at heval ⊢
            injection heval with hp'
            injection hp' with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, hp⟩
      | tuple xs =>
        cases xs with
        | nil => simp at heval
        | cons _ vals =>
          cases hg : vals[idx]? with
          | none => simp [hg] at heval
          | some _ =>
            simp only [hg] at heval ⊢
            injection heval with hp'
            injection hp' with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, hp⟩
      | _ => simp at heval
  | boxScalar x _ =>
    simp only [evalExpr] at heval ⊢
    cases hx : env x with
    | none => simp [hx] at heval
    | some _ =>
      simp only [hx] at heval ⊢
      injection heval with hp'
      injection hp' with hvw hst
      subst hvw
      subst hst
      exact ⟨h2, rfl, hp⟩
  | unboxScalar x _ =>
    simp only [evalExpr] at heval ⊢
    cases hx : env x with
    | none => simp [hx] at heval
    | some _ =>
      simp only [hx] at heval ⊢
      injection heval with hp'
      injection hp' with hvw hst
      subst hvw
      subst hst
      exact ⟨h2, rfl, hp⟩
  | sarrayLen av =>
    simp only [evalExpr] at heval ⊢
    cases ha : env av with
    | none => simp [ha] at heval
    | some va =>
      simp only [ha] at heval ⊢
      cases va with
      | sarrayId bid =>
        have hdEq := hreadDataEq bid
        cases hfb1 : h1.findBuffer bid with
        | none => simp [hfb1] at heval
        | some b1 =>
          cases hfb2 : h2.findBuffer bid with
          | none => simp [hfb1, hfb2] at hdEq
          | some b2 =>
            rw [hfb1, hfb2] at hdEq
            dsimp only [Option.map] at hdEq
            injection hdEq with hdata
            simp only [hfb1] at heval
            simp only [hfb2, ← hdata]
            injection heval with hp'
            injection hp' with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, hp⟩
      | _ => simp at heval
  | sarrayGet av iv _ =>
    simp only [evalExpr] at heval ⊢
    cases ha : env av with
    | none => simp [ha] at heval
    | some va =>
      cases hi : env iv with
      | none => simp [ha, hi] at heval
      | some vi =>
        simp only [ha, hi] at heval ⊢
        cases va with
        | sarrayId bid =>
          cases vi with
          | u64 idx =>
            unfold HeapState.readElem at heval ⊢
            have hdEq := hreadDataEq bid
            cases hfb1 : h1.findBuffer bid with
            | none => simp [hfb1] at heval
            | some b1 =>
              cases hfb2 : h2.findBuffer bid with
              | none => simp [hfb1, hfb2] at hdEq
              | some b2 =>
                rw [hfb1, hfb2] at hdEq
                dsimp only [Option.map] at hdEq
                injection hdEq with hdata
                simp only [hfb1] at heval
                simp only [hfb2, ← hdata]
                by_cases hlt : idx.toNat < b1.data.size
                · simp only [hlt] at heval ⊢
                  injection heval with hp'
                  injection hp' with hvw hst
                  subst hvw
                  subst hst
                  exact ⟨h2, rfl, hp⟩
                · simp [hlt] at heval
          | _ => simp at heval
        | _ => simp at heval
  | rawLoad pv iv _ =>
    simp only [evalExpr] at heval ⊢
    cases hp_ : env pv with
    | none => simp [hp_] at heval
    | some vp =>
      cases hi : env iv with
      | none => simp [hp_, hi] at heval
      | some vi =>
        simp only [hp_, hi] at heval ⊢
        cases vp with
        | rawPtrId bid | sarrayId bid =>
          cases vi with
          | u64 idx =>
            unfold HeapState.readElem at heval ⊢
            have hdEq := hreadDataEq bid
            cases hfb1 : h1.findBuffer bid with
            | none => simp [hfb1] at heval
            | some b1 =>
              cases hfb2 : h2.findBuffer bid with
              | none => simp [hfb1, hfb2] at hdEq
              | some b2 =>
                rw [hfb1, hfb2] at hdEq
                dsimp only [Option.map] at hdEq
                injection hdEq with hdata
                simp only [hfb1] at heval
                simp only [hfb2, ← hdata]
                by_cases hlt : idx.toNat < b1.data.size
                · simp only [hlt] at heval ⊢
                  injection heval with hp'
                  injection hp' with hvw hst
                  subst hvw
                  subst hst
                  exact ⟨h2, rfl, hp⟩
                · simp [hlt] at heval
          | _ => simp at heval
        | _ => simp at heval

private theorem evalIncRef_rcPlus {valV : Val} {delta : Nat} {h1 h2 h1' : HeapState}
    (hp : HeapRcPlus valV delta h1 h2) (env : VarEnv) (w : VarId) (cnt : Nat)
    (heval : h1.evalIncRef env w cnt = .ok h1') :
    ∃ h2', h2.evalIncRef env w cnt = .ok h2' ∧ HeapRcPlus valV delta h1' h2' := by
  by_cases hc0 : cnt = 0
  · subst hc0
    unfold HeapState.evalIncRef at heval ⊢
    cases hw : env w with
    | none => simp [hw] at heval
    | some vw =>
      simp only [hw] at heval ⊢
      cases vw with
      | objPtr oid2 =>
        dsimp only at heval ⊢
        unfold HeapState.incRefObj at heval ⊢
        dsimp only at heval ⊢
        have hrc0Eq : (h1.getObjRefCount oid2 == 0) = (h2.getObjRefCount oid2 == 0) := by
          cases valV with
          | objPtr oid =>
            by_cases hsame : oid2 = oid
            · subst hsame
              have h1p := hp.targetPos
              have h1r := hp.targetRc
              have h1f : (h1.getObjRefCount oid2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
              have h2f : (h2.getObjRefCount oid2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
              rw [h1f, h2f]
            · rw [getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc, hp.otherObjRc oid2 hsame]
          | sarrayId _ =>
            rw [getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc, hp.objRcEq oid2]
          | _ => rw [hp.getObjRefCount_eq oid2]
        rw [← hrc0Eq]
        by_cases hz : (h1.getObjRefCount oid2 == 0) = true
        · simp [hz] at heval
        · simp only [hz, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at heval ⊢
          injection heval with hs
          subst hs
          exact ⟨h2, rfl, hp⟩
      | sarrayId bid2 =>
        unfold HeapState.incRefBuf at heval ⊢
        cases hfb1 : h1.findBuffer bid2 with
        | none => simp [hfb1] at heval
        | some b1 =>
          simp only [hfb1, beq_self_eq_true, ↓reduceIte] at heval
          injection heval with hs
          subst hs
          have hfb2Ex : ∃ b2, h2.findBuffer bid2 = some b2 := by
            cases valV with
            | objPtr _ => exact ⟨b1, by rw [← hp.findBuffer_eq bid2, hfb1]⟩
            | sarrayId _ =>
              rw [hp.findBuffer_eq bid2] at hfb1
              cases h2f : h2.findBuffer bid2 with
              | none => simp [h2f] at hfb1
              | some b2 => exact ⟨b2, rfl⟩
            | _ => exact ⟨b1, by rw [← hp.findBuffer_eq bid2, hfb1]⟩
          rcases hfb2Ex with ⟨b2, hfb2⟩
          simp [hfb2]
          exact hp
      | _ =>
        injection heval with hs
        subst hs
        exact ⟨h2, rfl, hp⟩
  · have hcpos : cnt > 0 := by omega
    cases valV with
    | u64 _ | u256 _ | bool _ | unit | rawPtrId _ | storageMapId _ | tuple _ =>
      exact evalIncRef_rcRel_congr hp env w cnt heval
    | objPtr oid =>
      dsimp only [HeapRcPlus] at hp ⊢
      unfold HeapState.evalIncRef at heval ⊢
      cases hw : env w with
      | none => simp [hw] at heval
      | some vw =>
        simp only [hw] at heval ⊢
        cases vw with
        | objPtr oid2 =>
          obtain ⟨hb1, hn1, hsm1, hho1, hpos1, hrc1, hoth1, hbufF1⟩ := incRefObj_lookup_eq oid2 cnt heval
          have hwf1' := incRefObj_wf hp.wf1 oid2 cnt heval
          have hpos2 : h2.getObjRefCount oid2 > 0 := by
            by_cases hsame : oid2 = oid
            · subst hsame; exact hp.targetPos
            · rw [getObjRefCount_eq_lookupRc, ← hp.otherObjRc oid2 hsame, ← getObjRefCount_eq_lookupRc]
              exact hpos1
          have h2ne0 : (h2.getObjRefCount oid2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hcne0 : (cnt == 0) = false := beq_eq_false_iff_ne.mpr hc0
          have hinc2 : h2.incRefObj oid2 cnt = .ok { h2 with
              refCounts := (true, oid2, h2.getObjRefCount oid2 + cnt) ::
                h2.refCounts.filter (fun x => !x.1 || x.2.1 != oid2) } := by
            unfold HeapState.incRefObj
            simp [h2ne0, hcne0]
          obtain ⟨hb2, hn2, hsm2, hho2, _, hrc2, hoth2, hbufF2⟩ := incRefObj_lookup_eq oid2 cnt hinc2
          have hwf2' := incRefObj_wf hp.wf2 oid2 cnt hinc2
          refine ⟨_, hinc2, ⟨by rw [hb1, hb2, hp.buffersEq], by rw [hn1, hn2, hp.nextIdEq],
            by rw [hsm1, hsm2, hp.storageMapsEq], by rw [hho1, hho2, hp.heapObjsEq],
            hwf1', hwf2', ?_, ?_, ?_, ?_, ?_⟩⟩
          · by_cases hsame : oid2 = oid
            · subst hsame; omega
            · rw [getObjRefCount_eq_lookupRc, hoth2 oid (fun h => hsame h.symm), ← getObjRefCount_eq_lookupRc]
              exact hp.targetPos
          · by_cases hsame : oid2 = oid
            · subst hsame
              have := hp.targetRc
              omega
            · rw [getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc,
                hoth1 oid (fun h => hsame h.symm), hoth2 oid (fun h => hsame h.symm),
                ← getObjRefCount_eq_lookupRc, ← getObjRefCount_eq_lookupRc]
              exact hp.targetRc
          · intro id hne
            by_cases hsame : id = oid2
            · subst hsame
              have hrcEq : h1.getObjRefCount id = h2.getObjRefCount id := by
                rw [getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc, hp.otherObjRc id hne]
              have h1l : lookupRc h1'.refCounts true id = some (h1.getObjRefCount id + cnt) := by
                unfold HeapState.incRefObj at heval
                have h1ne0 : (h1.getObjRefCount id == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
                simp only [h1ne0, hcne0, Bool.false_eq_true, ↓reduceIte] at heval
                injection heval with hs
                subst hs
                simp [lookupRc_cons]
              rw [h1l, hrcEq]
              simp [lookupRc_cons]
            · rw [hoth1 id hsame, hoth2 id hsame, hp.otherObjRc id hne]
          · intro b hb
            rw [hb1] at hb
            rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
              hbufF1, hbufF2, ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
            exact hp.bufRcEq b hb
          · intro id hne
            rw [hbufF1] at hne
            rw [hbufF2]
            exact hp.bufKeySub id hne
        | sarrayId bid2 =>
          obtain ⟨buf, hfb1, hb1, hn1, hsm1, hho1, hrc1, htrue1, hfalse1⟩ :=
            incRefBuf_props bid2 cnt hcpos heval
          have hwf1' := incRefBuf_wf hp.wf1 bid2 cnt heval
          have hfb2 : h2.findBuffer bid2 = some buf := by rw [← hp.findBuffer_eq bid2, hfb1]
          have hbufRcEq : h1.getBufRefCount buf = h2.getBufRefCount buf :=
            hp.bufRcEq buf (find?_some_mem hfb1)
          have hcne0 : (cnt == 0) = false := beq_eq_false_iff_ne.mpr hc0
          have hinc2Ex : ∃ h2', h2.incRefBuf bid2 cnt = .ok h2' := by
            unfold HeapState.incRefBuf
            simp only [hfb2, hcne0, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, rfl⟩
          rcases hinc2Ex with ⟨h2', hinc2⟩
          obtain ⟨buf2, hfb2', hb2, hn2, hsm2, hho2, hrc2, htrue2, hfalse2⟩ :=
            incRefBuf_props bid2 cnt hcpos hinc2
          rw [hfb2] at hfb2'
          injection hfb2' with hbeq
          subst hbeq
          have hwf2' := incRefBuf_wf hp.wf2 bid2 cnt hinc2
          refine ⟨h2', hinc2, ⟨by rw [hb1, hb2, hp.buffersEq], by rw [hn1, hn2, hp.nextIdEq],
            by rw [hsm1, hsm2, hp.storageMapsEq], by rw [hho1, hho2, hp.heapObjsEq],
            hwf1', hwf2', ?_, ?_, ?_, ?_, ?_⟩⟩
          · rw [getObjRefCount_eq_lookupRc, htrue2, ← getObjRefCount_eq_lookupRc]
            exact hp.targetPos
          · rw [getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc,
              htrue1, htrue2, ← getObjRefCount_eq_lookupRc, ← getObjRefCount_eq_lookupRc]
            exact hp.targetRc
          · intro id hne
            rw [htrue1, htrue2, hp.otherObjRc id hne]
          · intro b hb
            rw [hb1] at hb
            rcases mem_setBufferExclusive_imp hb with ⟨hid, hex⟩ | ⟨hne, hm1⟩
            · have hbEq : b = { buf with exclusive := false } := by
                have hfb1' : h1'.buffers.find? (fun x => x.id == b.id) = some { buf with exclusive := false } := by
                  rw [hb1, hid, findBuffer_setBufferExclusive]
                  have hfb1u : h1.buffers.find? (fun x => x.id == bid2) = some buf := hfb1
                  rw [hfb1u]
                  have hbid : buf.id = bid2 := findBuffer_some_id hfb1
                  simp [hbid]
                exact mem_buffers_eq_of_findBuffer hwf1'.noDupBuf (hb1 ▸ hb) hfb1'
              rw [hbEq, hrc1, hrc2, hbufRcEq]
            · rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
                hfalse1 b.id hne, hfalse2 b.id hne,
                ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
              exact hp.bufRcEq b hm1
          · intro id hne
            by_cases heq : id = bid2
            · subst heq
              unfold HeapState.incRefBuf at heval hinc2
              simp only [hfb1, hcne0, Bool.false_eq_true, ↓reduceIte] at heval
              simp only [hfb2, hcne0, Bool.false_eq_true, ↓reduceIte] at hinc2
              by_cases hle2 : h1.getBufRefCount buf + cnt ≤ 2
              · simp only [hle2, ↓reduceIte] at heval
                injection heval with hs1
                subst hs1
                have hnone : lookupRc (h1.refCounts.filter (fun x => x.1 || x.2.1 != id)) false id = none := by
                  apply lookupRc_filter_none_of_disjoint
                  intro ⟨b, i, _⟩ hx
                  simp only [Bool.and_eq_true, beq_iff_eq] at hx
                  simp [hx.1, hx.2]
                exact absurd hnone hne
              · have hle2' : ¬h2.getBufRefCount buf + cnt ≤ 2 := by omega
                simp only [hle2', ↓reduceIte] at hinc2
                injection hinc2 with hs2
                subst hs2
                simp [lookupRc_cons]
            · rw [hfalse1 id heq] at hne
              rw [hfalse2 id heq]
              exact hp.bufKeySub id hne
        | u64 _ | u256 _ | bool _ | unit | rawPtrId _ | storageMapId _ | tuple _ =>
          injection heval with hs
          subst hs
          exact ⟨h2, rfl, hp⟩
    | sarrayId bid =>
      dsimp only [HeapRcPlus] at hp ⊢
      unfold HeapState.evalIncRef at heval ⊢
      cases hw : env w with
      | none => simp [hw] at heval
      | some vw =>
        simp only [hw] at heval ⊢
        cases vw with
        | objPtr oid2 =>
          obtain ⟨hb1, hn1, hsm1, hho1, hpos1, hrc1, hoth1, hbufF1⟩ := incRefObj_lookup_eq oid2 cnt heval
          have hwf1' := incRefObj_wf hp.wf1 oid2 cnt heval
          have hrcEq : h1.getObjRefCount oid2 = h2.getObjRefCount oid2 := by
            rw [getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc, hp.objRcEq oid2]
          have h2ne0 : (h2.getObjRefCount oid2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hcne0 : (cnt == 0) = false := beq_eq_false_iff_ne.mpr hc0
          have hinc2 : h2.incRefObj oid2 cnt = .ok { h2 with
              refCounts := (true, oid2, h2.getObjRefCount oid2 + cnt) ::
                h2.refCounts.filter (fun x => !x.1 || x.2.1 != oid2) } := by
            unfold HeapState.incRefObj
            simp [h2ne0, hcne0]
          obtain ⟨hb2, hn2, hsm2, hho2, _, hrc2, hoth2, hbufF2⟩ := incRefObj_lookup_eq oid2 cnt hinc2
          have hwf2' := incRefObj_wf hp.wf2 oid2 cnt hinc2
          refine ⟨_, hinc2, ⟨by rw [hb1, hb2, hp.buffersEq], by rw [hn1, hn2, hp.nextIdEq],
            by rw [hsm1, hsm2, hp.storageMapsEq], by rw [hho1, hho2, hp.heapObjsEq],
            hwf1', hwf2', ?_, ?_, ?_, ?_⟩⟩
          · intro id
            by_cases hsame : id = oid2
            · subst hsame
              have h1l : lookupRc h1'.refCounts true id = some (h1.getObjRefCount id + cnt) := by
                unfold HeapState.incRefObj at heval
                have h1ne0 : (h1.getObjRefCount id == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
                simp only [h1ne0, hcne0, Bool.false_eq_true, ↓reduceIte] at heval
                injection heval with hs
                subst hs
                simp [lookupRc_cons]
              rw [h1l, hrcEq]
              simp [lookupRc_cons]
            · rw [hoth1 id hsame, hoth2 id hsame, hp.objRcEq id]
          · rcases hp.targetExists with ⟨buf, hfb, hrc⟩
            refine ⟨buf, by unfold HeapState.findBuffer; rw [hb2]; exact hfb, ?_⟩
            rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
              hbufF1, hbufF2, ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
            exact hrc
          · intro b hb hne
            rw [hb2] at hb
            rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
              hbufF1, hbufF2, ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
            exact hp.otherBufRc b hb hne
          · intro id hne hne'
            rw [hbufF1] at hne'
            rw [hbufF2]
            exact hp.otherBufKeySub id hne hne'
        | sarrayId bid2 =>
          obtain ⟨buf1, hfb1, hb1, hn1, hsm1, hho1, hrc1, htrue1, hfalse1⟩ :=
            incRefBuf_props bid2 cnt hcpos heval
          have hwf1' := incRefBuf_wf hp.wf1 bid2 cnt heval
          have hfb1Map := hp.findBuffer_eq bid2
          rw [hfb1] at hfb1Map
          cases hfb2 : h2.findBuffer bid2 with
          | none => simp [hfb2] at hfb1Map
          | some buf2 =>
            rw [hfb2] at hfb1Map
            dsimp only [Option.map] at hfb1Map
            injection hfb1Map with hbuf1Eq
            have hcne0 : (cnt == 0) = false := beq_eq_false_iff_ne.mpr hc0
            have hinc2Ex : ∃ h2', h2.incRefBuf bid2 cnt = .ok h2' := by
              unfold HeapState.incRefBuf
              simp only [hfb2, hcne0, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, rfl⟩
            rcases hinc2Ex with ⟨h2', hinc2⟩
            obtain ⟨buf2', hfb2', hb2, hn2, hsm2, hho2, hrc2, htrue2, hfalse2⟩ :=
              incRefBuf_props bid2 cnt hcpos hinc2
            rw [hfb2] at hfb2'
            injection hfb2' with hbeq
            subst hbeq
            have hwf2' := incRefBuf_wf hp.wf2 bid2 cnt hinc2
            have hbuf2Id : buf2.id = bid2 := findBuffer_some_id hfb2
            by_cases hsame : bid2 = bid
            · subst hsame
              have hbeqT : (buf2.id == bid2) = true := beq_iff_eq.mpr hbuf2Id
              simp only [hbeqT, ↓reduceIte] at hbuf1Eq
              subst hbuf1Eq
              rcases hp.targetExists with ⟨bufT, hfbT, hrcT⟩
              rw [hfb2] at hfbT
              injection hfbT with hbtEq
              subst hbtEq
              have hfbH2' : h2'.findBuffer bid2 = some { buf2 with exclusive := false } := by
                unfold HeapState.findBuffer
                rw [hb2, findBuffer_setBufferExclusive]
                have hfb2u : h2.buffers.find? (fun b => b.id == bid2) = some buf2 := hfb2
                rw [hfb2u]
                simp [hbuf2Id]
              refine ⟨h2', hinc2, ⟨by rw [hb1, hb2, hp.buffersEq, setBufferExclusive_idem],
                by rw [hn1, hn2, hp.nextIdEq], by rw [hsm1, hsm2, hp.storageMapsEq],
                by rw [hho1, hho2, hp.heapObjsEq], hwf1', hwf2', ?_, ?_, ?_, ?_⟩⟩
              · intro id
                rw [htrue1, htrue2, hp.objRcEq]
              · refine ⟨{ buf2 with exclusive := false }, hfbH2', ?_⟩
                dsimp only
                rw [hrc1, hrcT, hrc2]
                omega
              · intro b hb hne
                rw [hb2] at hb
                rcases mem_setBufferExclusive_imp hb with ⟨hid, _⟩ | ⟨_, hm2⟩
                · exact absurd hid hne
                · rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
                    hfalse1 b.id hne, hfalse2 b.id hne,
                    ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
                  exact hp.otherBufRc b hm2 hne
              · intro id hne hne'
                rw [hfalse1 id hne] at hne'
                rw [hfalse2 id hne]
                exact hp.otherBufKeySub id hne hne'
            · have hbeqF : (buf2.id == bid) = false := beq_eq_false_iff_ne.mpr (by omega)
              simp only [hbeqF, Bool.false_eq_true, ↓reduceIte] at hbuf1Eq
              subst hbuf1Eq
              have hbufRcEq : h1.getBufRefCount buf1 = h2.getBufRefCount buf1 :=
                hp.otherBufRc buf1 (find?_some_mem hfb2) (by omega)
              rcases hp.targetExists with ⟨bufT, hfbT, hrcT⟩
              have hbufTId : bufT.id = bid := findBuffer_some_id hfbT
              have hfbH2' : h2'.findBuffer bid = some bufT := by
                unfold HeapState.findBuffer
                rw [hb2, findBuffer_setBufferExclusive]
                have hfbTu : h2.buffers.find? (fun b => b.id == bid) = some bufT := hfbT
                rw [hfbTu]
                have hneT : (bufT.id == bid2) = false := beq_eq_false_iff_ne.mpr (by omega)
                simp only [Option.map_some, hneT, Bool.false_eq_true, ↓reduceIte]
              refine ⟨h2', hinc2, ⟨by rw [hb1, hb2, hp.buffersEq, setBufferExclusive_comm _ _ _ (fun h => hsame h.symm)],
                by rw [hn1, hn2, hp.nextIdEq], by rw [hsm1, hsm2, hp.storageMapsEq],
                by rw [hho1, hho2, hp.heapObjsEq], hwf1', hwf2', ?_, ?_, ?_, ?_⟩⟩
              · intro id
                rw [htrue1, htrue2, hp.objRcEq]
              · refine ⟨bufT, hfbH2', ?_⟩
                rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
                  hfalse1 bufT.id (by omega), hfalse2 bufT.id (by omega),
                  ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
                exact hrcT
              · intro b hb hne
                rw [hb2] at hb
                rcases mem_setBufferExclusive_imp hb with ⟨hid, hex⟩ | ⟨hne2, hm2⟩
                · have hbEq : b = { buf1 with exclusive := false } := by
                    have hfb2u : h2'.buffers.find? (fun x => x.id == b.id) = some { buf1 with exclusive := false } := by
                      rw [hb2, hid, findBuffer_setBufferExclusive]
                      have hfb2'u : h2.buffers.find? (fun x => x.id == bid2) = some buf1 := hfb2
                      rw [hfb2'u]
                      simp [hbuf2Id]
                    exact mem_buffers_eq_of_findBuffer hwf2'.noDupBuf (hb2 ▸ hb) hfb2u
                  rw [hbEq, hrc1, hrc2, hbufRcEq]
                · rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc,
                    hfalse1 b.id hne2, hfalse2 b.id hne2,
                    ← getBufRefCount_eq_lookupRc, ← getBufRefCount_eq_lookupRc]
                  exact hp.otherBufRc b hm2 hne
              · intro id hne hne'
                by_cases heq2 : id = bid2
                · subst heq2
                  unfold HeapState.incRefBuf at heval hinc2
                  simp only [hfb1, hcne0, Bool.false_eq_true, ↓reduceIte] at heval
                  simp only [hfb2, hcne0, Bool.false_eq_true, ↓reduceIte] at hinc2
                  by_cases hle2 : h1.getBufRefCount buf1 + cnt ≤ 2
                  · simp only [hle2, ↓reduceIte] at heval
                    injection heval with hs1
                    subst hs1
                    have hnone : lookupRc (h1.refCounts.filter (fun x => x.1 || x.2.1 != id)) false id = none := by
                      apply lookupRc_filter_none_of_disjoint
                      intro ⟨b, i, _⟩ hx
                      simp only [Bool.and_eq_true, beq_iff_eq] at hx
                      simp [hx.1, hx.2]
                    exact absurd hnone hne'
                  · have hle2' : ¬h2.getBufRefCount buf1 + cnt ≤ 2 := by omega
                    simp only [hle2', ↓reduceIte] at hinc2
                    injection hinc2 with hs2
                    subst hs2
                    simp [lookupRc_cons]
                · rw [hfalse1 id heq2] at hne'
                  rw [hfalse2 id heq2]
                  exact hp.otherBufKeySub id hne hne'
        | u64 _ | u256 _ | bool _ | unit | rawPtrId _ | storageMapId _ | tuple _ =>
          injection heval with hs
          subst hs
          exact ⟨h2, rfl, hp⟩

/-! ## Exit Lemma: `decRef v c2` Restores `HeapRcSim` from `HeapRcPlus valV c2` -/

private theorem pairCancel_exit {valV : Val} {c2 : Nat} {h1 h2 h1' : HeapState}
    {env : VarEnv} {v : VarId}
    (hp : HeapRcPlus valV c2 h1 h2) (hv : env v = some valV) (hc2 : c2 > 0)
    (hdec : h1.evalDecRef env v c2 = .ok h1') :
    HeapRcSim h1' h2 := by
  unfold HeapState.evalDecRef at hdec
  rw [hv] at hdec
  have hc2ne0 : (c2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  cases valV with
  | objPtr oid =>
    dsimp only [HeapRcPlus] at hp
    unfold HeapState.decRefObj HeapState.decRefObjFuel at hdec
    have hpos2 := hp.targetPos
    have hrc1 := hp.targetRc
    have hnotbad : (h1.getObjRefCount oid == 0 || decide (c2 > h1.getObjRefCount oid)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      omega
    have hlt : c2 < h1.getObjRefCount oid := by omega
    simp only [hnotbad, hc2ne0, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceIte] at hdec
    injection hdec with hs
    subst hs
    have hrcSub : h1.getObjRefCount oid - c2 = h2.getObjRefCount oid := by omega
    have hsubNe0 : (h2.getObjRefCount oid == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hoidLe : oid ≤ h1.nextId := by
      rw [hp.nextIdEq]
      rw [getObjRefCount_eq_lookupRc] at hpos2
      cases hl : lookupRc h2.refCounts true oid with
      | none => rw [hl] at hpos2; simp at hpos2
      | some rc => exact hp.wf2.objLeNext oid rc hl
    have hwf1' := setObjRc_wf hp.wf1 oid (h1.getObjRefCount oid - c2) (Or.inr hoidLe)
    have hfalseKeep : ∀ id, lookupRc (h1.setObjRc oid (h1.getObjRefCount oid - c2)).refCounts false id =
        lookupRc h1.refCounts false id := by
      intro id
      unfold HeapState.setObjRc
      rw [hrcSub]
      simp only [hsubNe0, Bool.false_eq_true, ↓reduceIte, lookupRc_cons_true_false]
      apply lookupRc_filter_of_pred
      intro ⟨b, _, _⟩ hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp [hx.1]
    refine ⟨?_, ?_, ?_, ?_, hwf1', hp.wf2, ?_, ?_, ?_, fun hc => by cases hc⟩
    · unfold HeapState.setObjRc; rw [hrcSub]; simp [hsubNe0, hp.buffersEq]
    · unfold HeapState.setObjRc; rw [hrcSub]; simp [hsubNe0, hp.nextIdEq]
    · unfold HeapState.setObjRc; rw [hrcSub]; simp [hsubNe0, hp.storageMapsEq]
    · unfold HeapState.setObjRc; rw [hrcSub]; simp [hsubNe0, hp.heapObjsEq]
    · intro id
      unfold HeapState.setObjRc
      rw [hrcSub]
      simp only [hsubNe0, Bool.false_eq_true, ↓reduceIte, lookupRc_cons, beq_self_eq_true, Bool.true_and]
      by_cases heq : (oid == id) = true
      · have hid : oid = id := beq_iff_eq.mp heq
        subst hid
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [getObjRefCount_eq_lookupRc] at hpos2 ⊢
        cases hl : lookupRc h2.refCounts true oid with
        | none => rw [hl] at hpos2; simp at hpos2
        | some rc => rfl
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hne : id ≠ oid := fun h => by subst h; simp at heq
        have hfilt : lookupRc (h1.refCounts.filter (fun x => !x.1 || x.2.1 != oid)) true id =
            lookupRc h1.refCounts true id := by
          apply lookupRc_filter_of_pred
          intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2, hne]
        rw [hfilt, hp.otherObjRc id hne]
    · intro b hb
      have hb1 : b ∈ h1.buffers := by
        unfold HeapState.setObjRc at hb
        rw [hrcSub] at hb
        simp only [hsubNe0, Bool.false_eq_true, ↓reduceIte] at hb
        exact hb
      rw [getBufRefCount_eq_lookupRc, hfalseKeep, ← getBufRefCount_eq_lookupRc]
      exact hp.bufRcEq b hb1
    · intro id hne
      rw [hfalseKeep] at hne
      exact hp.bufKeySub id hne
  | sarrayId bid =>
    dsimp only [HeapRcPlus] at hp
    rcases hp.targetExists with ⟨buf, hfb2, hrc1⟩
    have hbufId : buf.id = bid := findBuffer_some_id hfb2
    have hfb1 : h1.findBuffer bid = some { buf with exclusive := false } := by
      rw [hp.findBuffer_eq bid, hfb2]
      simp [hbufId]
    have hwf1' := decRefBuf_wf hp.wf1 bid c2 hdec
    unfold HeapState.decRefBuf at hdec
    simp only [hfb1, hc2ne0, Bool.false_eq_true, ↓reduceIte] at hdec
    have hpos2 : h2.getBufRefCount buf ≥ 1 := getBufRefCount_pos h2 buf
    have hnotgt : ¬c2 > h1.getBufRefCount { buf with exclusive := false } := by omega
    have hsub : h1.getBufRefCount { buf with exclusive := false } - c2 = h2.getBufRefCount buf := by omega
    have hne0 : (h2.getBufRefCount buf == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hnotgt, ↓reduceIte, hsub, hne0, Bool.false_eq_true, ↓reduceIte] at hdec
    have htrueF : ∀ id, lookupRc (h1.refCounts.filter (fun x => x.1 || x.2.1 != bid)) true id =
        lookupRc h1.refCounts true id := by
      intro id
      apply lookupRc_filter_of_pred
      intro ⟨b, _, _⟩ hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp [hx.1]
    have hfalseFNe : ∀ id, id ≠ bid →
        lookupRc (h1.refCounts.filter (fun x => x.1 || x.2.1 != bid)) false id =
          lookupRc h1.refCounts false id := by
      intro id hne
      apply lookupRc_filter_of_pred
      intro ⟨b, i, _⟩ hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp [hx.1, hx.2, hne]
    have hfalseFEq : lookupRc (h1.refCounts.filter (fun x => x.1 || x.2.1 != bid)) false bid = none := by
      apply lookupRc_filter_none_of_disjoint
      intro ⟨b, i, _⟩ hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp [hx.1, hx.2]
    by_cases h1eq : (h2.getBufRefCount buf == 1) = true
    · simp only [h1eq, ↓reduceIte] at hdec
      injection hdec with hs
      subst hs
      have hrcEq1 : h2.getBufRefCount buf = 1 := beq_iff_eq.mp h1eq
      have hexTrue : buf.exclusive = true := by
        cases hx : buf.exclusive with
        | true => rfl
        | false =>
          have hge2 := getBufRefCount_shared_ge_two h2 buf hx
          omega
      have hbufsEq : HeapState.setBufferExclusive h1.buffers bid true = h2.buffers := by
        rw [hp.buffersEq, setBufferExclusive_idem, ← hexTrue]
        exact setBufferExclusive_restore hp.wf2.noDupBuf hfb2
      refine ⟨hbufsEq, hp.nextIdEq, hp.storageMapsEq, hp.heapObjsEq, hwf1', hp.wf2, ?_, ?_, ?_,
        fun hc => by cases hc⟩
      · intro id
        rw [htrueF, hp.objRcEq]
      · intro b hb
        rw [hbufsEq] at hb
        by_cases hbid : b.id = bid
        · have hbEq : b = buf := by
            have hfb2' : h2.buffers.find? (fun x => x.id == b.id) = some buf := by
              rw [hbid]; exact hfb2
            exact mem_buffers_eq_of_findBuffer hp.wf2.noDupBuf hb hfb2'
          rw [hbEq, getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc, hexTrue]
          rfl
        · rw [getBufRefCount_eq_lookupRc, hfalseFNe b.id hbid, ← getBufRefCount_eq_lookupRc]
          exact hp.otherBufRc b hb hbid
      · intro id hne
        by_cases heq : id = bid
        · subst heq
          exact absurd hfalseFEq hne
        · rw [hfalseFNe id heq] at hne
          exact hp.otherBufKeySub id heq hne
    · simp only [h1eq, Bool.false_eq_true, ↓reduceIte] at hdec
      have hrcNe1 : h2.getBufRefCount buf ≠ 1 := fun h => h1eq (beq_iff_eq.mpr h)
      have hexFalse : buf.exclusive = false := by
        cases hx : buf.exclusive with
        | false => rfl
        | true =>
          have : h2.getBufRefCount buf = 1 := by simp [HeapState.getBufRefCount, hx]
          omega
      have hbufsEq : HeapState.setBufferExclusive h1.buffers bid false = h2.buffers := by
        rw [hp.buffersEq, setBufferExclusive_idem, ← hexFalse]
        exact setBufferExclusive_restore hp.wf2.noDupBuf hfb2
      by_cases h2eq : (h2.getBufRefCount buf == 2) = true
      · simp only [h2eq, ↓reduceIte] at hdec
        injection hdec with hs
        subst hs
        have hrcEq2 : h2.getBufRefCount buf = 2 := beq_iff_eq.mp h2eq
        refine ⟨hbufsEq, hp.nextIdEq, hp.storageMapsEq, hp.heapObjsEq, hwf1', hp.wf2, ?_, ?_, ?_,
          fun hc => by cases hc⟩
        · intro id
          rw [htrueF, hp.objRcEq]
        · intro b hb
          rw [hbufsEq] at hb
          by_cases hbid : b.id = bid
          · have hbEq : b = buf := by
              have hfb2' : h2.buffers.find? (fun x => x.id == b.id) = some buf := by
                rw [hbid]; exact hfb2
              exact mem_buffers_eq_of_findBuffer hp.wf2.noDupBuf hb hfb2'
            rw [hbEq, getBufRefCount_eq_lookupRc, hexFalse]
            simp only [Bool.false_eq_true, ↓reduceIte, hbufId, hfalseFEq]
            omega
          · rw [getBufRefCount_eq_lookupRc, hfalseFNe b.id hbid, ← getBufRefCount_eq_lookupRc]
            exact hp.otherBufRc b hb hbid
        · intro id hne
          by_cases heq : id = bid
          · subst heq
            exact absurd hfalseFEq hne
          · rw [hfalseFNe id heq] at hne
            exact hp.otherBufKeySub id heq hne
      · simp only [h2eq, Bool.false_eq_true, ↓reduceIte] at hdec
        injection hdec with hs
        subst hs
        have hrcGe3 : h2.getBufRefCount buf ≥ 3 := by
          have hne2 : h2.getBufRefCount buf ≠ 2 := fun h => h2eq (beq_iff_eq.mpr h)
          omega
        have hlu2 : lookupRc h2.refCounts false bid = some (h2.getBufRefCount buf) := by
          rw [← hbufId]
          exact hp.wf2.lookupRc_of_getBufRefCount_ge_three (find?_some_mem hfb2) hexFalse hrcGe3
        refine ⟨hbufsEq, hp.nextIdEq, hp.storageMapsEq, hp.heapObjsEq, hwf1', hp.wf2, ?_, ?_, ?_,
          fun hc => by cases hc⟩
        · intro id
          rw [lookupRc_cons_false_true, htrueF, hp.objRcEq]
        · intro b hb
          rw [hbufsEq] at hb
          by_cases hbid : b.id = bid
          · have hbEq : b = buf := by
              have hfb2' : h2.buffers.find? (fun x => x.id == b.id) = some buf := by
                rw [hbid]; exact hfb2
              exact mem_buffers_eq_of_findBuffer hp.wf2.noDupBuf hb hfb2'
            rw [hbEq, getBufRefCount_eq_lookupRc, hexFalse]
            simp only [Bool.false_eq_true, ↓reduceIte, lookupRc_cons, beq_self_eq_true, Bool.true_and,
              hbufId, ↓reduceIte]
            exact Nat.max_eq_right (by omega)
          · have hbeq : (bid == b.id) = false := beq_eq_false_iff_ne.mpr (fun he => hbid he.symm)
            rw [getBufRefCount_eq_lookupRc]
            simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and, hbeq, Bool.false_eq_true, ↓reduceIte]
            rw [hfalseFNe b.id hbid, ← getBufRefCount_eq_lookupRc]
            exact hp.otherBufRc b hb hbid
        · intro id hne
          by_cases heq : id = bid
          · subst heq
            rw [hlu2]
            simp
          · have hbeq : (bid == id) = false := beq_eq_false_iff_ne.mpr (fun he => heq he.symm)
            simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and, hbeq, Bool.false_eq_true, ↓reduceIte] at hne
            rw [hfalseFNe id heq] at hne
            exact hp.otherBufKeySub id heq hne
  | u64 _ | u256 _ | bool _ | unit | rawPtrId _ | storageMapId _ | tuple _ =>
    injection hdec with hs
    subst hs
    exact hp

/-! ## Inductive Window Simulation & Rule 3 Soundness (`pairCancel_sound_rc`) -/

private theorem cancelDecInWindow_sim (v : VarId) (c1 : Nat) (body : LNIRCode) :
    ∀ body' c2,
      cancelDecInWindow v c1 body = some (body', c2) →
      c2 > 0 ∧ c2 ≤ c1 ∧
      ∀ fuel env valV h1 h2 res h1',
        env v = some valV →
        HeapRcPlus valV c2 h1 h2 →
        evalCode fuel env h1 body = .ok (res, h1') →
        ∃ h2', evalCode fuel env h2 body' = .ok (res, h2') ∧ HeapRcSim h1' h2' := by
  induction body with
  | decRef w c2 k _ =>
    intro body' c2Out hcan
    unfold cancelDecInWindow at hcan
    by_cases hcond : (w == v && decide (c2 > 0) && decide (c2 ≤ c1)) = true
    · simp only [hcond, ↓reduceIte] at hcan
      injection hcan with hp
      injection hp with hbk hc2eq
      subst hbk
      subst hc2eq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hwv, hc2pos⟩, hc2le⟩
      subst hwv
      refine ⟨hc2pos, hc2le, ?_⟩
      intro fuel env valV h1 h2 res h1' hv hp hev
      simp only [evalCode] at hev
      cases hdec : h1.evalDecRef env w c2 with
      | error _ => simp [hdec] at hev
      | ok stMid =>
        simp only [hdec] at hev
        have hsimMid := pairCancel_exit hp hv hc2pos hdec
        exact evalCode_rcSim_congr fuel env stMid h2 k res h1' hsimMid hev
    · simp [hcond] at hcan
  | letBind dst ty rhs k ih =>
    intro body' c2Out hcan
    unfold cancelDecInWindow at hcan
    by_cases hbad : (dst == v || !isSafeRcPairWindowExpr rhs) = true
    · simp [hbad] at hcan
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hcan
      cases hk : cancelDecInWindow v c1 k with
      | none => simp [hk] at hcan
      | some pair =>
        rcases pair with ⟨k', c2⟩
        simp only [hk] at hcan
        injection hcan with hp
        injection hp with hbk hc2eq
        subst hbk
        subst hc2eq
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or] at hbad
        have hne : dst ≠ v := hbad.1
        have hsafe : isSafeRcPairWindowExpr rhs = true := by
          cases h : isSafeRcPairWindowExpr rhs
          · exact absurd h hbad.2
          · rfl
        obtain ⟨hc2pos, hc2le, hsimK⟩ := ih k' c2 hk
        refine ⟨hc2pos, hc2le, ?_⟩
        intro fuel env valV h1 h2 res h1' hv hp hev
        simp only [evalCode] at hev ⊢
        cases he : evalExpr env h1 rhs with
        | error _ => simp [he] at hev
        | ok p1 =>
          rcases p1 with ⟨vrhs, h1Mid⟩
          simp only [he] at hev
          obtain ⟨h2Mid, he2, hpMid⟩ := evalSafeWindowExpr_rcPlus hp env rhs vrhs hsafe he
          simp only [he2]
          have hv' : (env.bind dst vrhs) v = some valV := by
            unfold VarEnv.bind
            have hbeq : (v == dst) = false := beq_eq_false_iff_ne.mpr (fun h => hne h.symm)
            simp [hbeq, hv]
          exact hsimK fuel (env.bind dst vrhs) valV h1Mid h2Mid res h1' hv' hpMid hev
  | incRef w cnt k ih =>
    intro body' c2Out hcan
    unfold cancelDecInWindow at hcan
    by_cases hwv : (w == v) = true
    · simp [hwv] at hcan
    · simp only [hwv, Bool.false_eq_true, ↓reduceIte] at hcan
      cases hk : cancelDecInWindow v c1 k with
      | none => simp [hk] at hcan
      | some pair =>
        rcases pair with ⟨k', c2⟩
        simp only [hk] at hcan
        injection hcan with hp
        injection hp with hbk hc2eq
        subst hbk
        subst hc2eq
        obtain ⟨hc2pos, hc2le, hsimK⟩ := ih k' c2 hk
        refine ⟨hc2pos, hc2le, ?_⟩
        intro fuel env valV h1 h2 res h1' hv hp hev
        simp only [evalCode] at hev ⊢
        cases hi1 : h1.evalIncRef env w cnt with
        | error _ => simp [hi1] at hev
        | ok h1Mid =>
          simp only [hi1] at hev
          obtain ⟨h2Mid, hi2, hpMid⟩ := evalIncRef_rcPlus hp env w cnt hi1
          simp only [hi2]
          exact hsimK fuel env valV h1Mid h2Mid res h1' hv hpMid hev
  | rawStore _ _ _ _ _ _ | ite _ _ _ _ _ | seqFor _ _ _ _ _ _ _ _ _ _
  | parFor _ _ _ _ _ _ _ | ret _ | unreachable =>
    intro _ _ hcan
    simp [cancelDecInWindow] at hcan

/-- Rule 3 (`pairCancel`) is sound under `CodeRefinesRc` (`HeapState.RcEquiv` / `HeapRcSim`). -/
theorem pairCancel_sound_rc (c c' : LNIRCode) (h : applyPairCancel c = some c') :
    CodeRefinesRc c c' := by
  cases c with
  | incRef v c1 body =>
    unfold applyPairCancel at h
    by_cases hc10 : (c1 == 0) = true
    · simp [hc10] at h
    · simp only [hc10, Bool.false_eq_true, ↓reduceIte] at h
      cases hcan : cancelDecInWindow v c1 body with
      | none => simp [hcan] at h
      | some pair =>
        rcases pair with ⟨body', c2⟩
        simp only [hcan] at h
        obtain ⟨hc2pos, hc2le, hsimW⟩ := cancelDecInWindow_sim v c1 body body' c2 hcan
        intro fuel env st1 st2 val st1' hsim hev
        simp only [evalCode] at hev
        cases hinc1 : st1.evalIncRef env v c1 with
        | error _ => simp [hinc1] at hev
        | ok h1Mid =>
          simp only [hinc1] at hev
          have hvEx : ∃ valV, env v = some valV := by
            unfold HeapState.evalIncRef at hinc1
            cases hv : env v with
            | none => simp [hv] at hinc1
            | some valV => exact ⟨valV, rfl⟩
          rcases hvEx with ⟨valV, hv⟩
          have hentry := pairCancel_entry hsim hv hc2pos hc2le hinc1
          by_cases heq : (c1 == c2) = true
          · simp only [heq, ↓reduceIte] at h hentry
            injection h with hceq
            subst hceq
            exact hsimW fuel env valV h1Mid st2 val st1' hv hentry hev
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h hentry
            injection h with hceq
            subst hceq
            rcases hentry with ⟨h2Mid, hinc2, hpMid⟩
            simp only [evalCode, hinc2]
            exact hsimW fuel env valV h1Mid h2Mid val st1' hv hpMid hev
  | letBind _ _ _ _ | rawStore _ _ _ _ _ | decRef _ _ _ | ite _ _ _
  | seqFor _ _ _ _ _ _ _ _ | parFor _ _ _ _ _ _ | ret _ | unreachable =>
    simp [applyPairCancel] at h

/-! ## Path Contextual Congruence & End-to-End 4-Rule Certified Pass Soundness -/

private theorem evalSeqLoop_codeRefinesRc :
    ∀ count curIdx idxVar accVar accVal env st1 st2 body1 body2 fuel res st1',
      HeapRcSim st1 st2 →
      CodeRefinesRc body1 body2 →
      evalSeqLoop count curIdx idxVar accVar accVal env st1 (evalCode fuel · · body1) = .ok (res, st1') →
      ∃ st2', evalSeqLoop count curIdx idxVar accVar accVal env st2 (evalCode fuel · · body2) = .ok (res, st2') ∧
        HeapRcSim st1' st2' := by
  intro count
  induction count with
  | zero =>
    intro curIdx idxVar accVar accVal env st1 st2 body1 body2 fuel res st1' hsim _ h
    simp only [evalSeqLoop] at h ⊢
    injection h with hp
    injection hp with hvr hst
    subst hvr
    subst hst
    exact ⟨st2, rfl, hsim⟩
  | succ rem ih =>
    intro curIdx idxVar accVar accVal env st1 st2 body1 body2 fuel res st1' hsim href h
    simp only [evalSeqLoop] at h ⊢
    cases hb : evalCode fuel ((env.bind idxVar (.u64 curIdx.toUInt64)).bind accVar accVal) st1 body1 with
    | error _ => simp [hb] at h
    | ok p1 =>
      rcases p1 with ⟨nextAcc, stMid1⟩
      simp only [hb] at h
      obtain ⟨stMid2, hb2, hsimMid⟩ := href fuel _ st1 st2 nextAcc stMid1 hsim hb
      simp only [hb2]
      exact ih (curIdx + 1) idxVar accVar nextAcc env stMid1 stMid2 body1 body2 fuel res st1' hsimMid href h

/-- Applying any `CodeRefinesRc`-sound rule at any valid `CodePath` preserves `CodeRefinesRc`. -/
theorem applyAtPath_sound_rc (path : CodePath) (f : LNIRCode → Option LNIRCode)
    (hf : ∀ c c', f c = some c' → CodeRefinesRc c c') :
    ∀ code code', applyAtPath path f code = some code' → CodeRefinesRc code code' := by
  induction path with
  | nil =>
    intro code code' h
    exact hf code code' h
  | cons dir rest ih =>
    intro code code' h
    cases code with
    | letBind d ty rhs k =>
      cases dir with
      | zero =>
        simp only [applyAtPath] at h
        cases hk : applyAtPath rest f k with
        | none => simp [hk] at h
        | some k' =>
          simp only [hk, Option.map] at h
          injection h with hc
          subst hc
          have ihk := ih k k' hk
          intro fuel env st1 st2 val st1' hsim hev
          simp only [evalCode] at hev ⊢
          cases he : evalExpr env st1 rhs with
          | error _ => simp [he] at hev
          | ok p1 =>
            rcases p1 with ⟨v1, stMid1⟩
            simp only [he] at hev
            obtain ⟨stMid2, he2, hsimMid⟩ := evalExpr_rcRel_congr hsim env rhs v1 he
            simp only [he2]
            exact ihk fuel (env.bind d v1) stMid1 stMid2 val st1' hsimMid hev
      | succ _ => simp [applyAtPath] at h
    | rawStore p i v ety k =>
      cases dir with
      | zero =>
        simp only [applyAtPath] at h
        cases hk : applyAtPath rest f k with
        | none => simp [hk] at h
        | some k' =>
          simp only [hk, Option.map] at h
          injection h with hc
          subst hc
          have ihk := ih k k' hk
          intro fuel env st1 st2 val st1' hsim hev
          simp only [evalCode] at hev ⊢
          cases hp_ : env p with
          | none => simp [hp_] at hev
          | some vp =>
            cases hi_ : env i with
            | none => simp [hp_, hi_] at hev
            | some vi =>
              cases hv_ : env v with
              | none => simp [hp_, hi_, hv_] at hev
              | some vv =>
                simp only [hp_, hi_, hv_] at hev ⊢
                cases vp with
                | rawPtrId bid | sarrayId bid =>
                  cases vi with
                  | u64 idx =>
                    cases vv with
                    | u64 uval =>
                      dsimp only at hev ⊢
                      cases hwe : st1.writeElemExclusive bid idx.toNat (maskElemVal ety uval) with
                      | error _ => simp [hwe] at hev
                      | ok stMid1 =>
                        simp only [hwe] at hev
                        obtain ⟨stMid2, hwe2, hsimMid⟩ := writeElemExclusive_rcRel_congr hsim bid idx.toNat (maskElemVal ety uval) hwe
                        simp only [hwe2]
                        exact ihk fuel env stMid1 stMid2 val st1' hsimMid hev
                    | _ => simp at hev
                  | _ => simp at hev
                | _ => simp at hev
      | succ _ => simp [applyAtPath] at h
    | incRef v cnt k =>
      cases dir with
      | zero =>
        simp only [applyAtPath] at h
        cases hk : applyAtPath rest f k with
        | none => simp [hk] at h
        | some k' =>
          simp only [hk, Option.map] at h
          injection h with hc
          subst hc
          have ihk := ih k k' hk
          intro fuel env st1 st2 val st1' hsim hev
          simp only [evalCode] at hev ⊢
          cases hi1 : st1.evalIncRef env v cnt with
          | error _ => simp [hi1] at hev
          | ok stMid1 =>
            simp only [hi1] at hev
            obtain ⟨stMid2, hi2, hsimMid⟩ := evalIncRef_rcRel_congr hsim env v cnt hi1
            simp only [hi2]
            exact ihk fuel env stMid1 stMid2 val st1' hsimMid hev
      | succ _ => simp [applyAtPath] at h
    | decRef v cnt k =>
      cases dir with
      | zero =>
        simp only [applyAtPath] at h
        cases hk : applyAtPath rest f k with
        | none => simp [hk] at h
        | some k' =>
          simp only [hk, Option.map] at h
          injection h with hc
          subst hc
          have ihk := ih k k' hk
          intro fuel env st1 st2 val st1' hsim hev
          simp only [evalCode] at hev ⊢
          cases hd1 : st1.evalDecRef env v cnt with
          | error _ => simp [hd1] at hev
          | ok stMid1 =>
            simp only [hd1] at hev
            obtain ⟨stMid2, hd2, hsimMid⟩ := evalDecRef_rcRel_congr hsim env v cnt hd1
            simp only [hd2]
            exact ihk fuel env stMid1 stMid2 val st1' hsimMid hev
      | succ _ => simp [applyAtPath] at h
    | ite cond t e =>
      cases dir with
      | zero =>
        simp only [applyAtPath] at h
        cases ht : applyAtPath rest f t with
        | none => simp [ht] at h
        | some t' =>
          simp only [ht, Option.map] at h
          injection h with hc
          subst hc
          have iht := ih t t' ht
          intro fuel env st1 st2 val st1' hsim hev
          simp only [evalCode] at hev ⊢
          cases hc_ : env cond with
          | none => simp [hc_] at hev
          | some vc =>
            simp only [hc_] at hev ⊢
            cases vc with
            | bool b =>
              cases b with
              | true => exact iht fuel env st1 st2 val st1' hsim hev
              | false => exact evalCode_rcSim_congr fuel env st1 st2 e val st1' hsim hev
            | u64 n =>
              dsimp only at hev ⊢
              by_cases hnz : (n != 0) = true
              · simp only [hnz, ↓reduceIte] at hev ⊢
                exact iht fuel env st1 st2 val st1' hsim hev
              · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                exact evalCode_rcSim_congr fuel env st1 st2 e val st1' hsim hev
            | u256 w =>
              dsimp only at hev ⊢
              by_cases hnz : (w != UInt256.zero) = true
              · simp only [hnz, ↓reduceIte] at hev ⊢
                exact iht fuel env st1 st2 val st1' hsim hev
              · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                exact evalCode_rcSim_congr fuel env st1 st2 e val st1' hsim hev
            | _ => simp at hev
      | succ dir' =>
        cases dir' with
        | zero =>
          change applyAtPath (1 :: rest) f (.ite cond t e) = some code' at h
          simp only [applyAtPath] at h
          cases he_ : applyAtPath rest f e with
          | none => simp [he_] at h
          | some e' =>
            simp only [he_, Option.map] at h
            injection h with hc
            subst hc
            have ihe := ih e e' he_
            intro fuel env st1 st2 val st1' hsim hev
            simp only [evalCode] at hev ⊢
            cases hc_ : env cond with
            | none => simp [hc_] at hev
            | some vc =>
              simp only [hc_] at hev ⊢
              cases vc with
              | bool b =>
                cases b with
                | true => exact evalCode_rcSim_congr fuel env st1 st2 t val st1' hsim hev
                | false => exact ihe fuel env st1 st2 val st1' hsim hev
              | u64 n =>
                dsimp only at hev ⊢
                by_cases hnz : (n != 0) = true
                · simp only [hnz, ↓reduceIte] at hev ⊢
                  exact evalCode_rcSim_congr fuel env st1 st2 t val st1' hsim hev
                · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                  exact ihe fuel env st1 st2 val st1' hsim hev
              | u256 w =>
                dsimp only at hev ⊢
                by_cases hnz : (w != UInt256.zero) = true
                · simp only [hnz, ↓reduceIte] at hev ⊢
                  exact evalCode_rcSim_congr fuel env st1 st2 t val st1' hsim hev
                · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                  exact ihe fuel env st1 st2 val st1' hsim hev
              | _ => simp at hev
        | succ _ => simp [applyAtPath] at h
    | seqFor idx lo hi acc ini ty body k =>
      cases dir with
      | zero =>
        simp only [applyAtPath] at h
        cases hb : applyAtPath rest f body with
        | none => simp [hb] at h
        | some b' =>
          simp only [hb, Option.map] at h
          injection h with hc
          subst hc
          have ihb := ih body b' hb
          intro fuel env st1 st2 val st1' hsim hev
          simp only [evalCode] at hev ⊢
          cases hlo : env lo with
          | none => simp [hlo] at hev
          | some vlo =>
            cases hhi : env hi with
            | none => simp [hlo, hhi] at hev
            | some vhi =>
              cases hini : env ini with
              | none => simp [hlo, hhi, hini] at hev
              | some vini =>
                simp only [hlo, hhi, hini] at hev ⊢
                cases vlo with
                | u64 loN =>
                  cases vhi with
                  | u64 hiN =>
                    dsimp only at hev ⊢
                    cases hlp : evalSeqLoop (hiN.toNat - loN.toNat) loN.toNat idx acc vini env st1 (evalCode fuel · · body) with
                    | error _ => simp [hlp] at hev
                    | ok p1 =>
                      rcases p1 with ⟨finalAcc, stMid1⟩
                      simp only [hlp] at hev
                      obtain ⟨stMid2, hlp2, hsimMid⟩ :=
                        evalSeqLoop_codeRefinesRc (hiN.toNat - loN.toNat) loN.toNat
                          idx acc vini env st1 st2 body b' fuel finalAcc stMid1 hsim ihb hlp
                      simp only [hlp2]
                      exact evalCode_rcSim_congr fuel (env.bind acc finalAcc) stMid1 stMid2 k val st1' hsimMid hev
                  | _ => simp at hev
                | _ => simp at hev
      | succ dir' =>
        cases dir' with
        | zero =>
          change applyAtPath (1 :: rest) f (.seqFor idx lo hi acc ini ty body k) = some code' at h
          simp only [applyAtPath] at h
          cases hk : applyAtPath rest f k with
          | none => simp [hk] at h
          | some k' =>
            simp only [hk, Option.map] at h
            injection h with hc
            subst hc
            have ihk := ih k k' hk
            intro fuel env st1 st2 val st1' hsim hev
            simp only [evalCode] at hev ⊢
            cases hlo : env lo with
            | none => simp [hlo] at hev
            | some vlo =>
              cases hhi : env hi with
              | none => simp [hlo, hhi] at hev
              | some vhi =>
                cases hini : env ini with
                | none => simp [hlo, hhi, hini] at hev
                | some vini =>
                  simp only [hlo, hhi, hini] at hev ⊢
                  cases vlo with
                  | u64 loN =>
                    cases vhi with
                    | u64 hiN =>
                      dsimp only at hev ⊢
                      cases hlp : evalSeqLoop (hiN.toNat - loN.toNat) loN.toNat idx acc vini env st1 (evalCode fuel · · body) with
                      | error _ => simp [hlp] at hev
                      | ok p1 =>
                        rcases p1 with ⟨finalAcc, stMid1⟩
                        simp only [hlp] at hev
                        obtain ⟨stMid2, hlp2, hsimMid⟩ :=
                          evalSeqLoop_codeRefinesRc (hiN.toNat - loN.toNat) loN.toNat
                            idx acc vini env st1 st2 body body fuel finalAcc stMid1
                            hsim (CodeRefinesRc.refl body) hlp
                        simp only [hlp2]
                        exact ihk fuel (env.bind acc finalAcc) stMid1 stMid2 val st1' hsimMid hev
                    | _ => simp at hev
                  | _ => simp at hev
        | succ _ => simp [applyAtPath] at h
    | parFor out len ins ety kern k =>
      cases dir with
      | zero =>
        simp only [applyAtPath] at h
        cases hk : applyAtPath rest f k with
        | none => simp [hk] at h
        | some k' =>
          simp only [hk, Option.map] at h
          injection h with hc
          subst hc
          have ihk := ih k k' hk
          intro fuel env st1 st2 val st1' hsim hev
          simp only [evalCode] at hev ⊢
          cases hp1 : evalParFor fuel env st1 len ins kern ety with
          | error _ => simp [hp1] at hev
          | ok p1 =>
            rcases p1 with ⟨outV, stMid1⟩
            simp only [hp1] at hev
            obtain ⟨stMid2, hp2, hsimMid⟩ := evalParFor_rcRel_congr hsim fuel env len ins kern ety outV hp1
            simp only [hp2]
            exact ihk fuel (env.bind out outV) stMid1 stMid2 val st1' hsimMid hev
      | succ _ => simp [applyAtPath] at h
    | ret _ | unreachable => simp [applyAtPath] at h

/-- Every certificate replayed by `replayCodeCertRc` refines the input under `CodeRefinesRc`. -/
theorem replayCodeCertRc_sound (rules : List VerifiedCodeRuleRc) (cert : CodeRewriteCert) :
    ∀ src dst, replayCodeCertRc rules cert src = some dst → CodeRefinesRc src dst := by
  induction cert with
  | nil =>
    intro src dst h
    simp only [replayCodeCertRc] at h
    injection h with heq
    subst heq
    exact CodeRefinesRc.refl src
  | cons step rest ih =>
    intro src dst h
    rcases step with ⟨path, ruleId⟩
    simp only [replayCodeCertRc] at h
    cases hr : rules[ruleId]? with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      cases ha : applyAtPath path r.apply src with
      | none => simp [ha] at h
      | some mid =>
        simp only [ha] at h
        have hstep := applyAtPath_sound_rc path r.apply r.sound src mid ha
        have hrest := ih mid dst h
        exact CodeRefinesRc.trans hstep hrest

/-- Kernel-verified 4-rule catalog for H3.5-P1b under `CodeRefinesRc`:
    `0 = incMerge`, `1 = immElide`, `2 = ctorProjFwd`, `3 = pairCancel`. -/
def verifiedCodeRuleCatalogRc : List VerifiedCodeRuleRc :=
  [ VerifiedCodeRuleRc.ofExact verifiedIncMergeRule,
    VerifiedCodeRuleRc.ofExact verifiedImmElideRule,
    VerifiedCodeRuleRc.ofExact verifiedCtorProjFwdRule,
    { rule := .pairCancel
      name := "pairCancel"
      apply := applyPairCancel
      sound := pairCancel_sound_rc } ]

/-- `replayCodeCertRc` on `verifiedCodeRuleCatalogRc` is identical to executable
    `replayCodeCertCatalog defaultCodeRuleCatalogRc`. -/
theorem replayCodeCertRc_eq_catalog (cert : CodeRewriteCert) :
    ∀ src, replayCodeCertRc verifiedCodeRuleCatalogRc cert src =
      replayCodeCertCatalog defaultCodeRuleCatalogRc cert src := by
  induction cert with
  | nil => intro _; rfl
  | cons step rest ih =>
    intro src
    rcases step with ⟨path, ruleId⟩
    simp only [replayCodeCertRc, replayCodeCertCatalog]
    cases ruleId with
    | zero =>
      simp only [verifiedCodeRuleCatalogRc, defaultCodeRuleCatalogRc,
        VerifiedCodeRuleRc.ofExact, verifiedIncMergeRule, List.getElem?_cons_zero, applyCodeRule]
      cases applyAtPath path applyIncMerge src with
      | none => rfl
      | some mid => exact ih mid
    | succ n1 =>
      cases n1 with
      | zero =>
        simp only [verifiedCodeRuleCatalogRc, defaultCodeRuleCatalogRc,
          VerifiedCodeRuleRc.ofExact, verifiedImmElideRule, List.getElem?_cons_succ,
          List.getElem?_cons_zero, applyCodeRule]
        cases applyAtPath path applyImmElide src with
        | none => rfl
        | some mid => exact ih mid
      | succ n2 =>
        cases n2 with
        | zero =>
          simp only [verifiedCodeRuleCatalogRc, defaultCodeRuleCatalogRc,
            VerifiedCodeRuleRc.ofExact, verifiedCtorProjFwdRule, List.getElem?_cons_succ,
            List.getElem?_cons_zero, applyCodeRule]
          cases applyAtPath path applyCtorProjFwd src with
          | none => rfl
          | some mid => exact ih mid
        | succ n3 =>
          cases n3 with
          | zero =>
            simp only [verifiedCodeRuleCatalogRc, defaultCodeRuleCatalogRc,
              List.getElem?_cons_succ, List.getElem?_cons_zero, applyCodeRule]
            cases applyAtPath path applyPairCancel src with
            | none => rfl
            | some mid => exact ih mid
          | succ _ =>
            simp only [verifiedCodeRuleCatalogRc, defaultCodeRuleCatalogRc,
              List.getElem?_cons_succ, List.getElem?_nil]

/-- The certified 4-rule pass `codeRewriteCertPassRcWith` ALWAYS returns a `CodeRefinesRc`-sound
    output, regardless of how arbitrary or adversarial the untrusted `proposer` is. -/
theorem codeRewriteCertPassRcWith_sound (rules : List VerifiedCodeRuleRc)
    (proposer : LNIRCode → LNIRCode × CodeRewriteCert) (src : LNIRCode) :
    CodeRefinesRc src (codeRewriteCertPassRcWith rules proposer src).1 := by
  unfold codeRewriteCertPassRcWith
  cases hp : proposer src with
  | mk proposed cert =>
    dsimp only
    cases hrep : replayCodeCertRc rules cert src with
    | none => exact CodeRefinesRc.refl src
    | some replayed =>
      dsimp only
      by_cases heq : (replayed == proposed) = true
      · simp only [heq, ↓reduceIte]
        exact replayCodeCertRc_sound rules cert src replayed hrep
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        exact CodeRefinesRc.refl src

/-- End-to-end soundness of the executable 4-rule driver `runCodeRewriteCertCatalogRc`. -/
theorem runCodeRewriteCertCatalogRc_sound (src : LNIRCode) :
    CodeRefinesRc src (runCodeRewriteCertCatalogRc src).1 := by
  unfold runCodeRewriteCertCatalogRc
  cases hp : proposeCodeRewriteRc src with
  | mk proposed cert =>
    dsimp only
    rw [← replayCodeCertRc_eq_catalog cert src]
    cases hrep : replayCodeCertRc verifiedCodeRuleCatalogRc cert src with
    | none => exact CodeRefinesRc.refl src
    | some replayed =>
      dsimp only
      by_cases heq : (replayed == proposed) = true
      · simp only [heq, ↓reduceIte]
        exact replayCodeCertRc_sound verifiedCodeRuleCatalogRc cert src replayed hrep
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        exact CodeRefinesRc.refl src

/-! ## Non-Vacuous Multi-Object Heap Witness & Mutant Kills -/

/-- Non-vacuous multi-object heap witness for `pairCancel_sound_rc`: on a 3-object heap
    (`objId = 1, 2, 3`), cancelling `incRef 1 2; ctorGetObj 1 0; decRef 1 2; ret 2` to
    `ctorGetObj 1 0; ret 2` produces identical return values and `RcEquiv` (NOT list-equal!)
    output heaps. -/
theorem pairCancel_nonvacuous_multiObj_witness :
    let src : LNIRCode :=
      .incRef 1 2 (.letBind 2 .i64 (.ctorGetObj 1 0) (.decRef 1 2 (.ret 2)))
    let dst : LNIRCode :=
      .letBind 2 .i64 (.ctorGetObj 1 0) (.ret 2)
    let st : HeapState := {
      buffers := []
      nextId := 3
      refCounts := [(true, 1, 2), (true, 2, 1), (true, 3, 4)]
      heapObjs := [
        { id := 1, tag := 0, objFields := [.u64 11], scalarFields := [] },
        { id := 2, tag := 0, objFields := [.u64 42], scalarFields := [] },
        { id := 3, tag := 0, objFields := [.u64 99], scalarFields := [] }
      ]
    }
    let env : VarEnv := VarEnv.empty.bind 1 (.objPtr 2)
    applyPairCancel src = some dst ∧
    ∃ st1' st2',
      evalCode 10 env st src = .ok (.u64 42, st1') ∧
      evalCode 10 env st dst = .ok (.u64 42, st2') ∧
      st1' ≠ st2' ∧
      st1'.RcEquiv st2' := by
  let src : LNIRCode :=
    .incRef 1 2 (.letBind 2 .i64 (.ctorGetObj 1 0) (.decRef 1 2 (.ret 2)))
  let dst : LNIRCode :=
    .letBind 2 .i64 (.ctorGetObj 1 0) (.ret 2)
  let st : HeapState := {
    buffers := []
    nextId := 3
    refCounts := [(true, 1, 2), (true, 2, 1), (true, 3, 4)]
    heapObjs := [
      { id := 1, tag := 0, objFields := [.u64 11], scalarFields := [] },
      { id := 2, tag := 0, objFields := [.u64 42], scalarFields := [] },
      { id := 3, tag := 0, objFields := [.u64 99], scalarFields := [] }
    ]
  }
  let env : VarEnv := VarEnv.empty.bind 1 (.objPtr 2)
  let st1' : HeapState := { st with refCounts := [(true, 2, 1), (true, 1, 2), (true, 3, 4)] }
  refine ⟨rfl, st1', st, rfl, rfl, ?_, ?_⟩
  · intro heq
    have hrc := congrArg HeapState.refCounts heq
    simp [st1', st] at hrc
  · have hwf1 : HeapIdsWF st1' := by
      refine ⟨?_, trivial, ?_, ?_, ?_⟩
      · simp [st1', NoDupRcKeys, lookupRc]
      · intro b hb; cases hb
      · intro id rc hr
        simp [st1', lookupRc] at hr
        rcases hr with ⟨_, ⟨rfl, _, _⟩ | ⟨_, ⟨rfl, _, _⟩ | ⟨_, rfl, _, _⟩⟩⟩ <;> simp only [st1', st] <;> omega
      · intro b hb; cases hb
    have hwf2 : HeapIdsWF st := by
      refine ⟨?_, trivial, ?_, ?_, ?_⟩
      · simp [st, NoDupRcKeys, lookupRc]
      · intro b hb; cases hb
      · intro id rc hr
        simp [st, lookupRc] at hr
        rcases hr with ⟨_, ⟨rfl, _, _⟩ | ⟨_, ⟨rfl, _, _⟩ | ⟨_, rfl, _, _⟩⟩⟩ <;> simp only [st] <;> omega
      · intro b hb; cases hb
    refine HeapRcEquiv.mk_of_lookup (h1 := st1') (h2 := st) rfl rfl rfl rfl hwf1 hwf2 ?_
    intro isObj id
    cases isObj with
    | false => rfl
    | true =>
      by_cases h1 : id = 1
      · subst h1; rfl
      · by_cases h2 : id = 2
        · subst h2; rfl
        · by_cases h3 : id = 3
          · subst h3; rfl
          · have hb1 : (1 == id) = false := beq_eq_false_iff_ne.mpr (fun h => h1 h.symm)
            have hb2 : (2 == id) = false := beq_eq_false_iff_ne.mpr (fun h => h2 h.symm)
            have hb3 : (3 == id) = false := beq_eq_false_iff_ne.mpr (fun h => h3 h.symm)
            simp [st1', st, lookupRc, hb1, hb2, hb3]

/-- Mutant kill M1: window containing `isExclusive v` MUST be rejected (`none`). -/
theorem mutant_pairCancel_isExclusive_rejected :
    applyPairCancel (.incRef 1 1 (.letBind 2 .i1 (.isExclusive 1) (.decRef 1 1 (.ret 2)))) = none :=
  rfl

/-- Mutant kill M2: window containing `sarrayEnsureExclusive v` MUST be rejected (`none`). -/
theorem mutant_pairCancel_ensureExclusive_rejected :
    applyPairCancel (.incRef 1 1 (.letBind 2 .i64 (.sarrayEnsureExclusive 1 .i64) (.decRef 1 1 (.ret 2)))) = none :=
  rfl

/-- Mutant kill M3: window containing `decRef y` (`y ≠ v`, possible alias!) MUST be rejected (`none`). -/
theorem mutant_pairCancel_other_decRef_rejected :
    applyPairCancel (.incRef 1 1 (.decRef 2 1 (.decRef 1 1 (.ret 1)))) = none :=
  rfl

/-- Mutant kill M4: window containing `.call` MUST be rejected (`none`). -/
theorem mutant_pairCancel_call_rejected :
    applyPairCancel (.incRef 1 1 (.letBind 2 .i64 (.call "foo" [1] .i64 false) (.decRef 1 1 (.ret 2)))) = none :=
  rfl

/-- Mutant kill M5: mismatched counts `c2 > c1` MUST be rejected (`none`). -/
theorem mutant_pairCancel_mismatched_gt_rejected :
    applyPairCancel (.incRef 1 1 (.decRef 1 2 (.ret 1))) = none :=
  rfl

/-- Mutant kill M6: partial cancellation (`c1 = 3, c2 = 1`) MUST retain `incRef 1 2`, NOT drop both. -/
theorem mutant_pairCancel_partial_keeps_remainder :
    applyPairCancel (.incRef 1 3 (.letBind 2 .i64 (.ctorGetObj 1 0) (.decRef 1 1 (.ret 2)))) =
      some (.incRef 1 2 (.letBind 2 .i64 (.ctorGetObj 1 0) (.ret 2))) :=
  rfl

/-- Mutant kill M7: window rebinding `v` (`letBind v ...`) MUST be rejected (`none`). -/
theorem mutant_pairCancel_rebind_rejected :
    applyPairCancel (.incRef 1 1 (.letBind 1 .i64 (.scalar (.constU64 7)) (.decRef 1 1 (.ret 1)))) = none :=
  rfl

end LeanNative.Proofs.H3.RcPairCancelSoundness
