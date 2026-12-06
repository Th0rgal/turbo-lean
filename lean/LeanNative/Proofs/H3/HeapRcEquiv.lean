import LeanNative.Semantics.Eval
import LeanNative.Semantics.Refinement

/-!
# H3.5-P1b: `HeapState.RcEquiv` & `CodeRefinesRc` (Finite-Map Refcount Equivalence)

Provides a clean, non-vacuous finite-map equivalence relation on `HeapState` (`HeapRcEquiv` /
`HeapState.RcEquiv`) and a matching simulation relation (`HeapRcSim`) for proving certified
code-level RC optimizations (`rc_pair_cancel`) without modifying any protected semantics file.

Key invariants:
- `NoDupRcKeys refs`: unique `(isObj, id)` keys in `HeapState.refCounts`.
- `NoDupBufIds bufs`: unique `id` keys in `HeapState.buffers`.
- `HeapIdsWF st`: `NoDupRcKeys st.refCounts`, `NoDupBufIds st.buffers`, and all live buffer/object
  IDs are `≤ st.nextId` (preserved by every `evalExpr` and `evalCode` step, and satisfied by
  `HeapState.empty`).
- `HeapRcEquiv h1 h2`: identical `buffers`, `nextId`, `storageMaps`, `heapObjs`, `HeapIdsWF`,
  and exact `lookupRc` equality on all `(isObj, id)` keys (implying `h1.refCounts.length =
  h2.refCounts.length` and `h1.releaseFuelBound = h2.releaseFuelBound`).
- `HeapRcSim h1 h2`: identical `buffers`, `nextId`, `storageMaps`, `heapObjs`, `HeapIdsWF`,
  exact `lookupRc` equality on all object keys (`isObj = true`), semantic `getBufRefCount`
  equality on all live buffers, and `bufKeySub` (`lookupRc h1 false id ≠ none → lookupRc h2
  false id ≠ none`, implying `h1.refCounts.length ≤ h2.refCounts.length`).
- `CodeRefinesRc src dst`: semantic refinement modulo `HeapRcSim` (never weakening `CodeRefines`).
-/

namespace LeanNative.Proofs.H3.HeapRcEquiv

open LeanNative.IR
open LeanNative.Semantics

/-! ## Finite-Map `refCounts` & `buffers` Definitions -/

/-- Finite-map lookup in `HeapState.refCounts` keyed by `(isObj, id)`. -/
def lookupRc (refs : List (Bool × Nat × Nat)) (isObj : Bool) (id : Nat) : Option Nat :=
  (refs.find? (fun (b, i, _) => b == isObj && i == id)).map (·.2.2)

/-- Unique `(isObj, id)` keys in `refCounts`. -/
def NoDupRcKeys : List (Bool × Nat × Nat) → Prop
  | [] => True
  | (b, i, _) :: tl => lookupRc tl b i = none ∧ NoDupRcKeys tl

/-- Unique `id` keys in `buffers`. -/
def NoDupBufIds : List ArrayBuffer → Prop
  | [] => True
  | b :: tl => tl.find? (fun x => x.id == b.id) = none ∧ NoDupBufIds tl

/-- Structural well-formedness of heap identifiers and refcount keys. -/
structure HeapIdsWF (st : HeapState) : Prop where
  noDupRc : NoDupRcKeys st.refCounts
  noDupBuf : NoDupBufIds st.buffers
  bufLeNext : ∀ b ∈ st.buffers, b.id ≤ st.nextId
  objLeNext : ∀ id rc, lookupRc st.refCounts true id = some rc → id ≤ st.nextId
  bufRcWF : ∀ b ∈ st.buffers, b.exclusive = false → ∀ rc, lookupRc st.refCounts false b.id = some rc → rc ≥ 3

/-- Unified finite-map RC relation parameterized by whether `isObj = false` (buffer) keys must
    match raw entries (`exactBuf = true`, yielding `HeapRcEquiv`) or match semantically with
    per-key subset (`exactBuf = false`, yielding `HeapRcSim`). -/
structure HeapRcRel (exactBuf : Bool) (h1 h2 : HeapState) : Prop where
  buffersEq : h1.buffers = h2.buffers
  nextIdEq : h1.nextId = h2.nextId
  storageMapsEq : h1.storageMaps = h2.storageMaps
  heapObjsEq : h1.heapObjs = h2.heapObjs
  wf1 : HeapIdsWF h1
  wf2 : HeapIdsWF h2
  objRcEq : ∀ id, lookupRc h1.refCounts true id = lookupRc h2.refCounts true id
  bufRcEq : ∀ b ∈ h1.buffers, h1.getBufRefCount b = h2.getBufRefCount b
  bufKeySub : ∀ id, lookupRc h1.refCounts false id ≠ none → lookupRc h2.refCounts false id ≠ none
  bufExact : exactBuf = true → ∀ id, lookupRc h1.refCounts false id = lookupRc h2.refCounts false id

/-- True equivalence relation on `HeapState` treating `refCounts` as a finite map with unique keys. -/
abbrev HeapRcEquiv (h1 h2 : HeapState) : Prop := HeapRcRel true h1 h2

/-- Convenience alias so `h1.RcEquiv h2` works directly on `HeapState`. -/
abbrev _root_.LeanNative.Semantics.HeapState.RcEquiv := HeapRcEquiv

/-- Simulation relation relaxing raw `isObj = false` buffer `refCounts` keys to semantic
    `getBufRefCount` equality plus per-key subset (`bufKeySub`). -/
abbrev HeapRcSim (h1 h2 : HeapState) : Prop := HeapRcRel false h1 h2

/-- Code refinement modulo `HeapRcSim` (never weakens `CodeRefines`). -/
def CodeRefinesRc (src dst : LNIRCode) : Prop :=
  ∀ fuel env st1 st2 val st1',
    HeapRcSim st1 st2 →
    evalCode fuel env st1 src = .ok (val, st1') →
    ∃ st2', evalCode fuel env st2 dst = .ok (val, st2') ∧ HeapRcSim st1' st2'

/-! ## `lookupRc`, `NoDupRcKeys` & Key-Cardinality Lemmas -/

theorem lookupRc_cons (b isObj : Bool) (i id r : Nat) (tl : List (Bool × Nat × Nat)) :
    lookupRc ((b, i, r) :: tl) isObj id =
      if (b == isObj && i == id) then some r else lookupRc tl isObj id := by
  unfold lookupRc
  cases h : (b == isObj && i == id)
  · simp [List.find?, h]
  · simp [List.find?, h]

theorem lookupRc_cons_true_false (i id r : Nat) (tl : List (Bool × Nat × Nat)) :
    lookupRc ((true, i, r) :: tl) false id = lookupRc tl false id := by
  simp [lookupRc_cons]

theorem lookupRc_cons_false_true (i id r : Nat) (tl : List (Bool × Nat × Nat)) :
    lookupRc ((false, i, r) :: tl) true id = lookupRc tl true id := by
  simp [lookupRc_cons]

theorem lookupRc_filter_of_pred {refs : List (Bool × Nat × Nat)} {p : Bool × Nat × Nat → Bool}
    {isObj : Bool} {id : Nat}
    (hp : ∀ x, (x.1 == isObj && x.2.1 == id) = true → p x = true) :
    lookupRc (refs.filter p) isObj id = lookupRc refs isObj id := by
  induction refs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨b, i, r⟩
    by_cases hm : (b == isObj && i == id) = true
    · have hpx : p (b, i, r) = true := hp (b, i, r) hm
      simp only [List.filter, hpx, lookupRc_cons, hm, ↓reduceIte]
    · cases hpx : p (b, i, r)
      · simp only [List.filter, hpx, lookupRc_cons, hm, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [List.filter, hpx, lookupRc_cons, hm, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem lookupRc_filter_none_of_disjoint {refs : List (Bool × Nat × Nat)}
    {p : Bool × Nat × Nat → Bool} {isObj : Bool} {id : Nat}
    (hp : ∀ x, (x.1 == isObj && x.2.1 == id) = true → p x = false) :
    lookupRc (refs.filter p) isObj id = none := by
  induction refs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨b, i, r⟩
    by_cases hm : (b == isObj && i == id) = true
    · have hpx : p (b, i, r) = false := hp (b, i, r) hm
      simp only [List.filter, hpx]
      exact ih
    · cases hpx : p (b, i, r)
      · simp only [List.filter, hpx]
        exact ih
      · simp only [List.filter, hpx, lookupRc_cons, hm, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem noDupRcKeys_filter {refs : List (Bool × Nat × Nat)} {p : Bool × Nat × Nat → Bool}
    (hnd : NoDupRcKeys refs) : NoDupRcKeys (refs.filter p) := by
  induction refs with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨b, i, r⟩
    rcases hnd with ⟨hnone, htl⟩
    cases hpx : p (b, i, r)
    · simp only [List.filter, hpx]
      exact ih htl
    · simp only [List.filter, hpx]
      refine ⟨?_, ih htl⟩
      clear ih htl hpx
      induction tl with
      | nil => rfl
      | cons hd2 tl2 ih2 =>
        rcases hd2 with ⟨b2, i2, r2⟩
        simp only [lookupRc_cons] at hnone
        by_cases hm : (b2 == b && i2 == i) = true
        · simp only [hm, ↓reduceIte] at hnone
          contradiction
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hnone
          cases hp2 : p (b2, i2, r2)
          · simp only [List.filter, hp2]
            exact ih2 hnone
          · simp only [List.filter, hp2, lookupRc_cons, hm, Bool.false_eq_true, ↓reduceIte]
            exact ih2 hnone

theorem length_filter_dropKey_of_some {refs : List (Bool × Nat × Nat)} {b : Bool} {i r : Nat}
    (hnd : NoDupRcKeys refs) (hfind : lookupRc refs b i = some r) :
    (refs.filter (fun x => !(x.1 == b && x.2.1 == i))).length + 1 = refs.length := by
  induction refs with
  | nil => simp [lookupRc] at hfind
  | cons hd tl ih =>
    rcases hd with ⟨b2, i2, r2⟩
    rcases hnd with ⟨hnone, htl⟩
    simp only [lookupRc_cons] at hfind
    by_cases hm : (b2 == b && i2 == i) = true
    · have hbi : b2 = b ∧ i2 = i := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact hm
      rcases hbi with ⟨rfl, rfl⟩
      have hfilt : tl.filter (fun x => !(x.1 == b2 && x.2.1 == i2)) = tl := by
        clear ih htl hfind hm
        induction tl with
        | nil => rfl
        | cons y ys ihy =>
          rcases y with ⟨by_, iy, ry⟩
          simp only [lookupRc_cons] at hnone
          by_cases hmy : (by_ == b2 && iy == i2) = true
          · simp only [hmy, ↓reduceIte] at hnone
            contradiction
          · simp only [hmy, Bool.false_eq_true, ↓reduceIte] at hnone
            simp only [List.filter, hmy, Bool.not_false]
            rw [ihy hnone]
      simp only [List.filter, hm, Bool.not_true, hfilt, List.length]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hfind
      have hsub := ih htl hfind
      simp only [List.filter, hm, Bool.not_false, List.length]
      omega

theorem noDupRcKeys_length_le_of_key_sub (l1 l2 : List (Bool × Nat × Nat))
    (h1 : NoDupRcKeys l1) (h2 : NoDupRcKeys l2)
    (hsub : ∀ b i, lookupRc l1 b i ≠ none → lookupRc l2 b i ≠ none) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons hd1 tl1 ih =>
    rcases hd1 with ⟨b, i, r⟩
    rcases h1 with ⟨hnone1, htl1⟩
    have hne2 : lookupRc l2 b i ≠ none := by
      apply hsub b i
      simp [lookupRc_cons]
    cases hl2 : lookupRc l2 b i with
    | none => exact absurd hl2 hne2
    | some r2 =>
      let l2' := l2.filter (fun x => !(x.1 == b && x.2.1 == i))
      have hnd2' : NoDupRcKeys l2' := noDupRcKeys_filter h2
      have hlen2 : l2'.length + 1 = l2.length := length_filter_dropKey_of_some h2 hl2
      have hsub' : ∀ b' i', lookupRc tl1 b' i' ≠ none → lookupRc l2' b' i' ≠ none := by
        intro b' i' hne1
        by_cases hm : (b == b' && i == i') = true
        · have hbi : b = b' ∧ i = i' := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            exact hm
          rcases hbi with ⟨rfl, rfl⟩
          exact absurd hnone1 hne1
        · have hne2' : lookupRc l2 b' i' ≠ none := by
            apply hsub b' i'
            simp only [lookupRc_cons, hm, Bool.false_eq_true, ↓reduceIte]
            exact hne1
          have hfilt : lookupRc l2' b' i' = lookupRc l2 b' i' := by
            apply lookupRc_filter_of_pred
            intro x hx
            have hxbi : x.1 = b' ∧ x.2.1 = i' := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hx
              exact hx
            rcases hxbi with ⟨hx1, hx2⟩
            have hneSym : (b' == b && i' == i) = false := by
              cases hb : (b == b')
              · have hnb : b' ≠ b := fun h => by
                  subst h
                  simp at hb
                simp [hnb]
              · cases hi : (i == i')
                · have hni : i' ≠ i := fun h => by
                    subst h
                    simp at hi
                  simp [hni]
                · simp [hb, hi] at hm
            simp [hx1, hx2, hneSym]
          rw [hfilt]
          exact hne2'
      have hrec := ih l2' htl1 hnd2' hsub'
      simp only [List.length]
      omega

theorem noDupRcKeys_length_eq (l1 l2 : List (Bool × Nat × Nat))
    (h1 : NoDupRcKeys l1) (h2 : NoDupRcKeys l2)
    (heq : ∀ b i, lookupRc l1 b i = lookupRc l2 b i) :
    l1.length = l2.length := by
  have hle1 : l1.length ≤ l2.length :=
    noDupRcKeys_length_le_of_key_sub l1 l2 h1 h2 (fun b i h => by rw [← heq b i]; exact h)
  have hle2 : l2.length ≤ l1.length :=
    noDupRcKeys_length_le_of_key_sub l2 l1 h2 h1 (fun b i h => by rw [heq b i]; exact h)
  omega

/-! ## `NoDupBufIds` & `HeapIdsWF` Helpers -/

theorem noDupBufIds_map_preserve_id {bs : List ArrayBuffer} {f : ArrayBuffer → ArrayBuffer}
    (hid : ∀ b, (f b).id = b.id) (hnd : NoDupBufIds bs) : NoDupBufIds (bs.map f) := by
  induction bs with
  | nil => trivial
  | cons b tl ih =>
    rcases hnd with ⟨hnone, htl⟩
    refine ⟨?_, ih htl⟩
    rw [hid]
    clear ih htl
    induction tl with
    | nil => rfl
    | cons x xs ihx =>
      simp only [List.find?] at hnone
      cases hx : (x.id == b.id) with
      | true => simp [hx] at hnone
      | false =>
        simp only [hx] at hnone
        simp only [List.map, List.find?, hid, hx]
        exact ihx hnone

theorem noDupBufIds_filter {bs : List ArrayBuffer} {p : ArrayBuffer → Bool}
    (hnd : NoDupBufIds bs) : NoDupBufIds (bs.filter p) := by
  induction bs with
  | nil => trivial
  | cons b tl ih =>
    rcases hnd with ⟨hnone, htl⟩
    cases hp : p b
    · simp only [List.filter, hp]
      exact ih htl
    · simp only [List.filter, hp]
      refine ⟨?_, ih htl⟩
      clear ih htl hp
      induction tl with
      | nil => rfl
      | cons x xs ihx =>
        simp only [List.find?] at hnone
        cases hx : (x.id == b.id) with
        | true => simp [hx] at hnone
        | false =>
          simp only [hx] at hnone
          cases hpx : p x
          · simp only [List.filter, hpx]
            exact ihx hnone
          · simp only [List.filter, hpx, List.find?, hx]
            exact ihx hnone

theorem heapIdsWF_empty : HeapIdsWF HeapState.empty := by
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩
  · intro b hb
    cases hb
  · intro id rc h
    simp [HeapState.empty, lookupRc] at h
  · intro b hb
    cases hb

private theorem find?_some_mem {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : a ∈ xs := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons hd tl ih =>
    simp only [List.find?] at h
    cases hp : p hd with
    | true =>
      simp only [hp] at h
      injection h with heq
      subst heq
      exact .head _
    | false =>
      simp only [hp] at h
      exact .tail _ (ih h)

private theorem find?_some_pred {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : p a = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons hd tl ih =>
    simp only [List.find?] at h
    cases hp : p hd with
    | true =>
      simp only [hp] at h
      injection h with heq
      subst heq
      exact hp
    | false =>
      simp only [hp] at h
      exact ih h

theorem findBuffer_eq_of_mem {bs : List ArrayBuffer} (hnd : NoDupBufIds bs)
    {b a : ArrayBuffer} (hb : b ∈ bs) (hf : bs.find? (fun x => x.id == b.id) = some a) :
    a = b := by
  induction bs with
  | nil => cases hb
  | cons hd tl ih =>
    rcases hnd with ⟨hnone, htl⟩
    cases hb with
    | head =>
      simp only [List.find?, beq_self_eq_true] at hf
      injection hf with hEq
      exact hEq.symm
    | tail _ hmem =>
      have hne : (hd.id == b.id) = false := by
        by_cases heq : (hd.id == b.id) = true
        · have hid : hd.id = b.id := beq_iff_eq.mp heq
          clear ih hf htl
          induction tl with
          | nil => cases hmem
          | cons y ys ihy =>
            simp only [List.find?] at hnone
            cases hmem with
            | head =>
              simp only [hid, beq_self_eq_true] at hnone
              contradiction
            | tail _ hm' =>
              cases hy : (y.id == hd.id) with
              | true => simp [hy] at hnone
              | false =>
                simp only [hy] at hnone
                exact ihy hnone hm'
        · cases h : (hd.id == b.id)
          · rfl
          · exact absurd h heq
      simp only [List.find?, hne] at hf
      exact ih htl hmem hf

theorem setBufferExclusive_setBufferExclusive_cancel {bs : List ArrayBuffer}
    (hnd : NoDupBufIds bs) {buf : ArrayBuffer} (hfind : bs.find? (fun x => x.id == buf.id) = some buf)
    (ex1 : Bool) :
    HeapState.setBufferExclusive (HeapState.setBufferExclusive bs buf.id ex1) buf.id buf.exclusive = bs := by
  unfold HeapState.setBufferExclusive
  induction bs with
  | nil => simp [List.find?] at hfind
  | cons hd tl ih =>
    rcases hnd with ⟨hnone, htl⟩
    simp only [List.map]
    by_cases heq : (hd.id == buf.id) = true
    · simp only [List.find?, heq] at hfind
      injection hfind with heqb
      subst heqb
      simp only [heq, ↓reduceIte]
      have htlId : (tl.map (fun b => if b.id == hd.id then { b with exclusive := ex1 } else b)).map
          (fun b => if b.id == hd.id then { b with exclusive := hd.exclusive } else b) = tl := by
        clear ih htl heq
        induction tl with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.find?] at hnone
          cases hy : (y.id == hd.id) with
          | true => simp [hy] at hnone
          | false =>
            simp only [hy] at hnone
            simp only [List.map, hy, Bool.false_eq_true, ↓reduceIte]
            rw [ihy hnone]
      rw [htlId]
    · simp only [List.find?, heq] at hfind
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
      rw [ih htl hfind]

/-! ## `HeapRcRel`, `HeapRcEquiv` & `HeapRcSim` Core Properties -/

theorem getObjRefCount_eq_lookupRc (st : HeapState) (o : Nat) :
    st.getObjRefCount o = (lookupRc st.refCounts true o).getD 0 := by
  unfold HeapState.getObjRefCount lookupRc
  have hpred : (fun x : Bool × Nat × Nat => x.1 && x.2.1 == o) =
      (fun x : Bool × Nat × Nat => x.1 == true && x.2.1 == o) := by
    funext x
    cases x.1 <;> rfl
  rw [hpred]
  cases st.refCounts.find? (fun x => x.1 == true && x.2.1 == o) <;> rfl

theorem getBufRefCount_eq_lookupRc (st : HeapState) (b : ArrayBuffer) :
    st.getBufRefCount b =
      if b.exclusive then 1
      else match lookupRc st.refCounts false b.id with
        | some rc => Nat.max 2 rc
        | none => 2 := by
  unfold HeapState.getBufRefCount lookupRc
  have hpred : (fun x : Bool × Nat × Nat => !x.1 && x.2.1 == b.id) =
      (fun x : Bool × Nat × Nat => x.1 == false && x.2.1 == b.id) := by
    funext x
    cases x.1 <;> rfl
  rw [hpred]
  cases b.exclusive with
  | true => rfl
  | false =>
    cases st.refCounts.find? (fun x => x.1 == false && x.2.1 == b.id) <;> rfl

theorem getBufRefCount_shared_ge_two (st : HeapState) (b : ArrayBuffer)
    (hsh : b.exclusive = false) : st.getBufRefCount b ≥ 2 := by
  rw [getBufRefCount_eq_lookupRc, hsh]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases lookupRc st.refCounts false b.id with
  | none => exact Nat.le_refl 2
  | some rc => exact Nat.le_max_left 2 rc

theorem getBufRefCount_pos (st : HeapState) (b : ArrayBuffer) :
    st.getBufRefCount b ≥ 1 := by
  cases hex : b.exclusive with
  | true => simp [HeapState.getBufRefCount, hex]
  | false =>
    have h2 := getBufRefCount_shared_ge_two st b hex
    omega

theorem HeapIdsWF.lookupRc_of_getBufRefCount_ge_three {st : HeapState} (hwf : HeapIdsWF st)
    {b : ArrayBuffer} (hb : b ∈ st.buffers) (hsh : b.exclusive = false)
    (hge : st.getBufRefCount b ≥ 3) :
    lookupRc st.refCounts false b.id = some (st.getBufRefCount b) := by
  rw [getBufRefCount_eq_lookupRc, hsh] at hge ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hge ⊢
  cases hl : lookupRc st.refCounts false b.id with
  | none =>
    rw [hl] at hge
    dsimp only at hge
    omega
  | some rc =>
    dsimp only
    have hge3 := hwf.bufRcWF b hb hsh rc hl
    have hmax : Nat.max 2 rc = rc := Nat.max_eq_right (by omega)
    rw [hmax]


theorem HeapRcRel.refl_of_wf {exactBuf : Bool} {h : HeapState} (hwf : HeapIdsWF h) :
    HeapRcRel exactBuf h h :=
  ⟨rfl, rfl, rfl, rfl, hwf, hwf, fun _ => rfl, fun _ _ => rfl, fun _ hne => hne, fun _ _ => rfl⟩

theorem HeapRcRel.trans {exactBuf : Bool} {h1 h2 h3 : HeapState}
    (h12 : HeapRcRel exactBuf h1 h2) (h23 : HeapRcRel exactBuf h2 h3) :
    HeapRcRel exactBuf h1 h3 := by
  refine ⟨h12.buffersEq.trans h23.buffersEq, h12.nextIdEq.trans h23.nextIdEq,
    h12.storageMapsEq.trans h23.storageMapsEq, h12.heapObjsEq.trans h23.heapObjsEq,
    h12.wf1, h23.wf2, fun id => (h12.objRcEq id).trans (h23.objRcEq id), ?_,
    fun id hne => h23.bufKeySub id (h12.bufKeySub id hne),
    fun he id => (h12.bufExact he id).trans (h23.bufExact he id)⟩
  intro b hb
  have hb2 : b ∈ h2.buffers := h12.buffersEq ▸ hb
  exact (h12.bufRcEq b hb).trans (h23.bufRcEq b hb2)

theorem HeapRcEquiv.mk_of_lookup {h1 h2 : HeapState}
    (hbuf : h1.buffers = h2.buffers) (hnid : h1.nextId = h2.nextId)
    (hsm : h1.storageMaps = h2.storageMaps) (hho : h1.heapObjs = h2.heapObjs)
    (hwf1 : HeapIdsWF h1) (hwf2 : HeapIdsWF h2)
    (hrc : ∀ isObj id, lookupRc h1.refCounts isObj id = lookupRc h2.refCounts isObj id) :
    HeapRcEquiv h1 h2 := by
  refine ⟨hbuf, hnid, hsm, hho, hwf1, hwf2, fun id => hrc true id, ?_, ?_, fun _ id => hrc false id⟩
  · intro b _
    rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc, hrc false b.id]
  · intro id hne
    rw [← hrc false id]
    exact hne

theorem HeapRcEquiv.symm {h1 h2 : HeapState} (h : HeapRcEquiv h1 h2) : HeapRcEquiv h2 h1 := by
  apply HeapRcEquiv.mk_of_lookup h.buffersEq.symm h.nextIdEq.symm h.storageMapsEq.symm
    h.heapObjsEq.symm h.wf2 h.wf1
  intro isObj id
  cases isObj with
  | true => exact (h.objRcEq id).symm
  | false => exact (h.bufExact rfl id).symm

theorem HeapRcEquiv.toSim {h1 h2 : HeapState} (h : HeapRcEquiv h1 h2) : HeapRcSim h1 h2 :=
  ⟨h.buffersEq, h.nextIdEq, h.storageMapsEq, h.heapObjsEq, h.wf1, h.wf2,
    h.objRcEq, h.bufRcEq, h.bufKeySub, fun hc => by cases hc⟩

theorem HeapRcRel.refCounts_length_le {exactBuf : Bool} {h1 h2 : HeapState}
    (h : HeapRcRel exactBuf h1 h2) : h1.refCounts.length ≤ h2.refCounts.length := by
  apply noDupRcKeys_length_le_of_key_sub h1.refCounts h2.refCounts h.wf1.noDupRc h.wf2.noDupRc
  intro b i hne
  cases b with
  | true =>
    rw [← h.objRcEq i]
    exact hne
  | false => exact h.bufKeySub i hne

theorem HeapRcEquiv.refCounts_length_eq {h1 h2 : HeapState} (h : HeapRcEquiv h1 h2) :
    h1.refCounts.length = h2.refCounts.length :=
  Nat.le_antisymm h.refCounts_length_le h.symm.refCounts_length_le

theorem HeapRcRel.releaseFuelBound_le {exactBuf : Bool} {h1 h2 : HeapState}
    (h : HeapRcRel exactBuf h1 h2) : h1.releaseFuelBound ≤ h2.releaseFuelBound := by
  unfold HeapState.releaseFuelBound
  rw [h.heapObjsEq]
  have hle := h.refCounts_length_le
  omega

theorem HeapRcEquiv.releaseFuelBound_eq {h1 h2 : HeapState} (h : HeapRcEquiv h1 h2) :
    h1.releaseFuelBound = h2.releaseFuelBound :=
  Nat.le_antisymm h.releaseFuelBound_le h.symm.releaseFuelBound_le

theorem HeapRcRel.getObjRefCount_eq {exactBuf : Bool} {h1 h2 : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (o : Nat) : h1.getObjRefCount o = h2.getObjRefCount o := by
  rw [getObjRefCount_eq_lookupRc, getObjRefCount_eq_lookupRc, h.objRcEq o]

theorem HeapRcRel.findBuffer_eq {exactBuf : Bool} {h1 h2 : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (bid : Nat) : h1.findBuffer bid = h2.findBuffer bid := by
  unfold HeapState.findBuffer
  rw [h.buffersEq]

theorem HeapRcRel.findHeapObj_eq {exactBuf : Bool} {h1 h2 : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (oid : Nat) : h1.findHeapObj oid = h2.findHeapObj oid := by
  unfold HeapState.findHeapObj
  rw [h.heapObjsEq]

theorem HeapRcRel.liveHeapObj_eq {exactBuf : Bool} {h1 h2 : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (oid : Nat) : h1.liveHeapObj oid = h2.liveHeapObj oid := by
  unfold HeapState.liveHeapObj
  rw [h.getObjRefCount_eq, h.findHeapObj_eq]

/-! ## Heap Operations Preserve `HeapRcRel exactBuf` -/

theorem setObjRc_wf {st : HeapState} (hwf : HeapIdsWF st) (objId rc : Nat)
    (hle : rc = 0 ∨ objId ≤ st.nextId) : HeapIdsWF (st.setObjRc objId rc) := by
  unfold HeapState.setObjRc
  have hfiltNd : NoDupRcKeys (st.refCounts.filter (fun x => !x.1 || x.2.1 != objId)) :=
    noDupRcKeys_filter hwf.noDupRc
  have hnone : lookupRc (st.refCounts.filter (fun x => !x.1 || x.2.1 != objId)) true objId = none := by
    apply lookupRc_filter_none_of_disjoint
    intro ⟨b, i, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1, hx.2]
  have hfalseKeep : ∀ id, lookupRc (st.refCounts.filter (fun x => !x.1 || x.2.1 != objId)) false id =
      lookupRc st.refCounts false id := by
    intro id
    apply lookupRc_filter_of_pred
    intro ⟨b, _, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1]
  by_cases h0 : (rc == 0) = true
  · simp only [h0, ↓reduceIte]
    refine ⟨hfiltNd, hwf.noDupBuf, hwf.bufLeNext, ?_, ?_⟩
    · intro id r hr
      by_cases heq : id = objId
      · subst heq
        rw [hnone] at hr
        contradiction
      · have hsame :
            lookupRc (st.refCounts.filter (fun x => !x.1 || x.2.1 != objId)) true id =
              lookupRc st.refCounts true id := by
          apply lookupRc_filter_of_pred
          intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2, heq]
        rw [hsame] at hr
        exact hwf.objLeNext id r hr
    · intro b hb hex r hr
      rw [hfalseKeep] at hr
      exact hwf.bufRcWF b hb hex r hr
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hobjLe : objId ≤ st.nextId := by
      rcases hle with rfl | h
      · simp at h0
      · exact h
    refine ⟨⟨hnone, hfiltNd⟩, hwf.noDupBuf, hwf.bufLeNext, ?_, ?_⟩
    · intro id r hr
      simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and] at hr
      by_cases heq : (objId == id) = true
      · have hid : objId = id := beq_iff_eq.mp heq
        subst hid
        exact hobjLe
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr
        have hne : id ≠ objId := fun h => by
          subst h
          simp at heq
        have hsame :
            lookupRc (st.refCounts.filter (fun x => !x.1 || x.2.1 != objId)) true id =
              lookupRc st.refCounts true id := by
          apply lookupRc_filter_of_pred
          intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2, hne]
        rw [hsame] at hr
        exact hwf.objLeNext id r hr
    · intro b hb hex r hr
      rw [lookupRc_cons_true_false, hfalseKeep] at hr
      exact hwf.bufRcWF b hb hex r hr

theorem setObjRc_rcRel_congr {exactBuf : Bool} {h1 h2 : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (objId rc : Nat) (hle : rc = 0 ∨ objId ≤ h1.nextId) :
    HeapRcRel exactBuf (h1.setObjRc objId rc) (h2.setObjRc objId rc) := by
  have hle2 : rc = 0 ∨ objId ≤ h2.nextId := by
    rw [← h.nextIdEq]
    exact hle
  have hwf1' := setObjRc_wf h.wf1 objId rc hle
  have hwf2' := setObjRc_wf h.wf2 objId rc hle2
  have hfalseSame : ∀ (st : HeapState) (id : Nat),
      lookupRc (st.setObjRc objId rc).refCounts false id = lookupRc st.refCounts false id := by
    intro st id
    unfold HeapState.setObjRc
    have hf : lookupRc (st.refCounts.filter (fun x => !x.1 || x.2.1 != objId)) false id =
        lookupRc st.refCounts false id := by
      apply lookupRc_filter_of_pred
      intro ⟨b0, _, _⟩ hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp [hx.1]
    by_cases h0 : (rc == 0) = true
    · simp only [h0, ↓reduceIte, hf]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, lookupRc_cons_true_false, hf]
  have hbufSame : ∀ (st : HeapState) (b : ArrayBuffer),
      (st.setObjRc objId rc).getBufRefCount b = st.getBufRefCount b := by
    intro st b
    rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc, hfalseSame]
  refine ⟨?_, ?_, ?_, ?_, hwf1', hwf2', ?_, ?_, ?_, ?_⟩
  · unfold HeapState.setObjRc
    cases (rc == 0) <;> exact h.buffersEq
  · unfold HeapState.setObjRc
    cases (rc == 0) <;> exact h.nextIdEq
  · unfold HeapState.setObjRc
    cases (rc == 0) <;> exact h.storageMapsEq
  · unfold HeapState.setObjRc
    cases h0 : (rc == 0) <;> simp [h.heapObjsEq]
  · intro id
    unfold HeapState.setObjRc
    by_cases h0 : (rc == 0) = true
    · simp only [h0, ↓reduceIte]
      by_cases heq : id = objId
      · subst heq
        rw [lookupRc_filter_none_of_disjoint, lookupRc_filter_none_of_disjoint]
        · intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2]
        · intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2]
      · rw [lookupRc_filter_of_pred, lookupRc_filter_of_pred, h.objRcEq]
        · intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2, heq]
        · intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2, heq]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, lookupRc_cons, beq_self_eq_true, Bool.true_and]
      by_cases heq : (objId == id) = true
      · simp [heq]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hne : id ≠ objId := fun he => by
          subst he
          simp at heq
        rw [lookupRc_filter_of_pred, lookupRc_filter_of_pred, h.objRcEq]
        · intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2, hne]
        · intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2, hne]
  · intro b hb
    rw [hbufSame, hbufSame]
    have hb1 : b ∈ h1.buffers := by
      unfold HeapState.setObjRc at hb
      cases h0 : (rc == 0) <;> simp only [h0] at hb <;> exact hb
    exact h.bufRcEq b hb1
  · intro id hne
    rw [hfalseSame] at hne ⊢
    exact h.bufKeySub id hne
  · intro hex id
    rw [hfalseSame, hfalseSame]
    exact h.bufExact hex id

theorem incRefObj_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (objId count : Nat)
    (heval : h1.incRefObj objId count = .ok h1') :
    ∃ h2', h2.incRefObj objId count = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.incRefObj at heval ⊢
  rw [← h.getObjRefCount_eq objId]
  by_cases hrc0 : (h1.getObjRefCount objId == 0) = true
  · simp [hrc0] at heval
  · simp only [hrc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hc0 : (count == 0) = true
    · simp only [hc0, ↓reduceIte] at heval ⊢
      injection heval with hs
      subst hs
      exact ⟨h2, rfl, h⟩
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      injection heval with hs
      subst hs
      have hrcPos : h1.getObjRefCount objId > 0 := by
        have hne : h1.getObjRefCount objId ≠ 0 := by simpa [beq_iff_eq] using hrc0
        omega
      have hobjLe : objId ≤ h1.nextId := by
        rw [getObjRefCount_eq_lookupRc] at hrcPos
        cases hl : lookupRc h1.refCounts true objId with
        | none => simp [hl] at hrcPos
        | some r => exact h.wf1.objLeNext objId r hl
      have hrcNe0 : (h1.getObjRefCount objId + count == 0) = false := by
        rw [beq_eq_false_iff_ne]
        omega
      have hset := setObjRc_rcRel_congr h objId (h1.getObjRefCount objId + count) (Or.inr hobjLe)
      simp only [HeapState.setObjRc, hrcNe0, Bool.false_eq_true, ↓reduceIte] at hset
      exact ⟨_, rfl, hset⟩

private theorem setBufferExclusive_id (bid : Nat) (ex : Bool) :
    ∀ b : ArrayBuffer, (if b.id == bid then { b with exclusive := ex } else b).id = b.id := by
  intro b
  cases (b.id == bid) <;> rfl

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

private theorem bufUpdateRefs_wf {st : HeapState} (hwf : HeapIdsWF st)
    (bufId : Nat) (newBufs : List ArrayBuffer) (hndBuf : NoDupBufIds newBufs)
    (hbufLe : ∀ b ∈ newBufs, b.id ≤ st.nextId)
    (hmemImp : ∀ b ∈ newBufs, b.id = bufId ∨ b ∈ st.buffers)
    (newRc? : Option Nat) (hnewRc : ∀ r, newRc? = some r → r ≥ 3) :
    let refs' := st.refCounts.filter (fun x => x.1 || x.2.1 != bufId)
    let newRefs := match newRc? with | none => refs' | some r => (false, bufId, r) :: refs'
    HeapIdsWF { st with buffers := newBufs, refCounts := newRefs } := by
  have hfiltNd : NoDupRcKeys (st.refCounts.filter (fun x => x.1 || x.2.1 != bufId)) :=
    noDupRcKeys_filter hwf.noDupRc
  have hnone : lookupRc (st.refCounts.filter (fun x => x.1 || x.2.1 != bufId)) false bufId = none := by
    apply lookupRc_filter_none_of_disjoint
    intro ⟨b, i, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1, hx.2]
  have htrueSame : ∀ id, lookupRc (st.refCounts.filter (fun x => x.1 || x.2.1 != bufId)) true id =
      lookupRc st.refCounts true id := by
    intro id
    apply lookupRc_filter_of_pred
    intro ⟨b, _, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1]
  have hfalseNe : ∀ id, id ≠ bufId →
      lookupRc (st.refCounts.filter (fun x => x.1 || x.2.1 != bufId)) false id =
        lookupRc st.refCounts false id := by
    intro id hne
    apply lookupRc_filter_of_pred
    intro ⟨b, i, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1, hx.2, hne]
  cases newRc? with
  | none =>
    refine ⟨hfiltNd, hndBuf, hbufLe, ?_, ?_⟩
    · intro id r hr
      rw [htrueSame] at hr
      exact hwf.objLeNext id r hr
    · intro b hb hex r hr
      by_cases heq : b.id = bufId
      · rw [heq, hnone] at hr
        contradiction
      · rcases hmemImp b hb with hid | hm
        · exact absurd hid heq
        · rw [hfalseNe b.id heq] at hr
          exact hwf.bufRcWF b hm hex r hr
  | some r =>
    refine ⟨⟨hnone, hfiltNd⟩, hndBuf, hbufLe, ?_, ?_⟩
    · intro id r' hr
      rw [lookupRc_cons_false_true, htrueSame] at hr
      exact hwf.objLeNext id r' hr
    · intro b hb hex r' hr
      simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and] at hr
      by_cases heq : (bufId == b.id) = true
      · simp only [heq, ↓reduceIte] at hr
        injection hr with hreq
        subst hreq
        exact hnewRc r rfl
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr
        have hne : b.id ≠ bufId := fun he => by
          subst he
          simp at heq
        rcases hmemImp b hb with hid | hm
        · exact absurd hid hne
        · rw [hfalseNe b.id hne] at hr
          exact hwf.bufRcWF b hm hex r' hr

private theorem bufUpdateRefs_rcRel {exactBuf : Bool} {h1 h2 : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (bufId : Nat)
    (newBufs : List ArrayBuffer) (hndBuf : NoDupBufIds newBufs)
    (hbufLe : ∀ b ∈ newBufs, b.id ≤ h1.nextId)
    (hmemImp : ∀ b ∈ newBufs, b.id = bufId ∨ b ∈ h1.buffers) (newRc? : Option Nat)
    (hnewRc : ∀ r, newRc? = some r → r ≥ 3) :
    let refs1' := h1.refCounts.filter (fun x => x.1 || x.2.1 != bufId)
    let refs2' := h2.refCounts.filter (fun x => x.1 || x.2.1 != bufId)
    let newRefs1 := match newRc? with | none => refs1' | some r => (false, bufId, r) :: refs1'
    let newRefs2 := match newRc? with | none => refs2' | some r => (false, bufId, r) :: refs2'
    HeapRcRel exactBuf { h1 with buffers := newBufs, refCounts := newRefs1 }
                       { h2 with buffers := newBufs, refCounts := newRefs2 } := by
  have hbufLe2 : ∀ b ∈ newBufs, b.id ≤ h2.nextId := by
    rw [← h.nextIdEq]
    exact hbufLe
  have hmemImp2 : ∀ b ∈ newBufs, b.id = bufId ∨ b ∈ h2.buffers := by
    rw [← h.buffersEq]
    exact hmemImp
  have hwf1' := bufUpdateRefs_wf h.wf1 bufId newBufs hndBuf hbufLe hmemImp newRc? hnewRc
  have hwf2' := bufUpdateRefs_wf h.wf2 bufId newBufs hndBuf hbufLe2 hmemImp2 newRc? hnewRc
  have htrueF : ∀ (st : HeapState) (id : Nat),
      lookupRc (st.refCounts.filter (fun x => x.1 || x.2.1 != bufId)) true id =
        lookupRc st.refCounts true id := by
    intro st id
    apply lookupRc_filter_of_pred
    intro ⟨b, _, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1]
  have hfalseFNe : ∀ (st : HeapState) (id : Nat), id ≠ bufId →
      lookupRc (st.refCounts.filter (fun x => x.1 || x.2.1 != bufId)) false id =
        lookupRc st.refCounts false id := by
    intro st id hne
    apply lookupRc_filter_of_pred
    intro ⟨b, i, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1, hx.2, hne]
  have hfalseFEq : ∀ (st : HeapState),
      lookupRc (st.refCounts.filter (fun x => x.1 || x.2.1 != bufId)) false bufId = none := by
    intro st
    apply lookupRc_filter_none_of_disjoint
    intro ⟨b, i, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1, hx.2]
  refine ⟨rfl, h.nextIdEq, h.storageMapsEq, h.heapObjsEq, hwf1', hwf2', ?_, ?_, ?_, ?_⟩
  · intro id
    cases newRc? with
    | none => rw [htrueF, htrueF, h.objRcEq]
    | some r =>
      rw [lookupRc_cons_false_true, lookupRc_cons_false_true, htrueF, htrueF, h.objRcEq]
  · intro b hb
    rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc]
    by_cases heq : b.id = bufId
    · cases newRc? with
      | none => rw [heq, hfalseFEq, hfalseFEq]
      | some r => simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and, heq, ↓reduceIte]
    · have hmem1 : b ∈ h1.buffers := by
        rcases hmemImp b hb with hid | hm
        · exact absurd hid heq
        · exact hm
      have hbufEq := h.bufRcEq b hmem1
      rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc] at hbufEq
      cases newRc? with
      | none =>
        rw [hfalseFNe h1 b.id heq, hfalseFNe h2 b.id heq]
        exact hbufEq
      | some r =>
        have hbeq : (bufId == b.id) = false := by
          have : bufId ≠ b.id := fun h => heq h.symm
          simp [this]
        simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [hfalseFNe h1 b.id heq, hfalseFNe h2 b.id heq]
        exact hbufEq
  · intro id hne
    by_cases heq : id = bufId
    · subst heq
      cases newRc? with
      | none =>
        rw [hfalseFEq] at hne
        exact absurd rfl hne
      | some r => simp [lookupRc_cons]
    · cases newRc? with
      | none =>
        rw [hfalseFNe h1 id heq] at hne
        rw [hfalseFNe h2 id heq]
        exact h.bufKeySub id hne
      | some r =>
        have hbeq : (bufId == id) = false := by
          have : bufId ≠ id := fun h => heq h.symm
          simp [this]
        simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and, hbeq, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        rw [hfalseFNe h1 id heq] at hne
        rw [hfalseFNe h2 id heq]
        exact h.bufKeySub id hne
  · intro hex id
    by_cases heq : id = bufId
    · subst heq
      cases newRc? with
      | none => rw [hfalseFEq, hfalseFEq]
      | some r => simp [lookupRc_cons]
    · cases newRc? with
      | none => rw [hfalseFNe h1 id heq, hfalseFNe h2 id heq, h.bufExact hex id]
      | some r =>
        have hbeq : (bufId == id) = false := by
          have : bufId ≠ id := fun h => heq h.symm
          simp [this]
        simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [hfalseFNe h1 id heq, hfalseFNe h2 id heq, h.bufExact hex id]

theorem incRefBuf_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (bufId count : Nat)
    (heval : h1.incRefBuf bufId count = .ok h1') :
    ∃ h2', h2.incRefBuf bufId count = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.incRefBuf at heval ⊢
  rw [← h.findBuffer_eq bufId]
  cases hfb : h1.findBuffer bufId with
  | none => simp [hfb] at heval
  | some buf =>
    simp only [hfb] at heval ⊢
    have hrcEq : h1.getBufRefCount buf = h2.getBufRefCount buf := h.bufRcEq buf (find?_some_mem hfb)
    rw [← hrcEq]
    by_cases hc0 : (count == 0) = true
    · simp only [hc0, ↓reduceIte] at heval ⊢
      injection heval with hs
      subst hs
      exact ⟨h2, rfl, h⟩
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      injection heval with hs
      subst hs
      have hndBuf : NoDupBufIds (HeapState.setBufferExclusive h1.buffers bufId false) :=
        noDupBufIds_map_preserve_id (setBufferExclusive_id bufId false) h.wf1.noDupBuf
      have hbufLe : ∀ b ∈ HeapState.setBufferExclusive h1.buffers bufId false, b.id ≤ h1.nextId := by
        intro b hb
        unfold HeapState.setBufferExclusive at hb
        rw [List.mem_map] at hb
        rcases hb with ⟨a, ha, rfl⟩
        rw [setBufferExclusive_id]
        exact h.wf1.bufLeNext a ha
      have hmemImp : ∀ b ∈ HeapState.setBufferExclusive h1.buffers bufId false,
          b.id = bufId ∨ b ∈ h1.buffers := by
        intro b hb
        rcases mem_setBufferExclusive_imp hb with ⟨hid, _⟩ | ⟨_, hm⟩
        · exact Or.inl hid
        · exact Or.inr hm
      by_cases hle2 : h1.getBufRefCount buf + count ≤ 2
      · simp only [hle2, ↓reduceIte]
        have hsim := bufUpdateRefs_rcRel h bufId (HeapState.setBufferExclusive h1.buffers bufId false)
          hndBuf hbufLe hmemImp none (by intro _ hc; cases hc)
        rw [← h.buffersEq]
        exact ⟨_, rfl, hsim⟩
      · simp only [hle2, ↓reduceIte]
        have hsim := bufUpdateRefs_rcRel h bufId (HeapState.setBufferExclusive h1.buffers bufId false)
          hndBuf hbufLe hmemImp (some (h1.getBufRefCount buf + count)) (by
            intro r hr
            injection hr with hreq
            subst hreq
            omega)
        rw [← h.buffersEq]
        exact ⟨_, rfl, hsim⟩

theorem decRefBuf_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (bufId count : Nat)
    (heval : h1.decRefBuf bufId count = .ok h1') :
    ∃ h2', h2.decRefBuf bufId count = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.decRefBuf at heval ⊢
  rw [← h.findBuffer_eq bufId]
  cases hfb : h1.findBuffer bufId with
  | none => simp [hfb] at heval
  | some buf =>
    simp only [hfb] at heval ⊢
    have hrcEq : h1.getBufRefCount buf = h2.getBufRefCount buf := h.bufRcEq buf (find?_some_mem hfb)
    rw [← hrcEq]
    by_cases hc0 : (count == 0) = true
    · simp only [hc0, ↓reduceIte] at heval ⊢
      injection heval with hs
      subst hs
      exact ⟨h2, rfl, h⟩
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases hgt : count > h1.getBufRefCount buf
      · simp [hgt] at heval
      · simp only [hgt, ↓reduceIte] at heval ⊢
        by_cases h0 : (h1.getBufRefCount buf - count == 0) = true
        · simp only [h0, ↓reduceIte] at heval ⊢
          injection heval with hs
          subst hs
          have hndBuf : NoDupBufIds (h1.buffers.filter (fun b => b.id != bufId)) :=
            noDupBufIds_filter h.wf1.noDupBuf
          have hbufLe : ∀ b ∈ h1.buffers.filter (fun b => b.id != bufId), b.id ≤ h1.nextId := by
            intro b hb
            exact h.wf1.bufLeNext b (List.mem_filter.mp hb).1
          have hmemImp : ∀ b ∈ h1.buffers.filter (fun b => b.id != bufId),
              b.id = bufId ∨ b ∈ h1.buffers := fun b hb => Or.inr (List.mem_filter.mp hb).1
          have hsim := bufUpdateRefs_rcRel h bufId (h1.buffers.filter (fun b => b.id != bufId))
            hndBuf hbufLe hmemImp none (by intro _ hc; cases hc)
          rw [← h.buffersEq]
          exact ⟨_, rfl, hsim⟩
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases h1eq : (h1.getBufRefCount buf - count == 1) = true
          · simp only [h1eq, ↓reduceIte] at heval ⊢
            injection heval with hs
            subst hs
            have hndBuf := noDupBufIds_map_preserve_id (setBufferExclusive_id bufId true) h.wf1.noDupBuf
            have hbufLe : ∀ b ∈ HeapState.setBufferExclusive h1.buffers bufId true, b.id ≤ h1.nextId := by
              intro b hb
              unfold HeapState.setBufferExclusive at hb
              rw [List.mem_map] at hb
              rcases hb with ⟨a, ha, rfl⟩
              rw [setBufferExclusive_id]
              exact h.wf1.bufLeNext a ha
            have hmemImp : ∀ b ∈ HeapState.setBufferExclusive h1.buffers bufId true,
                b.id = bufId ∨ b ∈ h1.buffers := by
              intro b hb
              rcases mem_setBufferExclusive_imp hb with ⟨hid, _⟩ | ⟨_, hm⟩
              · exact Or.inl hid
              · exact Or.inr hm
            have hsim := bufUpdateRefs_rcRel h bufId (HeapState.setBufferExclusive h1.buffers bufId true)
              hndBuf hbufLe hmemImp none (by intro _ hc; cases hc)
            rw [← h.buffersEq]
            exact ⟨_, rfl, hsim⟩
          · simp only [h1eq, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            have hndBuf := noDupBufIds_map_preserve_id (setBufferExclusive_id bufId false) h.wf1.noDupBuf
            have hbufLe : ∀ b ∈ HeapState.setBufferExclusive h1.buffers bufId false, b.id ≤ h1.nextId := by
              intro b hb
              unfold HeapState.setBufferExclusive at hb
              rw [List.mem_map] at hb
              rcases hb with ⟨a, ha, rfl⟩
              rw [setBufferExclusive_id]
              exact h.wf1.bufLeNext a ha
            have hmemImp : ∀ b ∈ HeapState.setBufferExclusive h1.buffers bufId false,
                b.id = bufId ∨ b ∈ h1.buffers := by
              intro b hb
              rcases mem_setBufferExclusive_imp hb with ⟨hid, _⟩ | ⟨_, hm⟩
              · exact Or.inl hid
              · exact Or.inr hm
            by_cases h2eq : (h1.getBufRefCount buf - count == 2) = true
            · simp only [h2eq, ↓reduceIte] at heval ⊢
              injection heval with hs
              subst hs
              have hsim := bufUpdateRefs_rcRel h bufId (HeapState.setBufferExclusive h1.buffers bufId false)
                hndBuf hbufLe hmemImp none (by intro _ hc; cases hc)
              rw [← h.buffersEq]
              exact ⟨_, rfl, hsim⟩
            · simp only [h2eq, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              injection heval with hs
              subst hs
              have hge3 : h1.getBufRefCount buf - count ≥ 3 := by
                have hne0 : h1.getBufRefCount buf - count ≠ 0 := fun he => h0 (beq_iff_eq.mpr he)
                have hne1 : h1.getBufRefCount buf - count ≠ 1 := fun he => h1eq (beq_iff_eq.mpr he)
                have hne2 : h1.getBufRefCount buf - count ≠ 2 := fun he => h2eq (beq_iff_eq.mpr he)
                omega
              have hsim := bufUpdateRefs_rcRel h bufId (HeapState.setBufferExclusive h1.buffers bufId false)
                hndBuf hbufLe hmemImp (some (h1.getBufRefCount buf - count)) (by
                  intro r hr
                  injection hr with hreq
                  subst hreq
                  exact hge3)
              rw [← h.buffersEq]
              exact ⟨_, rfl, hsim⟩

theorem decRefValsFuel_mono (fuel1 : Nat) :
    ∀ k1 ≤ fuel1, ∀ k2, k1 ≤ k2 → ∀ st st' vs,
      HeapState.decRefValsFuel k1 st vs = .ok st' →
      HeapState.decRefValsFuel k2 st vs = .ok st' := by
  induction fuel1 with
  | zero =>
    intro k1 hk1 k2 _ st st' vs h
    have hk0 : k1 = 0 := Nat.le_zero.mp hk1
    subst hk0
    cases vs with
    | nil =>
      simp only [HeapState.decRefValsFuel] at h ⊢
      exact h
    | cons _ _ => simp [HeapState.decRefValsFuel] at h
  | succ n ih =>
    intro k1 hk1 k2 hk12 st st' vs h
    cases k1 with
    | zero =>
      cases vs with
      | nil =>
        simp only [HeapState.decRefValsFuel] at h ⊢
        exact h
      | cons _ _ => simp [HeapState.decRefValsFuel] at h
    | succ f1 =>
      cases k2 with
      | zero => omega
      | succ f2 =>
        cases vs with
        | nil =>
          simp only [HeapState.decRefValsFuel] at h ⊢
          exact h
        | cons v rest =>
          unfold HeapState.decRefValsFuel at h ⊢
          dsimp only at h ⊢
          cases v with
          | objPtr o =>
            dsimp only at h ⊢
            by_cases h0 : (st.getObjRefCount o == 0) = true
            · simp [h0] at h
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases h1 : (st.getObjRefCount o == 1) = true
              · simp only [h1, ↓reduceIte] at h ⊢
                cases f1 with
                | zero => simp at h
                | succ f1' =>
                  cases f2 with
                  | zero => omega
                  | succ f2' => exact ih f1' (by omega) f2' (by omega) _ _ _ h
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
                exact ih f1 (by omega) f2 (by omega) _ _ _ h
          | sarrayId b =>
            dsimp only at h ⊢
            cases hdb : st.decRefBuf b 1 with
            | error e => simp [hdb, Except.bind] at h
            | ok stb =>
              simp only [hdb, Except.bind] at h ⊢
              exact ih f1 (by omega) f2 (by omega) stb st' rest h
          | tuple xs =>
            dsimp only at h ⊢
            by_cases ho : (Val.tuple xs).owns = true
            · simp [ho] at h
            · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact ih f1 (by omega) f2 (by omega) st st' rest h
          | u64 _ | u256 _ | bool _ | unit | rawPtrId _ | storageMapId _ =>
            exact ih f1 (by omega) f2 (by omega) st st' rest h

theorem decRefValsFuel_rcRel_congr (exactBuf : Bool) (fuel : Nat) :
    ∀ k ≤ fuel, ∀ h1 h2 h1' vs,
      HeapRcRel exactBuf h1 h2 →
      HeapState.decRefValsFuel k h1 vs = .ok h1' →
      ∃ h2', HeapState.decRefValsFuel k h2 vs = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  induction fuel with
  | zero =>
    intro k hk h1 h2 h1' vs hsim h
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    cases vs with
    | nil =>
      simp only [HeapState.decRefValsFuel] at h ⊢
      injection h with hs
      subst hs
      exact ⟨h2, rfl, hsim⟩
    | cons _ _ => simp [HeapState.decRefValsFuel] at h
  | succ n ih =>
    intro k hk h1 h2 h1' vs hsim h
    cases k with
    | zero =>
      cases vs with
      | nil =>
        simp only [HeapState.decRefValsFuel] at h ⊢
        injection h with hs
        subst hs
        exact ⟨h2, rfl, hsim⟩
      | cons _ _ => simp [HeapState.decRefValsFuel] at h
    | succ f =>
      cases vs with
      | nil =>
        simp only [HeapState.decRefValsFuel] at h ⊢
        injection h with hs
        subst hs
        exact ⟨h2, rfl, hsim⟩
      | cons v rest =>
        unfold HeapState.decRefValsFuel at h ⊢
        dsimp only at h ⊢
        cases v with
        | objPtr o =>
          dsimp only at h ⊢
          rw [← hsim.getObjRefCount_eq o]
          by_cases h0 : (h1.getObjRefCount o == 0) = true
          · simp [h0] at h
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases h1rc : (h1.getObjRefCount o == 1) = true
            · simp only [h1rc, ↓reduceIte] at h ⊢
              cases f with
              | zero => simp at h
              | succ f' =>
                rw [← hsim.findHeapObj_eq o]
                exact ih f' (by omega) _ _ h1' _
                  (setObjRc_rcRel_congr hsim o 0 (Or.inl rfl)) h
            · simp only [h1rc, Bool.false_eq_true, ↓reduceIte] at h ⊢
              have hrcPos : h1.getObjRefCount o > 0 := by
                have hne : h1.getObjRefCount o ≠ 0 := by simpa [beq_iff_eq] using h0
                omega
              have hobjLe : o ≤ h1.nextId := by
                rw [getObjRefCount_eq_lookupRc] at hrcPos
                cases hl : lookupRc h1.refCounts true o with
                | none => simp [hl] at hrcPos
                | some r => exact hsim.wf1.objLeNext o r hl
              exact ih f (by omega) _ _ h1' rest
                (setObjRc_rcRel_congr hsim o (h1.getObjRefCount o - 1) (Or.inr hobjLe)) h
        | sarrayId b =>
          dsimp only at h ⊢
          cases hdb : h1.decRefBuf b 1 with
          | error e => simp [hdb, Except.bind] at h
          | ok stb1 =>
            simp only [hdb, Except.bind] at h
            obtain ⟨stb2, hdb2, hsimB⟩ := decRefBuf_rcRel_congr hsim b 1 hdb
            simp only [hdb2, Except.bind]
            exact ih f (by omega) stb1 stb2 h1' rest hsimB h
        | tuple xs =>
          dsimp only at h ⊢
          by_cases ho : (Val.tuple xs).owns = true
          · simp [ho] at h
          · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact ih f (by omega) h1 h2 h1' rest hsim h
        | u64 _ | u256 _ | bool _ | unit | rawPtrId _ | storageMapId _ =>
          exact ih f (by omega) h1 h2 h1' rest hsim h

theorem decRefObj_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (objId count : Nat)
    (heval : h1.decRefObj objId count = .ok h1') :
    ∃ h2', h2.decRefObj objId count = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.decRefObj HeapState.decRefObjFuel at heval ⊢
  rw [← h.getObjRefCount_eq objId]
  by_cases hbad : (h1.getObjRefCount objId == 0 || count > h1.getObjRefCount objId) = true
  · simp [hbad] at heval
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hc0 : (count == 0) = true
    · simp only [hc0, ↓reduceIte] at heval ⊢
      injection heval with hs
      subst hs
      exact ⟨h2, rfl, h⟩
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      have hrcPos : h1.getObjRefCount objId > 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
        omega
      have hobjLe : objId ≤ h1.nextId := by
        rw [getObjRefCount_eq_lookupRc] at hrcPos
        cases hl : lookupRc h1.refCounts true objId with
        | none => simp [hl] at hrcPos
        | some r => exact h.wf1.objLeNext objId r hl
      by_cases hlt : count < h1.getObjRefCount objId
      · simp only [hlt, ↓reduceIte] at heval ⊢
        injection heval with hs
        subst hs
        exact ⟨_, rfl, setObjRc_rcRel_congr h objId (h1.getObjRefCount objId - count) (Or.inr hobjLe)⟩
      · simp only [hlt, ↓reduceIte] at heval ⊢
        have hsim1 := setObjRc_rcRel_congr h objId 1 (Or.inr hobjLe)
        obtain ⟨h2', hev2, hsim'⟩ :=
          decRefValsFuel_rcRel_congr exactBuf h1.releaseFuelBound h1.releaseFuelBound (Nat.le_refl _)
            (h1.setObjRc objId 1) (h2.setObjRc objId 1) h1' [.objPtr objId] hsim1 heval
        have hev2' := decRefValsFuel_mono h1.releaseFuelBound h1.releaseFuelBound (Nat.le_refl _)
          h2.releaseFuelBound h.releaseFuelBound_le (h2.setObjRc objId 1) h2' [.objPtr objId] hev2
        exact ⟨h2', hev2', hsim'⟩

theorem evalIncRef_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (env : VarEnv) (v : VarId) (cnt : Nat)
    (heval : h1.evalIncRef env v cnt = .ok h1') :
    ∃ h2', h2.evalIncRef env v cnt = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.evalIncRef at heval ⊢
  cases hv : env v with
  | none => simp [hv] at heval
  | some val =>
    simp only [hv] at heval ⊢
    cases val with
    | sarrayId bid => exact incRefBuf_rcRel_congr h bid cnt heval
    | objPtr oid => exact incRefObj_rcRel_congr h oid cnt heval
    | _ =>
      injection heval with hs
      subst hs
      exact ⟨h2, rfl, h⟩

theorem evalDecRef_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (env : VarEnv) (v : VarId) (cnt : Nat)
    (heval : h1.evalDecRef env v cnt = .ok h1') :
    ∃ h2', h2.evalDecRef env v cnt = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.evalDecRef at heval ⊢
  cases hv : env v with
  | none => simp [hv] at heval
  | some val =>
    simp only [hv] at heval ⊢
    cases val with
    | sarrayId bid => exact decRefBuf_rcRel_congr h bid cnt heval
    | objPtr oid => exact decRefObj_rcRel_congr h oid cnt heval
    | _ =>
      injection heval with hs
      subst hs
      exact ⟨h2, rfl, h⟩

theorem allocHeapCtor_rcRel_congr {exactBuf : Bool} {h1 h2 : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (tag : Nat) (objs scalars : List Val) :
    (h1.allocHeapCtor tag objs scalars).1 = (h2.allocHeapCtor tag objs scalars).1 ∧
    HeapRcRel exactBuf (h1.allocHeapCtor tag objs scalars).2 (h2.allocHeapCtor tag objs scalars).2 := by
  unfold HeapState.allocHeapCtor
  dsimp only
  refine ⟨by rw [h.nextIdEq], ?_⟩
  have hwfBump : ∀ (st : HeapState), HeapIdsWF st →
      HeapIdsWF { st with
        nextId := st.nextId + 1
        refCounts := (true, st.nextId + 1, 1) :: st.refCounts.filter (fun x => !x.1 || x.2.1 != st.nextId + 1)
        heapObjs := { id := st.nextId + 1, tag := tag, objFields := objs, scalarFields := scalars } ::
          st.heapObjs.filter (fun o => o.id != st.nextId + 1) } := by
    intro st hwf
    have hfiltNd := noDupRcKeys_filter (p := fun x => !x.1 || x.2.1 != st.nextId + 1) hwf.noDupRc
    have hnone : lookupRc (st.refCounts.filter (fun x => !x.1 || x.2.1 != st.nextId + 1)) true (st.nextId + 1) = none := by
      apply lookupRc_filter_none_of_disjoint
      intro ⟨b, i, _⟩ hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      simp [hx.1, hx.2]
    refine ⟨⟨hnone, hfiltNd⟩, hwf.noDupBuf,
      fun b hb => Nat.le_trans (hwf.bufLeNext b hb) (Nat.le_succ _), ?_, ?_⟩
    · intro id rc hr
      simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and] at hr
      by_cases heq : (st.nextId + 1 == id) = true
      · have hid : st.nextId + 1 = id := beq_iff_eq.mp heq
        subst hid
        exact Nat.le_refl _
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr
        have hne : id ≠ st.nextId + 1 := fun h => by
          subst h
          simp at heq
        have hsame :
            lookupRc (st.refCounts.filter (fun x => !x.1 || x.2.1 != st.nextId + 1)) true id =
              lookupRc st.refCounts true id := by
          apply lookupRc_filter_of_pred
          intro ⟨b, i, _⟩ hx
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.1, hx.2, hne]
        rw [hsame] at hr
        exact Nat.le_trans (hwf.objLeNext id rc hr) (Nat.le_succ _)
    · intro b hb hex rc hr
      rw [lookupRc_cons_true_false] at hr
      have hfs : lookupRc (st.refCounts.filter (fun x => !x.1 || x.2.1 != st.nextId + 1)) false b.id =
          lookupRc st.refCounts false b.id := by
        apply lookupRc_filter_of_pred
        intro ⟨b', _, _⟩ hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        simp [hx.1]
      rw [hfs] at hr
      exact hwf.bufRcWF b hb hex rc hr
  have hfalseSame : ∀ (st : HeapState) (id : Nat),
      lookupRc ((true, st.nextId + 1, 1) :: st.refCounts.filter (fun x => !x.1 || x.2.1 != st.nextId + 1)) false id =
        lookupRc st.refCounts false id := by
    intro st id
    rw [lookupRc_cons_true_false]
    apply lookupRc_filter_of_pred
    intro ⟨b, _, _⟩ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp [hx.1]
  refine ⟨h.buffersEq, by rw [h.nextIdEq], h.storageMapsEq, by rw [h.nextIdEq, h.heapObjsEq],
    hwfBump h1 h.wf1, hwfBump h2 h.wf2, ?_, ?_, ?_, ?_⟩
  · intro id
    rw [← h.nextIdEq]
    simp only [lookupRc_cons, beq_self_eq_true, Bool.true_and]
    by_cases heq : (h1.nextId + 1 == id) = true
    · simp only [heq, ↓reduceIte]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hne : id ≠ h1.nextId + 1 := fun h => by
        subst h
        simp at heq
      rw [lookupRc_filter_of_pred, lookupRc_filter_of_pred, h.objRcEq]
      · intro ⟨b, i, _⟩ hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        simp [hx.1, hx.2, hne]
      · intro ⟨b, i, _⟩ hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        simp [hx.1, hx.2, hne]
  · intro b hb
    rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc, hfalseSame, hfalseSame]
    have hbuf := h.bufRcEq b hb
    rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc] at hbuf
    exact hbuf
  · intro id hne
    rw [hfalseSame] at hne ⊢
    exact h.bufKeySub id hne
  · intro hex id
    rw [hfalseSame, hfalseSame]
    exact h.bufExact hex id

theorem delObjShell_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (objId : Nat)
    (heval : h1.delObjShell objId = .ok h1') :
    ∃ h2', h2.delObjShell objId = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.delObjShell HeapState.mutateHeapObjExclusive at heval ⊢
  rw [← h.liveHeapObj_eq objId, ← h.getObjRefCount_eq objId]
  cases hlo : h1.liveHeapObj objId with
  | error e => simp [hlo, bind, Except.bind] at heval
  | ok o =>
    simp only [hlo, bind, Except.bind, pure, Except.pure] at heval ⊢
    by_cases hrc : (h1.getObjRefCount objId != 1) = true
    · simp [hrc, throw, throwThe, MonadExceptOf.throw] at heval
    · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      injection heval with hs
      subst hs
      have hset := setObjRc_rcRel_congr h objId 0 (Or.inl rfl)
      simp only [HeapState.setObjRc, beq_self_eq_true, ↓reduceIte] at hset
      exact ⟨_, rfl, hset⟩

theorem mutateHeapObjExclusive_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (objId : Nat) (f : HeapObj → Except UBError HeapObj)
    (heval : h1.mutateHeapObjExclusive objId f = .ok h1') :
    ∃ h2', h2.mutateHeapObjExclusive objId f = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.mutateHeapObjExclusive at heval ⊢
  rw [← h.liveHeapObj_eq objId, ← h.getObjRefCount_eq objId]
  cases hlo : h1.liveHeapObj objId with
  | error e => simp [hlo, bind, Except.bind] at heval
  | ok o =>
    simp only [hlo, bind, Except.bind, pure, Except.pure] at heval ⊢
    by_cases hrc : (h1.getObjRefCount objId != 1) = true
    · simp [hrc, throw, throwThe, MonadExceptOf.throw] at heval
    · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      cases hf : f o with
      | error e => simp [hf] at heval
      | ok o' =>
        simp only [hf] at heval ⊢
        injection heval with hs
        subst hs
        refine ⟨_, rfl, ⟨h.buffersEq, h.nextIdEq, h.storageMapsEq, by rw [h.heapObjsEq],
          ⟨h.wf1.noDupRc, h.wf1.noDupBuf, h.wf1.bufLeNext, h.wf1.objLeNext, h.wf1.bufRcWF⟩,
          ⟨h.wf2.noDupRc, h.wf2.noDupBuf, h.wf2.bufLeNext, h.wf2.objLeNext, h.wf2.bufRcWF⟩,
          h.objRcEq, h.bufRcEq, h.bufKeySub, h.bufExact⟩⟩

theorem ensureExclusive_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (bid : Nat)
    (heval : h1.ensureExclusive bid = .ok h1') :
    ∃ h2', h2.ensureExclusive bid = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.ensureExclusive at heval ⊢
  rw [← h.findBuffer_eq bid]
  cases hfb : h1.findBuffer bid with
  | none => simp [hfb] at heval
  | some _ =>
    simp only [hfb] at heval ⊢
    injection heval with hs
    subst hs
    have hnd1 := noDupBufIds_map_preserve_id (setBufferExclusive_id bid true) h.wf1.noDupBuf
    have hnd2 := noDupBufIds_map_preserve_id (setBufferExclusive_id bid true) h.wf2.noDupBuf
    have hle1 : ∀ b ∈ h1.buffers.map (fun b => if b.id == bid then { b with exclusive := true } else b),
        b.id ≤ h1.nextId := by
      intro b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩
      rw [setBufferExclusive_id]
      exact h.wf1.bufLeNext a ha
    have hle2 : ∀ b ∈ h2.buffers.map (fun b => if b.id == bid then { b with exclusive := true } else b),
        b.id ≤ h2.nextId := by
      rw [← h.buffersEq, ← h.nextIdEq]
      exact hle1
    have hrcwf : ∀ (st : HeapState), HeapIdsWF st →
        ∀ b ∈ st.buffers.map (fun b => if b.id == bid then { b with exclusive := true } else b),
          b.exclusive = false → ∀ rc, lookupRc st.refCounts false b.id = some rc → rc ≥ 3 := by
      intro st hwf b hb hex rc hr
      rw [List.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩
      by_cases heq : (a.id == bid) = true
      · simp [heq] at hex
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hex hr
        exact hwf.bufRcWF a ha hex rc hr
    refine ⟨_, rfl, ⟨by rw [h.buffersEq], h.nextIdEq, h.storageMapsEq, h.heapObjsEq,
      ⟨h.wf1.noDupRc, hnd1, hle1, h.wf1.objLeNext, hrcwf h1 h.wf1⟩,
      ⟨h.wf2.noDupRc, hnd2, hle2, h.wf2.objLeNext, hrcwf h2 h.wf2⟩,
      h.objRcEq, ?_, h.bufKeySub, h.bufExact⟩⟩
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    by_cases heq : (a.id == bid) = true
    · simp only [heq, ↓reduceIte, HeapState.getBufRefCount]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hbuf := h.bufRcEq a ha
      rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc] at hbuf ⊢
      exact hbuf

theorem writeElemExclusive_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (bid idx : Nat) (val : UInt64)
    (heval : h1.writeElemExclusive bid idx val = .ok h1') :
    ∃ h2', h2.writeElemExclusive bid idx val = .ok h2' ∧ HeapRcRel exactBuf h1' h2' := by
  unfold HeapState.writeElemExclusive at heval ⊢
  rw [← h.findBuffer_eq bid]
  cases hfb : h1.findBuffer bid with
  | none => simp [hfb] at heval
  | some buf =>
    simp only [hfb] at heval ⊢
    by_cases hex : (!buf.exclusive) = true
    · simp [hex] at heval
    · simp only [hex, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases hlt : idx < buf.data.size
      · simp only [hlt] at heval ⊢
        injection heval with hs
        subst hs
        have hid : ∀ b : ArrayBuffer,
            (if b.id == bid then { b with data := b.data.set! idx val } else b).id = b.id := by
          intro b
          cases (b.id == bid) <;> rfl
        have hnd1 := noDupBufIds_map_preserve_id hid h.wf1.noDupBuf
        have hnd2 := noDupBufIds_map_preserve_id hid h.wf2.noDupBuf
        have hle1 : ∀ b ∈ h1.buffers.map (fun b => if b.id == bid then { b with data := b.data.set! idx val } else b),
            b.id ≤ h1.nextId := by
          intro b hb
          rw [List.mem_map] at hb
          rcases hb with ⟨a, ha, rfl⟩
          rw [hid]
          exact h.wf1.bufLeNext a ha
        have hle2 : ∀ b ∈ h2.buffers.map (fun b => if b.id == bid then { b with data := b.data.set! idx val } else b),
            b.id ≤ h2.nextId := by
          rw [← h.buffersEq, ← h.nextIdEq]
          exact hle1
        have hrcwf : ∀ (st : HeapState), HeapIdsWF st →
            ∀ b ∈ st.buffers.map (fun b => if b.id == bid then { b with data := b.data.set! idx val } else b),
              b.exclusive = false → ∀ rc, lookupRc st.refCounts false b.id = some rc → rc ≥ 3 := by
          intro st hwf b hb hex rc hr
          rw [List.mem_map] at hb
          rcases hb with ⟨a, ha, rfl⟩
          by_cases heq : (a.id == bid) = true
          · simp only [heq, ↓reduceIte] at hex hr
            exact hwf.bufRcWF a ha hex rc hr
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hex hr
            exact hwf.bufRcWF a ha hex rc hr
        refine ⟨_, rfl, ⟨by rw [h.buffersEq], h.nextIdEq, h.storageMapsEq, h.heapObjsEq,
          ⟨h.wf1.noDupRc, hnd1, hle1, h.wf1.objLeNext, hrcwf h1 h.wf1⟩,
          ⟨h.wf2.noDupRc, hnd2, hle2, h.wf2.objLeNext, hrcwf h2 h.wf2⟩,
          h.objRcEq, ?_, h.bufKeySub, h.bufExact⟩⟩
        intro b hb
        rw [List.mem_map] at hb
        rcases hb with ⟨a, ha, rfl⟩
        have hbuf := h.bufRcEq a ha
        rw [getBufRefCount_eq_lookupRc, getBufRefCount_eq_lookupRc] at hbuf ⊢
        by_cases heq : (a.id == bid) = true
        · simp only [heq, ↓reduceIte]
          exact hbuf
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          exact hbuf
      · simp [hlt] at heval

theorem evalExpr_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (env : VarEnv) (e : LNIRExpr) (v : Val)
    (heval : evalExpr env h1 e = .ok (v, h1')) :
    ∃ h2', evalExpr env h2 e = .ok (v, h2') ∧ HeapRcRel exactBuf h1' h2' := by
  cases e with
  | scalar se =>
    simp only [evalExpr] at heval ⊢
    cases hs : evalScalarExpr env se with
    | error _ => simp [hs] at heval
    | ok w =>
      simp only [hs] at heval ⊢
      injection heval with hp
      injection hp with hvw hst
      subst hvw
      subst hst
      exact ⟨h2, rfl, h⟩
  | constU256 w =>
    simp only [evalExpr] at heval ⊢
    injection heval with hp
    injection hp with hvw hst
    subst hvw
    subst hst
    exact ⟨h2, rfl, h⟩
  | mulDivDown a b d | mulDivUp a b d =>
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
          | some ua =>
            cases htb : vb.toU256? with
            | none => simp [hta, htb] at heval
            | some ub =>
              cases htd : vd.toU256? with
              | none => simp [hta, htb, htd] at heval
              | some ud =>
                simp only [hta, htb, htd] at heval ⊢
                by_cases hz : (ud == UInt256.zero) = true
                · simp [hz] at heval
                · simp only [hz, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                  split at heval
                  · injection heval with hp
                    injection hp with hvw hst
                    subst hvw
                    subst hst
                    exact ⟨h2, rfl, h⟩
                  · contradiction
  | storageLoad m s =>
    simp only [evalExpr] at heval ⊢
    unfold HeapState.storageLoad at heval ⊢
    rw [h.storageMapsEq] at heval
    cases hm : env m with
    | none => simp [hm] at heval
    | some vm =>
      cases hs : env s with
      | none => simp [hm, hs] at heval
      | some vs =>
        simp only [hm, hs] at heval ⊢
        cases vm with
        | storageMapId mid =>
          cases hvs : vs.toU256? with
          | none => simp [hvs] at heval
          | some sl =>
            simp only [hvs] at heval ⊢
            injection heval with hp
            injection hp with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, h⟩
        | _ => simp at heval
  | storageStore m s x =>
    simp only [evalExpr] at heval ⊢
    cases hm : env m with
    | none => simp [hm] at heval
    | some vm =>
      cases hs : env s with
      | none => simp [hm, hs] at heval
      | some vs =>
        cases hx : env x with
        | none => simp [hm, hs, hx] at heval
        | some vx =>
          simp only [hm, hs, hx] at heval ⊢
          cases vm with
          | storageMapId mid =>
            cases hvs : vs.toU256? with
            | none => simp [hvs] at heval
            | some sl =>
              cases hvx : vx.toU256? with
              | none => simp [hvs, hvx] at heval
              | some xv =>
                simp only [hvs, hvx] at heval ⊢
                injection heval with hp
                injection hp with hvw hst
                subst hvw
                subst hst
                refine ⟨_, rfl, ?_⟩
                unfold HeapState.storageStore
                rw [← h.storageMapsEq]
                cases h1.storageMaps.find? _ with
                | some _ =>
                  exact ⟨h.buffersEq, h.nextIdEq, rfl, h.heapObjsEq,
                    ⟨h.wf1.noDupRc, h.wf1.noDupBuf, h.wf1.bufLeNext, h.wf1.objLeNext, h.wf1.bufRcWF⟩,
                    ⟨h.wf2.noDupRc, h.wf2.noDupBuf, h.wf2.bufLeNext, h.wf2.objLeNext, h.wf2.bufRcWF⟩,
                    h.objRcEq, h.bufRcEq, h.bufKeySub, h.bufExact⟩
                | none =>
                  exact ⟨h.buffersEq, h.nextIdEq, rfl, h.heapObjsEq,
                    ⟨h.wf1.noDupRc, h.wf1.noDupBuf, h.wf1.bufLeNext, h.wf1.objLeNext, h.wf1.bufRcWF⟩,
                    ⟨h.wf2.noDupRc, h.wf2.noDupBuf, h.wf2.bufLeNext, h.wf2.objLeNext, h.wf2.bufRcWF⟩,
                    h.objRcEq, h.bufRcEq, h.bufKeySub, h.bufExact⟩
          | _ => simp at heval
  | mkTuple fs =>
    simp only [evalExpr] at heval ⊢
    cases hf : evalVarList env fs with
    | error _ => simp [hf] at heval
    | ok _ =>
      simp only [hf] at heval ⊢
      injection heval with hp
      injection hp with hvw hst
      subst hvw
      subst hst
      exact ⟨h2, rfl, h⟩
  | projTuple tv idx =>
    simp only [evalExpr] at heval ⊢
    cases ht : env tv with
    | none => simp [ht] at heval
    | some vt =>
      simp only [ht] at heval ⊢
      cases vt with
      | tuple vs =>
        cases hg : vs[idx]? with
        | none => simp [hg] at heval
        | some w =>
          simp only [hg] at heval ⊢
          injection heval with hp
          injection hp with hvw hst
          subst hvw
          subst hst
          exact ⟨h2, rfl, h⟩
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
          injection heval with hp
          injection hp with hvw hst
          subst hvw
          subst hst
          exact ⟨h2, rfl, h⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hbad : (!ovs.all Val.wfField) = true
          · simp [hbad] at heval
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            obtain ⟨hid, hsim⟩ := allocHeapCtor_rcRel_congr h tag ovs svs
            cases ha1 : h1.allocHeapCtor tag ovs svs with
            | mk oid1 st1' =>
              cases ha2 : h2.allocHeapCtor tag ovs svs with
              | mk oid2 st2' =>
                rw [ha1] at heval hid hsim
                rw [ha2] at hid hsim
                dsimp only at heval hid hsim ⊢
                injection heval with hp
                injection hp with hvw hst
                subst hvw
                subst hst
                exact ⟨st2', by rw [hid], hsim⟩
  | ctorGetObj cv idx =>
    simp only [evalExpr, evalCtorGet] at heval ⊢
    cases hc : env cv with
    | none => simp [hc] at heval
    | some val =>
      simp only [hc] at heval ⊢
      cases val with
      | objPtr oid =>
        have hloEq := h.liveHeapObj_eq oid
        cases hlo : h1.liveHeapObj oid with
        | error _ => simp [hlo, Except.bind] at heval
        | ok o =>
          rw [hlo] at hloEq
          simp only [hlo, ← hloEq, Except.bind, ↓reduceIte] at heval ⊢
          cases hg : o.objFields[idx]? with
          | none => simp [hg] at heval
          | some w =>
            simp only [hg] at heval ⊢
            injection heval with hp
            injection hp with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, h⟩
      | tuple xs =>
        cases xs with
        | nil => simp at heval
        | cons _ vals =>
          cases hg : vals[idx]? with
          | none => simp [hg] at heval
          | some w =>
            simp only [hg] at heval ⊢
            injection heval with hp
            injection hp with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, h⟩
      | _ => simp at heval
  | ctorGetScalar cv idx sty =>
    simp only [evalExpr, evalCtorGet] at heval ⊢
    cases hc : env cv with
    | none => simp [hc] at heval
    | some val =>
      simp only [hc] at heval ⊢
      cases val with
      | objPtr oid =>
        have hloEq := h.liveHeapObj_eq oid
        cases hlo : h1.liveHeapObj oid with
        | error _ => simp [hlo, Except.bind] at heval
        | ok o =>
          rw [hlo] at hloEq
          simp only [hlo, ← hloEq, Except.bind, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          cases hg : o.scalarFields[idx]? with
          | none => simp [hg] at heval
          | some w =>
            simp only [hg] at heval ⊢
            injection heval with hp
            injection hp with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, h⟩
      | tuple xs =>
        cases xs with
        | nil => simp at heval
        | cons _ vals =>
          cases hg : vals[idx]? with
          | none => simp [hg] at heval
          | some w =>
            simp only [hg] at heval ⊢
            injection heval with hp
            injection hp with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, h⟩
      | _ => simp at heval
  | boxScalar x ty =>
    simp only [evalExpr] at heval ⊢
    cases hx : env x with
    | none => simp [hx] at heval
    | some vx =>
      simp only [hx] at heval ⊢
      injection heval with hp
      injection hp with hvw hst
      subst hvw
      subst hst
      exact ⟨h2, rfl, h⟩
  | unboxScalar x ty =>
    simp only [evalExpr] at heval ⊢
    cases hx : env x with
    | none => simp [hx] at heval
    | some vx =>
      simp only [hx] at heval ⊢
      injection heval with hp
      injection hp with hvw hst
      subst hvw
      subst hst
      exact ⟨h2, rfl, h⟩
  | sarrayLen av =>
    simp only [evalExpr] at heval ⊢
    cases ha : env av with
    | none => simp [ha] at heval
    | some va =>
      simp only [ha] at heval ⊢
      cases va with
      | sarrayId bid =>
        have hfbEq := h.findBuffer_eq bid
        cases hfb : h1.findBuffer bid with
        | none => simp [hfb] at heval
        | some buf =>
          rw [hfb] at hfbEq
          simp only [hfb, ← hfbEq] at heval ⊢
          injection heval with hp
          injection hp with hvw hst
          subst hvw
          subst hst
          exact ⟨h2, rfl, h⟩
      | _ => simp at heval
  | isExclusive av =>
    simp only [evalExpr] at heval ⊢
    cases ha : env av with
    | none => simp [ha] at heval
    | some va =>
      simp only [ha] at heval ⊢
      cases va with
      | sarrayId bid =>
        have hfbEq := h.findBuffer_eq bid
        cases hfb : h1.findBuffer bid with
        | none => simp [hfb] at heval
        | some buf =>
          rw [hfb] at hfbEq
          simp only [hfb, ← hfbEq] at heval ⊢
          injection heval with hp
          injection hp with hvw hst
          subst hvw
          subst hst
          exact ⟨h2, rfl, h⟩
      | objPtr oid =>
        dsimp only at heval ⊢
        rw [← h.getObjRefCount_eq oid]
        by_cases hrc0 : (h1.getObjRefCount oid == 0) = true
        · simp [hrc0] at heval
        · simp only [hrc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          injection heval with hp
          injection hp with hvw hst
          subst hvw
          subst hst
          exact ⟨h2, rfl, h⟩
      | _ =>
        injection heval with hp
        injection hp with hvw hst
        subst hvw
        subst hst
        exact ⟨h2, rfl, h⟩
  | sarrayEnsureExclusive av _ =>
    simp only [evalExpr] at heval ⊢
    cases ha : env av with
    | none => simp [ha] at heval
    | some va =>
      simp only [ha] at heval ⊢
      cases va with
      | sarrayId bid =>
        cases hee : h1.ensureExclusive bid with
        | error _ => simp [hee] at heval
        | ok st1 =>
          simp only [hee] at heval
          injection heval with hp
          injection hp with hvw hst
          subst hvw
          subst hst
          obtain ⟨st2, hee2, hsim'⟩ := ensureExclusive_rcRel_congr h bid hee
          simp only [hee2]
          exact ⟨st2, rfl, hsim'⟩
      | _ => simp at heval
  | sarrayDataPtr av _ =>
    simp only [evalExpr] at heval ⊢
    cases ha : env av with
    | none => simp [ha] at heval
    | some va =>
      simp only [ha] at heval ⊢
      cases va with
      | sarrayId bid =>
        dsimp only at heval ⊢
        have hfbEq := h.findBuffer_eq bid
        cases hfb : h1.findBuffer bid with
        | none => simp [hfb] at heval
        | some buf =>
          rw [hfb] at hfbEq
          simp only [hfb, ← hfbEq] at heval ⊢
          by_cases hex : buf.exclusive = true
          · simp only [hex, ↓reduceIte] at heval ⊢
            injection heval with hp
            injection hp with hvw hst
            subst hvw
            subst hst
            exact ⟨h2, rfl, h⟩
          · simp [hex] at heval
      | rawPtrId bid =>
        dsimp only at heval ⊢
        injection heval with hp
        injection hp with hvw hst
        subst hvw
        subst hst
        exact ⟨h2, rfl, h⟩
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
            have hfbEq := h.findBuffer_eq bid
            cases hfb : h1.findBuffer bid with
            | none => simp [hfb] at heval
            | some buf =>
              rw [hfb] at hfbEq
              simp only [hfb, ← hfbEq] at heval ⊢
              by_cases hlt : idx.toNat < buf.data.size
              · simp only [hlt] at heval ⊢
                injection heval with hp
                injection hp with hvw hst
                subst hvw
                subst hst
                exact ⟨h2, rfl, h⟩
              · simp [hlt] at heval
          | _ => simp at heval
        | _ => simp at heval
  | sarraySet av iv vv ety =>
    simp only [evalExpr] at heval ⊢
    cases ha : env av with
    | none => simp [ha] at heval
    | some va =>
      cases hi : env iv with
      | none => simp [ha, hi] at heval
      | some vi =>
        cases hv : env vv with
        | none => simp [ha, hi, hv] at heval
        | some vv' =>
          simp only [ha, hi, hv] at heval ⊢
          cases va with
          | sarrayId bid =>
            cases vi with
            | u64 idx =>
              cases vv' with
              | u64 uval =>
                dsimp only at heval ⊢
                cases hee : h1.ensureExclusive bid with
                | error _ => simp [hee] at heval
                | ok st1e =>
                  simp only [hee] at heval
                  obtain ⟨st2e, hee2, hsimE⟩ := ensureExclusive_rcRel_congr h bid hee
                  simp only [hee2]
                  cases hwe : st1e.writeElemExclusive bid idx.toNat (maskElemVal ety uval) with
                  | error _ => simp [hwe] at heval
                  | ok st1 =>
                    simp only [hwe] at heval
                    injection heval with hp
                    injection hp with hvw hst
                    subst hvw
                    subst hst
                    obtain ⟨st2, hwe2, hsim'⟩ := writeElemExclusive_rcRel_congr hsimE bid idx.toNat (maskElemVal ety uval) hwe
                    simp only [hwe2]
                    exact ⟨st2, rfl, hsim'⟩
              | _ => simp at heval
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
            have hfbEq := h.findBuffer_eq bid
            cases hfb : h1.findBuffer bid with
            | none => simp [hfb] at heval
            | some buf =>
              rw [hfb] at hfbEq
              simp only [hfb, ← hfbEq] at heval ⊢
              by_cases hlt : idx.toNat < buf.data.size
              · simp only [hlt] at heval ⊢
                injection heval with hp
                injection hp with hvw hst
                subst hvw
                subst hst
                exact ⟨h2, rfl, h⟩
              · simp [hlt] at heval
          | _ => simp at heval
        | _ => simp at heval
  | call fn args retTy isExt =>
    simp only [evalExpr] at heval ⊢
    cases hargs : evalVarList env args with
    | error _ => simp [hargs] at heval
    | ok argVals =>
      simp only [hargs] at heval ⊢
      by_cases hext : isExt = true
      · simp [hext] at heval
      · simp only [hext, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases hf1 : (fn == "lean_native_box_u64" || fn == "lean_native_unbox_u64") = true
        · simp only [hf1, ↓reduceIte] at heval ⊢
          cases argVals with
          | cons a rest =>
            cases rest with
            | nil =>
              injection heval with hp
              injection hp with hvw hst
              subst hvw
              subst hst
              exact ⟨h2, rfl, h⟩
            | cons _ _ => simp at heval
          | nil => simp at heval
        · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hf3 : (fn == "lean_native_ensure_exclusive") = true
          · simp only [hf3, ↓reduceIte] at heval ⊢
            cases argVals with
            | cons a rest =>
              cases rest with
              | nil =>
                cases a with
                | sarrayId bid =>
                  cases hee : h1.ensureExclusive bid with
                  | error _ => simp [hee] at heval
                  | ok st1 =>
                    simp only [hee] at heval
                    injection heval with hp
                    injection hp with hvw hst
                    subst hvw
                    subst hst
                    obtain ⟨st2, hee2, hsim'⟩ := ensureExclusive_rcRel_congr h bid hee
                    simp only [hee2]
                    exact ⟨st2, rfl, hsim'⟩
                | _ =>
                  injection heval with hp
                  injection hp with hvw hst
                  subst hvw
                  subst hst
                  exact ⟨h2, rfl, h⟩
              | cons _ _ => simp at heval
            | nil => simp at heval
          · simp only [hf3, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            by_cases hf4 : (fn == "lean_native_sarray_len") = true
            · simp only [hf4, ↓reduceIte] at heval ⊢
              cases argVals with
              | cons a rest =>
                cases rest with
                | nil =>
                  cases a with
                  | sarrayId bid =>
                    have hfbEq := h.findBuffer_eq bid
                    cases hfb : h1.findBuffer bid with
                    | none => simp [hfb] at heval
                    | some _ =>
                      rw [hfb] at hfbEq
                      simp only [hfb, ← hfbEq] at heval ⊢
                      injection heval with hp
                      injection hp with hvw hst
                      subst hvw
                      subst hst
                      exact ⟨h2, rfl, h⟩
                  | _ => simp at heval
                | cons _ _ => simp at heval
              | nil => simp at heval
            · simp only [hf4, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              by_cases hf5 : (fn == "lean_mark_mt") = true
              · simp only [hf5, ↓reduceIte] at heval ⊢
                cases argVals with
                | cons a rest =>
                  cases rest with
                  | nil =>
                    cases a with
                    | sarrayId bid =>
                      have hfbEq := h.findBuffer_eq bid
                      cases hfb : h1.findBuffer bid with
                      | none => simp [hfb] at heval
                      | some _ =>
                        rw [hfb] at hfbEq
                        simp only [hfb, ← hfbEq] at heval ⊢
                        injection heval with hp
                        injection hp with hvw hst
                        subst hvw
                        subst hst
                        exact ⟨h2, rfl, h⟩
                    | objPtr oid =>
                      dsimp only at heval ⊢
                      rw [← h.getObjRefCount_eq oid]
                      by_cases hrc0 : (h1.getObjRefCount oid == 0) = true
                      · simp [hrc0] at heval
                      · simp only [hrc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                        injection heval with hp
                        injection hp with hvw hst
                        subst hvw
                        subst hst
                        exact ⟨h2, rfl, h⟩
                    | _ =>
                      injection heval with hp
                      injection hp with hvw hst
                      subst hvw
                      subst hst
                      exact ⟨h2, rfl, h⟩
                  | cons _ _ => simp at heval
                | nil => simp at heval
              · simp only [hf5, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                by_cases hf6 : (fn == "lean_native_ctor_set" || fn == "lean_native_ctor_set_scalar") = true
                · simp only [hf6, ↓reduceIte] at heval ⊢
                  cases argVals with
                  | cons a1 r1 =>
                    cases r1 with
                    | cons a2 r2 =>
                      cases r2 with
                      | cons a3 r3 =>
                        cases r3 with
                        | nil =>
                          cases a1 with
                          | objPtr oid =>
                            cases a2 with
                            | u64 idx =>
                              dsimp only at heval ⊢
                              cases hm : h1.writeHeapObjFieldExclusive oid idx.toNat a3 (fn == "lean_native_ctor_set") with
                              | error _ => simp [hm, Except.map] at heval
                              | ok st1 =>
                                simp only [hm, Except.map] at heval
                                injection heval with hp
                                injection hp with hvw hst
                                subst hvw
                                subst hst
                                have hmc := mutateHeapObjExclusive_rcRel_congr h oid _ hm
                                obtain ⟨st2, hm2, hsim'⟩ := hmc
                                change h2.writeHeapObjFieldExclusive oid idx.toNat a3 (fn == "lean_native_ctor_set") = .ok st2 at hm2
                                simp only [hm2, Except.map]
                                exact ⟨st2, rfl, hsim'⟩
                            | _ => simp at heval
                          | _ => simp at heval
                        | cons _ _ => simp at heval
                      | nil => simp at heval
                    | nil => simp at heval
                  | nil => simp at heval
                · simp only [hf6, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                  by_cases hf7 : (fn == "lean_native_ctor_set_tag") = true
                  · simp only [hf7, ↓reduceIte] at heval ⊢
                    cases argVals with
                    | cons a1 r1 =>
                      cases r1 with
                      | cons a2 r2 =>
                        cases r2 with
                        | nil =>
                          cases a1 with
                          | objPtr oid =>
                            cases a2 with
                            | u64 tag =>
                              dsimp only at heval ⊢
                              unfold HeapState.setHeapObjTagExclusive at heval ⊢
                              cases hm : h1.mutateHeapObjExclusive oid (fun o => .ok { o with tag := tag.toNat }) with
                              | error _ => simp [hm, Except.map] at heval
                              | ok st1 =>
                                simp only [hm, Except.map] at heval
                                injection heval with hp
                                injection hp with hvw hst
                                subst hvw
                                subst hst
                                obtain ⟨st2, hm2, hsim'⟩ := mutateHeapObjExclusive_rcRel_congr h oid _ hm
                                simp only [hm2, Except.map]
                                exact ⟨st2, rfl, hsim'⟩
                            | _ => simp at heval
                          | _ => simp at heval
                        | cons _ _ => simp at heval
                      | nil => simp at heval
                    | nil => simp at heval
                  · simp only [hf7, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                    by_cases hf8 : (fn == "lean_native_del_obj") = true
                    · simp only [hf8, ↓reduceIte] at heval ⊢
                      cases argVals with
                      | cons a1 r1 =>
                        cases r1 with
                        | nil =>
                          cases a1 with
                          | objPtr oid =>
                            cases hd : h1.delObjShell oid with
                            | error _ => simp [hd, Except.map] at heval
                            | ok st1 =>
                              simp only [hd, Except.map] at heval
                              injection heval with hp
                              injection hp with hvw hst
                              subst hvw
                              subst hst
                              obtain ⟨st2, hd2, hsim'⟩ := delObjShell_rcRel_congr h oid hd
                              simp only [hd2, Except.map]
                              exact ⟨st2, rfl, hsim'⟩
                          | _ => simp at heval
                        | cons _ _ => simp at heval
                      | nil => simp at heval
                    · simp only [hf8, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                      by_cases hf9 : (fn == "lean_native_ctor_tag") = true
                      · simp only [hf9, ↓reduceIte] at heval ⊢
                        cases argVals with
                        | cons a1 r1 =>
                          cases r1 with
                          | nil =>
                            cases a1 with
                            | objPtr oid =>
                              have hloEq := h.liveHeapObj_eq oid
                              cases hlo : h1.liveHeapObj oid with
                              | error _ => simp [hlo, Except.map] at heval
                              | ok _ =>
                                rw [hlo] at hloEq
                                simp only [hlo, ← hloEq, Except.map] at heval ⊢
                                injection heval with hp
                                injection hp with hvw hst
                                subst hvw
                                subst hst
                                exact ⟨h2, rfl, h⟩
                            | u64 _ | bool _ =>
                              injection heval with hp
                              injection hp with hvw hst
                              subst hvw
                              subst hst
                              exact ⟨h2, rfl, h⟩
                            | tuple xs =>
                              cases xs with
                              | cons x _ =>
                                cases x with
                                | u64 _ =>
                                  injection heval with hp
                                  injection hp with hvw hst
                                  subst hvw
                                  subst hst
                                  exact ⟨h2, rfl, h⟩
                                | _ => simp at heval
                              | nil => simp at heval
                            | _ => simp at heval
                          | cons _ _ => simp at heval
                        | nil => simp at heval
                      · simp only [hf9, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                        by_cases hf10 : (fn == "lean_native_dec_box") = true
                        · simp only [hf10, ↓reduceIte] at heval ⊢
                          cases argVals with
                          | cons _ r1 =>
                            cases r1 with
                            | nil =>
                              injection heval with hp
                              injection hp with hvw hst
                              subst hvw
                              subst hst
                              exact ⟨h2, rfl, h⟩
                            | cons _ _ => simp at heval
                          | nil => simp at heval
                        · simp only [hf10, Bool.false_eq_true, ↓reduceIte] at heval
                          simp at heval

private theorem readParInput_buffers_eq (env : VarEnv) {h1 h2 : HeapState}
    (hb : h1.buffers = h2.buffers) (inputs : List VarId) (argIdx elemIdx : Nat) :
    readParInput env h1 inputs argIdx elemIdx = readParInput env h2 inputs argIdx elemIdx := by
  unfold readParInput HeapState.readElem HeapState.findBuffer
  rw [hb]

private theorem bindCustomParInputs_buffers_eq (env : VarEnv) {h1 h2 : HeapState}
    (hb : h1.buffers = h2.buffers) (inputs : List VarId) (elemIdx : Nat) :
    ∀ curEnv argIdx inVars,
      bindCustomParInputs env h1 inputs elemIdx curEnv argIdx inVars =
        bindCustomParInputs env h2 inputs elemIdx curEnv argIdx inVars := by
  intro curEnv argIdx inVars
  induction inVars generalizing curEnv argIdx with
  | nil => rfl
  | cons iv rest ih =>
    unfold bindCustomParInputs
    rw [readParInput_buffers_eq env hb]
    cases readParInput env h2 inputs argIdx elemIdx with
    | error _ => rfl
    | ok x => exact ih _ _

private theorem evalParKernelElem_buffers_eq (env : VarEnv) {h1 h2 : HeapState}
    (hb : h1.buffers = h2.buffers) (inputs : List VarId) (len : Nat)
    (kernel : ParallelKernelKind) (i : Nat) :
    evalParKernelElem env h1 inputs len kernel i =
      evalParKernelElem env h2 inputs len kernel i := by
  cases kernel with
  | mapScaleAdd _ _ | zipAdd | zipMul | dotProduct | saxpy _ | stencil1D3Pt _ _ _ =>
    unfold evalParKernelElem
    simp only [readParInput_buffers_eq env hb]
  | customScalar idxVar inVars body =>
    unfold evalParKernelElem
    dsimp only
    rw [bindCustomParInputs_buffers_eq env hb]

private theorem evalParKernelLoop_buffers_eq (env : VarEnv) {h1 h2 : HeapState}
    (hb : h1.buffers = h2.buffers) (inputs : List VarId) (len : Nat)
    (kernel : ParallelKernelKind) (idxs : List Nat) :
    evalParKernelLoop env h1 inputs len kernel idxs =
      evalParKernelLoop env h2 inputs len kernel idxs := by
  induction idxs with
  | nil => rfl
  | cons i is ih =>
    unfold evalParKernelLoop
    rw [evalParKernelElem_buffers_eq env hb, ih]

private theorem evalSeqLoop_rcRel_congr (exactBuf : Bool) :
    ∀ count curIdx idxVar accVar accVal env st1 st2 evalStep res st1',
      HeapRcRel exactBuf st1 st2 →
      evalSeqLoop count curIdx idxVar accVar accVal env st1 evalStep = .ok (res, st1') →
      (∀ env' h1 h2 v h1', HeapRcRel exactBuf h1 h2 →
        evalStep env' h1 = .ok (v, h1') →
        ∃ h2', evalStep env' h2 = .ok (v, h2') ∧ HeapRcRel exactBuf h1' h2') →
      ∃ st2', evalSeqLoop count curIdx idxVar accVar accVal env st2 evalStep = .ok (res, st2') ∧
        HeapRcRel exactBuf st1' st2' := by
  intro count
  induction count with
  | zero =>
    intro curIdx idxVar accVar accVal env st1 st2 evalStep res st1' hsim h _
    simp only [evalSeqLoop] at h ⊢
    injection h with hp
    injection hp with hvr hst
    subst hvr
    subst hst
    exact ⟨st2, rfl, hsim⟩
  | succ rem ih =>
    intro curIdx idxVar accVar accVal env st1 st2 evalStep res st1' hsim h hstep
    simp only [evalSeqLoop] at h ⊢
    cases hb : evalStep ((env.bind idxVar (.u64 curIdx.toUInt64)).bind accVar accVal) st1 with
    | error _ => simp [hb] at h
    | ok pair =>
      rcases pair with ⟨nextAcc, stMid1⟩
      simp only [hb] at h
      obtain ⟨stMid2, hb2, hsimMid⟩ := hstep _ st1 st2 nextAcc stMid1 hsim hb
      simp only [hb2]
      exact ih (curIdx + 1) idxVar accVar nextAcc env stMid1 stMid2 evalStep res st1' hsimMid h hstep

theorem evalParFor_rcRel_congr {exactBuf : Bool} {h1 h2 h1' : HeapState}
    (h : HeapRcRel exactBuf h1 h2) (fuel : Nat) (env : VarEnv) (lenVar : VarId)
    (inputVars : List VarId) (kernel : ParallelKernelKind) (elemTy : LNIRType) (outVal : Val)
    (heval : evalParFor fuel env h1 lenVar inputVars kernel elemTy = .ok (outVal, h1')) :
    ∃ h2', evalParFor fuel env h2 lenVar inputVars kernel elemTy = .ok (outVal, h2') ∧
      HeapRcRel exactBuf h1' h2' := by
  unfold evalParFor at heval ⊢
  cases hl : env lenVar with
  | none => simp [hl] at heval
  | some vlen =>
    simp only [hl] at heval ⊢
    cases vlen with
    | u64 n =>
      by_cases hgt : n.toNat > fuel
      · simp [hgt] at heval
      · simp only [hgt, ↓reduceIte] at heval ⊢
        cases hin : evalVarList env inputVars with
        | error _ => simp [hin] at heval
        | ok _ =>
          simp only [hin] at heval ⊢
          have hbufInEq :
              (if (maskElemVal elemTy 0xFFFFFFFFFFFFFFFF == 0xFFFFFFFFFFFFFFFF) = true then h1
               else { h1 with buffers := h1.buffers.map (fun b => { b with data := b.data.map (maskElemVal elemTy) }) }).buffers =
              (if (maskElemVal elemTy 0xFFFFFFFFFFFFFFFF == 0xFFFFFFFFFFFFFFFF) = true then h2
               else { h2 with buffers := h2.buffers.map (fun b => { b with data := b.data.map (maskElemVal elemTy) }) }).buffers := by
            cases (maskElemVal elemTy 0xFFFFFFFFFFFFFFFF == 0xFFFFFFFFFFFFFFFF) <;> simp [h.buffersEq]
          rw [← evalParKernelLoop_buffers_eq env hbufInEq]
          cases hk : evalParKernelLoop env
              (if (maskElemVal elemTy 0xFFFFFFFFFFFFFFFF == 0xFFFFFFFFFFFFFFFF) = true then h1
               else { h1 with buffers := h1.buffers.map (fun b => { b with data := b.data.map (maskElemVal elemTy) }) })
              inputVars n.toNat kernel (List.range n.toNat) with
          | error _ => simp only [hk] at heval; cases heval
          | ok elems =>
            simp only [hk] at heval ⊢
            injection heval with hp
            injection hp with hvw hst
            subst hvw
            subst hst
            have hnid : h1.nextId + 1 = h2.nextId + 1 := by rw [h.nextIdEq]
            refine ⟨_, by rw [hnid], ?_⟩
            have hfresh : ∀ (st : HeapState), HeapIdsWF st →
                st.buffers.find? (fun x => x.id == st.nextId + 1) = none := by
              intro st hwf
              cases hf : st.buffers.find? (fun x => x.id == st.nextId + 1) with
              | none => rfl
              | some b =>
                have hmem := find?_some_mem hf
                have hpred := find?_some_pred hf
                have heq : b.id = st.nextId + 1 := beq_iff_eq.mp hpred
                have hle := hwf.bufLeNext b hmem
                omega
            have hwfOut : ∀ (st : HeapState) (d : Array UInt64), HeapIdsWF st →
                HeapIdsWF { st with
                  buffers := { id := st.nextId + 1, exclusive := true, data := d } :: st.buffers
                  nextId := st.nextId + 1 } := by
              intro st d hwf
              refine ⟨hwf.noDupRc, ⟨hfresh st hwf, hwf.noDupBuf⟩, ?_, ?_, ?_⟩
              · intro b hb
                cases hb with
                | head => exact Nat.le_refl _
                | tail _ hm => exact Nat.le_trans (hwf.bufLeNext b hm) (Nat.le_succ _)
              · intro id rc hr
                exact Nat.le_trans (hwf.objLeNext id rc hr) (Nat.le_succ _)
              · intro b hb hex rc hr
                cases hb with
                | head => simp at hex
                | tail _ hm => exact hwf.bufRcWF b hm hex rc hr
            refine ⟨by rw [h.buffersEq, h.nextIdEq], by rw [h.nextIdEq], h.storageMapsEq, h.heapObjsEq,
              hwfOut h1 _ h.wf1, hwfOut h2 _ h.wf2, h.objRcEq, ?_, h.bufKeySub, h.bufExact⟩
            intro b hb
            cases hb with
            | head => simp [HeapState.getBufRefCount]
            | tail _ hm => exact h.bufRcEq b hm
    | _ => simp at heval

/-- Unified congruence theorem: `evalCode` preserves `HeapRcRel exactBuf` for both
    `exactBuf = true` (`HeapRcEquiv`) and `exactBuf = false` (`HeapRcSim`). -/
theorem evalCode_rcRel_congr (exactBuf : Bool) (fuel : Nat) (code : LNIRCode) :
    ∀ env st1 st2 val st1',
      HeapRcRel exactBuf st1 st2 →
      evalCode fuel env st1 code = .ok (val, st1') →
      ∃ st2', evalCode fuel env st2 code = .ok (val, st2') ∧ HeapRcRel exactBuf st1' st2' := by
  induction code with
  | ret x =>
    intro env st1 st2 val st1' hsim h
    simp only [evalCode] at h ⊢
    cases hx : env x with
    | none => simp [hx] at h
    | some w =>
      simp only [hx] at h ⊢
      injection h with hp
      injection hp with hvw hst
      subst hvw
      subst hst
      exact ⟨st2, rfl, hsim⟩
  | unreachable =>
    intro env st1 st2 val st1' _ h
    simp [evalCode] at h
  | letBind dst ty rhs body ih =>
    intro env st1 st2 val st1' hsim h
    simp only [evalCode] at h ⊢
    cases he : evalExpr env st1 rhs with
    | error _ => simp [he] at h
    | ok pair =>
      rcases pair with ⟨w, stMid1⟩
      simp only [he] at h
      obtain ⟨stMid2, he2, hsimMid⟩ := evalExpr_rcRel_congr hsim env rhs w he
      simp only [he2]
      exact ih (env.bind dst w) stMid1 stMid2 val st1' hsimMid h
  | rawStore ptrVar idxVar valVar elemTy body ih =>
    intro env st1 st2 val st1' hsim h
    simp only [evalCode] at h ⊢
    cases hp_ : env ptrVar with
    | none => simp [hp_] at h
    | some vp =>
      cases hi : env idxVar with
      | none => simp [hp_, hi] at h
      | some vi =>
        cases hv : env valVar with
        | none => simp [hp_, hi, hv] at h
        | some vv =>
          simp only [hp_, hi, hv] at h ⊢
          cases vp with
          | rawPtrId bid | sarrayId bid =>
            cases vi with
            | u64 idx =>
              cases vv with
              | u64 uval =>
                cases hwe : st1.writeElemExclusive bid idx.toNat (maskElemVal elemTy uval) with
                | error _ => simp [hwe] at h
                | ok stMid1 =>
                  simp only [hwe] at h
                  obtain ⟨stMid2, hwe2, hsimMid⟩ :=
                    writeElemExclusive_rcRel_congr hsim bid idx.toNat (maskElemVal elemTy uval) hwe
                  simp only [hwe2]
                  exact ih env stMid1 stMid2 val st1' hsimMid h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
  | incRef objVar count body ih =>
    intro env st1 st2 val st1' hsim h
    simp only [evalCode] at h ⊢
    cases hi : st1.evalIncRef env objVar count with
    | error _ => simp [hi] at h
    | ok stMid1 =>
      simp only [hi] at h
      obtain ⟨stMid2, hi2, hsimMid⟩ := evalIncRef_rcRel_congr hsim env objVar count hi
      simp only [hi2]
      exact ih env stMid1 stMid2 val st1' hsimMid h
  | decRef objVar count body ih =>
    intro env st1 st2 val st1' hsim h
    simp only [evalCode] at h ⊢
    cases hd : st1.evalDecRef env objVar count with
    | error _ => simp [hd] at h
    | ok stMid1 =>
      simp only [hd] at h
      obtain ⟨stMid2, hd2, hsimMid⟩ := evalDecRef_rcRel_congr hsim env objVar count hd
      simp only [hd2]
      exact ih env stMid1 stMid2 val st1' hsimMid h
  | ite condVar thenBr elseBr ihT ihE =>
    intro env st1 st2 val st1' hsim h
    simp only [evalCode] at h ⊢
    cases hc : env condVar with
    | none => simp [hc] at h
    | some vc =>
      simp only [hc] at h ⊢
      cases vc with
      | bool b =>
        cases b with
        | true => exact ihT env st1 st2 val st1' hsim h
        | false => exact ihE env st1 st2 val st1' hsim h
      | u64 n =>
        by_cases hnz : (n != 0) = true
        · simp only [hnz, ↓reduceIte] at h ⊢
          exact ihT env st1 st2 val st1' hsim h
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ihE env st1 st2 val st1' hsim h
      | u256 w =>
        by_cases hnz : (w != UInt256.zero) = true
        · simp only [hnz, ↓reduceIte] at h ⊢
          exact ihT env st1 st2 val st1' hsim h
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ihE env st1 st2 val st1' hsim h
      | _ => simp at h
  | seqFor idxVar loVar hiVar accVar initVar accTy body cont ihB ihK =>
    intro env st1 st2 val st1' hsim h
    simp only [evalCode] at h ⊢
    cases hlo : env loVar with
    | none => simp [hlo] at h
    | some vlo =>
      cases hhi : env hiVar with
      | none => simp [hlo, hhi] at h
      | some vhi =>
        cases hini : env initVar with
        | none => simp [hlo, hhi, hini] at h
        | some vinit =>
          simp only [hlo, hhi, hini] at h ⊢
          cases vlo with
          | u64 lo =>
            cases vhi with
            | u64 hi =>
              cases hsl : evalSeqLoop (hi.toNat - lo.toNat) lo.toNat idxVar accVar vinit env st1
                  (fun stepEnv stepSt => evalCode fuel stepEnv stepSt body) with
              | error _ => simp [hsl] at h
              | ok pair =>
                rcases pair with ⟨resAcc, stMid1⟩
                simp only [hsl] at h
                obtain ⟨stMid2, hsl2, hsimMid⟩ :=
                  evalSeqLoop_rcRel_congr exactBuf (hi.toNat - lo.toNat) lo.toNat idxVar accVar vinit env
                    st1 st2 (fun stepEnv stepSt => evalCode fuel stepEnv stepSt body) resAcc stMid1
                    hsim hsl (fun env' h1 h2 v h1' hs hb => ihB env' h1 h2 v h1' hs hb)
                simp only [hsl2]
                exact ihK (env.bind accVar resAcc) stMid1 stMid2 val st1' hsimMid h
            | _ => simp at h
          | _ => simp at h
  | parFor outVar lenVar inputVars elemTy kernel cont ih =>
    intro env st1 st2 val st1' hsim h
    simp only [evalCode] at h ⊢
    cases hpf : evalParFor fuel env st1 lenVar inputVars kernel elemTy with
    | error _ => simp [hpf] at h
    | ok pair =>
      rcases pair with ⟨outVal, stMid1⟩
      simp only [hpf] at h
      obtain ⟨stMid2, hpf2, hsimMid⟩ :=
        evalParFor_rcRel_congr hsim fuel env lenVar inputVars kernel elemTy outVal hpf
      simp only [hpf2]
      exact ih (env.bind outVar outVal) stMid1 stMid2 val st1' hsimMid h

/-- Congruence of `evalCode` under `HeapRcSim`. -/
theorem evalCode_rcSim_congr (fuel : Nat) (env : VarEnv) (st1 st2 : HeapState)
    (code : LNIRCode) (val : Val) (st1' : HeapState)
    (hsim : HeapRcSim st1 st2)
    (heval : evalCode fuel env st1 code = .ok (val, st1')) :
    ∃ st2', evalCode fuel env st2 code = .ok (val, st2') ∧ HeapRcSim st1' st2' :=
  evalCode_rcRel_congr false fuel code env st1 st2 val st1' hsim heval

/-- Congruence of `evalCode` under `HeapState.RcEquiv` (`HeapRcEquiv`). -/
theorem evalCode_rcEquiv_congr (fuel : Nat) (env : VarEnv) (st1 st2 : HeapState)
    (code : LNIRCode) (val : Val) (st1' : HeapState)
    (heq : st1.RcEquiv st2)
    (heval : evalCode fuel env st1 code = .ok (val, st1')) :
    ∃ st2', evalCode fuel env st2 code = .ok (val, st2') ∧ st1'.RcEquiv st2' :=
  evalCode_rcRel_congr true fuel code env st1 st2 val st1' heq heval

/-! ## Multi-Object Cancellation Under `HeapState.RcEquiv` -/

/-- Exact `HeapState.RcEquiv` cancellation for arbitrary multi-object `HeapIdsWF` heaps:
    incrementing a live object `objId` by `c1` and decrementing by `c2 ≤ c1` yields a heap
    `HeapState.RcEquiv` to incrementing by `c1 - c2` (and `RcEquiv` to `st` when `c1 = c2`). -/
theorem incRefObj_decRefObj_rcEquiv (st st1 st2 : HeapState) (objId c1 c2 : Nat)
    (hwf : HeapIdsWF st) (hle : c2 ≤ c1)
    (hinc : st.incRefObj objId c1 = .ok st1)
    (hdec : st1.decRefObj objId c2 = .ok st2) :
    ∃ st', st.incRefObj objId (c1 - c2) = .ok st' ∧ st2.RcEquiv st' := by
  unfold HeapState.incRefObj at hinc ⊢
  by_cases hrc0 : (st.getObjRefCount objId == 0) = true
  · simp [hrc0] at hinc
  · simp only [hrc0, Bool.false_eq_true, ↓reduceIte] at hinc ⊢
    have hrcPos : st.getObjRefCount objId > 0 := by
      have hne : st.getObjRefCount objId ≠ 0 := by simpa [beq_iff_eq] using hrc0
      omega
    have hobjLe : objId ≤ st.nextId := by
      rw [getObjRefCount_eq_lookupRc] at hrcPos
      cases hl : lookupRc st.refCounts true objId with
      | none => simp [hl] at hrcPos
      | some r => exact hwf.objLeNext objId r hl
    have hst1Rc : st1.getObjRefCount objId = st.getObjRefCount objId + c1 := by
      by_cases hc1 : (c1 == 0) = true
      · have h0 : c1 = 0 := beq_iff_eq.mp hc1
        subst h0
        simp only [beq_self_eq_true, ↓reduceIte] at hinc
        injection hinc with hs
        subst hs
        omega
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hinc
        injection hinc with hs
        subst hs
        rw [getObjRefCount_eq_lookupRc]
        simp [lookupRc_cons]
    have hst1Wf : HeapIdsWF st1 := by
      by_cases hc1 : (c1 == 0) = true
      · simp only [hc1, ↓reduceIte] at hinc
        injection hinc with hs
        subst hs
        exact hwf
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hinc
        injection hinc with hs
        subst hs
        have hne0 : (st.getObjRefCount objId + c1 == 0) = false := by
          rw [beq_eq_false_iff_ne]
          omega
        have hwf' := setObjRc_wf hwf objId (st.getObjRefCount objId + c1) (Or.inr hobjLe)
        simpa [HeapState.setObjRc, hne0] using hwf'
    have hlt : c2 < st1.getObjRefCount objId := by omega
    unfold HeapState.decRefObj HeapState.decRefObjFuel at hdec
    have hnotbad : (st1.getObjRefCount objId == 0 || c2 > st1.getObjRefCount objId) = false := by
      have h1 : st1.getObjRefCount objId ≠ 0 := by omega
      have h2 : ¬(c2 > st1.getObjRefCount objId) := by omega
      simp [h1, h2]
    simp only [hnotbad, Bool.false_eq_true, ↓reduceIte] at hdec
    have hst2Lookup : ∀ isObj id,
        lookupRc st2.refCounts isObj id =
          if isObj == true && id == objId then some (st.getObjRefCount objId + (c1 - c2))
          else lookupRc st.refCounts isObj id := by
      intro isObj id
      have hst1Lookup : ∀ b i,
          lookupRc st1.refCounts b i =
            if b == true && i == objId then some (st.getObjRefCount objId + c1)
            else lookupRc st.refCounts b i := by
        intro b i
        by_cases hc1 : (c1 == 0) = true
        · have h0 : c1 = 0 := beq_iff_eq.mp hc1
          subst h0
          simp only [beq_self_eq_true, ↓reduceIte] at hinc
          injection hinc with hs
          subst hs
          by_cases hm : (b == true && i == objId) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm
            rcases hm with ⟨hb, hi⟩
            subst hb
            subst hi
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.add_zero]
            rw [getObjRefCount_eq_lookupRc] at hrcPos ⊢
            cases hl : lookupRc st.refCounts true i with
            | none => rw [hl] at hrcPos; simp at hrcPos
            | some r => rfl
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hinc
          injection hinc with hs
          subst hs
          simp only [lookupRc_cons]
          have hsym : (true == b && objId == i) = (b == true && i == objId) := by
            cases b
            · rfl
            · by_cases hEq : objId = i
              · subst hEq
                simp
              · have h1f : (objId == i) = false := beq_eq_false_iff_ne.mpr hEq
                have h2f : (i == objId) = false := beq_eq_false_iff_ne.mpr (fun h => hEq h.symm)
                simp [h1f, h2f]
          rw [hsym]
          by_cases hm : (b == true && i == objId) = true
          · simp only [hm, ↓reduceIte]
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            apply lookupRc_filter_of_pred
            intro ⟨b', i', _⟩ hx
            simp only [Bool.and_eq_true, beq_iff_eq] at hx
            rcases hx with ⟨hb', hi'⟩
            subst hb'
            subst hi'
            cases b' with
            | false => rfl
            | true =>
              have hne : i' ≠ objId := fun he => by
                subst he
                simp at hm
              simp [hne]
      by_cases hc2 : (c2 == 0) = true
      · have h0 : c2 = 0 := beq_iff_eq.mp hc2
        subst h0
        simp only [beq_self_eq_true, ↓reduceIte] at hdec
        injection hdec with hs
        subst hs
        simpa [Nat.sub_zero] using hst1Lookup isObj id
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceIte] at hdec
        injection hdec with hs
        subst hs
        have hrcRem : st1.getObjRefCount objId - c2 = st.getObjRefCount objId + (c1 - c2) := by omega
        have hne0 : (st.getObjRefCount objId + (c1 - c2) == 0) = false := by
          rw [beq_eq_false_iff_ne]
          omega
        unfold HeapState.setObjRc
        rw [hrcRem]
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, lookupRc_cons]
        have hsym : (true == isObj && objId == id) = (isObj == true && id == objId) := by
          cases isObj
          · rfl
          · by_cases hEq : objId = id
            · subst hEq
              simp
            · have h1f : (objId == id) = false := beq_eq_false_iff_ne.mpr hEq
              have h2f : (id == objId) = false := beq_eq_false_iff_ne.mpr (fun h => hEq h.symm)
              simp [h1f, h2f]
        rw [hsym]
        by_cases hm : (isObj == true && id == objId) = true
        · simp only [hm, ↓reduceIte]
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          have hfilt : lookupRc (st1.refCounts.filter (fun x => !x.1 || x.2.1 != objId)) isObj id =
              lookupRc st1.refCounts isObj id := by
            apply lookupRc_filter_of_pred
            intro ⟨b', i', _⟩ hx
            simp only [Bool.and_eq_true, beq_iff_eq] at hx
            rcases hx with ⟨hb', hi'⟩
            subst hb'
            subst hi'
            cases b' with
            | false => rfl
            | true =>
              have hne : i' ≠ objId := fun he => by
                subst he
                simp at hm
              simp [hne]
          rw [hfilt, hst1Lookup isObj id]
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
    have hst1Fields : st1.buffers = st.buffers ∧ st1.nextId = st.nextId ∧
        st1.storageMaps = st.storageMaps ∧ st1.heapObjs = st.heapObjs := by
      by_cases hc1 : (c1 == 0) = true
      · simp only [hc1, ↓reduceIte] at hinc
        injection hinc with hs
        subst hs
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hinc
        injection hinc with hs
        subst hs
        exact ⟨rfl, rfl, rfl, rfl⟩
    have hst2Fields : st2.buffers = st.buffers ∧ st2.nextId = st.nextId ∧
        st2.storageMaps = st.storageMaps ∧ st2.heapObjs = st.heapObjs ∧ HeapIdsWF st2 := by
      by_cases hc2 : (c2 == 0) = true
      · simp only [hc2, ↓reduceIte] at hdec
        injection hdec with hs
        subst hs
        exact ⟨hst1Fields.1, hst1Fields.2.1, hst1Fields.2.2.1, hst1Fields.2.2.2, hst1Wf⟩
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceIte] at hdec
        injection hdec with hs
        subst hs
        have hne0 : (st1.getObjRefCount objId - c2 == 0) = false := by
          rw [beq_eq_false_iff_ne]
          omega
        have hwf2 := setObjRc_wf hst1Wf objId (st1.getObjRefCount objId - c2)
          (Or.inr (hst1Fields.2.1 ▸ hobjLe))
        refine ⟨?_, ?_, ?_, ?_, hwf2⟩
        · simp [HeapState.setObjRc, hne0, hst1Fields.1]
        · simp [HeapState.setObjRc, hne0, hst1Fields.2.1]
        · simp [HeapState.setObjRc, hne0, hst1Fields.2.2.1]
        · simp [HeapState.setObjRc, hne0, hst1Fields.2.2.2]
    by_cases hrem : (c1 - c2 == 0) = true
    · simp only [hrem, ↓reduceIte]
      have hrem0 : c1 - c2 = 0 := beq_iff_eq.mp hrem
      refine ⟨st, rfl, HeapRcEquiv.mk_of_lookup hst2Fields.1 hst2Fields.2.1 hst2Fields.2.2.1
        hst2Fields.2.2.2.1 hst2Fields.2.2.2.2 hwf ?_⟩
      intro isObj id
      rw [hst2Lookup isObj id, hrem0, Nat.add_zero]
      by_cases hm : (isObj == true && id == objId) = true
      · simp only [hm, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨rfl, rfl⟩
        rw [getObjRefCount_eq_lookupRc] at hrcPos ⊢
        cases hl : lookupRc st.refCounts true id with
        | none => rw [hl] at hrcPos; simp at hrcPos
        | some r => rfl
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      have hne0 : (st.getObjRefCount objId + (c1 - c2) == 0) = false := by
        rw [beq_eq_false_iff_ne]
        omega
      have hwfR := setObjRc_wf hwf objId (st.getObjRefCount objId + (c1 - c2)) (Or.inr hobjLe)
      simp only [HeapState.setObjRc, hne0, Bool.false_eq_true, ↓reduceIte] at hwfR
      refine ⟨_, rfl, HeapRcEquiv.mk_of_lookup hst2Fields.1 hst2Fields.2.1 hst2Fields.2.2.1
        hst2Fields.2.2.2.1 hst2Fields.2.2.2.2 hwfR ?_⟩
      intro isObj id
      rw [hst2Lookup isObj id]
      simp only [lookupRc_cons]
      have hsym : (true == isObj && objId == id) = (isObj == true && id == objId) := by
        cases isObj
        · rfl
        · by_cases hEq : objId = id
          · subst hEq
            simp
          · have h1f : (objId == id) = false := beq_eq_false_iff_ne.mpr hEq
            have h2f : (id == objId) = false := beq_eq_false_iff_ne.mpr (fun h => hEq h.symm)
            simp [h1f, h2f]
      rw [hsym]
      by_cases hm : (isObj == true && id == objId) = true
      · simp only [hm, ↓reduceIte]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        symm
        apply lookupRc_filter_of_pred
        intro ⟨b', i', _⟩ hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        rcases hx with ⟨hb', hi'⟩
        subst hb'
        subst hi'
        cases b' with
        | false => rfl
        | true =>
          have hne : i' ≠ objId := fun he => by
            subst he
            simp at hm
          simp [hne]

/-! ## `CodeRefinesRc` Algebra & Lifting from `CodeRefines` -/

theorem CodeRefinesRc.refl (c : LNIRCode) : CodeRefinesRc c c := by
  intro fuel env st1 st2 val st1' hsim hev
  exact evalCode_rcSim_congr fuel env st1 st2 c val st1' hsim hev

theorem CodeRefinesRc.trans {c1 c2 c3 : LNIRCode}
    (h12 : CodeRefinesRc c1 c2) (h23 : CodeRefinesRc c2 c3) : CodeRefinesRc c1 c3 := by
  intro fuel env st1 st2 val st1' hsim hev1
  obtain ⟨stMid, hev2, hsim1⟩ := h12 fuel env st1 st1 val st1' (HeapRcRel.refl_of_wf hsim.wf1) hev1
  obtain ⟨st2', hev3, hsim2⟩ := h23 fuel env st1 st2 val stMid hsim hev2
  exact ⟨st2', hev3, hsim1.trans hsim2⟩

theorem codeRefines_to_codeRefinesRc {src dst : LNIRCode} (h : CodeRefines src dst) :
    CodeRefinesRc src dst := by
  intro fuel env st1 st2 val st1' hsim hev1
  have hevDst1 := h fuel env st1 val st1' hev1
  exact evalCode_rcSim_congr fuel env st1 st2 dst val st1' hsim hevDst1

/-- Non-vacuous multi-object heap witness for `incRefObj_decRefObj_rcEquiv`: on a 3-object heap
    (`objId = 1, 2, 3`), incrementing object 2 by 3 and decrementing by 3 yields a heap `RcEquiv`
    (with reordered `refCounts`, NOT list-equal!) to the original 3-object heap. -/
theorem incRefObj_decRefObj_multiObj_witness :
    let st : HeapState := {
      buffers := []
      nextId := 3
      refCounts := [(true, 1, 2), (true, 2, 1), (true, 3, 4)]
    }
    ∃ st1 st2,
      st.incRefObj 2 3 = .ok st1 ∧
      st1.decRefObj 2 3 = .ok st2 ∧
      st2 ≠ st ∧
      st2.RcEquiv st := by
  let st : HeapState := {
    buffers := []
    nextId := 3
    refCounts := [(true, 1, 2), (true, 2, 1), (true, 3, 4)]
  }
  have hwf : HeapIdsWF st := by
    refine ⟨?_, trivial, ?_, ?_, ?_⟩
    · simp [st, NoDupRcKeys, lookupRc]
    · intro b hb; cases hb
    · intro id rc hr
      simp [st, lookupRc] at hr
      rcases hr with ⟨_, ⟨rfl, _, _⟩ | ⟨_, ⟨rfl, _, _⟩ | ⟨_, rfl, _, _⟩⟩⟩ <;> simp only [st] <;> omega
    · intro b hb; cases hb
  have hinc : st.incRefObj 2 3 = .ok { st with refCounts := [(true, 2, 4), (true, 1, 2), (true, 3, 4)] } := by
    rfl
  have hdec : ({ st with refCounts := [(true, 2, 4), (true, 1, 2), (true, 3, 4)] } : HeapState).decRefObj 2 3 =
      .ok { st with refCounts := [(true, 2, 1), (true, 1, 2), (true, 3, 4)] } := by
    rfl
  obtain ⟨st', h0, heq⟩ := incRefObj_decRefObj_rcEquiv st _ _ 2 3 3 hwf (Nat.le_refl 3) hinc hdec
  have hst' : st' = st := by
    simp [HeapState.incRefObj, st, HeapState.getObjRefCount] at h0
    exact h0.symm
  subst hst'
  exact ⟨_, _, hinc, hdec, by decide, heq⟩

end LeanNative.Proofs.H3.HeapRcEquiv
