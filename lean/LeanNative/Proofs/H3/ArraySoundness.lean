import LeanNative.Runtime.ArrayRuntime
import LeanNative.Proofs.H3.StringSoundness
import LeanNative.Proofs.H3.ClosureSoundness
import LeanNative.Proofs.H3.NatSoundness

/-!
# H3.2-A1 `Array` runtime soundness

Kernel-checked properties of `LeanNative.Runtime.ArrSym` (`ArrayRuntime.lean`):

* **Table (R1/R2).** `arrayRuntimeTable` resolves exactly the `ArrSym` names, which are pairwise
  distinct and disjoint from `RtSym`, `NatRtSym`, `ClosureRtSym` and `StrSym`; `withArrays` resolves
  them and otherwise defers to the base table; a lowered call runs its entry through `evalExprRt`.
* **Heap representation.** `allocArr`, `readArr` and `writeArr` read back what they store.
* **Copy-on-write (R3).** An exclusive source is reused in place (`fset`, `push` with room). A
  shared source keeps its contents, loses exactly one reference, and every element gains exactly
  `objPtrCount` references (`lean_inc` in `lean_copy_expand_array`); the copy is the fresh object
  `nextId + 1` with `rc = 1`.
* **Entries.** `fget` returns its element with one fresh reference, `get_size` is `lean_box(m_size)`,
  `push` grows the size by one, `get_borrowed` does not move any count.
* **Mutants.** In-place `fset` on a shared array, `fget` without `lean_inc`, and `push` without
  `m_size + 1` are each refuted on a concrete heap by the kernel.
-/

namespace LeanNative.Proofs.H3.ArraySoundness

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime
open LeanNative.Proofs.H3.StringSoundness (rc_setObjRc_self rc_setObjRc_ne find_setObjRc
  setObjRc_nextId alloc_fst rc_alloc_self rc_alloc_ne find_alloc_self find_alloc_ne find_map_id)
open LeanNative.Proofs.H3.Closure (incRefObj_ok_of_rc_ne_zero)
open LeanNative.Proofs.H3.Nat (isTaggedScalarWord_tagSmallWord untagSmallWord_tagSmallWord)

/-! ## Table -/

theorem arrSym_count : ArrSym.all.length = 8 := by decide

theorem arrSym_sym_nodup : (ArrSym.all.map ArrSym.sym).Nodup := by decide

theorem arrSym_sym_injective {r s : ArrSym} (h : r.sym = s.sym) : r = s := by
  simpa [ArrSym.ofSym?_sym] using congrArg ArrSym.ofSym? h

theorem arrayRuntimeTable_sym (arch : TargetArch) (r : ArrSym) :
    arrayRuntimeTable arch r.sym = some (r.entry arch) := by
  simp [arrayRuntimeTable, ArrSym.ofSym?_sym]

theorem arrayRuntimeTable_closed {arch : TargetArch} {s : String} {e : RuntimeEntry}
    (h : arrayRuntimeTable arch s = some e) : ∃ r : ArrSym, r.entry arch = e ∧ r.sym = s := by
  simp only [arrayRuntimeTable, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rfl, ArrSym.ofSym?_eq_some hr⟩

/-- The array entries are disjoint from the H3.2-0 substrate table. -/
theorem arrSym_not_rtSym (r : ArrSym) : inRuntimeTable r.sym = false := by
  cases r <;> decide

theorem arrSym_disjoint_base (r : ArrSym) (b : RtSym) : r.sym ≠ b.sym := by
  have hall : ∀ r ∈ ArrSym.all, ∀ b ∈ RtSym.all, r.sym ≠ b.sym := by decide
  exact hall r (ArrSym.mem_all r) b (RtSym.mem_all b)

theorem arrSym_disjoint_nat (r : ArrSym) (n : NatRtSym) : r.sym ≠ n.sym := by
  have hn : n ∈ NatRtSym.all := by cases n <;> decide
  have hall : ∀ r ∈ ArrSym.all, ∀ n ∈ NatRtSym.all, r.sym ≠ n.sym := by decide
  exact hall r (ArrSym.mem_all r) n hn

theorem arrSym_disjoint_closure (r : ArrSym) (c : ClosureRtSym) : r.sym ≠ c.sym := by
  have hc : c ∈ ClosureRtSym.all := by cases c <;> decide
  have hall : ∀ r ∈ ArrSym.all, ∀ c ∈ ClosureRtSym.all, r.sym ≠ c.sym := by decide
  exact hall r (ArrSym.mem_all r) c hc

theorem arrSym_disjoint_str (r : ArrSym) (s : StrSym) : r.sym ≠ s.sym := by
  have hall : ∀ r ∈ ArrSym.all, ∀ s ∈ StrSym.all, r.sym ≠ s.sym := by decide
  exact hall r (ArrSym.mem_all r) s (StrSym.mem_all s)

theorem withArrays_arr (arch : TargetArch) (rt : RuntimeTable) (r : ArrSym) :
    withArrays arch rt r.sym = some (r.entry arch) := by
  simp [withArrays, arrayRuntimeTable_sym]

theorem withArrays_other (arch : TargetArch) (rt : RuntimeTable) {s : String}
    (h : ∀ r : ArrSym, r.sym ≠ s) : withArrays arch rt s = rt s := by
  have : arrayRuntimeTable arch s = none := by
    cases hs : arrayRuntimeTable arch s with
    | none => rfl
    | some e => exact absurd (arrayRuntimeTable_closed hs) fun ⟨r, _, hr⟩ => h r hr
  simp [withArrays, this]

/-- Overlaying arrays on the substrate keeps every substrate entry. -/
theorem withArrays_base (arch : TargetArch) (b : RtSym) :
    withArrays arch leanRuntimeTable b.sym = some b.entry :=
  (withArrays_other arch _ fun r => arrSym_disjoint_base r b).trans (leanRuntimeTable_sym b)

/-- ABI shape: only `fset`/`set`/`push`/`copy_expand` take owned arguments; every other entry
borrows; `get_borrowed` alone returns a borrowed result. -/
theorem arrSym_sig_modes (r : ArrSym) :
    (.owned ∈ r.sig.args ↔ r = .fset ∨ r = .set ∨ r = .push ∨ r = .copyExpand) ∧
      (r.sig.ret = .borrowed ↔ r = .getBorrowed) := by
  cases r <;> decide

/-! ## Evaluation and lowering (R1, R2) -/

/-- A lowered array call runs exactly its entry's reference semantics. -/
theorem evalExprRt_lowerArrCall (arch : TargetArch) (rt : RuntimeTable) (r : ArrSym)
    (env : VarEnv) (st : HeapState) (args : List VarId) (vals : List Val)
    (h : evalVarList env args = .ok vals) (funcs : FuncTable) :
    evalExprRt (withArrays arch rt) env st (lowerArrCall r args) funcs = r.sem arch vals st := by
  simp [evalExprRt, lowerArrCall, h, withArrays_arr, ArrSym.entry]

/-- R2: the lowerer marks an array call extern, under a name the array table resolves. -/
theorem lowerArrCall_extern (arch : TargetArch) (r : ArrSym) (args : List VarId) :
    ∃ f ty, lowerArrCall r args = .call f args ty true ∧ (arrayRuntimeTable arch f).isSome :=
  ⟨r.sym, r.retTy, rfl, by simp [arrayRuntimeTable_sym]⟩

/-! ## Heap representation -/

theorem arr?_of {id : Nat} {es : List Val} {c : UInt64} (h : es.length ≤ c.toNat) :
    (HeapObj.mk id arrTag es [.u64 c]).arr? = some (es, c) := by
  simp [HeapObj.arr?, h]

theorem arr?_tag {o : HeapObj} {es : List Val} {c : UInt64} (h : o.arr? = some (es, c)) :
    o.tag = arrTag ∧ o.objFields = es ∧ o.scalarFields = [.u64 c] ∧ es.length ≤ c.toNat := by
  unfold HeapObj.arr? at h
  split at h
  · split at h
    · rename_i hs
      split at h
      · cases h; exact ⟨by assumption, rfl, hs, by assumption⟩
      · cases h
    · cases h
  · cases h

theorem readArr_of {st : HeapState} {id : Nat} {o : HeapObj} {r : List Val × UInt64}
    (hrc : st.getObjRefCount id ≠ 0) (hf : st.findHeapObj id = some o) (ho : o.arr? = some r) :
    st.readArr id = .ok r := by
  simp [HeapState.readArr, hrc, hf, ho]

/-- A successful read pins the object: live, and a well-formed array object. -/
theorem readArr_inv {st : HeapState} {id : Nat} {r : List Val × UInt64}
    (h : st.readArr id = .ok r) :
    st.getObjRefCount id ≠ 0 ∧ ∃ o, st.findHeapObj id = some o ∧ o.arr? = some r := by
  unfold HeapState.readArr at h
  split at h
  · cases h
  · refine ⟨by assumption, ?_⟩
    split at h
    · cases h
    · rename_i o hf
      split at h
      · cases h; exact ⟨o, hf, by assumption⟩
      · cases h

theorem readArr_allocArr (st : HeapState) {es : List Val} {c : UInt64} (h : es.length ≤ c.toNat) :
    (st.allocArr es c).2.readArr (st.allocArr es c).1 = .ok (es, c) ∧
      (st.allocArr es c).2.getObjRefCount (st.allocArr es c).1 = 1 :=
  ⟨readArr_of (by simp [HeapState.allocArr, rc_alloc_self]) (find_alloc_self ..) (arr?_of h),
    rc_alloc_self ..⟩

private abbrev updArr (a : Nat) (es : List Val) (c : UInt64) (o : HeapObj) : HeapObj :=
  if o.id == a then { o with objFields := es, scalarFields := [.u64 c] } else o

private theorem updArr_id (a : Nat) (es : List Val) (c : UInt64) (o : HeapObj) :
    (updArr a es c o).id = o.id := by
  simp only [updArr]; split <;> rfl

theorem writeArr_refCounts (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) :
    (st.writeArr a es c).refCounts = st.refCounts := rfl

theorem writeArr_nextId (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) :
    (st.writeArr a es c).nextId = st.nextId := rfl

theorem writeArr_rc (st : HeapState) (a x : Nat) (es : List Val) (c : UInt64) :
    (st.writeArr a es c).getObjRefCount x = st.getObjRefCount x := rfl

theorem writeArr_read {st : HeapState} {a : Nat} {r : List Val × UInt64}
    (h : st.readArr a = .ok r) {es : List Val} {c : UInt64} (hc : es.length ≤ c.toNat) :
    (st.writeArr a es c).readArr a = .ok (es, c) := by
  obtain ⟨hrc, o, hf, ho⟩ := readArr_inv h
  have hid : o.id = a := by simpa [HeapState.findHeapObj] using List.find?_some hf
  have htag := (arr?_tag ho).1
  apply readArr_of (o := updArr a es c o) (by simpa [writeArr_rc] using hrc)
  · have hf' : st.heapObjs.find? (·.id == a) = some o := hf
    show (st.heapObjs.map (updArr a es c)).find? (·.id == a) = _
    rw [find_map_id _ _ (updArr_id a es c), hf']; rfl
  · obtain ⟨i, t, os, ss⟩ := o
    simp_all [updArr, HeapObj.arr?]

theorem writeArr_find_ne (st : HeapState) {a x : Nat} (es : List Val) (c : UInt64) (hx : x ≠ a) :
    (st.writeArr a es c).findHeapObj x = st.findHeapObj x := by
  show (st.heapObjs.map (updArr a es c)).find? (·.id == x) = _
  rw [find_map_id _ _ (updArr_id a es c)]
  show _ = st.heapObjs.find? (·.id == x)
  cases hq : st.heapObjs.find? (·.id == x) with
  | none => rfl
  | some q =>
    have hq' : q.id = x := by simpa using List.find?_some hq
    simp [updArr, hq', hx]

theorem writeArr_readArr_ne (st : HeapState) {a x : Nat} (es : List Val) (c : UInt64) (hx : x ≠ a) :
    (st.writeArr a es c).readArr x = st.readArr x := by
  simp [HeapState.readArr, writeArr_rc, writeArr_find_ne st es c hx]

/-! ## Reference-count steps -/

theorem getD_mem {es : List Val} {n : Nat} (hn : n < es.length) : es.getD n .unit ∈ es :=
  (List.getElem_eq_getD _).symm ▸ List.getElem_mem hn

theorem readArr_setObjRc {st : HeapState} {o rc : Nat} (h : rc ≠ 0) (ho : st.getObjRefCount o ≠ 0)
    (x : Nat) : (st.setObjRc o rc).readArr x = st.readArr x := by
  by_cases hx : x = o
  · subst hx; simp [HeapState.readArr, rc_setObjRc_self _ _ _ h, find_setObjRc _ _ _ _ h, h, ho]
  · simp [HeapState.readArr, rc_setObjRc_ne _ _ hx, find_setObjRc _ _ _ _ h]

theorem incRefVal_of_not_owns {v : Val} (h : v.owns = false) (st : HeapState) :
    incRefVal st v = .ok st := by
  cases v <;> simp_all [incRefVal, Val.owns]

theorem decRefVal_of_not_owns {v : Val} (h : v.owns = false) (st : HeapState) :
    decRefVal st v = .ok st := by
  cases v <;> simp_all [decRefVal, Val.owns]

theorem objPtrCount_of_not_owns {v : Val} (h : v.owns = false) (x : Nat) (vs : List Val) :
    objPtrCount x (v :: vs) = objPtrCount x vs := by
  cases v <;> simp_all [objPtrCount, Val.owns]

theorem objPtrCount_pos {x : Nat} {vs : List Val} (h : .objPtr x ∈ vs) : 1 ≤ objPtrCount x vs := by
  induction vs with
  | nil => cases h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [objPtrCount]
    · have := ih h
      cases v <;> simp only [objPtrCount] <;> omega

/-- Decrementing a shared object only lowers its count. -/
theorem decRefObj_shared {st : HeapState} {o : Nat} (h : 1 < st.getObjRefCount o) :
    st.decRefObj o 1 = .ok (st.setObjRc o (st.getObjRefCount o - 1)) := by
  have h0 : (st.getObjRefCount o == 0) = false := beq_false_of_ne (by omega)
  have h1 : ¬ (1 > st.getObjRefCount o) := by omega
  unfold HeapState.decRefObj HeapState.decRefObjFuel
  simp [h0, h1, h]

theorem arrElemsLive_mono {st st' : HeapState} {es : List Val}
    (hrc : ∀ x, st.getObjRefCount x ≤ st'.getObjRefCount x) (h : ArrElemsLive st es) :
    ArrElemsLive st' es := by
  intro v hv
  rcases h v hv with h | ⟨id, rfl, hne⟩
  · exact .inl h
  · exact .inr ⟨id, rfl, by have := hrc id; omega⟩

/-- `lean_inc` of every element: succeeds on live elements, moves no object, and adds exactly
`objPtrCount x es` to every count. -/
theorem incRefVals_elems {st : HeapState} {es : List Val} (h : ArrElemsLive st es) :
    ∃ st₁, incRefVals st es = .ok st₁ ∧ st₁.nextId = st.nextId ∧ st₁.heapObjs = st.heapObjs ∧
      ∀ x, st₁.getObjRefCount x = st.getObjRefCount x + objPtrCount x es := by
  induction es generalizing st with
  | nil => exact ⟨st, rfl, rfl, rfl, fun _ => rfl⟩
  | cons v es ih =>
    have hes : ArrElemsLive st es := fun u hu => h u (List.mem_cons_of_mem v hu)
    rcases h v (List.mem_cons_self ..) with hv | ⟨id, rfl, hne⟩
    · obtain ⟨st₁, h1, hn, hh, hr⟩ := ih hes
      exact ⟨st₁, by simp [incRefVals, incRefVal_of_not_owns hv, h1], hn, hh,
        fun x => by rw [hr, objPtrCount_of_not_owns hv]⟩
    · obtain ⟨st', hinc, hn', hh', _, hself, hother⟩ := incRefObj_ok_of_rc_ne_zero hne
      have hmono : ∀ x, st.getObjRefCount x ≤ st'.getObjRefCount x := by
        intro x; by_cases hx : x = id
        · subst hx; omega
        · rw [hother x hx]; exact Nat.le_refl _
      obtain ⟨st₁, h1, hn, hh, hr⟩ := ih (arrElemsLive_mono hmono hes)
      refine ⟨st₁, by simp [incRefVals, incRefVal, hinc, h1], hn.trans hn', hh.trans hh',
        fun x => ?_⟩
      rw [hr]
      by_cases hx : x = id
      · subst hx; simp [objPtrCount, hself]; omega
      · have : (id == x) = false := beq_false_of_ne (Ne.symm hx)
        simp [objPtrCount, hother x hx, this]

/-! ## Copy-on-write (R3) -/

/-- Exclusive source: `lean_ensure_exclusive_array` is the identity. -/
theorem ensureExclusive_excl (st : HeapState) {a : Nat} (h1 : st.getObjRefCount a = 1)
    (es : List Val) (c : UInt64) : ensureExclusive st a es c = .ok (a, st) := by
  simp [ensureExclusive, h1]

/-- Exclusive copy (`expand`): ownership of the elements moves (no count changes) and the old
shell is freed; the copy is fresh with one reference. -/
theorem rc_setObjRc_zero (st : HeapState) (a : Nat) : (st.setObjRc a 0).getObjRefCount a = 0 := by
  have : (st.setObjRc a 0).refCounts.find? (fun (isObj, id, _) => isObj && id == a) = none := by
    simp only [HeapState.setObjRc, beq_self_eq_true, ↓reduceIte, List.find?_eq_none]
    rintro ⟨b, i, r⟩ he
    have := (List.mem_filter.mp he).2
    cases b <;> simp_all
  simp [HeapState.getObjRefCount, this]

theorem copyArr_excl {st : HeapState} {a : Nat} (h1 : st.getObjRefCount a = 1) (ha : a ≤ st.nextId)
    (es : List Val) {c' : UInt64} (hc : es.length ≤ c'.toNat) :
    ∃ st', copyArr st a es c' = .ok (st.nextId + 1, st') ∧
      st'.readArr (st.nextId + 1) = .ok (es, c') ∧ st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.getObjRefCount a = 0 ∧
      ∀ x, x ≠ a → x ≠ st.nextId + 1 → st'.getObjRefCount x = st.getObjRefCount x := by
  let st₀ := st.setObjRc a 0
  have hn : st₀.nextId = st.nextId := setObjRc_nextId ..
  have hne : a ≠ st₀.nextId + 1 := by omega
  have hr := readArr_allocArr st₀ hc
  simp only [HeapState.allocArr, alloc_fst, hn] at hr
  refine ⟨(st₀.allocArr es c').2, ?_, hr.1, hr.2, ?_, ?_⟩
  · simp only [copyArr, h1, ↓reduceIte]; rw [← hn]; rfl
  · rw [HeapState.allocArr, rc_alloc_ne _ _ _ _ hne]; exact rc_setObjRc_zero st a
  · intro x hxa hxn
    rw [HeapState.allocArr, rc_alloc_ne _ _ _ _ (hn ▸ hxn), rc_setObjRc_ne _ _ hxa]

/-- Shared copy (`lean_copy_expand_array` on `rc > 1`): the source keeps its contents and loses
exactly one reference, every element gains `objPtrCount` references, and the copy is the fresh
object `nextId + 1` with one reference. `a ≤ nextId` is the allocator invariant. -/
theorem copyArr_shared {st : HeapState} {a : Nat} {es : List Val} {c : UInt64}
    (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a ≠ 1) (ha : a ≤ st.nextId)
    (hl : ArrElemsLive st es) {c' : UInt64} (hc : es.length ≤ c'.toNat) :
    ∃ st', copyArr st a es c' = .ok (st.nextId + 1, st') ∧
      st'.readArr (st.nextId + 1) = .ok (es, c') ∧ st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.readArr a = .ok (es, c) ∧
      st'.getObjRefCount a + 1 = st.getObjRefCount a + objPtrCount a es ∧
      ∀ x, x ≠ a → x ≠ st.nextId + 1 →
        st'.getObjRefCount x = st.getObjRefCount x + objPtrCount x es := by
  obtain ⟨hrc, o, hf, ho⟩ := readArr_inv h
  obtain ⟨st₁, hinc, hn₁, hh₁, hr₁⟩ := incRefVals_elems hl
  have hne : a ≠ st.nextId + 1 := by omega
  let st₂ := st₁.setObjRc a (st₁.getObjRefCount a - 1)
  have h2 : st₁.getObjRefCount a - 1 ≠ 0 := by rw [hr₁]; omega
  have hn : st₂.nextId = st.nextId := (setObjRc_nextId ..).trans hn₁
  have hr := readArr_allocArr st₂ hc
  simp only [HeapState.allocArr, alloc_fst, hn] at hr
  refine ⟨(st₂.allocArr es c').2, ?_, hr.1, hr.2, ?_, ?_, ?_⟩
  · simp only [copyArr, h1, ↓reduceIte, hinc]; rw [← hn]; rfl
  · have hf₂ : st₂.findHeapObj a = some o := by
      rw [find_setObjRc _ _ _ _ h2]; simpa [HeapState.findHeapObj, hh₁] using hf
    refine readArr_of ?_ ?_ ho
    · rw [HeapState.allocArr, rc_alloc_ne _ _ _ _ (hn ▸ hne), rc_setObjRc_self _ _ _ h2]; exact h2
    · rw [HeapState.allocArr, find_alloc_ne _ _ _ _ (hn ▸ hne), hf₂]
  · rw [HeapState.allocArr, rc_alloc_ne _ _ _ _ (hn ▸ hne), rc_setObjRc_self _ _ _ h2, hr₁]
    omega
  · intro x hxa hxn
    rw [HeapState.allocArr, rc_alloc_ne _ _ _ _ (hn ▸ hxn), rc_setObjRc_ne _ _ hxa, hr₁]

/-! ## Entries -/

section Entries

variable (arch : TargetArch) {st : HeapState} {a : Nat} {es : List Val} {c : UInt64}

theorem idxOf_box {n : Nat} (hn : n ≤ maxSmallNat arch) : idxOf (.u64 (tagSmallWord n)) = some n := by
  simp [idxOf, isTaggedScalarWord_tagSmallWord, untagSmallWord_tagSmallWord hn]

theorem rt_mkEmpty (st : HeapState) :
    ∃ id st', ArrSym.mkEmpty.sem arch [] st = .ok (.objPtr id, st') ∧
      st'.readArr id = .ok ([], 0) ∧ st'.getObjRefCount id = 1 :=
  ⟨_, _, rfl, readArr_allocArr st (by simp)⟩

/-- `lean_array_get_size` is `lean_box(m_size)` and moves no count. -/
theorem rt_getSize (h : st.readArr a = .ok (es, c)) (hs : es.length ≤ maxSmallNat arch) :
    ArrSym.getSize.sem arch [.objPtr a] st = .ok (.u64 (tagSmallWord es.length), st) := by
  simp [ArrSym.sem, withArr, h, boxSize, hs, Except.map]

/-- `lean_array_fget` is the element plus one `lean_inc`. -/
theorem rt_fget (h : st.readArr a = .ok (es, c)) {i : Val} {n : Nat} (hi : idxOf i = some n)
    (hn : n < es.length) :
    ArrSym.fget.sem arch [.objPtr a, i] st =
      (incRefVal st (es.getD n .unit)).map (es.getD n .unit, ·) := by
  simp [ArrSym.sem, withArr, h, hi, hn]

/-- An object element is returned with exactly one fresh reference. -/
theorem rt_fget_obj (h : st.readArr a = .ok (es, c)) {i : Val} {n e : Nat} (hi : idxOf i = some n)
    (hn : n < es.length) (he : es.getD n .unit = .objPtr e) (hl : ArrElemsLive st es) :
    ∃ st', ArrSym.fget.sem arch [.objPtr a, i] st = .ok (.objPtr e, st') ∧
      st'.getObjRefCount e = st.getObjRefCount e + 1 ∧
      ∀ x, x ≠ e → st'.getObjRefCount x = st.getObjRefCount x := by
  have hmem : Val.objPtr e ∈ es := he ▸ getD_mem hn
  have hne : st.getObjRefCount e ≠ 0 := by
    rcases hl _ hmem with h | ⟨_, hid, h⟩
    · simp [Val.owns] at h
    · cases hid; exact h
  obtain ⟨st', hinc, -, -, -, hself, hother⟩ := incRefObj_ok_of_rc_ne_zero hne
  exact ⟨st', by rw [rt_fget arch h hi hn, he]; simp [incRefVal, hinc, Except.map], hself, hother⟩

/-- `lean_array_get_borrowed` in bounds returns the element and moves no count. -/
theorem rt_getBorrowed (h : st.readArr a = .ok (es, c)) (d : Val) {i : Val} {n : Nat}
    (hi : idxOf i = some n) (hn : n < es.length) :
    ArrSym.getBorrowed.sem arch [d, .objPtr a, i] st = .ok (es.getD n .unit, st) := by
  simp [ArrSym.sem, withArr, h, hi, hn]

/-- `fget` out of bounds fails closed. -/
theorem rt_fget_oob (h : st.readArr a = .ok (es, c)) {i : Val} {n : Nat} (hi : idxOf i = some n)
    (hn : es.length ≤ n) :
    ArrSym.fget.sem arch [.objPtr a, i] st = .error (.outOfBounds n es.length) := by
  simp [ArrSym.sem, withArr, h, hi, Nat.not_lt.mpr hn]

/-- Exclusive `fset`: in place, after `lean_dec` of the old element. -/
theorem rt_fset_excl (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1) {i v : Val}
    {n : Nat} (hi : idxOf i = some n) (hn : n < es.length) :
    ArrSym.fset.sem arch [.objPtr a, i, v] st =
      (decRefVal st (es.getD n .unit)).map fun st₂ => (.objPtr a, st₂.writeArr a (es.set n v) c) := by
  simp only [ArrSym.sem, withArr, h, hi, hn, ite_true, fsetCore, ensureExclusive_excl st h1]
  cases decRefVal st (es.getD n .unit) <;> rfl

/-- Shared `fset`: copy-on-write. The source still reads back its old elements, the result is the
fresh `nextId + 1` holding `es.set n v` with one reference. -/
theorem rt_fset_shared (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a ≠ 1)
    (ha : a ≤ st.nextId) (hl : ArrElemsLive st es) (hel : ∀ e, .objPtr e ∈ es → e ≤ st.nextId)
    {i v : Val} {n : Nat} (hi : idxOf i = some n) (hn : n < es.length) :
    ∃ st', ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.readArr (st.nextId + 1) = .ok (es.set n v, c) ∧
      st'.getObjRefCount (st.nextId + 1) = 1 ∧ st'.readArr a = .ok (es, c) := by
  have hc := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  obtain ⟨st₁, hcp, hr, hrc, hsrc, hsa, hx⟩ := copyArr_shared h h1 ha hl hc
  have hfresh : st.nextId + 1 ≠ a := by omega
  have hdec : ∃ st₂, decRefVal st₁ (es.getD n .unit) = .ok st₂ ∧
      st₂.readArr (st.nextId + 1) = .ok (es, c) ∧ st₂.getObjRefCount (st.nextId + 1) = 1 ∧
      st₂.readArr a = .ok (es, c) := by
    have hmem : es.getD n .unit ∈ es := getD_mem hn
    rcases hl _ hmem with hv | ⟨e, he, hne⟩
    · exact ⟨st₁, decRefVal_of_not_owns hv _, hr, hrc, hsrc⟩
    · rw [he] at hmem ⊢
      have hpos := objPtrCount_pos hmem
      have hgt : 1 < st₁.getObjRefCount e := by
        by_cases hea : e = a
        · subst hea; omega
        · by_cases hen : e = st.nextId + 1
          · have := hel e hmem; omega
          · rw [hx e hea hen]; omega
      have hrd' := readArr_setObjRc (st := st₁) (o := e) (by omega : st₁.getObjRefCount e - 1 ≠ 0)
        (by omega)
      refine ⟨st₁.setObjRc e (st₁.getObjRefCount e - 1), by simp [decRefVal, decRefObj_shared hgt], by rw [hrd']; exact hr, ?_,
        by rw [hrd']; exact hsrc⟩
      by_cases hen : st.nextId + 1 = e
      · subst hen; omega
      · rw [rc_setObjRc_ne _ _ hen]; exact hrc
  obtain ⟨st₂, hd, hr₂, hrc₂, hsrc₂⟩ := hdec
  refine ⟨st₂.writeArr (st.nextId + 1) (es.set n v) c, ?_, writeArr_read hr₂ (by simpa using hc),
    by rw [writeArr_rc]; exact hrc₂, by rw [writeArr_readArr_ne _ _ _ hfresh.symm]; exact hsrc₂⟩
  simp only [ArrSym.sem, withArr, h, hi, hn, ite_true, fsetCore, ensureExclusive, h1, ite_false,
    hcp, hd]

/-- Exclusive `push` with spare capacity: in place, size `+ 1`. -/
theorem rt_push_excl (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    (hroom : es.length < c.toNat) (v : Val) :
    ArrSym.push.sem arch [.objPtr a, v] st = .ok (.objPtr a, st.writeArr a (es ++ [v]) c) ∧
      (st.writeArr a (es ++ [v]) c).readArr a = .ok (es ++ [v], c) := by
  refine ⟨?_, writeArr_read h (by simp; omega)⟩
  simp [ArrSym.sem, withArr, h, pushCore, pushTarget, h1, hroom]

theorem expandCap_toNat {c : UInt64} (hc : c.toNat < 2 ^ 62) : (expandCap c).toNat = 2 * c.toNat + 2 := by
  simp only [expandCap, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_ofNat]
  omega

/-- Shared `push`: copy-on-write; the source keeps its elements, the result holds `es ++ [v]` with
one reference. (`c < 2⁶²` rules out the `size_t` wrap of the doubled capacity.) -/
theorem rt_push_shared (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a ≠ 1)
    (ha : a ≤ st.nextId) (hl : ArrElemsLive st es) (hc : c.toNat < 2 ^ 62) (v : Val) :
    ∃ st' c', ArrSym.push.sem arch [.objPtr a, v] st = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.readArr (st.nextId + 1) = .ok (es ++ [v], c') ∧
      st'.getObjRefCount (st.nextId + 1) = 1 ∧ st'.readArr a = .ok (es, c) := by
  have hle := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  have he := expandCap_toNat hc
  let c' := if c.toNat < 2 * es.length + 1 then expandCap c else c
  have hc' : es.length < c'.toNat := by simp only [c']; split <;> omega
  obtain ⟨st₁, hcp, hr, hrc, hsrc, _, _⟩ := copyArr_shared h h1 ha hl (Nat.le_of_lt hc')
  refine ⟨st₁.writeArr (st.nextId + 1) (es ++ [v]) c', c', ?_,
    writeArr_read hr (by simp; omega), by rw [writeArr_rc]; exact hrc,
    by rw [writeArr_readArr_ne _ _ _ (by omega)]; exact hsrc⟩
  have ht : pushTarget st a es c = .ok (st.nextId + 1, st₁, c') := by
    simp [pushTarget, h1, c', hcp, Except.map]
  simp [ArrSym.sem, withArr, h, pushCore, ht, hc']

end Entries

/-! ## Non-vacuity and seeded mutants

`σ₂` is a concrete heap: array `2` holding the live element `1`, capacity `4`, shared (`rc = 2`). -/

section Concrete

local notation "σ₂" => HeapState.mk [] 2 [] [(Bool.true, 2, 2), (Bool.true, 1, 1)]
  [HeapObj.mk 2 arrTag [Val.objPtr 1] [Val.u64 4], HeapObj.mk 1 0 [] []]

local notation "i₀" => Val.u64 (tagSmallWord 0)

/-- Hypotheses of the shared COW theorems hold on `σ₂` (they are not vacuous). -/
theorem arr_sigma_shared :
    HeapState.readArr σ₂ 2 = .ok ([.objPtr 1], 4) ∧ HeapState.getObjRefCount σ₂ 2 = 2 ∧ ArrElemsLive σ₂ [.objPtr 1] := by
  refine ⟨rfl, rfl, ?_⟩
  intro v hv
  rw [List.mem_singleton.mp hv]
  exact .inr ⟨1, rfl, by decide⟩

/-- Positive witness: `#[] |>.push x |>.push x |>.size = 2` through `evalCodeRt` over the
substrate table extended with the array entries; the result is `lean_box(2)`. -/
theorem arr_pushPushSize_witness :
    (evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8 (VarEnv.empty.bind 0 (.u64 7))
      HeapState.empty
      (.letBind 1 .objPtr (lowerArrCall .mkEmpty []) <|
       .letBind 2 .objPtr (lowerArrCall .push [1, 0]) <|
       .letBind 3 .objPtr (lowerArrCall .push [2, 0]) <|
       .letBind 4 .taggedPtr (lowerArrCall .getSize [3]) (.ret 4))).toOption.map (·.1) =
      some (.u64 (tagSmallWord 2)) := by
  decide

/-- Shared `fset` preserves the source; `fget` adds one reference to its element; `push` grows the
size by one (concrete instances of `rt_fset_shared`, `rt_fget_obj`, `rt_push_shared`). -/
theorem arr_sigma_entries :
    arrAfter (ArrSym.fset.sem .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 2 = some ([.objPtr 1], 4) ∧
    arrAfter (ArrSym.fset.sem .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 3 = some ([.u64 7], 4) ∧
    rcAfter (ArrSym.fget.sem .x86_64 [.objPtr 2, i₀] σ₂) 1 = some 2 ∧
    (arrAfter (ArrSym.push.sem .x86_64 [.objPtr 2, .u64 7] σ₂) 3).map (·.1.length) = some 2 := by
  decide

/-- Mutant 1 (in-place `fset` on a shared array, no `lean_ensure_exclusive_array`): the other
holder of array `2` observes the write. -/
theorem mutantFsetNoCow_killed :
    arrAfter (mutantFsetNoCow [.objPtr 2, i₀, .u64 7] σ₂) 2 ≠
      arrAfter (ArrSym.fset.sem .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 2 := by
  decide

/-- Mutant 2 (`fget` without `lean_inc`): the owned result carries no reference of its own. -/
theorem mutantFgetNoInc_killed :
    rcAfter (mutantFgetNoInc [.objPtr 2, i₀] σ₂) 1 ≠
      rcAfter (ArrSym.fget.sem .x86_64 [.objPtr 2, i₀] σ₂) 1 := by
  decide

/-- Mutant 3 (`push` without `m_size + 1`): the size after the push is wrong. -/
theorem mutantPushNoGrow_killed :
    (match mutantPushNoGrow [.objPtr 2, .u64 7] σ₂ with
      | .ok (.objPtr r, st) => (st.readArr r).toOption.map (fun p : List Val × UInt64 => p.1.length)
      | _ => none) ≠
    (match ArrSym.push.sem .x86_64 [.objPtr 2, .u64 7] σ₂ with
      | .ok (.objPtr r, st) => (st.readArr r).toOption.map (fun p : List Val × UInt64 => p.1.length)
      | _ => none) := by
  decide

end Concrete

end LeanNative.Proofs.H3.ArraySoundness
