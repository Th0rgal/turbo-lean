import LeanNative.Runtime.ArrayRuntime
import LeanNative.Proofs.H3.StringSoundness
import LeanNative.Proofs.H3.ClosureSoundness
import LeanNative.Proofs.H3.NatSoundness

/-!
# H3.2-A1 `Array` runtime soundness

Kernel-checked properties of `LeanNative.Runtime.ArrSym` (`ArrayRuntime.lean`):

* **Table (R1/R2).** `arrayRuntimeTable` resolves exactly the 16 `ArrSym` names (9 A1 + 7 A2), which are pairwise
  distinct and disjoint from `RtSym`, `NatRtSym`, `ClosureRtSym` and `StrSym`; `withArrays`
  resolves them and otherwise defers to the base table; a lowered call runs its entry through
  `evalExprRt`.
* **Heap representation & framing.** `allocArr`, `readArr` and `writeArr` read back what they
  store and preserve `HeapExtends` / `HeapLiveExtends` / `HeapPreservesOther` /
  `HeapPreservesSurviving` / `HeapIdsBounded`.
* **Copy-on-write (R3).** An exclusive source is reused in place (`fset`, `push` with room) or
  expanded (`push` when full, `copy_expand_array`). A shared source keeps its contents, loses
  exactly one reference, and every element gains `objPtrCount` references (`lean_inc` in
  `lean_copy_expand_array`); the copy is the fresh object `nextId + 1` with `rc = 1`. Capacity
  expansion overflow (`¬ (c.toNat < (expandCap c).toNat)`) fails closed with `.arithmeticOverflow`.
* **Entries.** Complete entry-level theorems for `mk_empty_array`, `get_size`, `fget`,
  `fget_borrowed`, `get_borrowed` (in-bounds & out-of-bounds `lean_inc(def_val)`), `fset`
  (exclusive immediate / shared element / unique element release, and shared COW with net RC
  accounting for both shared and uniquely owned overwritten elements), `set` (in-bounds &
  out-of-bounds `lean_array_set_panic` dropping `v`), `push` (exclusive with room, exclusive full,
  exclusive overflow, shared COW), and `copy_expand_array` (exclusive, shared, overflow).
* **ILP32 index validation.** `idxOf .wasm32` rejects `2^31`.
* **Mutants.** Five non-trivial seeded mutants (`mutantFsetNoCow`, `mutantFgetNoInc`,
  `mutantPushNoGrow`, `mutantCopyNoInc`, `mutantFsetNoDec`) are refuted on concrete heaps by the
  kernel, alongside positive agreement witnesses showing non-triviality.
-/

namespace LeanNative.Proofs.H3.ArraySoundness

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime
open LeanNative.Proofs.H3.StringSoundness (rc_setObjRc_self rc_setObjRc_ne find_setObjRc
  setObjRc_nextId alloc_fst rc_alloc_self rc_alloc_ne find_alloc_self find_alloc_ne find_map_id)
open LeanNative.Proofs.H3.Closure (incRefObj_ok_of_rc_ne_zero)
open LeanNative.Proofs.H3.Nat (isValidSmallWordBool_tagSmallWord untagSmallWord_tagSmallWord)

/-! ## Table -/

theorem arrSym_count : ArrSym.all.length = 21 := by decide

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

/-- ABI shape: only mutating/consuming array entries take owned arguments; every other entry
borrows its object arguments; every entry's C prototype in pinned `v4.36.0` `lean.h` returns
`lean_obj_res` / `lean_object *` (`.owned` in `AbiSig`) except `lean_array_size` (`size_t`),
`lean_array_uget_borrowed` (`b_lean_obj_res`), and `lean_is_exclusive_obj` (`uint8_t`). -/
theorem arrSym_sig_modes (r : ArrSym) :
    (.owned ∈ r.sig.args ↔ r = .fset ∨ r = .set ∨ r = .push ∨ r = .copyExpand ∨ r = .uset ∨
        r = .mkArray ∨ r = .pop ∨ r = .propagateMark ∨ r = .markLinear ∨ r = .toList ∨
        r = .arrayMk) ∧
      (r.sig.ret = .owned ↔ r ≠ .usize ∧ r ≠ .ugetBorrowed ∧ r ≠ .isExclusiveObj) := by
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

/-! ## Heap representation and framing helpers -/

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

theorem liveHeapObj_inv {st : HeapState} {id : Nat} {o : HeapObj}
    (h : st.liveHeapObj id = .ok o) :
    st.getObjRefCount id ≠ 0 ∧ st.findHeapObj id = some o := by
  unfold HeapState.liveHeapObj at h
  split at h
  · cases h
  · rename_i hrc
    have hne : st.getObjRefCount id ≠ 0 := by simpa using hrc
    split at h
    · cases h; exact ⟨hne, by assumption⟩
    · cases h

theorem liveHeapObj_of {st : HeapState} {id : Nat} {o : HeapObj}
    (hrc : st.getObjRefCount id ≠ 0) (hf : st.findHeapObj id = some o) :
    st.liveHeapObj id = .ok o := by
  simp [HeapState.liveHeapObj, hrc, hf]

theorem rc_ne_zero_le_nextId {st : HeapState} (hb : HeapIdsBounded st) {id : Nat}
    (hrc : st.getObjRefCount id ≠ 0) : id ≤ st.nextId := by
  unfold HeapState.getObjRefCount at hrc
  cases hf : st.refCounts.find? (fun (isObj, i, _) => isObj && i == id) with
  | none => simp [hf] at hrc
  | some entry =>
    obtain ⟨isObj, i, rc⟩ := entry
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact hp.2 ▸ hb.1 isObj i rc hmem hp.1

theorem readArr_elem_lt_of_acyclic {st : HeapState} {a e : Nat} {es : List Val} {c : UInt64}
    (hacyc : HeapAcyclic st) (h : st.readArr a = .ok (es, c)) (he : .objPtr e ∈ es) : e < a := by
  obtain ⟨_, o, hf, ho⟩ := readArr_inv h
  have hid : o.id = a := by simpa [HeapState.findHeapObj] using List.find?_some hf
  have hmem : o ∈ st.heapObjs := List.mem_of_find?_eq_some hf
  have hof : o.objFields = es := (arr?_tag ho).2.1
  exact hid ▸ hacyc o hmem e (hof ▸ he)

theorem readArr_allocArr (st : HeapState) {es : List Val} {c : UInt64} (h : es.length ≤ c.toNat) :
    (st.allocArr es c).2.readArr (st.allocArr es c).1 = .ok (es, c) ∧
      (st.allocArr es c).2.getObjRefCount (st.allocArr es c).1 = 1 :=
  ⟨readArr_of (by simp [HeapState.allocArr, rc_alloc_self]) (find_alloc_self ..) (arr?_of h),
    rc_alloc_self ..⟩

theorem allocArr_heapIdsBounded {st : HeapState} (hb : HeapIdsBounded st) (es : List Val)
    (c : UInt64) : HeapIdsBounded (st.allocArr es c).2 := by
  refine ⟨?_, ?_⟩
  · intro isObj id rc hmem his
    simp only [HeapState.allocArr, HeapState.allocHeapCtor] at hmem ⊢
    rcases List.mem_cons.mp hmem with hhd | htl
    · cases hhd; omega
    · have := hb.1 isObj id rc (List.mem_filter.mp htl).1 his; omega
  · intro o hmem
    simp only [HeapState.allocArr, HeapState.allocHeapCtor] at hmem ⊢
    rcases List.mem_cons.mp hmem with hhd | htl
    · subst hhd; simp
    · have := hb.2 o (List.mem_filter.mp htl).1; omega

theorem allocArr_heapExtends {st : HeapState} (hb : HeapIdsBounded st) (es : List Val)
    (c : UInt64) : HeapExtends st (st.allocArr es c).2 := by
  refine ⟨by simp [HeapState.allocArr, HeapState.allocHeapCtor], ?_, ?_⟩
  · intro id hrc
    have hle := rc_ne_zero_le_nextId hb hrc
    exact rc_alloc_ne st arrTag es [.u64 c] (by omega)
  · intro id o ho
    obtain ⟨hrc, hf⟩ := liveHeapObj_inv ho
    have hle := rc_ne_zero_le_nextId hb hrc
    exact liveHeapObj_of
      (by rw [HeapState.allocArr, rc_alloc_ne st arrTag es [.u64 c] (by omega)]; exact hrc)
      (by rw [HeapState.allocArr, find_alloc_ne st arrTag es [.u64 c] (by omega)]; exact hf)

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

theorem writeArr_liveHeapObj_ne (st : HeapState) {a x : Nat} (es : List Val) (c : UInt64)
    (hx : x ≠ a) : (st.writeArr a es c).liveHeapObj x = st.liveHeapObj x := by
  simp [HeapState.liveHeapObj, writeArr_rc, writeArr_find_ne st es c hx]

theorem writeArr_preservesOther (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) :
    HeapPreservesOther a st (st.writeArr a es c) :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun id _ hne ho => by rw [writeArr_liveHeapObj_ne st es c hne]; exact ho⟩

theorem writeArr_heapIdsBounded {st : HeapState} (hb : HeapIdsBounded st) (a : Nat)
    (es : List Val) (c : UInt64) : HeapIdsBounded (st.writeArr a es c) := by
  refine ⟨hb.1, ?_⟩
  intro o hmem
  simp only [HeapState.writeArr, List.mem_map] at hmem
  obtain ⟨q, hq, rfl⟩ := hmem
  have := hb.2 q hq
  show (updArr a es c q).id ≤ st.nextId
  rw [updArr_id]; exact this

theorem setObjRc_nonzero_heapIdsBounded {st : HeapState} (hb : HeapIdsBounded st) {a rc : Nat}
    (ha : a ≤ st.nextId) (hrc : rc ≠ 0) : HeapIdsBounded (st.setObjRc a rc) := by
  have hbeq : (rc == 0) = false := beq_false_of_ne hrc
  refine ⟨?_, ?_⟩
  · intro isObj id r hmem his
    simp only [HeapState.setObjRc, hbeq, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
    rcases List.mem_cons.mp hmem with hhd | htl
    · cases hhd; exact ha
    · exact hb.1 isObj id r (List.mem_filter.mp htl).1 his
  · simp only [HeapState.setObjRc, hbeq, Bool.false_eq_true, ↓reduceIte]; exact hb.2

theorem setObjRc_zero_heapIdsBounded {st : HeapState} (hb : HeapIdsBounded st) (a : Nat) :
    HeapIdsBounded (st.setObjRc a 0) := by
  refine ⟨?_, ?_⟩
  · intro isObj id r hmem his
    simp only [HeapState.setObjRc, beq_self_eq_true, ↓reduceIte] at hmem ⊢
    exact hb.1 isObj id r (List.mem_filter.mp hmem).1 his
  · intro o hmem
    simp only [HeapState.setObjRc, beq_self_eq_true, ↓reduceIte] at hmem ⊢
    exact hb.2 o (List.mem_filter.mp hmem).1

theorem setObjRc_zero_find_ne (st : HeapState) {a x : Nat} (hx : x ≠ a) :
    (st.setObjRc a 0).findHeapObj x = st.findHeapObj x := by
  simp only [HeapState.setObjRc, beq_self_eq_true, ↓reduceIte, HeapState.findHeapObj]
  rw [List.find?_filter]
  congr 1; funext o
  cases h : (o.id == x)
  · simp
  · have : o.id = x := by simpa using h
    simp [this, hx]

theorem setObjRc_zero_preservesOther (st : HeapState) (a : Nat) :
    HeapPreservesOther a st (st.setObjRc a 0) := by
  refine ⟨by rw [setObjRc_nextId]; exact Nat.le_refl _, fun id hne _ => rc_setObjRc_ne st 0 hne, ?_⟩
  intro id o hne ho
  obtain ⟨hrc, hf⟩ := liveHeapObj_inv ho
  exact liveHeapObj_of (by rw [rc_setObjRc_ne st 0 hne]; exact hrc)
    (by rw [setObjRc_zero_find_ne st hne]; exact hf)

/-! ## Reference-count steps and release -/

theorem getD_mem {es : List Val} {n : Nat} (hn : n < es.length) : es.getD n .unit ∈ es :=
  (List.getElem_eq_getD _).symm ▸ List.getElem_mem hn

theorem readArr_setObjRc {st : HeapState} {o rc : Nat} (h : rc ≠ 0) (ho : st.getObjRefCount o ≠ 0)
    (x : Nat) : (st.setObjRc o rc).readArr x = st.readArr x := by
  by_cases hx : x = o
  · subst hx; simp [HeapState.readArr, rc_setObjRc_self _ _ _ h, find_setObjRc _ _ _ _ h, h, ho]
  · simp [HeapState.readArr, rc_setObjRc_ne _ _ hx, find_setObjRc _ _ _ _ h]

theorem liveHeapObj_setObjRc {st : HeapState} {o rc : Nat} (h : rc ≠ 0)
    (ho : st.getObjRefCount o ≠ 0) (x : Nat) :
    (st.setObjRc o rc).liveHeapObj x = st.liveHeapObj x := by
  by_cases hx : x = o
  · subst hx; simp [HeapState.liveHeapObj, rc_setObjRc_self _ _ _ h, find_setObjRc _ _ _ _ h, h, ho]
  · simp [HeapState.liveHeapObj, rc_setObjRc_ne _ _ hx, find_setObjRc _ _ _ _ h]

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

theorem objPtrCount_eq_zero_of_not_mem {x : Nat} {vs : List Val} (h : .objPtr x ∉ vs) :
    objPtrCount x vs = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hne : v ≠ .objPtr x := fun hv => h (hv ▸ List.mem_cons_self ..)
    have hrest : .objPtr x ∉ vs := fun hm => h (List.mem_cons_of_mem v hm)
    cases v with
    | objPtr id =>
      have : id ≠ x := fun hi => hne (by rw [hi])
      simp [objPtrCount, beq_false_of_ne this, ih hrest]
    | _ => simp [objPtrCount, ih hrest]

/-- Decrementing a shared object only lowers its count. -/
theorem decRefObj_shared {st : HeapState} {o : Nat} (h : 1 < st.getObjRefCount o) :
    st.decRefObj o 1 = .ok (st.setObjRc o (st.getObjRefCount o - 1)) := by
  have h0 : (st.getObjRefCount o == 0) = false := beq_false_of_ne (by omega)
  have h1 : ¬ (1 > st.getObjRefCount o) := by omega
  unfold HeapState.decRefObj HeapState.decRefObjFuel
  simp [h0, h1, h]

theorem decRefValsFuel_non_owning :
    ∀ {fuel : Nat} {st : HeapState} {vs : List Val},
      (∀ u ∈ vs, u.owns = false) → vs.length ≤ fuel →
      HeapState.decRefValsFuel fuel st vs = .ok st
  | _, st, [], _, _ => by simp [HeapState.decRefValsFuel]
  | 0, _, _ :: _, _, hlen => by simp at hlen
  | fuel + 1, st, v :: vs, howns, hlen => by
    have hv : v.owns = false := howns v (List.mem_cons_self ..)
    have hvs : ∀ u ∈ vs, u.owns = false := fun u hu => howns u (List.mem_cons_of_mem v hu)
    have hlen' : vs.length ≤ fuel := by simp at hlen; omega
    cases v with
    | objPtr _ => simp [Val.owns] at hv
    | sarrayId _ => simp [Val.owns] at hv
    | tuple ts =>
      simp only [HeapState.decRefValsFuel, hv, Bool.false_eq_true, ↓reduceIte]
      exact decRefValsFuel_non_owning hvs hlen'
    | _ =>
      simp only [HeapState.decRefValsFuel]
      exact decRefValsFuel_non_owning hvs hlen'

private theorem list_sum_map_ge_of_mem {α : Type} (f : α → Nat) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => by cases h
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp only [List.map_cons, List.sum_cons]; omega
    · have := list_sum_map_ge_of_mem f h'
      simp only [List.map_cons, List.sum_cons]; omega

private theorem setObjRc_one_zero (st : HeapState) (e : Nat) :
    (st.setObjRc e 1).setObjRc e 0 = st.setObjRc e 0 := by
  have h10 : ((1 : Nat) == 0) = false := by decide
  simp only [HeapState.setObjRc, h10, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    List.filter_cons, Bool.not_true, bne_self_eq_false, Bool.or_self, List.filter_filter]
  congr 1
  exact List.filter_congr (fun x _ => by simp)

/-- Releasing an exclusive (`rc = 1`) object whose object fields are non-owning frees it cleanly
via `setObjRc e 0` and preserves every other live object. -/
theorem decRefObj_unique_leaf {st : HeapState} {e : Nat} {oe : HeapObj}
    (h1 : st.getObjRefCount e = 1) (hf : st.findHeapObj e = some oe)
    (hfields : ∀ u ∈ oe.objFields, u.owns = false) :
    st.decRefObj e 1 = .ok (st.setObjRc e 0) := by
  have hmemObj : oe ∈ st.heapObjs := List.mem_of_find?_eq_some hf
  have hlenObj : 1 ≤ st.heapObjs.length := List.length_pos_of_mem hmemObj
  have hsum : oe.objFields.length ≤ (st.heapObjs.map (·.objFields.length)).sum :=
    list_sum_map_ge_of_mem (·.objFields.length) hmemObj
  have hfuel : oe.objFields.length + 2 ≤ st.releaseFuelBound := by
    unfold HeapState.releaseFuelBound; omega
  obtain ⟨k, hk⟩ : ∃ k, st.releaseFuelBound = k + 2 := ⟨st.releaseFuelBound - 2, by omega⟩
  have hk_ge : oe.objFields.length ≤ k := by omega
  unfold HeapState.decRefObj HeapState.decRefObjFuel
  rw [hk]
  simp only [h1, Nat.one_ne_zero, beq_iff_eq, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
  have hrc1' : (st.setObjRc e 1).getObjRefCount e = 1 := rc_setObjRc_self st e 1 (by omega)
  have hf1' : (st.setObjRc e 1).findHeapObj e = some oe := by
    rw [find_setObjRc st e e 1 (by omega)]; exact hf
  simp only [HeapState.decRefValsFuel, hrc1', beq_self_eq_true, ↓reduceIte, hf1',
    Option.map_some, Option.getD_some, List.append_nil, setObjRc_one_zero]
  exact decRefValsFuel_non_owning hfields hk_ge

private theorem decRefBuf_preserves_objs {st st' : HeapState} {b c : Nat}
    (h : st.decRefBuf b c = .ok st') :
    st'.nextId = st.nextId ∧ st'.heapObjs = st.heapObjs ∧
      ∀ x, st'.getObjRefCount x = st.getObjRefCount x := by
  have hfilter : ∀ x,
      (st.refCounts.filter (fun (isObj, id, _) => isObj || id != b)).find?
        (fun (isObj, id, _) => isObj && id == x) =
      st.refCounts.find? (fun (isObj, id, _) => isObj && id == x) := by
    intro x
    rw [List.find?_filter]
    congr 1; funext ⟨isObj, id, rc⟩
    cases isObj
    · simp
    · cases heq : (id == x) <;> simp [heq]
  unfold HeapState.decRefBuf at h
  cases hfb : st.findBuffer b with
  | none => simp [hfb] at h
  | some buf =>
    simp only [hfb] at h
    split at h
    · cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
    · split at h
      · cases h
      · split at h
        · cases h; exact ⟨rfl, rfl, fun x => by simp [HeapState.getObjRefCount, hfilter x]⟩
        · split at h
          · cases h; exact ⟨rfl, rfl, fun x => by simp [HeapState.getObjRefCount, hfilter x]⟩
          · split at h
            · cases h; exact ⟨rfl, rfl, fun x => by simp [HeapState.getObjRefCount, hfilter x]⟩
            · cases h
              exact ⟨rfl, rfl, fun x => by
                simp only [HeapState.getObjRefCount, List.find?_cons, Bool.false_and]
                simp [hfilter x]⟩

private theorem incRefBuf_heapIdsBounded {st st' : HeapState} {b c : Nat}
    (hb : HeapIdsBounded st) (h : st.incRefBuf b c = .ok st') : HeapIdsBounded st' := by
  unfold HeapState.incRefBuf at h
  cases hfb : st.findBuffer b with
  | none => simp [hfb] at h
  | some buf =>
    simp only [hfb] at h
    split at h
    · cases h; exact hb
    · simp only [Except.ok.injEq] at h
      subst h
      refine ⟨?_, hb.2⟩
      intro isObj id rc hm his
      by_cases hle : st.getBufRefCount buf + c ≤ 2
      · simp only [hle, ↓reduceIte] at hm
        exact hb.1 isObj id rc (List.mem_filter.mp hm).1 his
      · simp only [hle, ↓reduceIte] at hm
        rcases List.mem_cons.mp hm with hhd | htl
        · cases hhd; cases his
        · exact hb.1 isObj id rc (List.mem_filter.mp htl).1 his

/-- Acyclic release framing: releasing a worklist whose every object pointer has `id < bound`
never alters `nextId`, `getObjRefCount x`, or `findHeapObj x` for any `x ≥ bound`. -/
theorem decRefValsFuel_preserves_ge :
    ∀ {fuel : Nat} {st st₂ : HeapState} {wl : List Val} {bound : Nat},
      HeapAcyclic st →
      (∀ id, .objPtr id ∈ wl → id < bound) →
      HeapState.decRefValsFuel fuel st wl = .ok st₂ →
      st₂.nextId = st.nextId ∧
      (∀ x, bound ≤ x → st₂.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ x, bound ≤ x → st₂.findHeapObj x = st.findHeapObj x) ∧
      HeapAcyclic st₂
  | _, st, st₂, [], _, hacyc, _, hdec => by
    simp only [HeapState.decRefValsFuel, Except.ok.injEq] at hdec
    subst hdec; exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, hacyc⟩
  | 0, _, _, _ :: _, _, _, _, hdec => by cases hdec
  | fuel + 1, st, st₂, v :: rest, bound, hacyc, hwl, hdec => by
    have hrest : ∀ id, .objPtr id ∈ rest → id < bound :=
      fun id hm => hwl id (List.mem_cons_of_mem v hm)
    cases v with
    | objPtr o =>
      have hoLt : o < bound := hwl o (List.mem_cons_self ..)
      unfold HeapState.decRefValsFuel at hdec
      dsimp +zetaHave at hdec
      split at hdec
      · cases hdec
      · rename_i hrc0
        split at hdec
        · cases fuel with
          | zero => cases hdec
          | succ f =>
            have hacyc' : HeapAcyclic (st.setObjRc o 0) := by
              intro obj hm cid hcid
              simp only [HeapState.setObjRc, beq_self_eq_true, ↓reduceIte] at hm
              exact hacyc obj (List.mem_filter.mp hm).1 cid hcid
            have hwl' : ∀ id, .objPtr id ∈ ((st.findHeapObj o).map (·.objFields)).getD [] ++ rest →
                id < bound := by
              intro id hm
              rcases List.mem_append.mp hm with h1 | h2
              · cases hf : st.findHeapObj o with
                | none => simp [hf] at h1
                | some obj =>
                  simp only [hf, Option.map_some, Option.getD_some] at h1
                  have hid : obj.id = o := by simpa [HeapState.findHeapObj] using List.find?_some hf
                  have := hacyc obj (List.mem_of_find?_eq_some hf) id h1
                  omega
              · exact hrest id h2
            obtain ⟨hn, hrc, hf, ha⟩ := decRefValsFuel_preserves_ge hacyc' hwl' hdec
            refine ⟨hn.trans (setObjRc_nextId ..), ?_, ?_, ha⟩
            · intro x hx
              rw [hrc x hx, rc_setObjRc_ne st 0 (by omega)]
            · intro x hx
              rw [hf x hx, setObjRc_zero_find_ne st (by omega)]
        · rename_i hrc1
          have hsub : st.getObjRefCount o - 1 ≠ 0 := by
            have h0 : st.getObjRefCount o ≠ 0 := by simpa using hrc0
            have h1 : st.getObjRefCount o ≠ 1 := by simpa using hrc1
            omega
          have hbeqSub : (st.getObjRefCount o - 1 == 0) = false := beq_false_of_ne hsub
          have hacyc' : HeapAcyclic (st.setObjRc o (st.getObjRefCount o - 1)) := by
            intro obj hm cid hcid
            simp only [HeapState.setObjRc, hbeqSub, Bool.false_eq_true, ↓reduceIte] at hm
            exact hacyc obj hm cid hcid
          obtain ⟨hn, hrc, hf, ha⟩ := decRefValsFuel_preserves_ge hacyc' hrest hdec
          refine ⟨hn.trans (setObjRc_nextId ..), ?_, ?_, ha⟩
          · intro x hx
            rw [hrc x hx, rc_setObjRc_ne st _ (by omega)]
          · intro x hx
            rw [hf x hx, find_setObjRc st o x _ hsub]
    | sarrayId b =>
      simp only [HeapState.decRefValsFuel] at hdec
      cases hb : st.decRefBuf b 1 with
      | error _ => simp [hb, Except.bind] at hdec
      | ok st₁ =>
        simp only [hb, Except.bind] at hdec
        obtain ⟨hn1, ho1, hrc1⟩ := decRefBuf_preserves_objs hb
        have hacyc1 : HeapAcyclic st₁ := fun obj hm => hacyc obj (ho1 ▸ hm)
        obtain ⟨hn2, hrc2, hf2, ha2⟩ := decRefValsFuel_preserves_ge hacyc1 hrest hdec
        refine ⟨hn2.trans hn1, fun x hx => (hrc2 x hx).trans (hrc1 x), ?_, ha2⟩
        intro x hx
        rw [hf2 x hx]
        simp [HeapState.findHeapObj, ho1]
    | tuple ts =>
      simp only [HeapState.decRefValsFuel] at hdec
      split at hdec
      · cases hdec
      · exact decRefValsFuel_preserves_ge hacyc hrest hdec
    | _ =>
      simp only [HeapState.decRefValsFuel] at hdec
      exact decRefValsFuel_preserves_ge hacyc hrest hdec

/-- Releasing an exclusive (`rc = 1`) object `e < a` in an acyclic heap sets `rc e = 0` and
preserves `getObjRefCount` and `findHeapObj` for every `x ≥ a` (in particular, `a` itself). -/
theorem decRefObj_unique_acyclic {st st₂ : HeapState} {e a : Nat}
    (hacyc : HeapAcyclic st) (h1 : st.getObjRefCount e = 1) (hlt : e < a)
    (hdec : st.decRefObj e 1 = .ok st₂) :
    st₂.getObjRefCount e = 0 ∧ st₂.nextId = st.nextId ∧
    (∀ x, a ≤ x → st₂.getObjRefCount x = st.getObjRefCount x) ∧
    (∀ x, a ≤ x → st₂.findHeapObj x = st.findHeapObj x) ∧
    HeapAcyclic st₂ := by
  have h10 : ((1 : Nat) == 0) = false := by decide
  unfold HeapState.decRefObj HeapState.decRefObjFuel at hdec
  dsimp +zetaHave at hdec
  simp only [h1, h10, gt_iff_lt, Nat.lt_irrefl, decide_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hdec
  cases hfuel : st.releaseFuelBound with
  | zero => rw [hfuel] at hdec; cases hdec
  | succ f1 =>
    rw [hfuel] at hdec
    have hrc1 : (st.setObjRc e 1).getObjRefCount e = 1 := rc_setObjRc_self st e 1 (by omega)
    unfold HeapState.decRefValsFuel at hdec
    dsimp +zetaHave at hdec
    simp only [hrc1, h10, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hdec
    cases f1 with
    | zero => cases hdec
    | succ f =>
      have hf1 : (st.setObjRc e 1).findHeapObj e = st.findHeapObj e :=
        find_setObjRc st e e 1 (by omega)
      rw [setObjRc_one_zero, hf1, List.append_nil] at hdec
      have hacyc0 : HeapAcyclic (st.setObjRc e 0) := by
        intro obj hm cid hcid
        simp only [HeapState.setObjRc, beq_self_eq_true, ↓reduceIte] at hm
        exact hacyc obj (List.mem_filter.mp hm).1 cid hcid
      have hwl_e : ∀ id, .objPtr id ∈ ((st.findHeapObj e).map (·.objFields)).getD [] → id < e := by
        intro id hm
        cases hfe : st.findHeapObj e with
        | none => simp [hfe] at hm
        | some obj =>
          simp only [hfe, Option.map_some, Option.getD_some] at hm
          have hid : obj.id = e := by simpa [HeapState.findHeapObj] using List.find?_some hfe
          exact hid ▸ hacyc obj (List.mem_of_find?_eq_some hfe) id hm
      obtain ⟨hn, hrcE, hfE, ha⟩ := decRefValsFuel_preserves_ge hacyc0 hwl_e hdec
      have hrc0 : (st.setObjRc e 0).getObjRefCount e = 0 := by
        have hnone : (st.setObjRc e 0).refCounts.find? (fun (isObj, id, _) => isObj && id == e) = none := by
          simp only [HeapState.setObjRc, beq_self_eq_true, ↓reduceIte, List.find?_eq_none]
          rintro ⟨b, i, r⟩ hm
          have := (List.mem_filter.mp hm).2
          cases b <;> simp_all
        simp [HeapState.getObjRefCount, hnone]
      refine ⟨(hrcE e (Nat.le_refl e)).trans hrc0, hn.trans (setObjRc_nextId ..), ?_, ?_, ha⟩
      · intro x hx
        rw [hrcE x (by omega), rc_setObjRc_ne st 0 (by omega)]
      · intro x hx
        rw [hfE x (by omega), setObjRc_zero_find_ne st (by omega)]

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

theorem incRefVals_heapIdsBounded {st st₁ : HeapState} {es : List Val}
    (hb : HeapIdsBounded st) (h : incRefVals st es = .ok st₁) : HeapIdsBounded st₁ := by
  induction es generalizing st with
  | nil => cases h; exact hb
  | cons v es ih =>
    simp only [incRefVals] at h
    cases hv : incRefVal st v with
    | error _ => simp [hv] at h
    | ok st' =>
      simp only [hv] at h
      have hb' : HeapIdsBounded st' := by
        cases v with
        | objPtr id =>
          simp only [incRefVal, HeapState.incRefObj] at hv
          split at hv
          · cases hv
          · rename_i hne
            have hle := rc_ne_zero_le_nextId hb (by simpa using hne)
            simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hv
            cases hv
            refine ⟨?_, hb.2⟩
            intro isObj i r hm his
            rcases List.mem_cons.mp hm with hhd | htl
            · cases hhd; exact hle
            · exact hb.1 isObj i r (List.mem_filter.mp htl).1 his
        | sarrayId b =>
          exact incRefBuf_heapIdsBounded hb hv
        | tuple ts =>
          simp only [incRefVal] at hv
          split at hv
          · cases hv
          · cases hv; exact hb
        | _ =>
          cases hv; exact hb
      exact ih hb' h

/-! ## Capacity growth -/

theorem expandCap_toNat {c : UInt64} (hc : c.toNat < 2 ^ 63 - 1) :
    (expandCap c).toNat = 2 * c.toNat + 2 := by
  simp only [expandCap, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_ofNat]
  omega

/-- Exact no-wrap characterization of `expandCap`: `(c + 1) * 2` strictly exceeds `c` in `UInt64`
iff `c < 2^63 - 1` (no `size_t` overflow). -/
theorem expandCap_lt_iff (c : UInt64) : c.toNat < (expandCap c).toNat ↔ c.toNat < 2 ^ 63 - 1 := by
  have hlt := c.toNat_lt
  simp only [expandCap, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_ofNat]
  omega

/-! ## Copy-on-write (R3) -/

/-- Exclusive source: `lean_ensure_exclusive_array` is the identity. -/
theorem ensureExclusive_excl (st : HeapState) {a : Nat} (h1 : st.getObjRefCount a = 1)
    (es : List Val) (c : UInt64) : ensureExclusive st a es c = .ok (a, st) := by
  simp [ensureExclusive, h1]

theorem rc_setObjRc_zero (st : HeapState) (a : Nat) : (st.setObjRc a 0).getObjRefCount a = 0 := by
  have : (st.setObjRc a 0).refCounts.find? (fun (isObj, id, _) => isObj && id == a) = none := by
    simp only [HeapState.setObjRc, beq_self_eq_true, ↓reduceIte, List.find?_eq_none]
    rintro ⟨b, i, r⟩ he
    have := (List.mem_filter.mp he).2
    cases b <;> simp_all
  simp [HeapState.getObjRefCount, this]

/-- Exclusive copy (`expand`): ownership of the elements moves (no count changes) and the old
shell is freed; the copy is fresh with one reference and `HeapPreservesOther a` holds. -/
theorem copyArr_excl {st : HeapState} {a : Nat} (h1 : st.getObjRefCount a = 1)
    (hb : HeapIdsBounded st) (es : List Val) {c' : UInt64} (hc : es.length ≤ c'.toNat) :
    ∃ st', copyArr st a es c' = .ok (st.nextId + 1, st') ∧
      st'.readArr (st.nextId + 1) = .ok (es, c') ∧ st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.getObjRefCount a = 0 ∧
      HeapPreservesOther a st st' ∧
      HeapIdsBounded st' := by
  have ha : a ≤ st.nextId := rc_ne_zero_le_nextId hb (by omega)
  let st₀ := st.setObjRc a 0
  have hb₀ : HeapIdsBounded st₀ := setObjRc_zero_heapIdsBounded hb a
  have hn : st₀.nextId = st.nextId := setObjRc_nextId ..
  have hne : a ≠ st₀.nextId + 1 := by omega
  have hr := readArr_allocArr st₀ hc
  simp only [HeapState.allocArr, alloc_fst, hn] at hr
  have hext := allocArr_heapExtends hb₀ es c'
  have hpres0 := setObjRc_zero_preservesOther st a
  refine ⟨(st₀.allocArr es c').2, ?_, hr.1, hr.2, ?_, ?_, allocArr_heapIdsBounded hb₀ es c'⟩
  · simp only [copyArr, h1, ↓reduceIte]; rw [← hn]; rfl
  · rw [HeapState.allocArr, rc_alloc_ne _ _ _ _ hne]; exact rc_setObjRc_zero st a
  · refine ⟨Nat.le_trans hpres0.1 hext.1, ?_, ?_⟩
    · intro id hida hrc
      have hrc₀ : st₀.getObjRefCount id = st.getObjRefCount id := hpres0.2.1 id hida hrc
      rw [hext.2.1 id (by omega), hrc₀]
    · intro id o hida ho
      exact hext.2.2 id o (hpres0.2.2 id o hida ho)

/-- Shared copy (`lean_copy_expand_array` on `rc > 1`): the source keeps its contents and loses
exactly one reference, every element gains `objPtrCount` references, the copy is the fresh object
`nextId + 1` with one reference, and `HeapLiveExtends (st.setObjRc a (rc a - 1)) st'`,
`HeapPreservesSurviving st st'`, and `HeapIdsBounded st'` all hold. -/
theorem copyArr_shared {st : HeapState} {a : Nat} {es : List Val} {c : UInt64}
    (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a ≠ 1) (hb : HeapIdsBounded st)
    (hl : ArrElemsLive st es) {c' : UInt64} (hc : es.length ≤ c'.toNat) :
    ∃ st', copyArr st a es c' = .ok (st.nextId + 1, st') ∧
      st'.readArr (st.nextId + 1) = .ok (es, c') ∧ st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.readArr a = .ok (es, c) ∧
      st'.getObjRefCount a + 1 = st.getObjRefCount a + objPtrCount a es ∧
      (∀ x, x ≠ a → x ≠ st.nextId + 1 →
        st'.getObjRefCount x = st.getObjRefCount x + objPtrCount x es) ∧
      HeapLiveExtends (st.setObjRc a (st.getObjRefCount a - 1)) st' ∧
      HeapPreservesSurviving st st' ∧
      (∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      HeapIdsBounded st' := by
  obtain ⟨hrc, o, hf, ho⟩ := readArr_inv h
  have ha : a ≤ st.nextId := rc_ne_zero_le_nextId hb hrc
  obtain ⟨st₁, hinc, hn₁, hh₁, hr₁⟩ := incRefVals_elems hl
  have hb₁ : HeapIdsBounded st₁ := incRefVals_heapIdsBounded hb hinc
  have hne : a ≠ st.nextId + 1 := by omega
  let st₂ := st₁.setObjRc a (st₁.getObjRefCount a - 1)
  have h2 : st₁.getObjRefCount a - 1 ≠ 0 := by rw [hr₁]; omega
  have hb₂ : HeapIdsBounded st₂ := setObjRc_nonzero_heapIdsBounded hb₁ (by omega) h2
  have hn : st₂.nextId = st.nextId := (setObjRc_nextId ..).trans hn₁
  have hr := readArr_allocArr st₂ hc
  simp only [HeapState.allocArr, alloc_fst, hn] at hr
  have hsa : (st₂.allocArr es c').2.getObjRefCount a + 1 = st.getObjRefCount a + objPtrCount a es := by
    rw [HeapState.allocArr, rc_alloc_ne _ _ _ _ (hn ▸ hne), rc_setObjRc_self _ _ _ h2, hr₁]; omega
  have hother : ∀ x, x ≠ a → x ≠ st.nextId + 1 →
      (st₂.allocArr es c').2.getObjRefCount x = st.getObjRefCount x + objPtrCount x es := by
    intro x hxa hxn
    rw [HeapState.allocArr, rc_alloc_ne _ _ _ _ (hn ▸ hxn), rc_setObjRc_ne _ _ hxa, hr₁]
  have hliveAll : ∀ id obj, st.liveHeapObj id = .ok obj →
      (st₂.allocArr es c').2.liveHeapObj id = .ok obj := by
    intro id obj hlo
    obtain ⟨hrcId, hfId⟩ := liveHeapObj_inv hlo
    have hleId : id ≤ st.nextId := rc_ne_zero_le_nextId hb hrcId
    have hneN : id ≠ st.nextId + 1 := by omega
    have hf₂ : st₂.findHeapObj id = some obj := by
      rw [find_setObjRc _ _ _ _ h2]; simpa [HeapState.findHeapObj, hh₁] using hfId
    refine liveHeapObj_of ?_ ?_
    · by_cases hia : id = a
      · subst hia; omega
      · rw [hother id hia hneN]; omega
    · rw [HeapState.allocArr, find_alloc_ne _ _ _ _ (hn ▸ hneN), hf₂]
  have hsubA : st.getObjRefCount a - 1 ≠ 0 := by omega
  refine ⟨(st₂.allocArr es c').2, ?_, hr.1, hr.2, ?_, hsa, hother, ?_, ?_, hliveAll,
    allocArr_heapIdsBounded hb₂ es c'⟩
  · simp only [copyArr, h1, ↓reduceIte, hinc]; rw [← hn]; rfl
  · have hlo : st.liveHeapObj a = .ok o := liveHeapObj_of hrc hf
    obtain ⟨hrc', hf'⟩ := liveHeapObj_inv (hliveAll a o hlo)
    exact readArr_of hrc' hf' ho
  · refine ⟨by simp [HeapState.allocArr, HeapState.allocHeapCtor, hn, setObjRc_nextId], ?_, ?_⟩
    · intro id
      by_cases hia : id = a
      · subst hia; rw [rc_setObjRc_self _ _ _ hsubA]; omega
      · rw [rc_setObjRc_ne _ _ hia]
        by_cases hin : id = st.nextId + 1
        · subst hin
          have hz : st.getObjRefCount (st.nextId + 1) = 0 :=
            match hrcN : st.getObjRefCount (st.nextId + 1) with
            | 0 => rfl
            | k + 1 => absurd (rc_ne_zero_le_nextId hb (by rw [hrcN]; omega)) (by omega)
          rw [hz]; exact Nat.zero_le _
        · rw [hother id hia hin]; omega
    · intro id obj hlo
      rw [liveHeapObj_setObjRc hsubA hrc] at hlo
      exact hliveAll id obj hlo
  · refine ⟨by simp [HeapState.allocArr, HeapState.allocHeapCtor, hn], ?_, ?_⟩
    · intro id hle hz
      have hneA : id ≠ a := fun hEq => hrc (hEq ▸ hz)
      have hneN : id ≠ st.nextId + 1 := by omega
      have hnotMem : .objPtr id ∉ es := by
        intro hm
        rcases hl _ hm with hno | ⟨j, hj, hjne⟩
        · simp [Val.owns] at hno
        · cases hj; exact hjne hz
      rw [hother id hneA hneN, hz, objPtrCount_eq_zero_of_not_mem hnotMem]
    · intro id obj hlo _; exact hliveAll id obj hlo

/-! ## Entries -/

section Entries

variable (arch : TargetArch) {st : HeapState} {a : Nat} {es : List Val} {c : UInt64}

theorem idxOf_box {n : Nat} (hn : n ≤ maxSmallNat arch) :
    idxOf arch (.u64 (tagSmallWord n)) = some n := by
  simp [idxOf, isValidSmallWordBool_tagSmallWord hn, untagSmallWord_tagSmallWord hn]

/-- On ILP32 (`TargetArch.wasm32`), `2^31` exceeds `maxSmallNat .wasm32` (`2^31 - 1`) and is
rejected by `idxOf`. -/
theorem idxOf_wasm32_rejects_2p31 : idxOf .wasm32 (.u64 (tagSmallWord (2 ^ 31))) = none := by
  decide

/-- `lean_mk_empty_array`: allocates a fresh empty array (`rc = 1`), preserving `HeapExtends` and
`HeapIdsBounded`. -/
theorem rt_mkEmpty {st : HeapState} (hb : HeapIdsBounded st) :
    ∃ id st', ArrSym.mkEmpty.sem arch [] st = .ok (.objPtr id, st') ∧
      st'.readArr id = .ok ([], 0) ∧ st'.getObjRefCount id = 1 ∧
      HeapExtends st st' ∧ HeapIdsBounded st' :=
  ⟨_, _, rfl, (readArr_allocArr st (by simp)).1, (readArr_allocArr st (by simp)).2,
    allocArr_heapExtends hb [] 0, allocArr_heapIdsBounded hb [] 0⟩

/-- `lean_array_get_size` is `lean_box(m_size)` and moves no count. -/
theorem rt_getSize (h : st.readArr a = .ok (es, c)) (hs : es.length ≤ maxSmallNat arch) :
    ArrSym.getSize.sem arch [.objPtr a] st = .ok (.u64 (tagSmallWord es.length), st) := by
  simp [ArrSym.sem, withArr, h, boxSize, hs, Except.map]

/-- `lean_array_fget` is the element plus one `lean_inc`. -/
theorem rt_fget (h : st.readArr a = .ok (es, c)) {i : Val} {n : Nat} (hi : idxOf arch i = some n)
    (hn : n < es.length) :
    ArrSym.fget.sem arch [.objPtr a, i] st =
      (incRefVal st (es.getD n .unit)).map (es.getD n .unit, ·) := by
  simp [ArrSym.sem, withArr, h, hi, hn]

/-- An object element is returned by `fget` with one fresh reference, satisfying `HeapLiveExtends`
and `HeapPreservesOther e`. -/
theorem rt_fget_obj (h : st.readArr a = .ok (es, c)) {i : Val} {n e : Nat}
    (hi : idxOf arch i = some n) (hn : n < es.length) (he : es.getD n .unit = .objPtr e)
    (hl : ArrElemsLive st es) :
    ∃ st', ArrSym.fget.sem arch [.objPtr a, i] st = .ok (.objPtr e, st') ∧
      st'.getObjRefCount e = st.getObjRefCount e + 1 ∧
      (∀ x, x ≠ e → st'.getObjRefCount x = st.getObjRefCount x) ∧
      HeapLiveExtends st st' ∧ HeapPreservesOther e st st' := by
  have hmem : Val.objPtr e ∈ es := he ▸ getD_mem hn
  have hne : st.getObjRefCount e ≠ 0 := by
    rcases hl _ hmem with h | ⟨_, hid, h⟩
    · simp [Val.owns] at h
    · cases hid; exact h
  obtain ⟨st', hinc, hn', hh', _, hself, hother⟩ := incRefObj_ok_of_rc_ne_zero hne
  have hlive : ∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o := by
    intro id o ho
    obtain ⟨hrcId, hfId⟩ := liveHeapObj_inv ho
    refine liveHeapObj_of ?_ (by simpa [HeapState.findHeapObj, hh'] using hfId)
    by_cases hEq : id = e
    · subst hEq; omega
    · rw [hother id hEq]; exact hrcId
  refine ⟨st', by rw [rt_fget arch h hi hn, he]; simp [incRefVal, hinc, Except.map], hself, hother,
    ⟨by omega, fun id => by
      by_cases hEq : id = e
      · subst hEq; omega
      · rw [hother id hEq]; exact Nat.le_refl _,
      hlive⟩,
    ⟨by omega, fun id hEq _ => hother id hEq, fun id o _ ho => hlive id o ho⟩⟩

/-- `fget` out of bounds fails closed. -/
theorem rt_fget_oob (h : st.readArr a = .ok (es, c)) {i : Val} {n : Nat}
    (hi : idxOf arch i = some n) (hn : es.length ≤ n) :
    ArrSym.fget.sem arch [.objPtr a, i] st = .error (.outOfBounds n es.length) := by
  simp [ArrSym.sem, withArr, h, hi, Nat.not_lt.mpr hn]

/-- `lean_array_fget_borrowed` in bounds returns the element without moving any reference count. -/
theorem rt_fgetBorrowed (h : st.readArr a = .ok (es, c)) {i : Val} {n : Nat}
    (hi : idxOf arch i = some n) (hn : n < es.length) :
    ArrSym.fgetBorrowed.sem arch [.objPtr a, i] st = .ok (es.getD n .unit, st) := by
  simp [ArrSym.sem, withArr, h, hi, hn]

/-- `lean_array_fget_borrowed` out of bounds fails closed. -/
theorem rt_fgetBorrowed_oob (h : st.readArr a = .ok (es, c)) {i : Val} {n : Nat}
    (hi : idxOf arch i = some n) (hn : es.length ≤ n) :
    ArrSym.fgetBorrowed.sem arch [.objPtr a, i] st = .error (.outOfBounds n es.length) := by
  simp [ArrSym.sem, withArr, h, hi, Nat.not_lt.mpr hn]

/-- `lean_array_get_borrowed` in bounds returns the element and moves no count. -/
theorem rt_getBorrowed (h : st.readArr a = .ok (es, c)) (d : Val) {i : Val} {n : Nat}
    (hi : idxOf arch i = some n) (hn : n < es.length) :
    ArrSym.getBorrowed.sem arch [d, .objPtr a, i] st = .ok (es.getD n .unit, st) := by
  simp [ArrSym.sem, withArr, h, hi, hn]

/-- `lean_array_get_borrowed` out of bounds with a non-owning default returns `d` unchanged. -/
theorem rt_getBorrowed_oob_imm (h : st.readArr a = .ok (es, c)) {d i : Val}
    (hoob : idxOf arch i = none ∨ ∃ n, idxOf arch i = some n ∧ es.length ≤ n)
    (himm : d.owns = false) :
    ArrSym.getBorrowed.sem arch [d, .objPtr a, i] st = .ok (d, st) := by
  rcases hoob with hnone | ⟨n, hsome, hge⟩
  · simp [ArrSym.sem, withArr, h, hnone, incRefVal_of_not_owns himm, Except.map]
  · simp [ArrSym.sem, withArr, h, hsome, Nat.not_lt.mpr hge, incRefVal_of_not_owns himm, Except.map]

/-- `lean_array_get_borrowed` out of bounds with a live object default executes `lean_inc(def_val)`,
preserving `HeapLiveExtends` and `HeapPreservesOther e`. -/
theorem rt_getBorrowed_oob_obj (h : st.readArr a = .ok (es, c)) {e : Nat} {i : Val}
    (hoob : idxOf arch i = none ∨ ∃ n, idxOf arch i = some n ∧ es.length ≤ n)
    (hne : st.getObjRefCount e ≠ 0) :
    ∃ st', ArrSym.getBorrowed.sem arch [.objPtr e, .objPtr a, i] st = .ok (.objPtr e, st') ∧
      st'.getObjRefCount e = st.getObjRefCount e + 1 ∧
      HeapLiveExtends st st' ∧ HeapPreservesOther e st st' := by
  obtain ⟨st', hinc, hn', hh', _, hself, hother⟩ := incRefObj_ok_of_rc_ne_zero hne
  have hlive : ∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o := by
    intro id o ho
    obtain ⟨hrcId, hfId⟩ := liveHeapObj_inv ho
    refine liveHeapObj_of ?_ (by simpa [HeapState.findHeapObj, hh'] using hfId)
    by_cases hEq : id = e
    · subst hEq; omega
    · rw [hother id hEq]; exact hrcId
  refine ⟨st', ?_, hself,
    ⟨by omega, fun id => by
      by_cases hEq : id = e
      · subst hEq; omega
      · rw [hother id hEq]; exact Nat.le_refl _,
      hlive⟩,
    ⟨by omega, fun id hEq _ => hother id hEq, fun id o _ ho => hlive id o ho⟩⟩
  rcases hoob with hnone | ⟨n, hsome, hge⟩
  · simp [ArrSym.sem, withArr, h, hnone, incRefVal, hinc, Except.map]
  · simp [ArrSym.sem, withArr, h, hsome, Nat.not_lt.mpr hge, incRefVal, hinc, Except.map]

/-- Exclusive `fset` on a non-owning immediate slot: in place, preserves `HeapPreservesOther a`. -/
theorem rt_fset_excl_imm (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    {i v : Val} {n : Nat} (hi : idxOf arch i = some n) (hn : n < es.length)
    (himm : (es.getD n .unit).owns = false) :
    let st' := st.writeArr a (es.set n v) c
    ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr a, st') ∧
      st'.readArr a = .ok (es.set n v, c) ∧
      st'.getObjRefCount a = 1 ∧
      HeapPreservesOther a st st' := by
  have hc := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  refine ⟨?_, writeArr_read h (by simpa using hc), by rw [writeArr_rc]; exact h1,
    writeArr_preservesOther st a (es.set n v) c⟩
  simp only [ArrSym.sem, withArr, h, hi, hn, ↓reduceIte, fsetCore, ensureExclusive_excl st h1,
    decRefVal_of_not_owns himm]

/-- Exclusive `fset` on a shared (`rc > 1`) object slot: in place, decrements the overwritten
element by 1, keeps `rc a = 1`, and preserves all other objects. -/
theorem rt_fset_excl_shared_elem (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    {i v : Val} {n e : Nat} (hi : idxOf arch i = some n) (hn : n < es.length)
    (he : es.getD n .unit = .objPtr e) (hgt : 1 < st.getObjRefCount e) :
    ∃ st', ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr a, st') ∧
      st'.readArr a = .ok (es.set n v, c) ∧
      st'.getObjRefCount a = 1 ∧
      st'.getObjRefCount e = st.getObjRefCount e - 1 ∧
      (∀ x, x ≠ a → x ≠ e → st'.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ id o, id ≠ a → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) := by
  have hc := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  have hea : e ≠ a := fun hEq => by subst hEq; omega
  have hsub : st.getObjRefCount e - 1 ≠ 0 := by omega
  let st₂ := st.setObjRc e (st.getObjRefCount e - 1)
  have hdec : decRefVal st (es.getD n .unit) = .ok st₂ := by
    rw [he]; simp [decRefVal, decRefObj_shared hgt, st₂]
  have hr₂ : st₂.readArr a = .ok (es, c) := by
    rw [readArr_setObjRc hsub (by omega)]; exact h
  refine ⟨st₂.writeArr a (es.set n v) c, ?_, writeArr_read hr₂ (by simpa using hc), ?_, ?_, ?_, ?_⟩
  · simp only [ArrSym.sem, withArr, h, hi, hn, ↓reduceIte, fsetCore, ensureExclusive_excl st h1, hdec]
  · rw [writeArr_rc, rc_setObjRc_ne st _ hea.symm]; exact h1
  · rw [writeArr_rc, rc_setObjRc_self st e _ hsub]
  · intro x _ hxe
    rw [writeArr_rc, rc_setObjRc_ne st _ hxe]
  · intro id o hida ho
    rw [writeArr_liveHeapObj_ne _ _ _ hida, liveHeapObj_setObjRc hsub (by omega)]
    exact ho

/-- Exclusive `fset` on a uniquely owned (`rc = 1`) leaf/non-owning-fields object slot (`e ≠ a`):
releases `e` (`rc e = 0`), updates `a` in place (`rc a = 1`), and preserves all other objects. -/
theorem rt_fset_excl_unique_leaf (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    {i v : Val} {n e : Nat} {oe : HeapObj} (hi : idxOf arch i = some n) (hn : n < es.length)
    (he : es.getD n .unit = .objPtr e) (hea : e ≠ a) (he1 : st.getObjRefCount e = 1)
    (hfe : st.findHeapObj e = some oe) (hfields : ∀ u ∈ oe.objFields, u.owns = false) :
    ∃ st', ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr a, st') ∧
      st'.readArr a = .ok (es.set n v, c) ∧
      st'.getObjRefCount a = 1 ∧
      st'.getObjRefCount e = 0 ∧
      (∀ x, x ≠ a → x ≠ e → st'.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ id o, id ≠ a → id ≠ e → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) := by
  have hc := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  let st₂ := st.setObjRc e 0
  have hdec : decRefVal st (es.getD n .unit) = .ok st₂ := by
    rw [he]; simp [decRefVal, decRefObj_unique_leaf he1 hfe hfields, st₂]
  have hr₂ : st₂.readArr a = .ok (es, c) := by
    obtain ⟨hrcA, oa, hfA, hoA⟩ := readArr_inv h
    exact readArr_of (by rw [rc_setObjRc_ne st 0 hea.symm]; exact hrcA)
      (by rw [setObjRc_zero_find_ne st hea.symm]; exact hfA) hoA
  refine ⟨st₂.writeArr a (es.set n v) c, ?_, writeArr_read hr₂ (by simpa using hc), ?_, ?_, ?_, ?_⟩
  · simp only [ArrSym.sem, withArr, h, hi, hn, ↓reduceIte, fsetCore, ensureExclusive_excl st h1, hdec]
  · rw [writeArr_rc, rc_setObjRc_ne st 0 hea.symm]; exact h1
  · rw [writeArr_rc]; exact rc_setObjRc_zero st e
  · intro x _ hxe
    rw [writeArr_rc, rc_setObjRc_ne st 0 hxe]
  · intro id o hida hide ho
    rw [writeArr_liveHeapObj_ne _ _ _ hida]
    exact (setObjRc_zero_preservesOther st e).2.2 id o hide ho

/-- Exclusive `fset` on an arbitrary deep acyclic uniquely owned (`rc = 1`) object slot: when
recursive `decRefObj` succeeds, `e` is released (`rc e = 0`), `a` is updated in place with
`rc a = 1` (since acyclicity guarantees `e < a`), and all objects with `id > a` are untouched. -/
theorem rt_fset_excl_unique_acyclic (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    (hacyc : HeapAcyclic st) {i v : Val} {n e : Nat} {st₂ : HeapState}
    (hi : idxOf arch i = some n) (hn : n < es.length)
    (he : es.getD n .unit = .objPtr e) (he1 : st.getObjRefCount e = 1)
    (hdec : st.decRefObj e 1 = .ok st₂) :
    let st' := st₂.writeArr a (es.set n v) c
    ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr a, st') ∧
      st'.readArr a = .ok (es.set n v, c) ∧
      st'.getObjRefCount a = 1 ∧
      st'.getObjRefCount e = 0 ∧
      (∀ x, a < x → st'.getObjRefCount x = st.getObjRefCount x) := by
  have hc := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  have hlt : e < a := readArr_elem_lt_of_acyclic hacyc h (he ▸ getD_mem hn)
  obtain ⟨hrcE0, _, hrcGe, hfGe, _⟩ := decRefObj_unique_acyclic hacyc he1 hlt hdec
  have hr₂ : st₂.readArr a = .ok (es, c) := by
    obtain ⟨hrcA, oa, hfA, hoA⟩ := readArr_inv h
    exact readArr_of (by rw [hrcGe a (Nat.le_refl a)]; exact hrcA)
      (by rw [hfGe a (Nat.le_refl a)]; exact hfA) hoA
  refine ⟨?_, writeArr_read hr₂ (by simpa using hc), ?_, ?_, ?_⟩
  · simp only [ArrSym.sem, withArr, h, hi, hn, ↓reduceIte, fsetCore, ensureExclusive_excl st h1,
      he, decRefVal, hdec]
  · rw [writeArr_rc, hrcGe a (Nat.le_refl a)]; exact h1
  · rw [writeArr_rc]; exact hrcE0
  · intro x hx
    rw [writeArr_rc, hrcGe x (by omega)]

/-- Unified end-to-end exclusive `fset` theorem: under `HeapAcyclic st`, covers non-owning
immediate, shared (`rc > 1`) object decremented by 1, and uniquely owned (`rc = 1`) leaf object
released, proving readback `st'.readArr a = .ok (es.set n v, c)` and `st'.getObjRefCount a = 1`. -/
theorem rt_fset_excl (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    (hacyc : HeapAcyclic st) {i v : Val} {n : Nat} (hi : idxOf arch i = some n) (hn : n < es.length)
    (hslot : (es.getD n .unit).owns = false ∨
      (∃ e, es.getD n .unit = .objPtr e ∧ 1 < st.getObjRefCount e) ∨
      (∃ e oe, es.getD n .unit = .objPtr e ∧ st.getObjRefCount e = 1 ∧
        st.findHeapObj e = some oe ∧ ∀ u ∈ oe.objFields, u.owns = false)) :
    ∃ st', ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr a, st') ∧
      st'.readArr a = .ok (es.set n v, c) ∧
      st'.getObjRefCount a = 1 ∧
      ((es.getD n .unit).owns = false → HeapPreservesOther a st st') ∧
      (∀ e, es.getD n .unit = .objPtr e → 1 < st.getObjRefCount e →
        st'.getObjRefCount e = st.getObjRefCount e - 1 ∧
        ∀ x, x ≠ a → x ≠ e → st'.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ e, es.getD n .unit = .objPtr e → st.getObjRefCount e = 1 →
        st'.getObjRefCount e = 0 ∧
        ∀ x, x ≠ a → x ≠ e → st'.getObjRefCount x = st.getObjRefCount x) := by
  rcases hslot with himm | ⟨e, he, hgt⟩ | ⟨e, oe, he, he1, hfe, hfields⟩
  · obtain ⟨hsem, hread, hrca, hpres⟩ := rt_fset_excl_imm arch h h1 hi hn himm
    refine ⟨_, hsem, hread, hrca, fun _ => hpres, ?_, ?_⟩
    · intro e he _; rw [he] at himm; simp [Val.owns] at himm
    · intro e he _; rw [he] at himm; simp [Val.owns] at himm
  · obtain ⟨st', hsem, hread, hrca, hrce, hother, _⟩ :=
      rt_fset_excl_shared_elem arch h h1 hi hn he hgt
    refine ⟨st', hsem, hread, hrca, ?_, ?_, ?_⟩
    · intro himm; rw [he] at himm; simp [Val.owns] at himm
    · intro e' he' _
      rw [he] at he'
      cases he'
      exact ⟨hrce, hother⟩
    · intro e' he' he1'
      rw [he] at he'
      cases he'
      omega
  · have hlt : e < a := readArr_elem_lt_of_acyclic hacyc h (he ▸ getD_mem hn)
    obtain ⟨st', hsem, hread, hrca, hrce, hother, _⟩ :=
      rt_fset_excl_unique_leaf arch h h1 hi hn he (by omega) he1 hfe hfields
    refine ⟨st', hsem, hread, hrca, ?_, ?_, ?_⟩
    · intro himm; rw [he] at himm; simp [Val.owns] at himm
    · intro e' he' hgt'
      rw [he] at he'
      cases he'
      omega
    · intro e' he' _
      rw [he] at he'
      cases he'
      exact ⟨hrce, hother⟩

/-- Shared `fset`: copy-on-write with exact net RC accounting for BOTH shared (`1 < rc`) and
uniquely owned (`rc = 1`) overwritten elements, source-RC decrement, `HeapLiveExtends`,
`HeapPreservesSurviving`, and `HeapIdsBounded`. -/
theorem rt_fset_shared (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a ≠ 1)
    (hb : HeapIdsBounded st) (hl : ArrElemsLive st es)
    {i v : Val} {n : Nat} (hi : idxOf arch i = some n) (hn : n < es.length) :
    ∃ st', ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.readArr (st.nextId + 1) = .ok (es.set n v, c) ∧
      st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.readArr a = .ok (es, c) ∧
      st'.getObjRefCount a + 1 + (if es.getD n .unit = .objPtr a then 1 else 0) =
        st.getObjRefCount a + objPtrCount a es ∧
      (∀ x, x ≠ a → x ≠ st.nextId + 1 →
        st'.getObjRefCount x + (if es.getD n .unit = .objPtr x then 1 else 0) =
          st.getObjRefCount x + objPtrCount x es) ∧
      HeapLiveExtends (st.setObjRc a (st.getObjRefCount a - 1)) st' ∧
      HeapPreservesSurviving st st' ∧
      (∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      HeapIdsBounded st' := by
  obtain ⟨hrcA, _, _, _⟩ := readArr_inv h
  have hc := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  have ha : a ≤ st.nextId := rc_ne_zero_le_nextId hb hrcA
  obtain ⟨st₁, hcp, hr, hrc, hsrc, hsa, hx, hle₁, hps₁, hlive₁, hb₁⟩ :=
    copyArr_shared h h1 hb hl hc
  have hfresh : st.nextId + 1 ≠ a := by omega
  have hdec : ∃ st₂, decRefVal st₁ (es.getD n .unit) = .ok st₂ ∧
      st₂.nextId = st₁.nextId ∧
      st₂.readArr (st.nextId + 1) = .ok (es, c) ∧
      st₂.getObjRefCount (st.nextId + 1) = 1 ∧
      st₂.readArr a = .ok (es, c) ∧
      st₂.getObjRefCount a + 1 + (if es.getD n .unit = .objPtr a then 1 else 0) =
        st.getObjRefCount a + objPtrCount a es ∧
      (∀ x, x ≠ a → x ≠ st.nextId + 1 →
        st₂.getObjRefCount x + (if es.getD n .unit = .objPtr x then 1 else 0) =
          st.getObjRefCount x + objPtrCount x es) ∧
      (∀ id o, st.liveHeapObj id = .ok o → st₂.liveHeapObj id = .ok o) ∧
      HeapIdsBounded st₂ := by
    have hmem : es.getD n .unit ∈ es := getD_mem hn
    rcases hl _ hmem with hv | ⟨e, he, hne⟩
    · have hnotPtr : ∀ x, es.getD n .unit ≠ .objPtr x := fun x hEq => by
        rw [hEq] at hv; simp [Val.owns] at hv
      refine ⟨st₁, decRefVal_of_not_owns hv _, rfl, hr, hrc, hsrc, ?_, ?_, hlive₁, hb₁⟩
      · simp only [hnotPtr a, ↓reduceIte, Nat.add_zero]; exact hsa
      · intro x hxa hxn; simp only [hnotPtr x, ↓reduceIte, Nat.add_zero]; exact hx x hxa hxn
    · rw [he] at hmem ⊢
      have heLe : e ≤ st.nextId := rc_ne_zero_le_nextId hb hne
      have heFresh : e ≠ st.nextId + 1 := by omega
      have hpos := objPtrCount_pos hmem
      have hgt : 1 < st₁.getObjRefCount e := by
        by_cases hea : e = a
        · subst hea; omega
        · rw [hx e hea heFresh]; omega
      have hsub : st₁.getObjRefCount e - 1 ≠ 0 := by omega
      have hrd' := readArr_setObjRc (st := st₁) (o := e) hsub (by omega)
      have hlive' := liveHeapObj_setObjRc (st := st₁) (o := e) hsub (by omega)
      refine ⟨st₁.setObjRc e (st₁.getObjRefCount e - 1), by simp [decRefVal, decRefObj_shared hgt],
        setObjRc_nextId .., by rw [hrd']; exact hr,
        by rw [rc_setObjRc_ne _ _ heFresh.symm]; exact hrc,
        by rw [hrd']; exact hsrc, ?_, ?_,
        fun id o ho => by rw [hlive']; exact hlive₁ id o ho,
        setObjRc_nonzero_heapIdsBounded hb₁ (by have := hps₁.1; omega) hsub⟩
      · by_cases hea : e = a
        · subst hea
          rw [rc_setObjRc_self _ _ _ hsub]
          simp
          omega
        · rw [rc_setObjRc_ne _ _ (Ne.symm hea)]; simp [hea]; exact hsa
      · intro x hxa hxn
        by_cases hxe : e = x
        · subst hxe
          rw [rc_setObjRc_self _ _ _ hsub, hx e hxa hxn]
          simp
          omega
        · rw [rc_setObjRc_ne _ _ (Ne.symm hxe), hx x hxa hxn]; simp [hxe]
  obtain ⟨st₂, hd, hn₂, hr₂, hrc₂, hsrc₂, hsa₂, hx₂, hlive₂, hb₂⟩ := hdec
  let st' := st₂.writeArr (st.nextId + 1) (es.set n v) c
  have hlive' : ∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o := by
    intro id o ho
    have hleId : id ≤ st.nextId := rc_ne_zero_le_nextId hb (liveHeapObj_inv ho).1
    rw [writeArr_liveHeapObj_ne _ _ _ (by omega)]
    exact hlive₂ id o ho
  have hsubA : st.getObjRefCount a - 1 ≠ 0 := by omega
  have hnext' : st.nextId ≤ st'.nextId := by
    rw [writeArr_nextId, hn₂]; exact hps₁.1
  refine ⟨st', ?_, writeArr_read hr₂ (by simpa using hc), by rw [writeArr_rc]; exact hrc₂,
    by rw [writeArr_readArr_ne _ _ _ hfresh.symm]; exact hsrc₂,
    by rw [writeArr_rc]; exact hsa₂,
    fun x hxa hxn => by rw [writeArr_rc]; exact hx₂ x hxa hxn,
    ?_, ?_, hlive', writeArr_heapIdsBounded hb₂ ..⟩
  · simp only [ArrSym.sem, withArr, h, hi, hn, ↓reduceIte, fsetCore, ensureExclusive, h1,
      hcp, hd]; rfl
  · refine ⟨by rw [setObjRc_nextId]; exact hnext', ?_, ?_⟩
    · intro id
      rw [writeArr_rc]
      by_cases hia : id = a
      · subst id
        rw [rc_setObjRc_self _ _ _ hsubA]
        by_cases hEq : es.getD n .unit = .objPtr a
        · have hpos := objPtrCount_pos (hEq ▸ getD_mem hn)
          simp only [hEq, ↓reduceIte] at hsa₂; omega
        · simp only [hEq, ↓reduceIte] at hsa₂; omega
      · rw [rc_setObjRc_ne _ _ hia]
        by_cases hin : id = st.nextId + 1
        · subst hin
          have hz : st.getObjRefCount (st.nextId + 1) = 0 :=
            match hrcN : st.getObjRefCount (st.nextId + 1) with
            | 0 => rfl
            | k + 1 => absurd (rc_ne_zero_le_nextId hb (by rw [hrcN]; omega)) (by omega)
          rw [hz, hrc₂]; omega
        · have := hx₂ id hia hin
          by_cases hEq : es.getD n .unit = .objPtr id
          · have hpos := objPtrCount_pos (hEq ▸ getD_mem hn)
            simp only [hEq, ↓reduceIte] at this; omega
          · simp only [hEq, ↓reduceIte] at this; omega
    · intro id o ho
      rw [liveHeapObj_setObjRc hsubA hrcA] at ho
      exact hlive' id o ho
  · refine ⟨hnext', ?_, fun id o ho _ => hlive' id o ho⟩
    intro id hle hz
    rw [writeArr_rc]
    have hneA : id ≠ a := fun hEq => hrcA (hEq ▸ hz)
    have hneN : id ≠ st.nextId + 1 := by omega
    have hnotMem : .objPtr id ∉ es := by
      intro hm
      rcases hl _ hm with hno | ⟨j, hj, hjne⟩
      · simp [Val.owns] at hno
      · cases hj; exact hjne hz
    have hnotEq : es.getD n .unit ≠ .objPtr id := fun hEq => hnotMem (hEq ▸ getD_mem hn)
    have := hx₂ id hneA hneN
    simp only [hnotEq, ↓reduceIte, hz, objPtrCount_eq_zero_of_not_mem hnotMem] at this
    omega

/-- Corollary of `rt_fset_shared` for a uniquely owned (`rc = 1`) overwritten element `e ≠ a`:
the shared source still owns `e`, so `e` stays live with net count `objPtrCount e es ≥ 1` and
source `a` loses 1 ref (when `a ∉ es`). -/
theorem rt_fset_shared_unique_elem (h : st.readArr a = .ok (es, c))
    (h1 : st.getObjRefCount a ≠ 1) (hb : HeapIdsBounded st) (hl : ArrElemsLive st es)
    {i v : Val} {n e : Nat} (hi : idxOf arch i = some n) (hn : n < es.length)
    (he : es.getD n .unit = .objPtr e) (hea : e ≠ a) (he1 : st.getObjRefCount e = 1) :
    ∃ st', ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.readArr (st.nextId + 1) = .ok (es.set n v, c) ∧
      st'.readArr a = .ok (es, c) ∧
      st'.getObjRefCount e = objPtrCount e es ∧ 1 ≤ st'.getObjRefCount e ∧
      st'.getObjRefCount a + 1 = st.getObjRefCount a + objPtrCount a es := by
  obtain ⟨st', hsem, hrNew, _, hrSrc, hsa, hx, _, _, _, _⟩ :=
    rt_fset_shared arch h h1 hb hl hi hn
  have hleE : e ≤ st.nextId := rc_ne_zero_le_nextId hb (by omega)
  have hpos := objPtrCount_pos (he ▸ getD_mem hn)
  have hxe := hx e hea (by omega)
  simp only [he, ↓reduceIte, he1] at hxe
  have hneA : es.getD n .unit ≠ .objPtr a := by
    rw [he]
    intro hEq
    cases hEq
    exact hea rfl
  simp only [hneA, ↓reduceIte] at hsa
  exact ⟨st', hsem, hrNew, hrSrc, by omega, by omega, by omega⟩

/-- Corollary of `rt_fset_shared` for a shared (`1 < rc`) overwritten element `e ≠ a`: net count
is `st.rc e + objPtrCount e es - 1` (plus `objPtrCount` from copy, minus `1` from `decRef`). -/
theorem rt_fset_shared_shared_elem (h : st.readArr a = .ok (es, c))
    (h1 : st.getObjRefCount a ≠ 1) (hb : HeapIdsBounded st) (hl : ArrElemsLive st es)
    {i v : Val} {n e : Nat} (hi : idxOf arch i = some n) (hn : n < es.length)
    (he : es.getD n .unit = .objPtr e) (hea : e ≠ a) (hgt : 1 < st.getObjRefCount e) :
    ∃ st', ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.readArr (st.nextId + 1) = .ok (es.set n v, c) ∧
      st'.readArr a = .ok (es, c) ∧
      st'.getObjRefCount e + 1 = st.getObjRefCount e + objPtrCount e es ∧
      st'.getObjRefCount a + 1 = st.getObjRefCount a + objPtrCount a es := by
  obtain ⟨st', hsem, hrNew, _, hrSrc, hsa, hx, _, _, _, _⟩ :=
    rt_fset_shared arch h h1 hb hl hi hn
  have hleE : e ≤ st.nextId := rc_ne_zero_le_nextId hb (by omega)
  have hxe := hx e hea (by omega)
  simp only [he, ↓reduceIte] at hxe
  have hneA : es.getD n .unit ≠ .objPtr a := by
    rw [he]
    intro hEq
    cases hEq
    exact hea rfl
  simp only [hneA, ↓reduceIte] at hsa
  exact ⟨st', hsem, hrNew, hrSrc, hxe, by omega⟩

/-- `lean_array_set` in bounds agrees identically with `lean_array_fset`. -/
theorem rt_set_inbounds (h : st.readArr a = .ok (es, c)) {i v : Val} {n : Nat}
    (hi : idxOf arch i = some n) (hn : n < es.length) :
    ArrSym.set.sem arch [.objPtr a, i, v] st = ArrSym.fset.sem arch [.objPtr a, i, v] st := by
  simp [ArrSym.sem, withArr, h, hi, hn]

/-- `lean_array_set` out of bounds (`lean_array_set_panic`) drops `v` via `decRefVal` and returns
the array pointer `a`. -/
theorem rt_set_oob (h : st.readArr a = .ok (es, c)) {i v : Val}
    (hoob : idxOf arch i = none ∨ ∃ n, idxOf arch i = some n ∧ es.length ≤ n) :
    ArrSym.set.sem arch [.objPtr a, i, v] st = (decRefVal st v).map (.objPtr a, ·) := by
  rcases hoob with hnone | ⟨n, hsome, hge⟩
  · simp [ArrSym.sem, withArr, h, hnone]
  · simp [ArrSym.sem, withArr, h, hsome, Nat.not_lt.mpr hge]

theorem rt_set_oob_imm (h : st.readArr a = .ok (es, c)) {i v : Val}
    (hoob : idxOf arch i = none ∨ ∃ n, idxOf arch i = some n ∧ es.length ≤ n)
    (himm : v.owns = false) :
    ArrSym.set.sem arch [.objPtr a, i, v] st = .ok (.objPtr a, st) := by
  rw [rt_set_oob arch h hoob, decRefVal_of_not_owns himm]; rfl

theorem rt_set_oob_shared (h : st.readArr a = .ok (es, c)) {i : Val} {e : Nat}
    (hoob : idxOf arch i = none ∨ ∃ n, idxOf arch i = some n ∧ es.length ≤ n)
    (hgt : 1 < st.getObjRefCount e) :
    ∃ st', ArrSym.set.sem arch [.objPtr a, i, .objPtr e] st = .ok (.objPtr a, st') ∧
      st'.readArr a = .ok (es, c) ∧
      st'.getObjRefCount e = st.getObjRefCount e - 1 ∧
      ∀ x, x ≠ e → st'.getObjRefCount x = st.getObjRefCount x := by
  have hsub : st.getObjRefCount e - 1 ≠ 0 := by omega
  refine ⟨st.setObjRc e (st.getObjRefCount e - 1), ?_,
    by rw [readArr_setObjRc hsub (by omega)]; exact h,
    rc_setObjRc_self st e _ hsub, fun x hxe => rc_setObjRc_ne st _ hxe⟩
  rw [rt_set_oob arch h hoob]; simp [decRefVal, decRefObj_shared hgt, Except.map]

theorem rt_set_oob_unique_leaf (h : st.readArr a = .ok (es, c)) {i : Val} {e : Nat} {oe : HeapObj}
    (hoob : idxOf arch i = none ∨ ∃ n, idxOf arch i = some n ∧ es.length ≤ n)
    (hea : e ≠ a) (he1 : st.getObjRefCount e = 1) (hfe : st.findHeapObj e = some oe)
    (hfields : ∀ u ∈ oe.objFields, u.owns = false) :
    ∃ st', ArrSym.set.sem arch [.objPtr a, i, .objPtr e] st = .ok (.objPtr a, st') ∧
      st'.readArr a = .ok (es, c) ∧
      st'.getObjRefCount e = 0 ∧
      HeapPreservesOther e st st' := by
  obtain ⟨hrcA, oa, hfA, hoA⟩ := readArr_inv h
  refine ⟨st.setObjRc e 0, ?_,
    readArr_of (by rw [rc_setObjRc_ne st 0 hea.symm]; exact hrcA)
      (by rw [setObjRc_zero_find_ne st hea.symm]; exact hfA) hoA,
    rc_setObjRc_zero st e, setObjRc_zero_preservesOther st e⟩
  rw [rt_set_oob arch h hoob]; simp [decRefVal, decRefObj_unique_leaf he1 hfe hfields, Except.map]

/-- Exclusive `push` with spare capacity: in place, size `+ 1`, preserving `HeapPreservesOther a`. -/
theorem rt_push_excl (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    (hroom : es.length < c.toNat) (v : Val) :
    let st' := st.writeArr a (es ++ [v]) c
    ArrSym.push.sem arch [.objPtr a, v] st = .ok (.objPtr a, st') ∧
      st'.readArr a = .ok (es ++ [v], c) ∧
      st'.getObjRefCount a = 1 ∧
      HeapPreservesOther a st st' := by
  refine ⟨?_, writeArr_read h (by simp; omega), by rw [writeArr_rc]; exact h1,
    writeArr_preservesOther st a (es ++ [v]) c⟩
  simp [ArrSym.sem, withArr, h, pushCore, pushTarget, h1, hroom]

/-- Exclusive `push` when full (`es.length = c.toNat`): expands capacity to `expandCap c`,
allocates fresh `nextId + 1` with `rc = 1`, frees old shell `a`, and preserves
`HeapPreservesOther a` and `HeapIdsBounded`. -/
theorem rt_push_excl_full (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    (hfull : es.length = c.toNat) (hb : HeapIdsBounded st) (hc : c.toNat < 2 ^ 63 - 1) (v : Val) :
    ∃ st', ArrSym.push.sem arch [.objPtr a, v] st = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.readArr (st.nextId + 1) = .ok (es ++ [v], expandCap c) ∧
      st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.getObjRefCount a = 0 ∧
      HeapPreservesOther a st st' ∧
      HeapIdsBounded st' := by
  have he := expandCap_toNat hc
  have hlt : c.toNat < (expandCap c).toNat := by omega
  have hroom : es.length < (expandCap c).toNat := by omega
  obtain ⟨st₁, hcp, hr₁, hrc₁, hrcA₁, hpres₁, hb₁⟩ := copyArr_excl h1 hb es (Nat.le_of_lt hroom)
  let st' := st₁.writeArr (st.nextId + 1) (es ++ [v]) (expandCap c)
  have ht : pushTarget st a es c = .ok (st.nextId + 1, st₁, expandCap c) := by
    simp [pushTarget, h1, hfull, hlt, hcp, Except.map]
  refine ⟨st', by simp [ArrSym.sem, withArr, h, pushCore, ht, hroom, st'],
    writeArr_read hr₁ (by simp; omega), by rw [writeArr_rc]; exact hrc₁,
    by rw [writeArr_rc]; exact hrcA₁, ?_, writeArr_heapIdsBounded hb₁ ..⟩
  refine ⟨by rw [writeArr_nextId]; exact hpres₁.1,
    fun id hida hrc => by rw [writeArr_rc]; exact hpres₁.2.1 id hida hrc, ?_⟩
  intro id o hida ho
  have hleId : id ≤ st.nextId := rc_ne_zero_le_nextId hb (liveHeapObj_inv ho).1
  rw [writeArr_liveHeapObj_ne _ _ _ (by omega)]
  exact hpres₁.2.2 id o hida ho

/-- Exclusive `push` when full with capacity wrap fails closed with `.arithmeticOverflow`. -/
theorem rt_push_excl_full_overflow (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    (hfull : es.length = c.toNat) (hov : 2 ^ 63 - 1 ≤ c.toNat) (v : Val) :
    ArrSym.push.sem arch [.objPtr a, v] st =
      .error (.arithmeticOverflow "lean_array_push: capacity overflow") := by
  have hnotlt : ¬ (c.toNat < (expandCap c).toNat) := by
    rw [expandCap_lt_iff]; omega
  simp [ArrSym.sem, withArr, h, pushCore, pushTarget, h1, hfull, hnotlt]

/-- Shared `push`: copy-on-write; the source keeps its elements and loses 1 ref, elements gain
`objPtrCount`, the result holds `es ++ [v]` with `rc = 1`, and `HeapLiveExtends`,
`HeapPreservesSurviving`, and `HeapIdsBounded` hold. -/
theorem rt_push_shared (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a ≠ 1)
    (hb : HeapIdsBounded st) (hl : ArrElemsLive st es) (hc : c.toNat < 2 ^ 63 - 1) (v : Val) :
    ∃ st' c', ArrSym.push.sem arch [.objPtr a, v] st = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.readArr (st.nextId + 1) = .ok (es ++ [v], c') ∧
      st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.readArr a = .ok (es, c) ∧
      st'.getObjRefCount a + 1 = st.getObjRefCount a + objPtrCount a es ∧
      (∀ x, x ≠ a → x ≠ st.nextId + 1 →
        st'.getObjRefCount x = st.getObjRefCount x + objPtrCount x es) ∧
      HeapLiveExtends (st.setObjRc a (st.getObjRefCount a - 1)) st' ∧
      HeapPreservesSurviving st st' ∧
      (∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      HeapIdsBounded st' := by
  obtain ⟨hrcA, _, _, _⟩ := readArr_inv h
  have hle := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  have ha : a ≤ st.nextId := rc_ne_zero_le_nextId hb hrcA
  have he := expandCap_toNat hc
  let c' := if c.toNat < 2 * es.length + 1 then expandCap c else c
  have hc' : es.length < c'.toNat := by simp only [c']; split <;> omega
  have hnoOv : ¬ ((c.toNat < 2 * es.length + 1) ∧ ¬ (c.toNat < c'.toNat)) := by
    rintro ⟨hsmall, hnot⟩
    have : c' = expandCap c := by simp [c', hsmall]
    rw [this, he] at hnot; omega
  obtain ⟨st₁, hcp, hr, hrc, hsrc, hsa, hx, hle₁, hps₁, hlive₁, hb₁⟩ :=
    copyArr_shared h h1 hb hl (Nat.le_of_lt hc')
  let st' := st₁.writeArr (st.nextId + 1) (es ++ [v]) c'
  have hlive' : ∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o := by
    intro id o ho
    have hleId : id ≤ st.nextId := rc_ne_zero_le_nextId hb (liveHeapObj_inv ho).1
    rw [writeArr_liveHeapObj_ne _ _ _ (by omega)]
    exact hlive₁ id o ho
  have ht : pushTarget st a es c = .ok (st.nextId + 1, st₁, c') := by
    by_cases hsmall : c.toNat < 2 * es.length + 1
    · have hlt : c.toNat < (expandCap c).toNat := by omega
      have hcp' : copyArr st a es (expandCap c) = .ok (st.nextId + 1, st₁) := by
        simpa [c', hsmall] using hcp
      simp [pushTarget, h1, c', hsmall, hlt, hcp', Except.map]
    · have hcp' : copyArr st a es c = .ok (st.nextId + 1, st₁) := by
        simpa [c', hsmall] using hcp
      simp [pushTarget, h1, c', hsmall, hcp', Except.map]
  refine ⟨st', c', by simp [ArrSym.sem, withArr, h, pushCore, ht, hc', st'],
    writeArr_read hr (by simp; omega), by rw [writeArr_rc]; exact hrc,
    by rw [writeArr_readArr_ne _ _ _ (by omega)]; exact hsrc,
    by rw [writeArr_rc]; exact hsa,
    fun x hxa hxn => by rw [writeArr_rc]; exact hx x hxa hxn,
    ?_, ?_, hlive', writeArr_heapIdsBounded hb₁ ..⟩
  · refine ⟨by rw [writeArr_nextId]; exact hle₁.1,
      fun id => by rw [writeArr_rc]; exact hle₁.2.1 id, ?_⟩
    intro id o ho
    have hsubA : st.getObjRefCount a - 1 ≠ 0 := by omega
    rw [liveHeapObj_setObjRc hsubA hrcA] at ho
    exact hlive' id o ho
  · refine ⟨by rw [writeArr_nextId]; exact hps₁.1,
      fun id hleId hz => by rw [writeArr_rc]; exact hps₁.2.1 id hleId hz,
      fun id o ho _ => hlive' id o ho⟩

/-- `lean_copy_expand_array` on an exclusive source: moves elements into fresh `nextId + 1` with
capacity `if e then expandCap c else c`, frees `a`, and preserves `HeapPreservesOther a` and
`HeapIdsBounded`. -/
theorem rt_copyExpand_excl (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    (hb : HeapIdsBounded st) (e : Bool) (he : e = true → c.toNat < 2 ^ 63 - 1) :
    let c' := if e then expandCap c else c
    ∃ st', ArrSym.copyExpand.sem arch [.objPtr a, .bool e] st = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.readArr (st.nextId + 1) = .ok (es, c') ∧
      st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.getObjRefCount a = 0 ∧
      HeapPreservesOther a st st' ∧
      HeapIdsBounded st' := by
  have hle := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  cases e with
  | false =>
    obtain ⟨st', hcp, hr, hrc, hrcA, hpres, hb'⟩ := copyArr_excl h1 hb es hle
    exact ⟨st', by simp [ArrSym.sem, withArr, h, hcp, Except.map], hr, hrc, hrcA, hpres, hb'⟩
  | true =>
    have hc : c.toNat < 2 ^ 63 - 1 := he rfl
    have hexp := expandCap_toNat hc
    have hlt : c.toNat < (expandCap c).toNat := by omega
    obtain ⟨st', hcp, hr, hrc, hrcA, hpres, hb'⟩ :=
      copyArr_excl h1 hb es (c' := expandCap c) (by omega)
    exact ⟨st', by simp [ArrSym.sem, withArr, h, hlt, hcp, Except.map], hr, hrc, hrcA, hpres, hb'⟩

/-- `lean_copy_expand_array` on a shared source: increments elements by `objPtrCount`, decrements
source once, allocates fresh `nextId + 1`, and preserves `HeapLiveExtends`,
`HeapPreservesSurviving`, and `HeapIdsBounded`. -/
theorem rt_copyExpand_shared (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a ≠ 1)
    (hb : HeapIdsBounded st) (hl : ArrElemsLive st es) (e : Bool)
    (he : e = true → c.toNat < 2 ^ 63 - 1) :
    let c' := if e then expandCap c else c
    ∃ st', ArrSym.copyExpand.sem arch [.objPtr a, .bool e] st = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.readArr (st.nextId + 1) = .ok (es, c') ∧
      st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.readArr a = .ok (es, c) ∧
      st'.getObjRefCount a + 1 = st.getObjRefCount a + objPtrCount a es ∧
      (∀ x, x ≠ a → x ≠ st.nextId + 1 →
        st'.getObjRefCount x = st.getObjRefCount x + objPtrCount x es) ∧
      HeapLiveExtends (st.setObjRc a (st.getObjRefCount a - 1)) st' ∧
      HeapPreservesSurviving st st' ∧
      (∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) ∧
      HeapIdsBounded st' := by
  have hle := (arr?_tag (readArr_inv h).2.choose_spec.2).2.2.2
  cases e with
  | false =>
    obtain ⟨st', hcp, hr, hrc, hsrc, hsa, hx, hle', hps', hlive', hb'⟩ :=
      copyArr_shared h h1 hb hl hle
    exact ⟨st', by simp [ArrSym.sem, withArr, h, hcp, Except.map],
      hr, hrc, hsrc, hsa, hx, hle', hps', hlive', hb'⟩
  | true =>
    have hc : c.toNat < 2 ^ 63 - 1 := he rfl
    have hexp := expandCap_toNat hc
    have hlt : c.toNat < (expandCap c).toNat := by omega
    obtain ⟨st', hcp, hr, hrc, hsrc, hsa, hx, hle', hps', hlive', hb'⟩ :=
      copyArr_shared h h1 hb hl (c' := expandCap c) (by omega)
    exact ⟨st', by simp [ArrSym.sem, withArr, h, hlt, hcp, Except.map],
      hr, hrc, hsrc, hsa, hx, hle', hps', hlive', hb'⟩

/-- `lean_copy_expand_array` with `expand = true` fails closed with `.arithmeticOverflow`
whenever `(c + 1) * 2` wraps `UInt64` (`2^63 - 1 ≤ c.toNat`). -/
theorem rt_copyExpand_overflow (h : st.readArr a = .ok (es, c)) (hov : 2 ^ 63 - 1 ≤ c.toNat) :
    ArrSym.copyExpand.sem arch [.objPtr a, .bool true] st =
      .error (.arithmeticOverflow "lean_copy_expand_array: capacity overflow") := by
  have hnotlt : ¬ (c.toNat < (expandCap c).toNat) := by
    rw [expandCap_lt_iff]; omega
  simp [ArrSym.sem, withArr, h, hnotlt]

end Entries

/-! ## Non-vacuity and seeded mutants

`σ₂` is a concrete heap: array `2` holding the live leaf element `1`, capacity `4`, shared (`rc = 2`).
`σ₁` is the exclusive full counterpart: array `2` holding element `1`, capacity `1`, exclusive (`rc = 1`).
`σ_spare` is exclusive with spare capacity (`len = 1, cap = 4`), used to witness mutant non-triviality. -/

section Concrete

local notation "σ₂" => HeapState.mk [] 2 [] [(Bool.true, 2, 2), (Bool.true, 1, 1)]
  [HeapObj.mk 2 arrTag [Val.objPtr 1] [Val.u64 4], HeapObj.mk 1 0 [] []]

local notation "σ₁" => HeapState.mk [] 2 [] [(Bool.true, 2, 1), (Bool.true, 1, 1)]
  [HeapObj.mk 2 arrTag [Val.objPtr 1] [Val.u64 1], HeapObj.mk 1 0 [] []]

local notation "σ_spare" => HeapState.mk [] 2 [] [(Bool.true, 2, 1), (Bool.true, 1, 1)]
  [HeapObj.mk 2 arrTag [Val.objPtr 1] [Val.u64 4], HeapObj.mk 1 0 [] []]

local notation "σ_imm" => HeapState.mk [] 1 [] [(Bool.true, 1, 1)]
  [HeapObj.mk 1 arrTag [Val.u64 9] [Val.u64 4]]

local notation "i₀" => Val.u64 (tagSmallWord 0)

/-- Hypotheses of the shared and exclusive COW theorems (`readArr`, `ArrElemsLive`,
`HeapIdsBounded`, `HeapAcyclic`) hold on `σ₂` and `σ₁` (they are not vacuous). -/
theorem arr_sigma_shared :
    HeapState.readArr σ₂ 2 = .ok ([.objPtr 1], 4) ∧ HeapState.getObjRefCount σ₂ 2 = 2 ∧
      ArrElemsLive σ₂ [.objPtr 1] ∧ HeapIdsBounded σ₂ ∧ HeapAcyclic σ₂ := by
  refine ⟨rfl, rfl, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro v hv; rw [List.mem_singleton.mp hv]; exact .inr ⟨1, rfl, by decide⟩
  · intro isObj id rc hm _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> cases h <;> decide
  · intro o hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> decide
  · intro o hm id hid
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · simp only [List.mem_singleton, Val.objPtr.injEq] at hid; subst hid; decide
    · cases hid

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

/-- Shared `fset` preserves the source and keeps unique element `1` live (`rc = 1`); `fget` adds
one reference; `fget_borrowed` leaves counts unchanged; `push` grows size by one. -/
theorem arr_sigma_entries :
    arrAfter (ArrSym.fset.sem .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 2 = some ([.objPtr 1], 4) ∧
    arrAfter (ArrSym.fset.sem .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 3 = some ([.u64 7], 4) ∧
    rcAfter (ArrSym.fset.sem .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 1 = some 1 ∧
    rcAfter (ArrSym.fget.sem .x86_64 [.objPtr 2, i₀] σ₂) 1 = some 2 ∧
    rcAfter (ArrSym.fgetBorrowed.sem .x86_64 [.objPtr 2, i₀] σ₂) 1 = some 1 ∧
    (arrAfter (ArrSym.push.sem .x86_64 [.objPtr 2, .u64 7] σ₂) 3).map (·.1.length) = some 2 := by
  decide

/-- Mutant 1 (in-place `fset` on a shared array, no `lean_ensure_exclusive_array`): the other
holder of array `2` observes the write. -/
theorem mutantFsetNoCow_killed :
    arrAfter (mutantFsetNoCow .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 2 ≠
      arrAfter (ArrSym.fset.sem .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 2 := by
  decide

/-- Mutant 2 (`fget` without `lean_inc`): the owned result carries no reference of its own. -/
theorem mutantFgetNoInc_killed :
    rcAfter (mutantFgetNoInc .x86_64 [.objPtr 2, i₀] σ₂) 1 ≠
      rcAfter (ArrSym.fget.sem .x86_64 [.objPtr 2, i₀] σ₂) 1 := by
  decide

/-- Non-triviality of Mutant 3: on an exclusive array with spare capacity, `mutantPushNoGrow`
agrees with `ArrSym.push`. -/
theorem mutantPushNoGrow_agrees_spare :
    arrAfter (mutantPushNoGrow [.objPtr 2, .u64 7] σ_spare) 2 =
      arrAfter (ArrSym.push.sem .x86_64 [.objPtr 2, .u64 7] σ_spare) 2 := by
  decide

/-- Mutant 3 (`push` forgets `expandCap` when full): killed on full exclusive array `σ₁`. -/
theorem mutantPushNoGrow_killed :
    (mutantPushNoGrow [.objPtr 2, .u64 7] σ₁).toBool ≠
      (ArrSym.push.sem .x86_64 [.objPtr 2, .u64 7] σ₁).toBool := by
  decide

/-- Non-triviality of Mutant 4: on an exclusive array, `mutantCopyNoInc` agrees with
`ArrSym.copyExpand`. -/
theorem mutantCopyNoInc_agrees_excl :
    rcAfter (mutantCopyNoInc [.objPtr 2, .bool true] σ₁) 1 =
      rcAfter (ArrSym.copyExpand.sem .x86_64 [.objPtr 2, .bool true] σ₁) 1 := by
  decide

/-- Mutant 4 (`copy_expand_array` forgets element `lean_inc` on shared copy): killed on `σ₂`. -/
theorem mutantCopyNoInc_killed :
    rcAfter (mutantCopyNoInc [.objPtr 2, .bool false] σ₂) 1 ≠
      rcAfter (ArrSym.copyExpand.sem .x86_64 [.objPtr 2, .bool false] σ₂) 1 := by
  decide

/-- Non-triviality of Mutant 5: on a non-owning immediate slot, `mutantFsetNoDec` agrees with
`ArrSym.fset`. -/
theorem mutantFsetNoDec_agrees_imm :
    arrAfter (mutantFsetNoDec .x86_64 [.objPtr 1, i₀, .u64 7] σ_imm) 1 =
      arrAfter (ArrSym.fset.sem .x86_64 [.objPtr 1, i₀, .u64 7] σ_imm) 1 := by
  decide

/-- Mutant 5 (`fset` forgets `lean_dec` on overwritten object slot): killed on both exclusive
(`σ₁`, leaks `rc = 1` instead of `0`) and shared (`σ₂`, leaks `rc = 2` instead of `1`) arrays. -/
theorem mutantFsetNoDec_killed :
    rcAfter (mutantFsetNoDec .x86_64 [.objPtr 2, i₀, .u64 7] σ₁) 1 ≠
      rcAfter (ArrSym.fset.sem .x86_64 [.objPtr 2, i₀, .u64 7] σ₁) 1 ∧
    rcAfter (mutantFsetNoDec .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 1 ≠
      rcAfter (ArrSym.fset.sem .x86_64 [.objPtr 2, i₀, .u64 7] σ₂) 1 := by
  decide

end Concrete

end LeanNative.Proofs.H3.ArraySoundness
