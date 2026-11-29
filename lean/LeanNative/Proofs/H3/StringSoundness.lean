import LeanNative.Runtime.String

/-!
# H3.2-S1 `String` soundness (`docs/H3_RUNTIME_OBJECTS.md` §3.2, R1–R3, R6)

Theorems only; the definitions are in `LeanNative.Runtime.String`. Kernel-checked with standard axioms only.

* **Layout.** `utf8Layout_size` (`m_size = utf8ByteSize + 1`), `utf8Layout_length`
  (`m_length = s.length`), `utf8Layout_data_length` (`m_data` has `m_size` bytes),
  `utf8Layout_nul` (`0x00` at index `utf8ByteSize`), `utf8Layout_singleton[_multibyte]`.
* **`lean_string_append` bytes.** `append_size` (`m_size' = m_size1 + m_size2 - 1`),
  `append_length`, `utf8Layout_append` (strip the NUL of `s1`, copy `s2` with its NUL: the
  layout of `s ++ t`).
* **`lean_string_eq` bytes.** `lean_string_eq_sound`: `m_size` check plus `memcmp` iff `s = t`.
* **Concrete.** `utf8Layout_empty` (`m_size = 1`, `m_length = 0`), `_e_acute` (2 bytes), `_euro`
  / `_turnstile` (3), `_grin` (4), `utf8Layout_multibyte_gt` (`m_size > m_length + 1`).
* **Payload.** `decodeStr_encodeStr` (the NUL-terminated payload reads back exactly),
  `ofBytes?_no_nul` (a missing terminator is refused) and `encodeStr_owns` (owns nothing, K1).
* **Heap.** `readStr_allocStr`: a fresh string object reads back its string with `rc = 1`.
* **Build entries (R3, owned first argument).** `consumeStr_correct`: the result reads back the
  new string with exactly one reference. `consumeStr_excl`: at `rc = 1` the same object is reused
  and every count is unchanged. `consumeStr_shared`: at `rc > 1` the source loses exactly one
  reference, keeps its string (`*_shared_source`: the "append ignores exclusivity" mutant is
  killed), and the result is the fresh `nextId + 1`; no other count moves. `rt_append` /
  `rt_push` instantiate them with `s ++ t` and `s.push c`.
* **Borrowing entries.** `rt_length`, `rt_utf8ByteSize`, `rt_decEq`, `rt_decLt`, `rt_hash`: the
  state is unchanged and the result is the `Init` definition (`String.length`,
  `String.utf8ByteSize`, `=`, `<`) or the oracle (`hashStr`, R6). `rt_append` and `rt_decEq` go
  through the byte-level models via `utf8Layout_append` and `lean_string_eq_sound`.
* **Signatures.** `strSym_owned_args`: only `append`/`push` own an argument, and only the first.
* **Table.** `stringRuntimeTable_sym` / `_closed`, `strSym_not_rtSym` (disjoint from
  `leanRuntimeTable`), `withStrings_str` / `withStrings_other`.
* **Evaluation and lowering (R1/R2).** `evalExprRt_empty` (at the empty table the R1 rule is
  `evalExpr`), `evalExprRt_lowerStrCall` (a lowered string call runs its entry's `sem`).
* **Mutants killed by proof.** `utf8Layout_length_killed`, `append_keepNul_killed`,
  `append_sizeSum_killed`, `decEq_sizeOnly_killed`, `decLt_byteLength_killed`.
-/

namespace LeanNative.Proofs.H3.StringSoundness

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime

/-! ## Layout: `m_size`, `m_length` and the NUL terminator -/

section Layout

variable (s t : String)

theorem utf8Layout_size : (utf8Layout s).size = s.utf8ByteSize + 1 := rfl

theorem utf8Layout_length : (utf8Layout s).length = s.length := rfl

/-- `m_data` holds exactly `m_size` bytes. -/
theorem utf8Layout_data_length : (utf8Layout s).data.length = (utf8Layout s).size := by
  simp [utf8Layout, ← String.size_toByteArray]

/-- The trailing NUL sits at index `utf8ByteSize = m_size - 1`. -/
theorem utf8Layout_nul : (utf8Layout s).data[s.utf8ByteSize]? = some 0 := by
  simp [utf8Layout, ← String.size_toByteArray]

/-- The bytes before the NUL are the UTF-8 encoding of `s`. -/
theorem utf8Layout_dropLast : (utf8Layout s).data.dropLast = s.toByteArray.data.toList := by
  simp [utf8Layout]

/-- A one-scalar string: `m_size = utf8Size + 1`, `m_length = 1`. -/
theorem utf8Layout_singleton (c : Char) :
    (utf8Layout (String.singleton c)).size = c.utf8Size + 1 ∧
      (utf8Layout (String.singleton c)).length = 1 := by
  simp [utf8Layout, String.utf8ByteSize_singleton]

/-- A multibyte scalar (`utf8Size > 1`) has `m_size > m_length + 1`. -/
theorem utf8Layout_singleton_multibyte {c : Char} (h : 1 < c.utf8Size) :
    (utf8Layout (String.singleton c)).length + 1 < (utf8Layout (String.singleton c)).size := by
  have := utf8Layout_singleton c; omega

/-- The bytes determine the string. -/
theorem utf8Layout_data_inj {s t : String} (h : (utf8Layout s).data = (utf8Layout t).data) :
    s = t := by
  have h' : s.toByteArray.data.toList = t.toByteArray.data.toList := by
    simpa [utf8Layout] using h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h'))

/-! ### `lean_string_append`: `m_size' = m_size1 + m_size2 - 1` -/

theorem append_size :
    ((utf8Layout s).append (utf8Layout t)).size = (utf8Layout s).size + (utf8Layout t).size - 1 :=
  rfl

theorem append_length :
    ((utf8Layout s).append (utf8Layout t)).length = (utf8Layout s).length + (utf8Layout t).length :=
  rfl

/-- Dropping the NUL of `s` and copying `t` with its NUL is the layout of `s ++ t`. -/
theorem utf8Layout_append : (utf8Layout s).append (utf8Layout t) = utf8Layout (s ++ t) := by
  simp only [StrLayout.append, utf8Layout, String.utf8ByteSize_append, String.length_append,
    String.toByteArray_append, ByteArray.data_append, Array.toList_append, List.dropLast_concat,
    List.append_assoc, StrLayout.mk.injEq, and_true]
  omega

/-! ### `lean_string_eq`: `m_size` and `memcmp` -/

/-- Byte-level `lean_string_eq` (`m_size` check, then `memcmp` of `m_size` bytes) decides `=`. -/
theorem lean_string_eq_sound : (utf8Layout s).eq (utf8Layout t) = true ↔ s = t := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [StrLayout.eq]⟩
  simp only [StrLayout.eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hs, hd⟩ := h
  have hl : (utf8Layout s).data.length = (utf8Layout t).data.length := by
    rw [utf8Layout_data_length, utf8Layout_data_length, hs]
  apply utf8Layout_data_inj
  rwa [← utf8Layout_data_length s, List.take_length, hl, List.take_length] at hd

end Layout

/-! ## Payload -/

theorem decodeByte_u64 (b : UInt8) : decodeByte (.u64 b.toUInt64) = some b := by
  have : b.toUInt64 < 256 := by
    rw [UInt64.lt_iff_toNat_lt]; simpa using b.toNat_lt
  simp [decodeByte, this]

private theorem mapM_some {α : Type} : ∀ l : List α, l.mapM (fun x => some x) = some l
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, mapM_some l]

theorem decodeBytes (bs : List UInt8) : decodeStr (bytesVal bs) = ofBytes? bs := by
  simp only [decodeStr, bytesVal, List.mapM_map, Function.comp_def, decodeByte_u64, mapM_some]
  rfl

theorem ofBytes?_utf8Layout (s : String) : ofBytes? (utf8Layout s).data = some s := by
  simp [ofBytes?, utf8Layout, String.fromUTF8?, s.isValidUTF8]
  rfl

theorem decodeStr_encodeStr (s : String) : decodeStr (encodeStr s) = some s := by
  rw [encodeStr, decodeBytes, ofBytes?_utf8Layout]

/-- A buffer without its NUL terminator is refused. -/
theorem ofBytes?_no_nul {bs : List UInt8} (h : bs.getLast? ≠ some 0) : ofBytes? bs = none := by
  simp [ofBytes?, h]

theorem encodeStr_owns (s : String) : (encodeStr s).owns = false := by
  simp [encodeStr, bytesVal, Val.owns]

/-! ## Reference counts and object lookup -/

/-- The well-formed string object `id` holding `s`. -/
private abbrev strObj (id : Nat) (s : String) : HeapObj := ⟨id, strTag, [], [encodeStr s]⟩

private theorem find?_filter_ne {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a, q a = true → p a = true) : (l.filter p).find? q = l.find? q := by
  rw [List.find?_filter]
  congr 1
  funext a
  cases hq : q a <;> simp [hq, h a]

theorem rc_setObjRc_self (st : HeapState) (o rc : Nat) (h : rc ≠ 0) :
    (st.setObjRc o rc).getObjRefCount o = rc := by
  simp [HeapState.setObjRc, HeapState.getObjRefCount, h]

/-- Dropping the entries of `o` does not change the lookup of `x ≠ o`. -/
private theorem find_refs_filter (l : List (Bool × Nat × Nat)) {o x : Nat} (hx : x ≠ o) :
    (l.filter (fun e => !e.1 || e.2.1 != o)).find? (fun e => e.1 && e.2.1 == x) =
      l.find? (fun e => e.1 && e.2.1 == x) :=
  find?_filter_ne l _ _ (by rintro ⟨b, i, r⟩ h; simp at h ⊢; omega)

theorem rc_setObjRc_ne (st : HeapState) {o x : Nat} (rc : Nat) (hx : x ≠ o) :
    (st.setObjRc o rc).getObjRefCount x = st.getObjRefCount x := by
  have hf := find_refs_filter st.refCounts hx
  have hb : (o == x) = false := by simp; omega
  unfold HeapState.setObjRc HeapState.getObjRefCount
  by_cases hr : rc = 0 <;> simp_all

theorem find_setObjRc (st : HeapState) (o x rc : Nat) (h : rc ≠ 0) :
    (st.setObjRc o rc).findHeapObj x = st.findHeapObj x := by
  simp [HeapState.setObjRc, HeapState.findHeapObj, h]

theorem setObjRc_nextId (st : HeapState) (o rc : Nat) : (st.setObjRc o rc).nextId = st.nextId := by
  unfold HeapState.setObjRc; split <;> rfl

theorem alloc_fst (st : HeapState) (t : Nat) (os ss : List Val) :
    (st.allocHeapCtor t os ss).1 = st.nextId + 1 := rfl

theorem rc_alloc_self (st : HeapState) (t : Nat) (os ss : List Val) :
    (st.allocHeapCtor t os ss).2.getObjRefCount (st.allocHeapCtor t os ss).1 = 1 := by
  simp [HeapState.allocHeapCtor, HeapState.getObjRefCount]

theorem rc_alloc_ne (st : HeapState) (t : Nat) (os ss : List Val) {x : Nat}
    (hx : x ≠ st.nextId + 1) :
    (st.allocHeapCtor t os ss).2.getObjRefCount x = st.getObjRefCount x := by
  have hf := find_refs_filter st.refCounts hx
  have hb : (st.nextId + 1 == x) = false := by simp; omega
  simp only [HeapState.allocHeapCtor, HeapState.getObjRefCount, List.find?_cons, Bool.true_and, hb]
  simp_all

theorem find_alloc_self (st : HeapState) (t : Nat) (os ss : List Val) :
    (st.allocHeapCtor t os ss).2.findHeapObj (st.allocHeapCtor t os ss).1 =
      some ⟨(st.allocHeapCtor t os ss).1, t, os, ss⟩ := by
  simp [HeapState.allocHeapCtor, HeapState.findHeapObj]

theorem find_alloc_ne (st : HeapState) (t : Nat) (os ss : List Val) {x : Nat}
    (hx : x ≠ st.nextId + 1) :
    (st.allocHeapCtor t os ss).2.findHeapObj x = st.findHeapObj x := by
  have hf := find?_filter_ne st.heapObjs (fun (o : HeapObj) => o.id != st.nextId + 1)
    (fun o => o.id == x) (by intro o h; simp at h ⊢; omega)
  have hb : (st.nextId + 1 == x) = false := by simp; omega
  simp only [HeapState.allocHeapCtor, HeapState.findHeapObj, List.find?_cons, hb]
  simp_all

/-! ## Reading strings back -/

theorem str?_strObj (id : Nat) (s : String) : (strObj id s).str? = some s := by
  simp [HeapObj.str?, decodeStr_encodeStr]

theorem readStr_of (st : HeapState) (id : Nat) (s : String) (hrc : st.getObjRefCount id ≠ 0)
    (hf : st.findHeapObj id = some (strObj id s)) : st.readStr id = .ok s := by
  simp [HeapState.readStr, hrc, hf, str?_strObj]

/-- A successful read pins the object: live, and a well-formed string object of `s`. -/
theorem readStr_inv {st : HeapState} {id : Nat} {s : String} (h : st.readStr id = .ok s) :
    st.getObjRefCount id ≠ 0 ∧ ∃ o, st.findHeapObj id = some o ∧ o.str? = some s := by
  unfold HeapState.readStr at h
  split at h
  · cases h
  · refine ⟨by assumption, ?_⟩
    split at h
    · cases h
    · rename_i o hf
      split at h
      · cases h; exact ⟨o, hf, by assumption⟩
      · cases h

theorem allocStr_eq (st : HeapState) (s : String) :
    st.allocStr s = st.allocHeapCtor strTag [] [encodeStr s] := rfl

theorem readStr_allocStr (st : HeapState) (s : String) :
    (st.allocStr s).2.readStr (st.allocStr s).1 = .ok s ∧
      (st.allocStr s).2.getObjRefCount (st.allocStr s).1 = 1 :=
  ⟨readStr_of _ _ s (by simp [allocStr_eq, rc_alloc_self]) (find_alloc_self ..),
    rc_alloc_self ..⟩

/-- A map that preserves ids commutes with lookup by id. -/
theorem find_map_id (l : List HeapObj) (f : HeapObj → HeapObj) (hid : ∀ o, (f o).id = o.id)
    (x : Nat) : (l.map f).find? (·.id == x) = (l.find? (·.id == x)).map f := by
  induction l with
  | nil => rfl
  | cons o l ih => by_cases h : o.id = x <;> simp [h, hid, ih]

private abbrev upd (a : Nat) (u : String) (o : HeapObj) : HeapObj :=
  if o.id == a then { o with scalarFields := [encodeStr u] } else o

private theorem upd_id (a : Nat) (u : String) (o : HeapObj) : (upd a u o).id = o.id := by
  simp only [upd]; split <;> rfl

theorem writeStr_refCounts (st : HeapState) (a : Nat) (u : String) :
    (st.writeStr a u).refCounts = st.refCounts := rfl

theorem writeStr_read {st : HeapState} {a : Nat} {s : String} (h : st.readStr a = .ok s)
    (u : String) : (st.writeStr a u).readStr a = .ok u := by
  obtain ⟨hrc, o, hf, ho⟩ := readStr_inv h
  have hid : o.id = a := by simpa [HeapState.findHeapObj] using List.find?_some hf
  apply readStr_of _ _ _ (by simpa [HeapState.getObjRefCount, writeStr_refCounts] using hrc)
  have hf' : st.heapObjs.find? (·.id == a) = some o := hf
  show (st.heapObjs.map (upd a u)).find? (·.id == a) = _
  rw [find_map_id _ _ (upd_id a u), hf']
  simp only [HeapObj.str?] at ho
  split at ho
  · rename_i hk
    obtain ⟨i, t, os, ss⟩ := o
    simp_all [upd]
  · cases ho

theorem writeStr_find_ne (st : HeapState) {a x : Nat} (u : String) (hx : x ≠ a) :
    (st.writeStr a u).findHeapObj x = st.findHeapObj x := by
  show (st.heapObjs.map (upd a u)).find? (·.id == x) = _
  rw [find_map_id _ _ (upd_id a u)]
  show _ = st.heapObjs.find? (·.id == x)
  cases hq : st.heapObjs.find? (·.id == x) with
  | none => rfl
  | some q =>
    have hq' : q.id = x := by simpa using List.find?_some hq
    simp [upd, hq', hx]

/-! ## R3: the owned first argument of `append` / `push` -/

/-- The result reads back `u` with exactly one reference. -/
theorem consumeStr_eq (st : HeapState) (a : Nat) (u : String) :
    consumeStr st a u = if st.getObjRefCount a = 1 then .ok (.objPtr a, st.writeStr a u) else
      .ok (Val.objPtr ((st.setObjRc a (st.getObjRefCount a - 1)).allocStr u).1,
        ((st.setObjRc a (st.getObjRefCount a - 1)).allocStr u).2) := rfl

theorem consumeStr_correct {st : HeapState} {a : Nat} {s : String} (h : st.readStr a = .ok s)
    (u : String) : ∃ r st', consumeStr st a u = .ok (.objPtr r, st') ∧
      st'.readStr r = .ok u ∧ st'.getObjRefCount r = 1 := by
  by_cases h1 : st.getObjRefCount a = 1
  · exact ⟨a, _, by simp [consumeStr_eq, h1], writeStr_read h u, by
      simpa [HeapState.getObjRefCount, writeStr_refCounts] using h1⟩
  · let st₁ := st.setObjRc a (st.getObjRefCount a - 1)
    exact ⟨(st₁.allocStr u).1, (st₁.allocStr u).2, by simp [consumeStr_eq, h1, st₁],
      (readStr_allocStr _ u).1, (readStr_allocStr _ u).2⟩

/-- Exclusive source (`rc = 1`): reused in place, every count and every other object unchanged. -/
theorem consumeStr_excl (st : HeapState) {a : Nat} (h1 : st.getObjRefCount a = 1) (u : String) :
    consumeStr st a u = .ok (.objPtr a, st.writeStr a u) ∧
      (st.writeStr a u).refCounts = st.refCounts ∧
      ∀ x, x ≠ a → (st.writeStr a u).findHeapObj x = st.findHeapObj x :=
  ⟨by simp [consumeStr_eq, h1], rfl, fun _ hx => writeStr_find_ne st u hx⟩

/-- Shared source (`rc > 1`): the source loses exactly one reference and keeps its string, the
result is the fresh object `nextId + 1`, and no other count moves. `a ≤ nextId` is the
allocator invariant (every allocated id is `≤ nextId`). -/
theorem consumeStr_shared {st : HeapState} {a : Nat} {s : String} (h : st.readStr a = .ok s)
    (h1 : st.getObjRefCount a ≠ 1) (ha : a ≤ st.nextId) (u : String) :
    ∃ st', consumeStr st a u = .ok (.objPtr (st.nextId + 1), st') ∧
      st'.getObjRefCount a = st.getObjRefCount a - 1 ∧ st'.readStr a = .ok s ∧
      st'.readStr (st.nextId + 1) = .ok u ∧ st'.getObjRefCount (st.nextId + 1) = 1 ∧
      ∀ x, x ≠ a → x ≠ st.nextId + 1 → st'.getObjRefCount x = st.getObjRefCount x := by
  obtain ⟨hrc, o, hf, ho⟩ := readStr_inv h
  have h2 : st.getObjRefCount a - 1 ≠ 0 := by omega
  have hne : a ≠ st.nextId + 1 := by omega
  let st₁ := st.setObjRc a (st.getObjRefCount a - 1)
  have hn : st₁.nextId = st.nextId := setObjRc_nextId ..
  have hr := readStr_allocStr st₁ u
  simp only [allocStr_eq, alloc_fst, hn] at hr
  refine ⟨(st₁.allocStr u).2, ?_, ?_, ?_, hr.1, hr.2, ?_⟩
  · simp only [consumeStr_eq, h1, ite_false]
    show Except.ok (Val.objPtr (st₁.nextId + 1), _) = _
    rw [hn]
  · rw [allocStr_eq, rc_alloc_ne _ _ _ _ (hn ▸ hne), rc_setObjRc_self _ _ _ h2]
  · have hrc₁ : (st₁.allocStr u).2.getObjRefCount a ≠ 0 := by
      rw [allocStr_eq, rc_alloc_ne _ _ _ _ (hn ▸ hne), rc_setObjRc_self _ _ _ h2]; exact h2
    unfold HeapState.readStr
    simp only [hrc₁, ↓reduceIte]
    rw [allocStr_eq, find_alloc_ne _ _ _ _ (hn ▸ hne), find_setObjRc _ _ _ _ h2,
      hf]
    simp [ho]
  · intro x hxa hxn
    rw [allocStr_eq, rc_alloc_ne _ _ _ _ (hn ▸ hxn), rc_setObjRc_ne _ _ hxa]

/-! ## Entry semantics = `Init` definitions -/

section Entries

variable (o : StrOracle) {st : HeapState} {a b : Nat} {s t : String}

/-- The byte-level `lean_string_append` (NUL of `s` stripped) builds exactly `s ++ t`. -/
theorem rt_append (ha : st.readStr a = .ok s) (hb : st.readStr b = .ok t) :
    StrSym.append.sem o [.objPtr a, .objPtr b] st = consumeStr st a (s ++ t) := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha, hb, utf8Layout_append, consumeStr]

theorem rt_push (ha : st.readStr a = .ok s) (c : Char) :
    StrSym.push.sem o [.objPtr a, .u64 c.val.toUInt64] st = consumeStr st a (s.push c) := by
  have hv : c.val.toUInt64.toNat.isValidChar := by
    rw [UInt32.toNat_toUInt64]; exact c.valid
  have hc : Char.ofNatAux c.val.toUInt64.toNat hv = c := by
    apply Char.ext; apply UInt32.toNat_inj.mp; simp [Char.ofNatAux]
  simp only [StrSym.sem, StrSym.withStr, strArg, ha, dite_eq_left_of_eq_true (eq_true hv), hc]

theorem rt_length (ha : st.readStr a = .ok s) (hs : s.length < 2 ^ 63) :
    StrSym.length.sem o [.objPtr a] st = .ok (.u64 s.length.toUInt64, st) := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha, boxSmallNat, hs, Except.map, utf8Layout]

/-- `lean_string_utf8_byte_size` is `m_size - 1`, the byte count without the NUL. -/
theorem rt_utf8ByteSize (ha : st.readStr a = .ok s) (hs : s.utf8ByteSize < 2 ^ 63) :
    StrSym.utf8ByteSize.sem o [.objPtr a] st = .ok (.u64 s.utf8ByteSize.toUInt64, st) := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha, boxSmallNat, hs, Except.map, utf8Layout]

/-- Byte-level `lean_string_dec_eq` (pointer shortcut, `m_size`, `memcmp`) is `decide (s = t)`. -/
theorem rt_decEq (ha : st.readStr a = .ok s) (hb : st.readStr b = .ok t) :
    StrSym.decEq.sem o [.objPtr a, .objPtr b] st = .ok (.bool (decide (s = t)), st) := by
  have hab : a = b → s = t := by rintro rfl; simpa [ha] using hb
  have key : (a == b || (utf8Layout s).eq (utf8Layout t)) = decide (s = t) := by
    by_cases h : s = t
    · simp [h, (lean_string_eq_sound t t).mpr rfl]
    · have h1 : (a == b) = false := by simpa using mt hab h
      have h2 : (utf8Layout s).eq (utf8Layout t) = false := by
        simpa using mt (lean_string_eq_sound s t).mp h
      simp [h, h1, h2]
  simp [StrSym.sem, StrSym.withStr, strArg, ha, hb, key]

theorem rt_decLt (ha : st.readStr a = .ok s) (hb : st.readStr b = .ok t) :
    StrSym.decLt.sem o [.objPtr a, .objPtr b] st = .ok (.bool (decide (s < t)), st) := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha, hb]

theorem rt_hash (ha : st.readStr a = .ok s) :
    StrSym.hash.sem o [.objPtr a] st = .ok (.u64 (o.hashStr s), st) := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha]

/-- Large results fail closed instead of producing a wrong boxed `Nat`. -/
theorem rt_length_big (ha : st.readStr a = .ok s) (hs : 2 ^ 63 ≤ s.length) :
    StrSym.length.sem o [.objPtr a] st =
      .error (.arithmeticOverflow "string size exceeds small nat") := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha, boxSmallNat, Nat.not_lt.mpr hs, Except.map,
    utf8Layout]

end Entries

/-- Only `append`/`push` own an argument, and only the first; the rest borrow. -/
theorem strSym_owned_args (r : StrSym) :
    (r = .append ∨ r = .push) ∧ r.sig.args.head? = some .owned ∧ .owned ∉ r.sig.args.tail ∨
      .owned ∉ r.sig.args := by
  cases r <;> decide

/-! ## Table -/

theorem stringRuntimeTable_sym (o : StrOracle) (r : StrSym) :
    stringRuntimeTable o r.sym = some (r.entry o) := by
  simp [stringRuntimeTable, StrSym.ofSym?_sym]

theorem stringRuntimeTable_closed {o : StrOracle} {s : String} {e : RuntimeEntry}
    (h : stringRuntimeTable o s = some e) : ∃ r : StrSym, r.entry o = e ∧ r.sym = s := by
  simp only [stringRuntimeTable, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rfl, StrSym.ofSym?_eq_some hr⟩

/-- The string entries are disjoint from the H3.2-0 substrate table. -/
theorem strSym_not_rtSym (r : StrSym) : inRuntimeTable r.sym = false := by
  cases r <;> decide

theorem withStrings_str (o : StrOracle) (rt : RuntimeTable) (r : StrSym) :
    withStrings o rt r.sym = some (r.entry o) := by
  simp [withStrings, stringRuntimeTable_sym]

theorem withStrings_other (o : StrOracle) (rt : RuntimeTable) {s : String}
    (h : ∀ r : StrSym, r.sym ≠ s) : withStrings o rt s = rt s := by
  have : stringRuntimeTable o s = none := by
    cases hs : stringRuntimeTable o s with
    | none => rfl
    | some e => exact absurd (stringRuntimeTable_closed hs) fun ⟨r, _, hr⟩ => h r hr
  simp [withStrings, this]

/-! ## Evaluation and lowering (R1, R2) -/

/-- At the empty table the R1 rule is exactly `evalExpr` (extern calls are refused). -/
theorem evalExprRt_empty (env : VarEnv) (st : HeapState) (e : LNIRExpr) (funcs : FuncTable) :
    evalExprRt RuntimeTable.empty env st e funcs = evalExpr env st e funcs := by
  unfold evalExprRt
  split
  · rename_i f args ty
    simp only [RuntimeTable.empty_apply, evalExpr]
    split <;> simp_all
  · rfl

/-- A lowered string call runs exactly its entry's reference semantics. -/
theorem evalExprRt_lowerStrCall (o : StrOracle) (rt : RuntimeTable) (r : StrSym)
    (env : VarEnv) (st : HeapState) (args : List VarId) (vals : List Val)
    (h : evalVarList env args = .ok vals) (funcs : FuncTable) :
    evalExprRt (withStrings o rt) env st (lowerStrCall r args) funcs = r.sem o vals st := by
  simp [evalExprRt, lowerStrCall, h, withStrings_str, StrSym.entry]

/-- R2: the lowerer marks a string call extern, under a name the string table resolves. -/
theorem lowerStrCall_extern (o : StrOracle) (r : StrSym) (args : List VarId) :
    ∃ f ty, lowerStrCall r args = .call f args ty true ∧ (stringRuntimeTable o f).isSome :=
  ⟨r.sym, r.retTy, rfl, by simp [stringRuntimeTable_sym]⟩

/-- A literal is a fresh object reading back its string with one reference (K4). -/
theorem strLitSem_correct (s : String) (st : HeapState) :
    ∃ id, (strLitSem s st).1 = .objPtr id ∧ (strLitSem s st).2.readStr id = .ok s ∧
      (strLitSem s st).2.getObjRefCount id = 1 :=
  ⟨_, rfl, (readStr_allocStr st s).1, (readStr_allocStr st s).2⟩

/-! ## Concrete layouts: empty and 1–4-byte UTF-8 -/

/-- `""`: `m_size = 1` (the NUL alone), `m_length = 0`. -/
theorem utf8Layout_empty : utf8Layout "" = ⟨1, 0, [0]⟩ := by decide

/-- 2-byte UTF-8 (U+00E9). -/
theorem utf8Layout_e_acute : utf8Layout "é" = ⟨3, 1, [0xC3, 0xA9, 0]⟩ := by decide

/-- 3-byte UTF-8 (U+20AC). -/
theorem utf8Layout_euro : utf8Layout "€" = ⟨4, 1, [0xE2, 0x82, 0xAC, 0]⟩ := by decide

/-- 3-byte UTF-8 (U+22A2). -/
theorem utf8Layout_turnstile : utf8Layout "⊢" = ⟨4, 1, [0xE2, 0x8A, 0xA2, 0]⟩ := by decide

/-- 4-byte UTF-8 (U+1F600). -/
theorem utf8Layout_grin : utf8Layout "😀" = ⟨5, 1, [0xF0, 0x9F, 0x98, 0x80, 0]⟩ := by decide

/-- Every multibyte sample has `m_size > m_length + 1`. -/
theorem utf8Layout_multibyte_gt :
    ∀ s ∈ ["é", "€", "⊢", "😀"], (utf8Layout s).length + 1 < (utf8Layout s).size := by decide

/-- Appending across multibyte code points: `m_size = 3 + 5 - 1`, `m_length = 1 + 1`. -/
theorem append_e_acute_grin :
    (utf8Layout "é").append (utf8Layout "😀") = ⟨7, 2, [0xC3, 0xA9, 0xF0, 0x9F, 0x98, 0x80, 0]⟩ :=
  by decide

/-! ## Mutants killed by proof -/

/-- Mutant "`m_length` = byte size" is killed: they differ on `"é"`. -/
theorem utf8Layout_length_killed : (utf8Layout "é").length ≠ (utf8Layout "é").size - 1 := by
  decide

/-- Mutant "append keeps both NULs" is killed: the buffer is not that of `"a" ++ "b"`. -/
theorem append_keepNul_killed :
    (utf8Layout "a").data ++ (utf8Layout "b").data ≠ (utf8Layout ("a" ++ "b")).data := by decide

/-- Mutant "`m_size1 + m_size2`" is killed: it overcounts the dropped NUL. -/
theorem append_sizeSum_killed :
    (utf8Layout "a").size + (utf8Layout "b").size ≠ (utf8Layout ("a" ++ "b")).size := by decide

/-- Mutant "`dec_eq` on `m_size`/`m_length` only" is killed: `"ab"` and `"ba"` agree on both. -/
theorem decEq_sizeOnly_killed :
    (utf8Layout "ab").size = (utf8Layout "ba").size ∧
      (utf8Layout "ab").length = (utf8Layout "ba").length ∧
      (utf8Layout "ab").eq (utf8Layout "ba") = false := by decide

/-- Mutant "`dec_lt` on byte length" is killed: `"b" < "aa"` is false, byte length says true. -/
theorem decLt_byteLength_killed :
    decide ("b" < "aa") ≠ decide ("b".utf8ByteSize < "aa".utf8ByteSize) := by decide

end LeanNative.Proofs.H3.StringSoundness
