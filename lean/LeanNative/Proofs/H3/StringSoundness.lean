import LeanNative.Runtime.String

/-!
# H3.2-S1 `String` soundness (`docs/H3_RUNTIME_OBJECTS.md` §3.2, R1–R3, R6)

Theorems only; the definitions are in `LeanNative.Runtime.String`. Kernel-checked with standard axioms only.

* **Payload.** `decodeStr_encodeStr` (the UTF-8 byte payload reads back exactly) and
  `encodeStr_owns` (it owns nothing, K1).
* **Heap.** `readStr_allocStr`: a fresh string object reads back its string with `rc = 1`.
* **Build entries (R3, owned first argument).** `consumeStr_correct`: the result reads back the
  new string with exactly one reference. `consumeStr_excl`: at `rc = 1` the same object is reused
  and every count is unchanged. `consumeStr_shared`: at `rc > 1` the source loses exactly one
  reference, keeps its string (`*_shared_source`: the "append ignores exclusivity" mutant is
  killed), and the result is the fresh `nextId + 1`; no other count moves. `rt_append` /
  `rt_push` instantiate them with `s ++ t` and `s.push c`.
* **Borrowing entries.** `rt_length`, `rt_utf8ByteSize`, `rt_decEq`, `rt_decLt`, `rt_hash`: the
  state is unchanged and the result is the `Init` definition (`String.length`,
  `String.utf8ByteSize`, `=`, `<`) or the oracle (`hashStr`, R6).
* **Signatures.** `strSym_owned_args`: only `append`/`push` own an argument, and only the first.
* **Table.** `stringRuntimeTable_sym` / `_closed`, `strSym_not_rtSym` (disjoint from
  `leanRuntimeTable`), `withStrings_str` / `withStrings_other`.
* **Evaluation and lowering (R1/R2).** `evalExprRt_empty` (at the empty table the R1 rule is
  `evalExpr`), `evalExprRt_lowerStrCall` (a lowered string call runs its entry's `sem`).
* **Mutants killed by proof.** `decLt_byteLength_killed`, `utf8Layout_length_killed`.
-/

namespace LeanNative.Proofs.H3.StringSoundness

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime

/-! ## Payload -/

theorem decodeByte_u64 (b : UInt8) : decodeByte (.u64 b.toUInt64) = some b := by
  have : b.toUInt64 < 256 := by
    rw [UInt64.lt_iff_toNat_lt]; simpa using b.toNat_lt
  simp [decodeByte, this]

private theorem mapM_some {α : Type} : ∀ l : List α, l.mapM (fun x => some x) = some l
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, mapM_some l]

theorem decodeStr_encodeStr (s : String) : decodeStr (encodeStr s) = some s := by
  simp only [decodeStr, encodeStr, List.mapM_map, Function.comp_def, decodeByte_u64, mapM_some]
  simp [String.fromUTF8?, s.isValidUTF8]
  rfl

theorem encodeStr_owns (s : String) : (encodeStr s).owns = false := by
  simp [encodeStr, Val.owns]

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

theorem readStr_allocStr (st : HeapState) (s : String) :
    (st.allocStr s).2.readStr (st.allocStr s).1 = .ok s ∧
      (st.allocStr s).2.getObjRefCount (st.allocStr s).1 = 1 :=
  ⟨readStr_of _ _ s (by simp [HeapState.allocStr, rc_alloc_self]) (find_alloc_self ..),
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
theorem consumeStr_correct {st : HeapState} {a : Nat} {s : String} (h : st.readStr a = .ok s)
    (u : String) : ∃ r st', consumeStr st a u = .ok (.objPtr r, st') ∧
      st'.readStr r = .ok u ∧ st'.getObjRefCount r = 1 := by
  by_cases h1 : st.getObjRefCount a = 1
  · exact ⟨a, _, by simp [consumeStr, h1], writeStr_read h u, by
      simpa [HeapState.getObjRefCount, writeStr_refCounts] using h1⟩
  · let st₁ := st.setObjRc a (st.getObjRefCount a - 1)
    exact ⟨(st₁.allocStr u).1, (st₁.allocStr u).2, by simp [consumeStr, h1, st₁],
      (readStr_allocStr _ u).1, (readStr_allocStr _ u).2⟩

/-- Exclusive source (`rc = 1`): reused in place, every count and every other object unchanged. -/
theorem consumeStr_excl (st : HeapState) {a : Nat} (h1 : st.getObjRefCount a = 1) (u : String) :
    consumeStr st a u = .ok (.objPtr a, st.writeStr a u) ∧
      (st.writeStr a u).refCounts = st.refCounts ∧
      ∀ x, x ≠ a → (st.writeStr a u).findHeapObj x = st.findHeapObj x :=
  ⟨by simp [consumeStr, h1], rfl, fun _ hx => writeStr_find_ne st u hx⟩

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
  simp only [HeapState.allocStr, alloc_fst, hn] at hr
  refine ⟨(st₁.allocStr u).2, ?_, ?_, ?_, hr.1, hr.2, ?_⟩
  · simp only [consumeStr, h1, ite_false]
    show Except.ok (Val.objPtr (st₁.nextId + 1), _) = _
    rw [hn]
  · rw [HeapState.allocStr, rc_alloc_ne _ _ _ _ (hn ▸ hne), rc_setObjRc_self _ _ _ h2]
  · have hrc₁ : (st₁.allocStr u).2.getObjRefCount a ≠ 0 := by
      rw [HeapState.allocStr, rc_alloc_ne _ _ _ _ (hn ▸ hne), rc_setObjRc_self _ _ _ h2]; exact h2
    unfold HeapState.readStr
    simp only [hrc₁, ↓reduceIte]
    rw [HeapState.allocStr, find_alloc_ne _ _ _ _ (hn ▸ hne), find_setObjRc _ _ _ _ h2,
      hf]
    simp [ho]
  · intro x hxa hxn
    rw [HeapState.allocStr, rc_alloc_ne _ _ _ _ (hn ▸ hxn), rc_setObjRc_ne _ _ hxa]

/-! ## Entry semantics = `Init` definitions -/

section Entries

variable (o : StrOracle) {st : HeapState} {a b : Nat} {s t : String}

theorem rt_append (ha : st.readStr a = .ok s) (hb : st.readStr b = .ok t) :
    StrSym.append.sem o [.objPtr a, .objPtr b] st = consumeStr st a (s ++ t) := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha, hb]

theorem rt_push (ha : st.readStr a = .ok s) (c : Char) :
    StrSym.push.sem o [.objPtr a, .u64 c.val.toUInt64] st = consumeStr st a (s.push c) := by
  have hv : c.val.toUInt64.toNat.isValidChar := by
    rw [UInt32.toNat_toUInt64]; exact c.valid
  have hc : Char.ofNatAux c.val.toUInt64.toNat hv = c := by
    apply Char.ext; apply UInt32.toNat_inj.mp; simp [Char.ofNatAux]
  simp only [StrSym.sem, StrSym.withStr, strArg, ha, dite_eq_left_of_eq_true (eq_true hv), hc]

theorem rt_length (ha : st.readStr a = .ok s) (hs : s.length < 2 ^ 63) :
    StrSym.length.sem o [.objPtr a] st = .ok (.u64 s.length.toUInt64, st) := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha, boxSmallNat, hs, Except.map]

theorem rt_utf8ByteSize (ha : st.readStr a = .ok s) (hs : s.utf8ByteSize < 2 ^ 63) :
    StrSym.utf8ByteSize.sem o [.objPtr a] st = .ok (.u64 s.utf8ByteSize.toUInt64, st) := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha, boxSmallNat, hs, Except.map]

theorem rt_decEq (ha : st.readStr a = .ok s) (hb : st.readStr b = .ok t) :
    StrSym.decEq.sem o [.objPtr a, .objPtr b] st = .ok (.bool (decide (s = t)), st) := by
  simp [StrSym.sem, StrSym.withStr, strArg, ha, hb]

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
  simp [StrSym.sem, StrSym.withStr, strArg, ha, boxSmallNat, Nat.not_lt.mpr hs, Except.map]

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

/-! ## Layout and mutants -/

theorem utf8Layout_spec (s : String) : utf8Layout s = (s.utf8ByteSize, s.length) := rfl

/-- Mutant "`utf8Layout` length = byte size" is killed: they differ on `"é"`. -/
theorem utf8Layout_length_killed : (utf8Layout "é").2 ≠ (utf8Layout "é").1 := by decide

/-- Mutant "`dec_lt` on byte length" is killed: `"b" < "aa"` is false, byte length says true. -/
theorem decLt_byteLength_killed :
    decide ("b" < "aa") ≠ decide ("b".utf8ByteSize < "aa".utf8ByteSize) := by decide

end LeanNative.Proofs.H3.StringSoundness
