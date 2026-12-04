import LeanNative.Proofs.H3.NatSoundness
import LeanNative.Runtime.IntLowering

/-!
# H3.2-INT `Int` representation and operation soundness

Proves, for every `TargetArch`:
1. The small-`Int` payload arithmetic: `intPayload` is a bijection from `[-intHalf, intHalf)` onto
   `[0, intPayloadMod)`, every payload is a valid small `Nat`, and `-1` is `0x1_FFFF_FFFF` on LP64.
2. `encodeInt_represents` / `decodeInt_encodeInt`: exact round trip, the heap only grows.
3. `ofNat_represents`: `lean_nat_to_int` returns a small `Nat` below `intHalf` as the same word,
   boxes `[intHalf, maxSmallNat]` into a fresh `LeanMPZ`, and returns a big `Nat` as the same
   pointer (the reference is transferred).
4. Soundness of `add`/`sub` (result represented, heap extended) and `decEq`/`decLt`/`decLe` (signed
   comparison, heap unchanged).
5. `decodeNat_rejects_negInt`: a negative big `Int` is never decoded as a `Nat`.
6. Small-`Int` RC no-op, and the closed `IntSym` table / ABI facts.
-/

namespace LeanNative.Proofs.H3.Int

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.Nat

/-! ## 1. Small-`Int` payload arithmetic -/

theorem intHalf_cases (arch : TargetArch) :
    (intHalf arch = 1073741824 ∧ maxSmallNat arch = 2147483647) ∨
      (intHalf arch = 2147483648 ∧ maxSmallNat arch = 9223372036854775807) := by
  unfold intHalf
  cases h : arch.isILP32
  · right; exact ⟨rfl, by rw [maxSmallNat_lp64 arch h]⟩
  · left; exact ⟨rfl, by rw [maxSmallNat_ilp32 arch h]⟩

theorem intHalf_pos (arch : TargetArch) : 0 < intHalf arch := by
  rcases intHalf_cases arch with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Every payload is a small `Nat` (`2 * intHalf ≤ maxSmallNat + 1`). -/
theorem intPayloadMod_le (arch : TargetArch) : intPayloadMod arch ≤ maxSmallNat arch + 1 := by
  unfold intPayloadMod
  rcases intHalf_cases arch with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

theorem isSmallInt_iff (arch : TargetArch) (i : Int) :
    isSmallInt arch i = true ↔ -(intHalf arch : Int) ≤ i ∧ i < intHalf arch := by
  simp [isSmallInt]

theorem intPayload_lt {arch : TargetArch} (i : Int) : intPayload arch i < intPayloadMod arch := by
  unfold intPayload intPayloadMod
  rcases intHalf_cases arch with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

theorem intPayload_le_maxSmallNat {arch : TargetArch} (i : Int) : intPayload arch i ≤ maxSmallNat arch := by
  have := intPayload_lt (arch := arch) i
  have := intPayloadMod_le arch
  omega

theorem intOfPayload_intPayload {arch : TargetArch} {i : Int}
    (hs : -(intHalf arch : Int) ≤ i ∧ i < intHalf arch) :
    intOfPayload arch (intPayload arch i) = i := by
  unfold intOfPayload intPayload intPayloadMod
  rcases intHalf_cases arch with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hs ⊢
  all_goals split <;> omega

/-- On a non-negative small `Int` the payload is the value (`Int.ofNat` keeps the `Nat` word). -/
theorem intPayload_ofNat {arch : TargetArch} {n : Nat} (hn : n < intHalf arch) :
    intPayload arch n = n := by
  unfold intPayload intPayloadMod
  rcases intHalf_cases arch with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hn ⊢ <;> omega

theorem intPayload_injective {arch : TargetArch} {a b : Int}
    (ha : -(intHalf arch : Int) ≤ a ∧ a < intHalf arch) (hb : -(intHalf arch : Int) ≤ b ∧ b < intHalf arch)
    (h : intPayload arch a = intPayload arch b) : a = b := by
  rw [← intOfPayload_intPayload ha, ← intOfPayload_intPayload hb, h]

/-- M2: `-1` is `lean_box((unsigned)-1) = 0x1_FFFF_FFFF` on LP64 (zero-extended, not sign-extended). -/
theorem intSmallWord_neg_one_lp64 : intSmallWord .x86_64 (-1) = 0x1FFFFFFFF := by decide

/-- On ILP32 the payload is 31 bits wide: `-1` is `0xFFFF_FFFF`. -/
theorem intSmallWord_neg_one_ilp32 : intSmallWord .wasm32 (-1) = 0xFFFFFFFF := by decide

theorem isTaggedScalarWord_intSmallWord (arch : TargetArch) (i : Int) :
    isTaggedScalarWord (intSmallWord arch i) = true :=
  isTaggedScalarWord_tagSmallWord _

theorem untagSmallWord_intSmallWord (arch : TargetArch) (i : Int) :
    untagSmallWord (intSmallWord arch i) = intPayload arch i :=
  untagSmallWord_tagSmallWord (intPayload_le_maxSmallNat i)

/-! ## 2. Representation, encoding and decoding -/

theorem intMPZFields_nonneg {i : Int} (h : 0 ≤ i) : intMPZFields i = (natToLimbs i.toNat).map Val.u64 := by
  simp [intMPZFields, h]

theorem intMPZFields_neg {i : Int} (h : ¬ 0 ≤ i) :
    intMPZFields i = .bool true :: (natToLimbs i.natAbs).map Val.u64 := by
  simp [intMPZFields, h]

theorem decodeMPZInt_limbs (arch : TargetArch) (ls : List UInt64) :
    decodeMPZInt arch (ls.map Val.u64) =
      if canonicalLimbsBool ls && decide (intHalf arch ≤ limbsToNat ls) then .ok (limbsToNat ls : Int)
      else .error (.typeError "decodeInt: non-canonical non-negative LeanMPZ") := by
  cases ls with
  | nil => simp [decodeMPZInt, extractLimbs?]
  | cons l ls =>
    have h := extractLimbs?_map_u64 (l :: ls)
    simp only [List.map_cons] at h
    simp only [decodeMPZInt, List.map_cons, h]

theorem decodeMPZInt_neg (arch : TargetArch) (ls : List UInt64) :
    decodeMPZInt arch (.bool true :: ls.map Val.u64) =
      if canonicalLimbsBool ls && decide (intHalf arch < limbsToNat ls) then .ok (-(limbsToNat ls : Int))
      else .error (.typeError "decodeInt: non-canonical negative LeanMPZ") := by
  simp only [decodeMPZInt, extractLimbs?_map_u64]

theorem decodeMPZInt_intMPZFields {arch : TargetArch} {i : Int} (hs : isSmallInt arch i = false) :
    decodeMPZInt arch (intMPZFields i) = .ok i := by
  have hs' : ¬ (-(intHalf arch : Int) ≤ i ∧ i < intHalf arch) := by
    intro h; rw [(isSmallInt_iff arch i).mpr h] at hs; exact nomatch hs
  by_cases h0 : 0 ≤ i
  · rw [intMPZFields_nonneg h0, decodeMPZInt_limbs, limbsToNat_natToLimbs,
      (canonicalLimbsBool_iff _).mpr (canonicalLimbs_natToLimbs _)]
    have : intHalf arch ≤ i.toNat := by omega
    simp [this]; omega
  · rw [intMPZFields_neg (by omega), decodeMPZInt_neg, limbsToNat_natToLimbs,
      (canonicalLimbsBool_iff _).mpr (canonicalLimbs_natToLimbs _)]
    have : intHalf arch < i.natAbs := by omega
    simp [this]; omega

theorem encodeInt_small {arch : TargetArch} {st : HeapState} {i : Int} (hs : isSmallInt arch i = true) :
    encodeInt arch st i = (.u64 (intSmallWord arch i), st) := by
  simp [encodeInt, hs]

theorem encodeInt_preserves_bounded {arch : TargetArch} {st : HeapState} (hb : HeapIdsBounded st) (i : Int) :
    HeapIdsBounded (encodeInt arch st i).2 := by
  unfold encodeInt; split
  · exact hb
  · exact allocHeapCtor_preserves_bounded hb _ _ _

theorem encodeInt_extends {arch : TargetArch} {st : HeapState} (hb : HeapIdsBounded st) (i : Int) :
    HeapExtends st (encodeInt arch st i).2 := by
  unfold encodeInt; split
  · exact heapExtends_refl st
  · exact allocHeapCtor_extends hb _ _ _

theorem encodeInt_represents {arch : TargetArch} {st : HeapState} (hb : HeapIdsBounded st) (i : Int) :
    ValRepresentsInt arch (encodeInt arch st i).2 (encodeInt arch st i).1 i := by
  unfold encodeInt ValRepresentsInt
  split
  · rfl
  · have hlive := allocHeapCtor_live hb leanMPZTag [] (intMPZFields i)
    exact ⟨_, _, rfl, hlive.1, rfl, rfl, rfl⟩

theorem decodeInt_of_represents {arch : TargetArch} {st : HeapState} {v : Val} {i : Int}
    (hrep : ValRepresentsInt arch st v i) : decodeInt arch st v = .ok i := by
  unfold ValRepresentsInt at hrep
  split at hrep
  · next hs =>
    subst hrep
    have hs' := (isSmallInt_iff arch i).mp hs
    simp [decodeInt, isTaggedScalarWord_intSmallWord, untagSmallWord_intSmallWord, intPayload_lt,
      intOfPayload_intPayload hs']
  · next hs =>
    obtain ⟨objId, o, rfl, hlive, htag, hof, hsf⟩ := hrep
    simp [decodeInt, hlive, htag, hof, hsf, decodeMPZInt_intMPZFields (Bool.eq_false_iff.mpr hs)]

theorem decodeInt_encodeInt {arch : TargetArch} {st : HeapState} (hb : HeapIdsBounded st) (i : Int) :
    decodeInt arch (encodeInt arch st i).2 (encodeInt arch st i).1 = .ok i :=
  decodeInt_of_represents (encodeInt_represents hb i)

theorem valRepresentsInt_unique {arch : TargetArch} {st : HeapState} {v : Val} {a b : Int}
    (ha : ValRepresentsInt arch st v a) (hb : ValRepresentsInt arch st v b) : a = b := by
  have h := (decodeInt_of_represents ha).symm.trans (decodeInt_of_represents hb)
  exact Except.ok.inj h

theorem valRepresentsInt_mono {arch : TargetArch} {st st' : HeapState} {v : Val} {i : Int}
    (hext : HeapExtends st st') (hrep : ValRepresentsInt arch st v i) : ValRepresentsInt arch st' v i := by
  unfold ValRepresentsInt at hrep ⊢
  split at hrep
  · next hs => simp only [hs, ↓reduceIte]; exact hrep
  · next hs =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨objId, o, rfl, hlive, htag, hof, hsf⟩ := hrep
    exact ⟨objId, o, rfl, hext.2.2 objId o hlive, htag, hof, hsf⟩

/-- Every runtime `Int` value may be stored in a constructor field (`Val.wfField`). -/
theorem valRepresentsInt_wfField {arch : TargetArch} {st : HeapState} {v : Val} {i : Int}
    (hrep : ValRepresentsInt arch st v i) : v.wfField = true := by
  unfold ValRepresentsInt at hrep
  split at hrep
  · subst hrep; rfl
  · obtain ⟨_, _, rfl, _⟩ := hrep; rfl

/-! ## 3. `lean_nat_to_int` -/

/-- M8: a small `Nat` below `intHalf` is the same tagged word as an `Int`. -/
theorem intSmallWord_ofNat {arch : TargetArch} {n : Nat} (hn : n < intHalf arch) :
    intSmallWord arch n = tagSmallWord n := by
  simp [intSmallWord, intPayload_ofNat hn]

theorem isSmallInt_ofNat {arch : TargetArch} {n : Nat} :
    isSmallInt arch n = decide (n < intHalf arch) := by
  simp [isSmallInt]

/-- `lean_nat_to_int` on a represented `Nat`: the result represents `(n : Int)` and the heap only
    grows (it grows only when a small `Nat` in `[intHalf, maxSmallNat]` is boxed). -/
theorem ofNat_represents {arch : TargetArch} {st : HeapState} {v : Val} {n : Nat}
    (hb : HeapIdsBounded st) (hrep : ValRepresentsNat arch st v n) :
    ∃ v' st', rtIntOfNat arch [v] st = .ok (v', st') ∧ ValRepresentsInt arch st' v' n ∧
      HeapExtends st st' ∧ HeapIdsBounded st' := by
  have hdec := decodeNat_of_represents hrep
  unfold ValRepresentsNat at hrep
  split at hrep
  · subst hrep
    exact ⟨_, _, by simp [rtIntOfNat, hdec], encodeInt_represents hb _, encodeInt_extends hb _,
      encodeInt_preserves_bounded hb _⟩
  · next hbig =>
    obtain ⟨objId, o, limbs, rfl, hlive, htag, hof, hsf, hcan, hval⟩ := hrep
    refine ⟨.objPtr objId, st, by simp [rtIntOfNat, hdec], ?_, heapExtends_refl st, hb⟩
    have hns : isSmallInt arch (n : Int) = false := by
      rw [isSmallInt_ofNat]
      rcases intHalf_cases arch with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only [decide_eq_false_iff_not] <;> omega
    unfold ValRepresentsInt
    simp only [hns, Bool.false_eq_true, ↓reduceIte]
    refine ⟨objId, o, rfl, hlive, htag, hof, ?_⟩
    rw [hsf, intMPZFields_nonneg (by omega), Int.toNat_natCast, ← hval, natToLimbs_limbsToNat limbs hcan]

/-- M3: a big `Nat` is returned as the same pointer, the heap unchanged (the owned reference is
    transferred to the result: no `inc`, no `dec`, no copy). -/
theorem ofNat_bigNat_same_ptr {arch : TargetArch} {st : HeapState} {objId n : Nat}
    (hrep : ValRepresentsNat arch st (.objPtr objId) n) :
    rtIntOfNat arch [.objPtr objId] st = .ok (.objPtr objId, st) := by
  simp [rtIntOfNat, decodeNat_of_represents hrep]

/-- M8: a small `Nat` below `intHalf` is returned as the same word, the heap unchanged. -/
theorem ofNat_small_same_word {arch : TargetArch} {st : HeapState} {n : Nat}
    (hn : n < intHalf arch) (hle : n ≤ maxSmallNat arch) :
    rtIntOfNat arch [.u64 (tagSmallWord n)] st = .ok (.u64 (tagSmallWord n), st) := by
  have hdec : decodeNat arch st (.u64 (tagSmallWord n)) = .ok n :=
    decodeNat_of_represents (by unfold ValRepresentsNat; simp [hle])
  have hs : isSmallInt arch (n : Int) = true := by rw [isSmallInt_ofNat]; simpa using hn
  simp [rtIntOfNat, hdec, encodeInt_small hs, intSmallWord_ofNat hn]

/-- M1: a small `Nat` in `[intHalf, maxSmallNat]` (e.g. `2^31` on LP64) is boxed into a fresh
    `LeanMPZ` cell. -/
theorem ofNat_allocates {arch : TargetArch} {st : HeapState} {n : Nat}
    (hn : intHalf arch ≤ n) (hle : n ≤ maxSmallNat arch) :
    rtIntOfNat arch [.u64 (tagSmallWord n)] st =
      .ok (.objPtr (st.allocHeapCtor leanMPZTag [] (intMPZFields n)).1,
        (st.allocHeapCtor leanMPZTag [] (intMPZFields n)).2) := by
  have hdec : decodeNat arch st (.u64 (tagSmallWord n)) = .ok n :=
    decodeNat_of_represents (by unfold ValRepresentsNat; simp [hle])
  have hs : isSmallInt arch (n : Int) = false := by rw [isSmallInt_ofNat]; simpa using hn
  simp [rtIntOfNat, hdec, encodeInt, hs]

/-! ## 4. `add` / `sub` / `decEq` / `decLt` / `decLe` -/

theorem rtIntBin_sound {arch : TargetArch} {name : String} {f : Int → Int → Int} {st : HeapState}
    {va vb : Val} {a b : Int} (hb : HeapIdsBounded st)
    (ha : ValRepresentsInt arch st va a) (hvb : ValRepresentsInt arch st vb b) :
    ∃ v' st', rtIntBin arch name f [va, vb] st = .ok (v', st') ∧ ValRepresentsInt arch st' v' (f a b) ∧
      HeapExtends st st' ∧ HeapIdsBounded st' :=
  ⟨_, _, by simp [rtIntBin, decodeInt_of_represents ha, decodeInt_of_represents hvb],
    encodeInt_represents hb _, encodeInt_extends hb _, encodeInt_preserves_bounded hb _⟩

theorem rtIntAdd_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Int}
    (hb : HeapIdsBounded st) (ha : ValRepresentsInt arch st va a) (hvb : ValRepresentsInt arch st vb b) :
    ∃ v' st', IntSym.add.sem arch [va, vb] st = .ok (v', st') ∧ ValRepresentsInt arch st' v' (a + b) ∧
      HeapExtends st st' ∧ HeapIdsBounded st' :=
  rtIntBin_sound (name := "lean_int_add") hb ha hvb

theorem rtIntSub_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Int}
    (hb : HeapIdsBounded st) (ha : ValRepresentsInt arch st va a) (hvb : ValRepresentsInt arch st vb b) :
    ∃ v' st', IntSym.sub.sem arch [va, vb] st = .ok (v', st') ∧ ValRepresentsInt arch st' v' (a - b) ∧
      HeapExtends st st' ∧ HeapIdsBounded st' :=
  rtIntBin_sound (name := "lean_int_sub") hb ha hvb

theorem rtIntCmp_sound {arch : TargetArch} {name : String} {f : Int → Int → Bool} {st : HeapState}
    {va vb : Val} {a b : Int} (ha : ValRepresentsInt arch st va a) (hvb : ValRepresentsInt arch st vb b) :
    rtIntCmp arch name f [va, vb] st = .ok (.bool (f a b), st) := by
  simp [rtIntCmp, decodeInt_of_represents ha, decodeInt_of_represents hvb]

theorem rtIntDecEq_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Int}
    (ha : ValRepresentsInt arch st va a) (hvb : ValRepresentsInt arch st vb b) :
    IntSym.decEq.sem arch [va, vb] st = .ok (.bool (decide (a = b)), st) :=
  rtIntCmp_sound (name := "lean_int_dec_eq") ha hvb

/-- M5: `decLt` is the signed order (`-1 < 0`), not the order of the tagged words. -/
theorem rtIntDecLt_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Int}
    (ha : ValRepresentsInt arch st va a) (hvb : ValRepresentsInt arch st vb b) :
    IntSym.decLt.sem arch [va, vb] st = .ok (.bool (decide (a < b)), st) :=
  rtIntCmp_sound (name := "lean_int_dec_lt") ha hvb

theorem rtIntDecLe_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Int}
    (ha : ValRepresentsInt arch st va a) (hvb : ValRepresentsInt arch st vb b) :
    IntSym.decLe.sem arch [va, vb] st = .ok (.bool (decide (a ≤ b)), st) :=
  rtIntCmp_sound (name := "lean_int_dec_le") ha hvb

/-- M5: the tagged words of `-1` and `0` are ordered the other way round (`0x1_FFFF_FFFF > 0x1`),
    so a word comparison would be wrong; `decLt` decodes instead. -/
theorem intSmallWord_order_not_signed :
    intSmallWord .x86_64 0 < intSmallWord .x86_64 (-1) := by decide

/-- Comparisons leave the heap unchanged; arithmetic only grows it. -/
theorem int_cmp_pure (arch : TargetArch) (r : IntSym) (hr : r = .decEq ∨ r = .decLt ∨ r = .decLe)
    (args : List Val) (st st' : HeapState) (v : Val) (h : r.sem arch args st = .ok (v, st')) : st' = st := by
  rcases hr with rfl | rfl | rfl <;>
  · simp only [IntSym.sem, rtIntCmp] at h
    split at h
    · split at h
      · injection h with h; injection h with _ h; exact h.symm
      · exact nomatch h
      · exact nomatch h
    · exact nomatch h

/-! ## 5. A negative big `Int` is not a `Nat` -/

/-- M4: `decodeNat` rejects a negative big `Int` (its first scalar field is the sign flag). -/
theorem decodeNat_rejects_negInt {arch : TargetArch} {st : HeapState} {v : Val} {i : Int}
    (hneg : ¬ 0 ≤ i) (hbig : isSmallInt arch i = false) (hrep : ValRepresentsInt arch st v i) :
    ∃ e, decodeNat arch st v = .error e := by
  unfold ValRepresentsInt at hrep
  simp only [hbig, Bool.false_eq_true, ↓reduceIte] at hrep
  obtain ⟨objId, o, rfl, hlive, htag, hof, hsf⟩ := hrep
  rw [intMPZFields_neg hneg] at hsf
  exact ⟨.typeError "decodeNat: LeanMPZ scalarFields must be u64 limbs",
    by simp [decodeNat, hlive, htag, hof, hsf, extractLimbs?]⟩

/-! ## 6. RC and the closed table -/

/-- M7: `inc`/`dec` on a small `Int` is a no-op (a tagged scalar, never a heap reference). -/
theorem int_small_rc_noop {arch : TargetArch} {st : HeapState} {env : VarEnv} {x : VarId}
    {v : Val} {i : Int} {count : Nat}
    (henv : env x = some v) (hrep : ValRepresentsInt arch st v i) (hsmall : isSmallInt arch i = true) :
    st.evalIncRef env x count = .ok st ∧ st.evalDecRef env x count = .ok st := by
  unfold ValRepresentsInt at hrep
  simp only [hsmall, ↓reduceIte] at hrep
  subst hrep
  simp [HeapState.evalIncRef, HeapState.evalDecRef, henv]

theorem intSym_all_sym_nodup : (IntSym.all.map IntSym.sym).Nodup := by decide

theorem intSym_all_shim_nodup : (IntSym.all.map IntSym.shim).Nodup := by decide

/-- Every `lean_*int*` symbol is disjoint from the base `RtSym` and the `lean_nat_*` tables. -/
theorem intSym_disjoint_base (r : IntSym) (b : RtSym) : r.sym ≠ b.sym := by
  cases r <;> cases b <;> decide

theorem intSym_disjoint_nat (r : IntSym) (n : NatRtSym) : r.sym ≠ n.sym := by
  cases r <;> cases n <;> decide

/-- ABI: `Int.ofNat` consumes its argument, the five others borrow both; no entry is `unique`. -/
theorem intSym_sigs :
    IntSym.natToInt.sig = ⟨[.owned], .owned⟩ ∧
      IntSym.add.sig = ⟨[.borrowed, .borrowed], .owned⟩ ∧
      IntSym.sub.sig = ⟨[.borrowed, .borrowed], .owned⟩ ∧
      IntSym.decEq.sig = ⟨[.borrowed, .borrowed], .scalar .u8⟩ ∧
      IntSym.decLt.sig = ⟨[.borrowed, .borrowed], .scalar .u8⟩ ∧
      IntSym.decLe.sig = ⟨[.borrowed, .borrowed], .scalar .u8⟩ := by
  decide

theorem intSym_syms :
    IntSym.natToInt.sym = "lean_nat_to_int" ∧ IntSym.add.sym = "lean_int_add" ∧
      IntSym.sub.sym = "lean_int_sub" ∧ IntSym.decEq.sym = "lean_int_dec_eq" ∧
      IntSym.decLt.sym = "lean_int_dec_lt" ∧ IntSym.decLe.sym = "lean_int_dec_le" := by
  decide

theorem int_entries_no_unique (r : IntSym) : .unique ∉ r.sig.args := by
  cases r <;> decide

end LeanNative.Proofs.H3.Int
