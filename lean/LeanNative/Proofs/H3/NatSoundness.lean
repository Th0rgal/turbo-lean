import LeanNative.Runtime.NatRuntime

/-!
# H3.2-N1 `Nat` runtime representation, ABI, RC, and operation soundness proofs

Proves:
1. Architecture small-`Nat` thresholds (`2^63 - 1` on LP64, `2^31 - 1` on ILP32).
2. Tagged small-`Nat` word invariants (`lean_box` / `lean_unbox` / `lean_is_scalar`), order
   isomorphism (`==`, `<`, `≤` on tagged words), and overflow witness at `2^63`.
3. Base-`2^64` GMP limb bijection (`limbsToNat (natToLimbs n) = n`, canonical uniqueness).
4. Heap framing (`HeapIdsBounded`, `HeapExtends`) and exact `encodeNat` / `decodeNat` round-trip.
5. Closed `NatRtSym` table properties, disjointness from H3.2-0 `RtSym`, borrowed-arg ABI law
   (`nat_entries_borrow_all`), RC no-op on small `Nat`, single-step release on `LeanMPZ`, and
   `Val.wfField` compatibility for `Nat` fields in constructors.
6. Exact soundness of all 9 `lean_nat_*` operations across both scalar fast paths (including
   `lean.h:1685`'s `r / n1 == n2` overflow guard) and `lean_nat_big_*` slow paths.
7. Decimal literal codec invertibility (`decodeNatDec? (encodeNatDec n) = some n`) and
   `natRuntimeTableFull` literal entry soundness.

All `inductive` and specification declarations live in `LeanNative.Runtime.NatRuntime` so
`audit-spec --policy strict-proofs` passes with 0 `forbidden_scope_decls`.
-/

namespace LeanNative.Proofs.H3.Nat

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime

/-! ## 1. Architecture small-`Nat` thresholds -/

theorem wordBits_lp64 (arch : TargetArch) (h : arch.isILP32 = false) :
    wordBits arch = 64 := by
  simp [wordBits, h]

theorem wordBits_ilp32 (arch : TargetArch) (h : arch.isILP32 = true) :
    wordBits arch = 32 := by
  simp [wordBits, h]

theorem maxSmallNat_lp64 (arch : TargetArch) (h : arch.isILP32 = false) :
    maxSmallNat arch = 2 ^ 63 - 1 := by
  simp [maxSmallNat, sizeMax, sizeMod, wordBits, h]

theorem maxSmallNat_ilp32 (arch : TargetArch) (h : arch.isILP32 = true) :
    maxSmallNat arch = 2 ^ 31 - 1 := by
  simp [maxSmallNat, sizeMax, sizeMod, wordBits, h]

theorem maxSmallNat_le_lp64 (arch : TargetArch) :
    maxSmallNat arch ≤ 2 ^ 63 - 1 := by
  unfold maxSmallNat sizeMax sizeMod wordBits
  cases arch.isILP32 <;> decide

theorem sizeMax_le_u64 (arch : TargetArch) :
    sizeMax arch ≤ 2 ^ 64 - 1 := by
  unfold sizeMax sizeMod wordBits
  cases arch.isILP32 <;> decide

theorem two_mul_maxSmallNat_add_one (arch : TargetArch) :
    2 * maxSmallNat arch + 1 = sizeMax arch := by
  unfold maxSmallNat sizeMax sizeMod wordBits
  cases arch.isILP32 <;> decide

theorem maxSmallNat_lt_sizeMax (arch : TargetArch) :
    maxSmallNat arch < sizeMax arch := by
  unfold maxSmallNat sizeMax sizeMod wordBits
  cases arch.isILP32 <;> decide

theorem sizeMod_eq_sizeMax_add_one (arch : TargetArch) :
    sizeMod arch = sizeMax arch + 1 := by
  unfold sizeMax sizeMod wordBits
  cases arch.isILP32 <;> decide

theorem mpz_ctor_tag_disjoint {tag : Nat} (h : tag ≤ leanMaxCtorTag) :
    tag ≠ leanMPZTag := by
  unfold leanMaxCtorTag leanMPZTag at *
  omega

/-! ## 2. Tagged small-`Nat` word invariants (`lean_box`, `lean_unbox`, `lean_is_scalar`) -/

private theorem u64_ofNat_toNat (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 := by
  simp [UInt64.ofNat, UInt64.toNat]

private theorem lor_two_mul_one (n : Nat) : (2 * n) ||| 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp
  | succ k =>
    rw [Nat.testBit_or]
    have h1 : (1 : Nat).testBit (k + 1) = false := by
      rw [Nat.testBit_succ]; simp
    rw [h1, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv1 : (2 * n) / 2 = n := by omega
    have hdiv2 : (2 * n + 1) / 2 = n := by omega
    rw [hdiv1, hdiv2]

private theorem two_mul_mod_u64_lor_one (n : Nat) :
    (tagSmallWord n).toNat = (2 * (n % 2 ^ 64)) % 2 ^ 64 + 1 := by
  have heven : (2 * (n % 2 ^ 64)) % 2 ^ 64 = 2 * ((n % 2 ^ 64) % 2 ^ 63) := by omega
  unfold tagSmallWord
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  simp only [Nat.toUInt64, u64_ofNat_toNat, Nat.shiftLeft_eq]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h64 : 1 % 64 = 1 := rfl
  have hpow : (2 : Nat) ^ 1 = 2 := rfl
  rw [h1, h64, hpow, Nat.mul_comm (n % 2 ^ 64) 2, heven, lor_two_mul_one]

theorem tagSmallWord_toNat {arch : TargetArch} {n : Nat} (hn : n ≤ maxSmallNat arch) :
    (tagSmallWord n).toNat = 2 * n + 1 := by
  have h63 : maxSmallNat arch ≤ 2 ^ 63 - 1 := maxSmallNat_le_lp64 arch
  rw [two_mul_mod_u64_lor_one]
  omega

theorem tagSmallWord_le_sizeMax {arch : TargetArch} {n : Nat} (hn : n ≤ maxSmallNat arch) :
    (tagSmallWord n).toNat ≤ sizeMax arch := by
  rw [tagSmallWord_toNat hn]
  have h := two_mul_maxSmallNat_add_one arch
  omega

theorem isTaggedScalarWord_iff (w : UInt64) :
    isTaggedScalarWord w = true ↔ w.toNat % 2 = 1 := by
  unfold isTaggedScalarWord
  rw [beq_iff_eq]
  constructor
  · intro h
    have h1 := congrArg UInt64.toNat h
    rw [UInt64.toNat_and] at h1
    simp only [UInt64.toNat_ofNat] at h1
    rw [Nat.and_one_is_mod] at h1
    exact h1
  · intro h
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (w &&& 1).toNat = (1 : UInt64).toNat
    rw [UInt64.toNat_and]
    simp only [UInt64.toNat_ofNat]
    rw [Nat.and_one_is_mod]
    exact h

theorem untagSmallWord_eq (w : UInt64) :
    untagSmallWord w = w.toNat / 2 := by
  unfold untagSmallWord
  rw [UInt64.toNat_shiftRight]
  have h64 : (1 : UInt64).toNat % 64 = 1 := by decide
  rw [h64, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem isTaggedScalarWord_tagSmallWord (n : Nat) :
    isTaggedScalarWord (tagSmallWord n) = true := by
  rw [isTaggedScalarWord_iff, two_mul_mod_u64_lor_one]
  omega

theorem untagSmallWord_tagSmallWord {arch : TargetArch} {n : Nat} (hn : n ≤ maxSmallNat arch) :
    untagSmallWord (tagSmallWord n) = n := by
  rw [untagSmallWord_eq, tagSmallWord_toNat hn]
  omega

theorem isValidSmallWordBool_iff (arch : TargetArch) (w : UInt64) :
    isValidSmallWordBool arch w = true ↔ IsValidSmallWord arch w := by
  simp [isValidSmallWordBool, IsValidSmallWord, Bool.and_eq_true, and_assoc]

theorem isValidSmallWord_tagSmallWord {arch : TargetArch} {n : Nat} (hn : n ≤ maxSmallNat arch) :
    IsValidSmallWord arch (tagSmallWord n) :=
  ⟨isTaggedScalarWord_tagSmallWord n, by rw [untagSmallWord_tagSmallWord hn]; exact hn,
   tagSmallWord_le_sizeMax hn⟩

theorem isValidSmallWordBool_tagSmallWord {arch : TargetArch} {n : Nat} (hn : n ≤ maxSmallNat arch) :
    isValidSmallWordBool arch (tagSmallWord n) = true :=
  (isValidSmallWordBool_iff arch _).mpr (isValidSmallWord_tagSmallWord hn)

theorem tagSmallWord_untagSmallWord {arch : TargetArch} {w : UInt64}
    (hw : IsValidSmallWord arch w) :
    tagSmallWord (untagSmallWord w) = w := by
  obtain ⟨htag, hle, _⟩ := hw
  have hmod : w.toNat % 2 = 1 := (isTaggedScalarWord_iff w).mp htag
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (tagSmallWord (untagSmallWord w)).toNat = w.toNat
  rw [tagSmallWord_toNat hle, untagSmallWord_eq]
  omega

theorem tagSmallWord_injective {arch : TargetArch} {a b : Nat}
    (ha : a ≤ maxSmallNat arch) (hb : b ≤ maxSmallNat arch)
    (h : tagSmallWord a = tagSmallWord b) : a = b := by
  have := congrArg untagSmallWord h
  rwa [untagSmallWord_tagSmallWord ha, untagSmallWord_tagSmallWord hb] at this

/-- Fast-path equality on tagged scalar words matches mathematical `Nat` equality (`lean.h:1737`). -/
theorem tagSmallWord_eq_iff {arch : TargetArch} {a b : Nat}
    (ha : a ≤ maxSmallNat arch) (hb : b ≤ maxSmallNat arch) :
    (tagSmallWord a == tagSmallWord b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : tagSmallWord a ≠ tagSmallWord b := fun heq => h (tagSmallWord_injective ha hb heq)
    rw [beq_false_of_ne hne, beq_false_of_ne h]

/-- Fast-path strict inequality on tagged scalar words matches mathematical `<` (`lean.h:1769`). -/
theorem tagSmallWord_lt_iff {arch : TargetArch} {a b : Nat}
    (ha : a ≤ maxSmallNat arch) (hb : b ≤ maxSmallNat arch) :
    tagSmallWord a < tagSmallWord b ↔ a < b := by
  change (tagSmallWord a).toNat < (tagSmallWord b).toNat ↔ a < b
  rw [tagSmallWord_toNat ha, tagSmallWord_toNat hb]
  omega

/-- Fast-path non-strict inequality on tagged scalar words matches mathematical `≤` (`lean.h:1754`). -/
theorem tagSmallWord_le_iff {arch : TargetArch} {a b : Nat}
    (ha : a ≤ maxSmallNat arch) (hb : b ≤ maxSmallNat arch) :
    tagSmallWord a ≤ tagSmallWord b ↔ a ≤ b := by
  change (tagSmallWord a).toNat ≤ (tagSmallWord b).toNat ↔ a ≤ b
  rw [tagSmallWord_toNat ha, tagSmallWord_toNat hb]
  omega

/-- Boundary proof: tagging `2^63 = maxSmallNat .x86_64 + 1` wraps to `0` on unbox, proving why
    all values `> maxSmallNat` must be heap-boxed as `LeanMPZ`. -/
theorem tagSmallWord_lp64_boundary_overflows :
    untagSmallWord (tagSmallWord (maxSmallNat .x86_64 + 1)) = 0 := by
  decide

/-- Boundary proof for ILP32: `tagSmallWord (maxSmallNat .wasm32 + 1)` exceeds 32-bit `sizeMax`. -/
theorem tagSmallWord_ilp32_boundary_exceeds_sizeMax :
    (tagSmallWord (maxSmallNat .wasm32 + 1)).toNat > sizeMax .wasm32 := by
  decide

/-! ## 3. Base-`2^64` GMP limb bijection (`LeanMPZ`) -/

theorem canonicalLimbsBool_iff (ls : List UInt64) :
    canonicalLimbsBool ls = true ↔ CanonicalLimbs ls := by
  induction ls with
  | nil => simp [canonicalLimbsBool, CanonicalLimbs]
  | cons x xs ih =>
    cases xs with
    | nil => simp [canonicalLimbsBool, CanonicalLimbs]
    | cons y ys => exact ih

theorem extractLimbs?_map_u64 (ls : List UInt64) :
    extractLimbs? (ls.map Val.u64) = some ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [extractLimbs?, ih]

private theorem extractLimbs?_eq_some_map :
    ∀ {vs : List Val} {ls : List UInt64},
      extractLimbs? vs = some ls → vs = ls.map Val.u64
  | [], ls, h => by simp [extractLimbs?] at h; subst h; rfl
  | .u64 u :: tl, ls, h => by
    simp only [extractLimbs?, Option.map_eq_some_iff] at h
    obtain ⟨ls', hls', rfl⟩ := h
    simp [extractLimbs?_eq_some_map hls']
  | .u256 _ :: _, _, h | .bool _ :: _, _, h | .tuple _ :: _, _, h
  | .objPtr _ :: _, _, h | .sarrayId _ :: _, _, h | .rawPtrId _ :: _, _, h
  | .storageMapId _ :: _, _, h | .unit :: _, _, h => by
    simp [extractLimbs?] at h

theorem limbsToNat_natToLimbs (n : Nat) : limbsToNat (natToLimbs n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToLimbs
    split
    · next h => subst h; rfl
    · next h =>
      simp only [limbsToNat]
      have hlt : n / limbBase < n :=
        Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide : 1 < limbBase)
      rw [ih (n / limbBase) hlt]
      have hmod : (UInt64.ofNat (n % limbBase)).toNat = n % limbBase := by
        rw [u64_ofNat_toNat]
        have hltb : n % limbBase < 2 ^ 64 := Nat.mod_lt n (by decide : 0 < limbBase)
        exact Nat.mod_eq_of_lt hltb
      rw [hmod, Nat.add_comm]
      exact Nat.div_add_mod n limbBase

theorem natToLimbs_eq_nil_iff (n : Nat) : natToLimbs n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := limbsToNat_natToLimbs n
    rw [h] at this
    simpa [limbsToNat] using this.symm
  · intro h
    subst h
    unfold natToLimbs
    simp

theorem canonicalLimbs_natToLimbs (n : Nat) : CanonicalLimbs (natToLimbs n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToLimbs
    split
    · trivial
    · next h =>
      have hlt : n / limbBase < n :=
        Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide : 1 < limbBase)
      have hrec := ih (n / limbBase) hlt
      cases htail : natToLimbs (n / limbBase) with
      | nil =>
        have hq0 : n / limbBase = 0 := (natToLimbs_eq_nil_iff _).mp htail
        have hdivmod : limbBase * (n / limbBase) + n % limbBase = n := Nat.div_add_mod n limbBase
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdivmod
        change UInt64.ofNat (n % limbBase) ≠ 0
        intro heq
        have htonat := congrArg UInt64.toNat heq
        rw [u64_ofNat_toNat] at htonat
        have hzero : (0 : UInt64).toNat = 0 := rfl
        rw [hzero] at htonat
        have hmod_lt : n % limbBase < 2 ^ 64 := Nat.mod_lt n (by decide : 0 < limbBase)
        rw [Nat.mod_eq_of_lt hmod_lt] at htonat
        rw [htonat] at hdivmod
        exact h hdivmod.symm
      | cons y ys =>
        rw [htail] at hrec
        exact hrec

theorem limbsToNat_pos_of_canonical_cons {l : UInt64} {ls : List UInt64}
    (hc : CanonicalLimbs (l :: ls)) : 0 < limbsToNat (l :: ls) := by
  induction ls generalizing l with
  | nil =>
    simp only [CanonicalLimbs] at hc
    simp only [limbsToNat, Nat.mul_zero, Nat.add_zero]
    have hne : l.toNat ≠ 0 := by
      intro h0
      apply hc
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      exact h0
    omega
  | cons l' ls' ih =>
    have hpos := ih hc
    simp only [limbsToNat] at hpos ⊢
    have hbase : 0 < limbBase := by decide
    have : 0 < limbBase * (l'.toNat + limbBase * limbsToNat ls') := Nat.mul_pos hbase hpos
    omega

theorem natToLimbs_limbsToNat (ls : List UInt64) (hc : CanonicalLimbs ls) :
    natToLimbs (limbsToNat ls) = ls := by
  induction ls with
  | nil => unfold natToLimbs; simp [limbsToNat]
  | cons l ls ih =>
    have hpos : 0 < limbsToNat (l :: ls) := limbsToNat_pos_of_canonical_cons hc
    have hne : limbsToNat (l :: ls) ≠ 0 := Nat.ne_of_gt hpos
    unfold natToLimbs
    simp only [hne, ↓reduceDIte]
    have hl_lt : l.toNat < limbBase := l.toBitVec.isLt
    have hmod : (l.toNat + limbBase * limbsToNat ls) % limbBase = l.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl_lt]
    have hdiv : (l.toNat + limbBase * limbsToNat ls) / limbBase = limbsToNat ls := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < limbBase), Nat.div_eq_of_lt hl_lt, Nat.zero_add]
    have hhead : UInt64.ofNat ((l.toNat + limbBase * limbsToNat ls) % limbBase) = l := by
      rw [hmod]
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UInt64.ofNat l.toNat).toNat = l.toNat
      rw [u64_ofNat_toNat]
      exact Nat.mod_eq_of_lt hl_lt
    simp only [limbsToNat, hdiv, hhead]
    cases ls with
    | nil =>
      congr 1
      unfold natToLimbs; simp [limbsToNat]
    | cons l' ls' =>
      congr 1
      exact ih hc

theorem limbsToNat_injective {ls1 ls2 : List UInt64}
    (h1 : CanonicalLimbs ls1) (h2 : CanonicalLimbs ls2)
    (heq : limbsToNat ls1 = limbsToNat ls2) : ls1 = ls2 := by
  rw [← natToLimbs_limbsToNat ls1 h1, ← natToLimbs_limbsToNat ls2 h2, heq]

theorem natToLimbs_nonempty_of_big {arch : TargetArch} {n : Nat} (hbig : n > maxSmallNat arch) :
    natToLimbs n ≠ [] := by
  intro hnil
  have h0 : n = 0 := (natToLimbs_eq_nil_iff n).mp hnil
  omega

/-! ## 4. Heap framing (`HeapIdsBounded`, `HeapExtends`) and `encodeNat` / `decodeNat` -/

theorem heapIdsBounded_empty : HeapIdsBounded HeapState.empty := by
  refine ⟨?_, ?_⟩ <;> simp [HeapState.empty]

theorem heapExtends_trans {s1 s2 s3 : HeapState}
    (h12 : HeapExtends s1 s2) (h23 : HeapExtends s2 s3) : HeapExtends s1 s3 := by
  refine ⟨Nat.le_trans h12.1 h23.1, ?_, ?_⟩
  · intro id hne
    have hrc2 : s2.getObjRefCount id = s1.getObjRefCount id := h12.2.1 id hne
    have hne2 : s2.getObjRefCount id ≠ 0 := by rw [hrc2]; exact hne
    rw [h23.2.1 id hne2, hrc2]
  · intro id o ho
    exact h23.2.2 id o (h12.2.2 id o ho)

private theorem filter_refCounts_fresh {st : HeapState} (hb : HeapIdsBounded st) :
    st.refCounts.filter (fun (isObj, id, _) => !isObj || id != st.nextId + 1) = st.refCounts := by
  rw [List.filter_eq_self]
  intro ⟨isObj, id, rc⟩ hmem
  cases isObj with
  | false => simp
  | true =>
    have hle := hb.1 true id rc hmem rfl
    have hne : id ≠ st.nextId + 1 := by omega
    simp [hne]

private theorem filter_heapObjs_fresh {st : HeapState} (hb : HeapIdsBounded st) :
    st.heapObjs.filter (fun o => o.id != st.nextId + 1) = st.heapObjs := by
  rw [List.filter_eq_self]
  intro o hmem
  have hle := hb.2 o hmem
  have hne : o.id ≠ st.nextId + 1 := by omega
  simp [hne]

theorem getObjRefCount_le_nextId {st : HeapState} (hb : HeapIdsBounded st) {id : Nat}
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

theorem liveHeapObj_rc_ne_zero {st : HeapState} {id : Nat} {o : HeapObj}
    (h : st.liveHeapObj id = .ok o) : st.getObjRefCount id ≠ 0 := by
  unfold HeapState.liveHeapObj at h
  split at h
  · cases h
  · next hne => simpa using hne

theorem allocHeapCtor_preserves_bounded {st : HeapState} (hb : HeapIdsBounded st)
    (tag : Nat) (objFields scalarFields : List Val) :
    HeapIdsBounded (st.allocHeapCtor tag objFields scalarFields).2 := by
  simp only [HeapState.allocHeapCtor, filter_refCounts_fresh hb, filter_heapObjs_fresh hb]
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

theorem allocHeapCtor_extends {st : HeapState} (hb : HeapIdsBounded st)
    (tag : Nat) (objFields scalarFields : List Val) :
    HeapExtends st (st.allocHeapCtor tag objFields scalarFields).2 := by
  simp only [HeapState.allocHeapCtor, filter_refCounts_fresh hb, filter_heapObjs_fresh hb]
  refine ⟨by dsimp only; omega, ?_, ?_⟩
  · intro id hne
    have hle := getObjRefCount_le_nextId hb hne
    have hneId : (st.nextId + 1 == id) = false := beq_false_of_ne (by omega)
    simp [HeapState.getObjRefCount, hneId]
  · intro id o ho
    have hne := liveHeapObj_rc_ne_zero ho
    have hle := getObjRefCount_le_nextId hb hne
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

theorem allocHeapCtor_live {st : HeapState} (hb : HeapIdsBounded st)
    (tag : Nat) (objFields scalarFields : List Val) :
    let res := st.allocHeapCtor tag objFields scalarFields
    res.2.liveHeapObj res.1 = .ok { id := res.1, tag, objFields, scalarFields } ∧
    res.2.getObjRefCount res.1 = 1 := by
  simp [HeapState.allocHeapCtor, filter_refCounts_fresh hb, filter_heapObjs_fresh hb,
        HeapState.liveHeapObj, HeapState.getObjRefCount, HeapState.findHeapObj]

theorem valRepresentsNat_mono {arch : TargetArch} {st st' : HeapState} {v : Val} {n : Nat}
    (hext : HeapExtends st st') (hrep : ValRepresentsNat arch st v n) :
    ValRepresentsNat arch st' v n := by
  unfold ValRepresentsNat at hrep ⊢
  by_cases hle : n ≤ maxSmallNat arch
  · simp only [hle, ↓reduceIte] at hrep ⊢
    exact hrep
  · simp only [hle, ↓reduceIte] at hrep ⊢
    obtain ⟨objId, o, limbs, rfl, hlive, htag, hof, hsf, hcan, hval⟩ := hrep
    exact ⟨objId, o, limbs, rfl, hext.2.2 objId o hlive, htag, hof, hsf, hcan, hval⟩

theorem encodeNat_small_no_alloc {arch : TargetArch} {st : HeapState} {n : Nat}
    (hn : n ≤ maxSmallNat arch) :
    encodeNat arch st n = (.u64 (tagSmallWord n), st) := by
  simp [encodeNat, hn]

theorem encodeNat_preserves_bounded {arch : TargetArch} {st : HeapState}
    (hb : HeapIdsBounded st) (n : Nat) :
    HeapIdsBounded (encodeNat arch st n).2 := by
  unfold encodeNat
  split
  · exact hb
  · exact allocHeapCtor_preserves_bounded hb _ _ _

theorem encodeNat_extends {arch : TargetArch} {st : HeapState}
    (hb : HeapIdsBounded st) (n : Nat) :
    HeapExtends st (encodeNat arch st n).2 := by
  unfold encodeNat
  split
  · exact heapExtends_refl st
  · exact allocHeapCtor_extends hb _ _ _

theorem encodeNat_represents {arch : TargetArch} {st : HeapState}
    (hb : HeapIdsBounded st) (n : Nat) :
    ValRepresentsNat arch (encodeNat arch st n).2 (encodeNat arch st n).1 n := by
  unfold encodeNat ValRepresentsNat
  split
  · rfl
  · have hlive := allocHeapCtor_live hb leanMPZTag [] ((natToLimbs n).map Val.u64)
    refine ⟨(st.allocHeapCtor leanMPZTag [] ((natToLimbs n).map Val.u64)).1,
      { id := (st.allocHeapCtor leanMPZTag [] ((natToLimbs n).map Val.u64)).1
        tag := leanMPZTag
        objFields := []
        scalarFields := (natToLimbs n).map Val.u64 },
      natToLimbs n, rfl, hlive.1, rfl, rfl, rfl,
      canonicalLimbs_natToLimbs n, limbsToNat_natToLimbs n⟩

theorem decodeNat_of_represents {arch : TargetArch} {st : HeapState} {v : Val} {n : Nat}
    (hrep : ValRepresentsNat arch st v n) :
    decodeNat arch st v = .ok n := by
  unfold ValRepresentsNat at hrep
  split at hrep
  · next hle =>
    subst hrep
    simp [decodeNat, isValidSmallWordBool_tagSmallWord hle, untagSmallWord_tagSmallWord hle]
  · next hgt =>
    obtain ⟨objId, o, limbs, rfl, hlive, htag, hof, hsf, hcan, hval⟩ := hrep
    have hcanB : canonicalLimbsBool limbs = true := (canonicalLimbsBool_iff limbs).mpr hcan
    simp [decodeNat, hlive, htag, hof, hsf, extractLimbs?_map_u64, hcanB, hval]
    omega

theorem represents_of_decodeNat {arch : TargetArch} {st : HeapState} {v : Val} {n : Nat}
    (hdec : decodeNat arch st v = .ok n) :
    ValRepresentsNat arch st v n := by
  cases v with
  | u64 w =>
    simp only [decodeNat] at hdec
    split at hdec
    · next hvalid =>
      cases hdec
      have hw : IsValidSmallWord arch w := (isValidSmallWordBool_iff arch w).mp hvalid
      unfold ValRepresentsNat
      simp only [hw.2.1, ↓reduceIte]
      exact congrArg Val.u64 (tagSmallWord_untagSmallWord hw).symm
    · cases hdec
  | objPtr objId =>
    simp only [decodeNat] at hdec
    cases hlive : st.liveHeapObj objId with
    | error err => rw [hlive] at hdec; cases hdec
    | ok o =>
      rw [hlive] at hdec
      by_cases htag : o.tag = leanMPZTag
      · simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
        cases hof : o.objFields with
        | cons x xs => simp [hof] at hdec
        | nil =>
          simp only [hof, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
          cases hex : extractLimbs? o.scalarFields with
          | none => rw [hex] at hdec; cases hdec
          | some limbs =>
            rw [hex] at hdec
            by_cases hcan : canonicalLimbsBool limbs = true
            · simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
              by_cases hle : limbsToNat limbs ≤ maxSmallNat arch
              · simp [hle] at hdec
              · simp only [hle, ↓reduceIte] at hdec
                cases hdec
                have hsf : o.scalarFields = limbs.map Val.u64 := extractLimbs?_eq_some_map hex
                unfold ValRepresentsNat
                simp only [hle, ↓reduceIte]
                exact ⟨objId, o, limbs, rfl, hlive, htag, hof, hsf,
                       (canonicalLimbsBool_iff limbs).mp hcan, rfl⟩
            · simp [hcan] at hdec
      · have hne : (o.tag != leanMPZTag) = true := bne_iff_ne.mpr htag
        simp [hne] at hdec
  | _ => simp [decodeNat] at hdec

theorem decodeNat_encodeNat {arch : TargetArch} {st : HeapState}
    (hb : HeapIdsBounded st) (n : Nat) :
    decodeNat arch (encodeNat arch st n).2 (encodeNat arch st n).1 = .ok n :=
  decodeNat_of_represents (encodeNat_represents hb n)

theorem valRepresentsNat_unique {arch : TargetArch} {st : HeapState} {v : Val} {n1 n2 : Nat}
    (h1 : ValRepresentsNat arch st v n1) (h2 : ValRepresentsNat arch st v n2) :
    n1 = n2 := by
  have hd1 := decodeNat_of_represents h1
  have hd2 := decodeNat_of_represents h2
  rw [hd1] at hd2
  exact Except.ok.inj hd2

/-- Small and big representations are strictly disjoint (`.u64` vs `.objPtr`), and every small
    `Nat` is strictly smaller than every big `Nat`. -/
theorem small_lt_big {arch : TargetArch} {st : HeapState} {w : UInt64} {objId a b : Nat}
    (ha : ValRepresentsNat arch st (.u64 w) a)
    (hb : ValRepresentsNat arch st (.objPtr objId) b) :
    a ≤ maxSmallNat arch ∧ maxSmallNat arch < b ∧ a < b := by
  unfold ValRepresentsNat at ha hb
  split at ha
  · next hle =>
    split at hb
    · cases hb
    · next hgt =>
      exact ⟨hle, Nat.lt_of_not_le hgt, by omega⟩
  · obtain ⟨_, _, _, hfalse, _⟩ := ha
    cases hfalse

/-- Every runtime `Val` representing a `Nat` (small or big) satisfies `Val.wfField` (C5.2),
    so `Nat` values may be stored directly in constructor `objFields`. -/
theorem valRepresentsNat_wfField {arch : TargetArch} {st : HeapState} {v : Val} {n : Nat}
    (hrep : ValRepresentsNat arch st v n) : v.wfField = true := by
  unfold ValRepresentsNat at hrep
  split at hrep
  · subst hrep; rfl
  · obtain ⟨objId, _, _, rfl, _⟩ := hrep; rfl

/-! ## 5. Closed `NatRtSym` table, ABI borrowing, and RC invariants -/

theorem natRtSym_mem_all (r : NatRtSym) : r ∈ NatRtSym.all := by
  cases r <;> decide

theorem natRtSym_all_sym_nodup : (NatRtSym.all.map NatRtSym.sym).Nodup := by
  decide

theorem natRtSym_ofSym?_sym (r : NatRtSym) : NatRtSym.ofSym? r.sym = some r := by
  cases r <;> decide

theorem natRtSym_ofSym?_eq_some {s : String} {r : NatRtSym} (h : NatRtSym.ofSym? s = some r) :
    r.sym = s := by
  simpa using List.find?_some h

theorem natRtSym_sym_injective {r s : NatRtSym} (h : r.sym = s.sym) : r = s :=
  Option.some.inj ((natRtSym_ofSym?_sym r).symm.trans (h ▸ natRtSym_ofSym?_sym s))

@[simp]
theorem natRuntimeTable_sym (arch : TargetArch) (r : NatRtSym) :
    natRuntimeTable arch r.sym = some (r.entry arch) := by
  simp [natRuntimeTable, natRtSym_ofSym?_sym]

theorem natRuntimeTable_closed {arch : TargetArch} {s : String} {e : RuntimeEntry}
    (h : natRuntimeTable arch s = some e) :
    ∃ r : NatRtSym, r.entry arch = e ∧ r.sym = s := by
  simp only [natRuntimeTable, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rfl, natRtSym_ofSym?_eq_some hr⟩

theorem natRuntimeTable_key {arch : TargetArch} {s : String} {e : RuntimeEntry}
    (h : natRuntimeTable arch s = some e) : e.sym = s := by
  obtain ⟨r, rfl, hs⟩ := natRuntimeTable_closed h
  exact hs

theorem natRuntimeTable_shim {arch : TargetArch} {s : String} {e : RuntimeEntry}
    (h : natRuntimeTable arch s = some e) :
    ∃ t, s = "lean_" ++ t ∧ e.shim = "lean_native_rt_" ++ t := by
  obtain ⟨r, rfl, rfl⟩ := natRuntimeTable_closed h
  exact ⟨r.stem, rfl, rfl⟩

/-- Every H3.2-N1 `lean_nat_*` symbol is disjoint from the H3.2-0 base `RtSym` table. -/
theorem natRuntimeTable_disjoint_base (r : NatRtSym) (b : RtSym) :
    r.sym ≠ b.sym := by
  cases r <;> cases b <;> decide

/-- `docs/H3_RUNTIME_OBJECTS.md` §3.1 obligation: every H3.2-N1 `lean_nat_*` entry borrows
    all of its arguments (`b_lean_obj_arg`), so no `lean_nat_*` entry mutates in place or
    tests exclusivity. -/
theorem nat_entries_borrow_all (r : NatRtSym) :
    r.sig.args.all (· == .borrowed) = true := by
  cases r <;> decide

theorem nat_entries_no_unique (r : NatRtSym) :
    .unique ∉ r.sig.args := by
  cases r <;> decide

/-- Small-`Nat` RC no-op: `evalIncRef` and `evalDecRef` leave `HeapState` untouched on a small `Nat`. -/
theorem nat_small_rc_noop {arch : TargetArch} {st : HeapState} {env : VarEnv} {x : VarId}
    {v : Val} {n count : Nat}
    (henv : env x = some v) (hrep : ValRepresentsNat arch st v n) (hsmall : n ≤ maxSmallNat arch) :
    st.evalIncRef env x count = .ok st ∧ st.evalDecRef env x count = .ok st := by
  unfold ValRepresentsNat at hrep
  simp only [hsmall, ↓reduceIte] at hrep
  subst hrep
  simp [HeapState.evalIncRef, HeapState.evalDecRef, henv]

/-- Releasing an exclusive (`rc = 1`) `LeanMPZ` heap object frees only that cell in a single step
    with zero child releases (`objFields = []`). -/
theorem nat_big_decRef_single_step {st : HeapState} {objId : Nat} {o : HeapObj}
    (hrc : st.getObjRefCount objId = 1) (hfind : st.findHeapObj objId = some o)
    (hof : o.objFields = []) :
    st.decRefObj objId 1 = .ok (st.setObjRc objId 0) := by
  unfold HeapState.decRefObj HeapState.decRefObjFuel
  simp only [hrc, Nat.lt_irrefl, ↓reduceIte]
  have hrc1 : (st.setObjRc objId 1).getObjRefCount objId = 1 := by
    simp [HeapState.setObjRc, HeapState.getObjRefCount]
  have hfind1 : (st.setObjRc objId 1).findHeapObj objId = some o := by
    simpa [HeapState.setObjRc, HeapState.findHeapObj] using hfind
  have hset0 : (st.setObjRc objId 1).setObjRc objId 0 = st.setObjRc objId 0 := by
    simp [HeapState.setObjRc, List.filter_filter]
  have hlen : 0 < st.heapObjs.length := by
    cases h : st.heapObjs with
    | nil => simp [HeapState.findHeapObj, h] at hfind
    | cons _ _ => simp
  have hfuel : ∃ k, st.releaseFuelBound = k + 2 := by
    unfold HeapState.releaseFuelBound
    exact ⟨st.refCounts.length + (st.heapObjs.length - 1) + (st.heapObjs.map (·.objFields.length)).sum,
           by omega⟩
  obtain ⟨k, hk⟩ := hfuel
  rw [hk]
  simp [HeapState.decRefValsFuel, hrc1, hfind1, hof, hset0]

/-! ## 6. Operation soundness theorems (scalar fast paths + `lean_nat_big_*` slow paths) -/

/-- Core C overflow-guard soundness (`lean.h:1685`): if `n1 > 0` and the modular product
    `r = (n1 * n2) % sizeMod arch` satisfies `r / n1 = n2`, then `n1 * n2` did not overflow. -/
theorem lean_nat_mul_overflow_guard_sound {arch : TargetArch} {n1 n2 : Nat}
    (_hn1 : 0 < n1) (hdiv : ((n1 * n2) % sizeMod arch) / n1 = n2) :
    (n1 * n2) % sizeMod arch = n1 * n2 := by
  have hle1 : (n1 * n2) % sizeMod arch ≤ n1 * n2 := Nat.mod_le _ _
  have hle2 : n1 * n2 ≤ (n1 * n2) % sizeMod arch := by
    calc n1 * n2 = n1 * (((n1 * n2) % sizeMod arch) / n1) := by rw [hdiv]
      _ ≤ (n1 * n2) % sizeMod arch := Nat.mul_div_le _ _
  exact Nat.le_antisymm hle1 hle2

private theorem valRepresentsNat_u64_or_objPtr {arch : TargetArch} {st : HeapState} {v : Val} {n : Nat}
    (hrep : ValRepresentsNat arch st v n) :
    (∃ w, v = .u64 w) ∨ (∃ id, v = .objPtr id) := by
  unfold ValRepresentsNat at hrep
  split at hrep
  · exact .inl ⟨_, hrep⟩
  · obtain ⟨id, _, _, rfl, _⟩ := hrep
    exact .inr ⟨id, rfl⟩

theorem rtNatSucc_sound {arch : TargetArch} {st : HeapState} {va : Val} {a : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a) :
    ∃ v' st',
      rtNatSucc arch [va] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a + 1) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have hdec := decodeNat_of_represents ha
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨w, rfl⟩ | ⟨id, rfl⟩
  · simp only [decodeNat] at hdec
    split at hdec
    · next hvalid =>
      cases hdec
      refine ⟨(encodeNat arch st (untagSmallWord w + 1)).1,
              (encodeNat arch st (untagSmallWord w + 1)).2, ?_,
              encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
      simp [rtNatSucc, hvalid]
    · cases hdec
  · refine ⟨(encodeNat arch st (a + 1)).1, (encodeNat arch st (a + 1)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatSucc, hdec, Except.map]

theorem rtNatAdd_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatAdd arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a + b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have hda := decodeNat_of_represents ha
  have hdb := decodeNat_of_represents hvb
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        refine ⟨(encodeNat arch st (untagSmallWord wa + untagSmallWord wb)).1,
                (encodeNat arch st (untagSmallWord wa + untagSmallWord wb)).2, ?_,
                encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
        simp [rtNatAdd, hwa, hwb]
      · cases hdb
    · cases hda
  · refine ⟨(encodeNat arch st (a + b)).1, (encodeNat arch st (a + b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatAdd, hda, hdb]
  · refine ⟨(encodeNat arch st (a + b)).1, (encodeNat arch st (a + b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatAdd, hda, hdb]
  · refine ⟨(encodeNat arch st (a + b)).1, (encodeNat arch st (a + b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatAdd, hda, hdb]

theorem rtNatSub_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatSub arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a - b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have hda := decodeNat_of_represents ha
  have hdb := decodeNat_of_represents hvb
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        have hwa' := (isValidSmallWordBool_iff arch wa).mp hwa
        have hle : untagSmallWord wa - untagSmallWord wb ≤ maxSmallNat arch :=
          Nat.le_trans (Nat.sub_le _ _) hwa'.2.1
        by_cases hlt : untagSmallWord wa < untagSmallWord wb
        · have hsub0 : untagSmallWord wa - untagSmallWord wb = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
          refine ⟨.u64 (tagSmallWord 0), st, ?_, ?_, heapExtends_refl st, hb⟩
          · simp [rtNatSub, hwa, hwb, hlt]
          · rw [hsub0]; unfold ValRepresentsNat; simp
        · refine ⟨.u64 (tagSmallWord (untagSmallWord wa - untagSmallWord wb)), st, ?_, ?_,
                  heapExtends_refl st, hb⟩
          · simp [rtNatSub, hwa, hwb, hlt]
          · unfold ValRepresentsNat; simp [hle]
      · cases hdb
    · cases hda
  · refine ⟨(encodeNat arch st (a - b)).1, (encodeNat arch st (a - b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatSub, hda, hdb]
  · refine ⟨(encodeNat arch st (a - b)).1, (encodeNat arch st (a - b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatSub, hda, hdb]
  · refine ⟨(encodeNat arch st (a - b)).1, (encodeNat arch st (a - b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatSub, hda, hdb]

theorem rtNatMul_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatMul arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a * b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have hda := decodeNat_of_represents ha
  have hdb := decodeNat_of_represents hvb
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        have hwa' := (isValidSmallWordBool_iff arch wa).mp hwa
        by_cases hzero : untagSmallWord wa = 0
        · refine ⟨.u64 wa, st, ?_, ?_, heapExtends_refl st, hb⟩
          · simp [rtNatMul, hwa, hwb, hzero]
          · rw [hzero, Nat.zero_mul]
            unfold ValRepresentsNat
            simp only [Nat.zero_le, ↓reduceIte]
            have hwa_eq := tagSmallWord_untagSmallWord hwa'
            rw [hzero] at hwa_eq
            exact congrArg Val.u64 hwa_eq.symm
        · have hpos : 0 < untagSmallWord wa := Nat.pos_of_ne_zero hzero
          let r := (untagSmallWord wa * untagSmallWord wb) % sizeMod arch
          by_cases hguard : r ≤ maxSmallNat arch ∧ r / untagSmallWord wa = untagSmallWord wb
          · have hno_ovf : r = untagSmallWord wa * untagSmallWord wb :=
              lean_nat_mul_overflow_guard_sound hpos hguard.2
            refine ⟨.u64 (tagSmallWord r), st, ?_, ?_, heapExtends_refl st, hb⟩
            · simp [rtNatMul, hwa, hwb, hzero, r, hguard.1, hguard.2]
            · unfold ValRepresentsNat
              rw [← hno_ovf]
              simp [hguard.1]
          · have hguardF : (decide (r ≤ maxSmallNat arch) && (r / untagSmallWord wa == untagSmallWord wb)) = false := by
              cases h1 : decide (r ≤ maxSmallNat arch) <;> cases h2 : (r / untagSmallWord wa == untagSmallWord wb)
              · rfl
              · rfl
              · rfl
              · exact absurd ⟨of_decide_eq_true h1, beq_iff_eq.mp h2⟩ hguard
            refine ⟨(encodeNat arch st (untagSmallWord wa * untagSmallWord wb)).1,
                    (encodeNat arch st (untagSmallWord wa * untagSmallWord wb)).2, ?_,
                    encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
            simp [rtNatMul, hwa, hwb, hzero, r, hguardF]
      · cases hdb
    · cases hda
  · refine ⟨(encodeNat arch st (a * b)).1, (encodeNat arch st (a * b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatMul, hda, hdb]
  · refine ⟨(encodeNat arch st (a * b)).1, (encodeNat arch st (a * b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatMul, hda, hdb]
  · refine ⟨(encodeNat arch st (a * b)).1, (encodeNat arch st (a * b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatMul, hda, hdb]

theorem rtNatDiv_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatDiv arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a / b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have hda := decodeNat_of_represents ha
  have hdb := decodeNat_of_represents hvb
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        have hwa' := (isValidSmallWordBool_iff arch wa).mp hwa
        have hle : untagSmallWord wa / untagSmallWord wb ≤ maxSmallNat arch :=
          Nat.le_trans (Nat.div_le_self _ _) hwa'.2.1
        by_cases hz : untagSmallWord wb = 0
        · refine ⟨.u64 (tagSmallWord 0), st, ?_, ?_, heapExtends_refl st, hb⟩
          · simp [rtNatDiv, hwa, hwb, hz]
          · rw [hz, Nat.div_zero]; unfold ValRepresentsNat; simp
        · refine ⟨.u64 (tagSmallWord (untagSmallWord wa / untagSmallWord wb)), st, ?_, ?_,
                  heapExtends_refl st, hb⟩
          · simp [rtNatDiv, hwa, hwb, hz]
          · unfold ValRepresentsNat; simp [hle]
      · cases hdb
    · cases hda
  · refine ⟨(encodeNat arch st (a / b)).1, (encodeNat arch st (a / b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatDiv, hda, hdb]
  · refine ⟨(encodeNat arch st (a / b)).1, (encodeNat arch st (a / b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatDiv, hda, hdb]
  · refine ⟨(encodeNat arch st (a / b)).1, (encodeNat arch st (a / b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatDiv, hda, hdb]

theorem rtNatMod_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatMod arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a % b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have hda := decodeNat_of_represents ha
  have hdb := decodeNat_of_represents hvb
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        have hwa' := (isValidSmallWordBool_iff arch wa).mp hwa
        have hle : untagSmallWord wa % untagSmallWord wb ≤ maxSmallNat arch :=
          Nat.le_trans (Nat.mod_le _ _) hwa'.2.1
        by_cases hz : untagSmallWord wb = 0
        · refine ⟨.u64 (tagSmallWord (untagSmallWord wa)), st, ?_, ?_, heapExtends_refl st, hb⟩
          · simp [rtNatMod, hwa, hwb, hz]
          · rw [hz, Nat.mod_zero]; unfold ValRepresentsNat; simp [hwa'.2.1]
        · refine ⟨.u64 (tagSmallWord (untagSmallWord wa % untagSmallWord wb)), st, ?_, ?_,
                  heapExtends_refl st, hb⟩
          · simp [rtNatMod, hwa, hwb, hz]
          · unfold ValRepresentsNat; simp [hle]
      · cases hdb
    · cases hda
  · refine ⟨(encodeNat arch st (a % b)).1, (encodeNat arch st (a % b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatMod, hda, hdb]
  · refine ⟨(encodeNat arch st (a % b)).1, (encodeNat arch st (a % b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatMod, hda, hdb]
  · refine ⟨(encodeNat arch st (a % b)).1, (encodeNat arch st (a % b)).2, ?_,
            encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
    simp [rtNatMod, hda, hdb]

theorem rtNatDecEq_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (ha : ValRepresentsNat arch st va a) (hvb : ValRepresentsNat arch st vb b) :
    rtNatDecEq arch [va, vb] st = .ok (.bool (a == b), st) := by
  have hda := decodeNat_of_represents ha
  have hdb := decodeNat_of_represents hvb
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        have hwa' := (isValidSmallWordBool_iff arch wa).mp hwa
        have hwb' := (isValidSmallWordBool_iff arch wb).mp hwb
        simp only [rtNatDecEq, hwa, hwb, Bool.and_self, ↓reduceIte]
        have hcmp := tagSmallWord_eq_iff hwa'.2.1 hwb'.2.1
        rw [tagSmallWord_untagSmallWord hwa', tagSmallWord_untagSmallWord hwb'] at hcmp
        rw [hcmp]
      · cases hdb
    · cases hda
  · simp [rtNatDecEq, hda, hdb]
  · simp [rtNatDecEq, hda, hdb]
  · simp [rtNatDecEq, hda, hdb]

theorem rtNatDecLt_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (ha : ValRepresentsNat arch st va a) (hvb : ValRepresentsNat arch st vb b) :
    rtNatDecLt arch [va, vb] st = .ok (.bool (decide (a < b)), st) := by
  have hda := decodeNat_of_represents ha
  have hdb := decodeNat_of_represents hvb
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        have hwa' := (isValidSmallWordBool_iff arch wa).mp hwa
        have hwb' := (isValidSmallWordBool_iff arch wb).mp hwb
        simp only [rtNatDecLt, hwa, hwb, Bool.and_self, ↓reduceIte]
        have hcmp : decide (tagSmallWord (untagSmallWord wa) < tagSmallWord (untagSmallWord wb)) =
            decide (untagSmallWord wa < untagSmallWord wb) :=
          decide_eq_decide.mpr (tagSmallWord_lt_iff hwa'.2.1 hwb'.2.1)
        rw [tagSmallWord_untagSmallWord hwa', tagSmallWord_untagSmallWord hwb'] at hcmp
        rw [hcmp]
      · cases hdb
    · cases hda
  · simp [rtNatDecLt, hda, hdb]
  · simp [rtNatDecLt, hda, hdb]
  · simp [rtNatDecLt, hda, hdb]

theorem rtNatDecLe_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (ha : ValRepresentsNat arch st va a) (hvb : ValRepresentsNat arch st vb b) :
    rtNatDecLe arch [va, vb] st = .ok (.bool (decide (a ≤ b)), st) := by
  have hda := decodeNat_of_represents ha
  have hdb := decodeNat_of_represents hvb
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        have hwa' := (isValidSmallWordBool_iff arch wa).mp hwa
        have hwb' := (isValidSmallWordBool_iff arch wb).mp hwb
        simp only [rtNatDecLe, hwa, hwb, Bool.and_self, ↓reduceIte]
        have hcmp : decide (tagSmallWord (untagSmallWord wa) ≤ tagSmallWord (untagSmallWord wb)) =
            decide (untagSmallWord wa ≤ untagSmallWord wb) :=
          decide_eq_decide.mpr (tagSmallWord_le_iff hwa'.2.1 hwb'.2.1)
        rw [tagSmallWord_untagSmallWord hwa', tagSmallWord_untagSmallWord hwb'] at hcmp
        rw [hcmp]
      · cases hdb
    · cases hda
  · simp [rtNatDecLe, hda, hdb]
  · simp [rtNatDecLe, hda, hdb]
  · simp [rtNatDecLe, hda, hdb]

/-! ### H3.2-N3 bitwise entries (`rtNatBin`) -/

/-- Generic soundness of an `rtNatBin` entry whose scalar fast path agrees with its slow path on
    small operands: the result represents `slow a b` and only extends the heap. -/
theorem rtNatBin_sound {arch : TargetArch} {name : String} {fast slow : Nat → Nat → Nat}
    (hfs : ∀ a b, a ≤ maxSmallNat arch → b ≤ maxSmallNat arch → fast a b = slow a b)
    {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatBin arch name fast slow [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (slow a b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  have hda := decodeNat_of_represents ha
  have hdb := decodeNat_of_represents hvb
  refine ⟨(encodeNat arch st (slow a b)).1, (encodeNat arch st (slow a b)).2, ?_,
          encodeNat_represents hb _, encodeNat_extends hb _, encodeNat_preserves_bounded hb _⟩
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        have hsa := ((isValidSmallWordBool_iff arch wa).mp hwa).2.1
        have hsb := ((isValidSmallWordBool_iff arch wb).mp hwb).2.1
        simp [rtNatBin, hwa, hwb, hfs _ _ hsa hsb]
      · cases hdb
    · cases hda
  · simp [rtNatBin, hda, hdb]
  · simp [rtNatBin, hda, hdb]
  · simp [rtNatBin, hda, hdb]

/-- Any successful `rtNatBin` call only extends the heap (both arguments are borrowed). -/
theorem rtNatBin_preserves {arch : TargetArch} {name : String} {fast slow : Nat → Nat → Nat}
    {args : List Val} {st st' : HeapState} {v' : Val}
    (hb : HeapIdsBounded st) (hrun : rtNatBin arch name fast slow args st = .ok (v', st')) :
    HeapExtends st st' ∧ HeapIdsBounded st' := by
  have hEnc : ∀ n, (encodeNat arch st n = (v', st')) → HeapExtends st st' ∧ HeapIdsBounded st' := by
    intro n heq
    have hst' : st' = (encodeNat arch st n).2 := (congrArg Prod.snd heq).symm
    rw [hst']
    exact ⟨encodeNat_extends hb n, encodeNat_preserves_bounded hb n⟩
  unfold rtNatBin at hrun
  split at hrun
  · split at hrun
    · split at hrun
      · exact hEnc _ (Except.ok.inj hrun)
      · cases hrun
    · split at hrun
      · exact hEnc _ (Except.ok.inj hrun)
      · cases hrun
      · cases hrun
  · cases hrun

/-- `lean.h:1817`: a small `Nat` shifted right by the word width or more is `0`, so the guarded fast
    path agrees with the mathematical shift. -/
theorem natShiftrFast_eq {arch : TargetArch} {a b : Nat} (ha : a ≤ maxSmallNat arch) :
    natShiftrFast arch a b = a >>> b := by
  unfold natShiftrFast
  split
  · rfl
  · next hge =>
    have hlt : a < 2 ^ wordBits arch := by
      have h1 := two_mul_maxSmallNat_add_one arch
      have h2 := sizeMod_eq_sizeMax_add_one arch
      unfold sizeMod at h2
      omega
    have hpow : 2 ^ wordBits arch ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]

theorem rtNatShiftr_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatShiftr arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a >>> b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' :=
  rtNatBin_sound (fun _ _ hx _ => natShiftrFast_eq hx) hb ha hvb

theorem rtNatShiftl_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatShiftl arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a <<< b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' :=
  rtNatBin_sound (fun _ _ _ _ => rfl) hb ha hvb

theorem rtNatLand_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatLand arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a &&& b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' :=
  rtNatBin_sound (fun _ _ _ _ => rfl) hb ha hvb

theorem rtNatLor_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatLor arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a ||| b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' :=
  rtNatBin_sound (fun _ _ _ _ => rfl) hb ha hvb

theorem rtNatLxor_sound {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hb : HeapIdsBounded st) (ha : ValRepresentsNat arch st va a)
    (hvb : ValRepresentsNat arch st vb b) :
    ∃ v' st',
      rtNatLxor arch [va, vb] st = .ok (v', st') ∧
      ValRepresentsNat arch st' v' (a ^^^ b) ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' :=
  rtNatBin_sound (fun _ _ _ _ => rfl) hb ha hvb

/-- Spec form of an `rtNatBin` entry on decoded arguments: `encodeNat (slow a b)`. -/
theorem rtNatBin_spec {arch : TargetArch} {name : String} {fast slow : Nat → Nat → Nat}
    (hfs : ∀ a b, a ≤ maxSmallNat arch → b ≤ maxSmallNat arch → fast a b = slow a b)
    {st : HeapState} {va vb : Val} {a b : Nat}
    (hda : decodeNat arch st va = .ok a) (hdb : decodeNat arch st vb = .ok b) :
    rtNatBin arch name fast slow [va, vb] st = .ok (encodeNat arch st (slow a b)) := by
  have ha := represents_of_decodeNat hda
  have hvb := represents_of_decodeNat hdb
  rcases valRepresentsNat_u64_or_objPtr ha with ⟨wa, rfl⟩ | ⟨ia, rfl⟩ <;>
  rcases valRepresentsNat_u64_or_objPtr hvb with ⟨wb, rfl⟩ | ⟨ib, rfl⟩
  · simp only [decodeNat] at hda hdb
    split at hda
    · next hwa =>
      cases hda
      split at hdb
      · next hwb =>
        cases hdb
        have hsa := ((isValidSmallWordBool_iff arch wa).mp hwa).2.1
        have hsb := ((isValidSmallWordBool_iff arch wb).mp hwb).2.1
        simp [rtNatBin, hwa, hwb, hfs _ _ hsa hsb]
      · cases hdb
    · cases hda
  · simp [rtNatBin, hda, hdb]
  · simp [rtNatBin, hda, hdb]
  · simp [rtNatBin, hda, hdb]

/-- `lean_nat_shiftr` spec: `rtNatShiftr [a, b] = encodeNat (decodeNat a >>> decodeNat b)`. -/
theorem rtNatShiftr_spec {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hda : decodeNat arch st va = .ok a) (hdb : decodeNat arch st vb = .ok b) :
    rtNatShiftr arch [va, vb] st = .ok (encodeNat arch st (a >>> b)) :=
  rtNatBin_spec (fun _ _ hx _ => natShiftrFast_eq hx) hda hdb

/-- `lean_nat_shiftl` spec: an exact shift, allocating an owned `LeanMPZ` when it overflows. -/
theorem rtNatShiftl_spec {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hda : decodeNat arch st va = .ok a) (hdb : decodeNat arch st vb = .ok b) :
    rtNatShiftl arch [va, vb] st = .ok (encodeNat arch st (a <<< b)) :=
  rtNatBin_spec (fun _ _ _ _ => rfl) hda hdb

theorem rtNatLand_spec {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hda : decodeNat arch st va = .ok a) (hdb : decodeNat arch st vb = .ok b) :
    rtNatLand arch [va, vb] st = .ok (encodeNat arch st (a &&& b)) :=
  rtNatBin_spec (fun _ _ _ _ => rfl) hda hdb

theorem rtNatLor_spec {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hda : decodeNat arch st va = .ok a) (hdb : decodeNat arch st vb = .ok b) :
    rtNatLor arch [va, vb] st = .ok (encodeNat arch st (a ||| b)) :=
  rtNatBin_spec (fun _ _ _ _ => rfl) hda hdb

theorem rtNatLxor_spec {arch : TargetArch} {st : HeapState} {va vb : Val} {a b : Nat}
    (hda : decodeNat arch st va = .ok a) (hdb : decodeNat arch st vb = .ok b) :
    rtNatLxor arch [va, vb] st = .ok (encodeNat arch st (a ^^^ b)) :=
  rtNatBin_spec (fun _ _ _ _ => rfl) hda hdb

/-- R3 `rt_respects_sig` for all H3.2-N1 `lean_nat_*` entries: every call preserves the reference
    count of every previously live heap object (all arguments are borrowed). -/
theorem rtNat_preserves_existing_rc {arch : TargetArch} {r : NatRtSym}
    {args : List Val} {st st' : HeapState} {v' : Val}
    (hb : HeapIdsBounded st) (hrun : (r.sem arch) args st = .ok (v', st')) :
    HeapExtends st st' ∧ HeapIdsBounded st' := by
  have hEnc : ∀ n, (encodeNat arch st n = (v', st')) → HeapExtends st st' ∧ HeapIdsBounded st' := by
    intro n heq
    have hst' : st' = (encodeNat arch st n).2 := (congrArg Prod.snd heq).symm
    rw [hst']
    exact ⟨encodeNat_extends hb n, encodeNat_preserves_bounded hb n⟩
  cases r with
  | succ =>
    cases args with
    | nil => cases hrun
    | cons v rest =>
      cases rest with
      | cons _ _ => cases hrun
      | nil =>
        cases v with
        | u64 w =>
          dsimp only [NatRtSym.sem, rtNatSucc] at hrun
          split at hrun
          · exact hEnc _ (Except.ok.inj hrun)
          · cases hrun
        | _ =>
          dsimp only [NatRtSym.sem, rtNatSucc, Except.map] at hrun
          cases hd : decodeNat arch st _ with
          | error e => rw [hd] at hrun; cases hrun
          | ok a => rw [hd] at hrun; exact hEnc _ (Except.ok.inj hrun)
  | add =>
    cases args with
    | nil => cases hrun
    | cons v1 rest =>
      cases rest with
      | nil => cases hrun
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hrun
        | nil =>
          cases v1 with
          | u64 w1 =>
            cases v2 with
            | u64 w2 =>
              dsimp only [NatRtSym.sem, rtNatAdd] at hrun
              split at hrun
              · exact hEnc _ (Except.ok.inj hrun)
              · cases hrun
            | _ =>
              dsimp only [NatRtSym.sem, rtNatAdd] at hrun
              split at hrun
              · exact hEnc _ (Except.ok.inj hrun)
              · cases hrun
              · cases hrun
          | _ =>
            dsimp only [NatRtSym.sem, rtNatAdd] at hrun
            split at hrun
            · exact hEnc _ (Except.ok.inj hrun)
            · cases hrun
            · cases hrun
  | sub =>
    cases args with
    | nil => cases hrun
    | cons v1 rest =>
      cases rest with
      | nil => cases hrun
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hrun
        | nil =>
          cases v1 with
          | u64 w1 =>
            cases v2 with
            | u64 w2 =>
              dsimp only [NatRtSym.sem, rtNatSub] at hrun
              split at hrun
              · split at hrun <;> (cases hrun; exact ⟨heapExtends_refl st, hb⟩)
              · cases hrun
            | _ =>
              dsimp only [NatRtSym.sem, rtNatSub] at hrun
              split at hrun
              · exact hEnc _ (Except.ok.inj hrun)
              · cases hrun
              · cases hrun
          | _ =>
            dsimp only [NatRtSym.sem, rtNatSub] at hrun
            split at hrun
            · exact hEnc _ (Except.ok.inj hrun)
            · cases hrun
            · cases hrun
  | mul =>
    cases args with
    | nil => cases hrun
    | cons v1 rest =>
      cases rest with
      | nil => cases hrun
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hrun
        | nil =>
          cases v1 with
          | u64 w1 =>
            cases v2 with
            | u64 w2 =>
              dsimp only [NatRtSym.sem, rtNatMul] at hrun
              split at hrun
              · split at hrun
                · cases hrun; exact ⟨heapExtends_refl st, hb⟩
                · split at hrun
                  · cases hrun; exact ⟨heapExtends_refl st, hb⟩
                  · exact hEnc _ (Except.ok.inj hrun)
              · cases hrun
            | _ =>
              dsimp only [NatRtSym.sem, rtNatMul] at hrun
              split at hrun
              · exact hEnc _ (Except.ok.inj hrun)
              · cases hrun
              · cases hrun
          | _ =>
            dsimp only [NatRtSym.sem, rtNatMul] at hrun
            split at hrun
            · exact hEnc _ (Except.ok.inj hrun)
            · cases hrun
            · cases hrun
  | div =>
    cases args with
    | nil => cases hrun
    | cons v1 rest =>
      cases rest with
      | nil => cases hrun
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hrun
        | nil =>
          cases v1 with
          | u64 w1 =>
            cases v2 with
            | u64 w2 =>
              dsimp only [NatRtSym.sem, rtNatDiv] at hrun
              split at hrun
              · split at hrun <;> (cases hrun; exact ⟨heapExtends_refl st, hb⟩)
              · cases hrun
            | _ =>
              dsimp only [NatRtSym.sem, rtNatDiv] at hrun
              split at hrun
              · exact hEnc _ (Except.ok.inj hrun)
              · cases hrun
              · cases hrun
          | _ =>
            dsimp only [NatRtSym.sem, rtNatDiv] at hrun
            split at hrun
            · exact hEnc _ (Except.ok.inj hrun)
            · cases hrun
            · cases hrun
  | mod =>
    cases args with
    | nil => cases hrun
    | cons v1 rest =>
      cases rest with
      | nil => cases hrun
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hrun
        | nil =>
          cases v1 with
          | u64 w1 =>
            cases v2 with
            | u64 w2 =>
              dsimp only [NatRtSym.sem, rtNatMod] at hrun
              split at hrun
              · split at hrun <;> (cases hrun; exact ⟨heapExtends_refl st, hb⟩)
              · cases hrun
            | _ =>
              dsimp only [NatRtSym.sem, rtNatMod] at hrun
              split at hrun
              · exact hEnc _ (Except.ok.inj hrun)
              · cases hrun
              · cases hrun
          | _ =>
            dsimp only [NatRtSym.sem, rtNatMod] at hrun
            split at hrun
            · exact hEnc _ (Except.ok.inj hrun)
            · cases hrun
            · cases hrun
  | decEq =>
    cases args with
    | nil => cases hrun
    | cons v1 rest =>
      cases rest with
      | nil => cases hrun
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hrun
        | nil =>
          cases v1 with
          | u64 w1 =>
            cases v2 with
            | u64 w2 =>
              dsimp only [NatRtSym.sem, rtNatDecEq] at hrun
              split at hrun
              · cases hrun; exact ⟨heapExtends_refl st, hb⟩
              · cases hrun
            | _ =>
              dsimp only [NatRtSym.sem, rtNatDecEq] at hrun
              split at hrun
              · cases hrun; exact ⟨heapExtends_refl st, hb⟩
              · cases hrun
              · cases hrun
          | _ =>
            dsimp only [NatRtSym.sem, rtNatDecEq] at hrun
            split at hrun
            · cases hrun; exact ⟨heapExtends_refl st, hb⟩
            · cases hrun
            · cases hrun
  | decLt =>
    cases args with
    | nil => cases hrun
    | cons v1 rest =>
      cases rest with
      | nil => cases hrun
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hrun
        | nil =>
          cases v1 with
          | u64 w1 =>
            cases v2 with
            | u64 w2 =>
              dsimp only [NatRtSym.sem, rtNatDecLt] at hrun
              split at hrun
              · cases hrun; exact ⟨heapExtends_refl st, hb⟩
              · cases hrun
            | _ =>
              dsimp only [NatRtSym.sem, rtNatDecLt] at hrun
              split at hrun
              · cases hrun; exact ⟨heapExtends_refl st, hb⟩
              · cases hrun
              · cases hrun
          | _ =>
            dsimp only [NatRtSym.sem, rtNatDecLt] at hrun
            split at hrun
            · cases hrun; exact ⟨heapExtends_refl st, hb⟩
            · cases hrun
            · cases hrun
  | decLe =>
    cases args with
    | nil => cases hrun
    | cons v1 rest =>
      cases rest with
      | nil => cases hrun
      | cons v2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hrun
        | nil =>
          cases v1 with
          | u64 w1 =>
            cases v2 with
            | u64 w2 =>
              dsimp only [NatRtSym.sem, rtNatDecLe] at hrun
              split at hrun
              · cases hrun; exact ⟨heapExtends_refl st, hb⟩
              · cases hrun
            | _ =>
              dsimp only [NatRtSym.sem, rtNatDecLe] at hrun
              split at hrun
              · cases hrun; exact ⟨heapExtends_refl st, hb⟩
              · cases hrun
              · cases hrun
          | _ =>
            dsimp only [NatRtSym.sem, rtNatDecLe] at hrun
            split at hrun
            · cases hrun; exact ⟨heapExtends_refl st, hb⟩
            · cases hrun
            · cases hrun
  | shiftr => exact rtNatBin_preserves hb hrun
  | shiftl => exact rtNatBin_preserves hb hrun
  | land => exact rtNatBin_preserves hb hrun
  | lor => exact rtNatBin_preserves hb hrun
  | lxor => exact rtNatBin_preserves hb hrun

/-! ## 7. Decimal codec & big-`Nat` literal entry soundness -/

private theorem parseDecDigit?_decDigitChar {d : Nat} (hd : d < 10) :
    parseDecDigit? (decDigitChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl

private theorem parseDecCharsAcc_append (acc : Nat) (cs1 cs2 : List Char) :
    parseDecCharsAcc acc (cs1 ++ cs2) =
      (parseDecCharsAcc acc cs1).bind fun v => parseDecCharsAcc v cs2 := by
  induction cs1 generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, parseDecCharsAcc]
    cases parseDecDigit? c with
    | none => rfl
    | some d => exact ih (acc * 10 + d)

private theorem parseDecCharsAcc_natToDecChars (n : Nat) :
    parseDecCharsAcc 0 (natToDecChars n) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToDecChars
    split
    · next hlt =>
      simp [parseDecCharsAcc, parseDecDigit?_decDigitChar hlt]
    · next hge =>
      have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      rw [parseDecCharsAcc_append, ih (n / 10) hlt]
      simp only [Option.bind_some, parseDecCharsAcc,
                 parseDecDigit?_decDigitChar (Nat.mod_lt n (by decide : 0 < 10))]
      congr 1
      omega

private theorem natToDecChars_nonempty (n : Nat) : natToDecChars n ≠ [] := by
  unfold natToDecChars
  split
  · simp
  · simp

/-- Exact invertibility of the decimal big-`Nat` literal codec (`lean_cstr_to_nat` model). -/
theorem decodeNatDec?_encodeNatDec (n : Nat) :
    decodeNatDec? (encodeNatDec n) = some n := by
  have hne := natToDecChars_nonempty n
  have hacc := parseDecCharsAcc_natToDecChars n
  unfold decodeNatDec? encodeNatDec
  rw [String.toList_ofList]
  cases hcs : natToDecChars n with
  | nil => exact absurd hcs hne
  | cons c cs =>
    rw [hcs] at hacc
    simp only [parseDecCharsAcc, Nat.zero_mul, Nat.zero_add] at hacc
    cases hd : parseDecDigit? c with
    | none => rw [hd] at hacc; cases hacc
    | some d =>
      rw [hd] at hacc
      simp only [hd]
      exact hacc

theorem encodeNatDec_injective {a b : Nat} (h : encodeNatDec a = encodeNatDec b) : a = b := by
  have := congrArg decodeNatDec? h
  rw [decodeNatDec?_encodeNatDec, decodeNatDec?_encodeNatDec] at this
  exact Option.some.inj this

private theorem stripPrefixChars_append (p rest : List Char) :
    stripPrefixChars p (p ++ rest) = some rest := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [stripPrefixChars, ih]

theorem decodeBigNatLitSym?_bigNatLitSym (n : Nat) :
    decodeBigNatLitSym? (bigNatLitSym n) = some n := by
  unfold decodeBigNatLitSym? bigNatLitSym
  rw [String.toList_append, stripPrefixChars_append]
  dsimp only
  rw [String.ofList_toList]
  exact decodeNatDec?_encodeNatDec n

private theorem natRtSym_not_bigNatLitSym (r : NatRtSym) (n : Nat) :
    r.sym ≠ bigNatLitSym n := by
  intro h
  have h1 := congrArg (fun s => stripPrefixChars bigNatLitPrefix.toList s.toList) h
  unfold bigNatLitSym at h1
  rw [String.toList_append, stripPrefixChars_append] at h1
  have hnone : stripPrefixChars bigNatLitPrefix.toList r.sym.toList = none := by
    cases r <;> decide
  rw [hnone] at h1
  cases h1

theorem natRuntimeTable_none_of_bigNatLitSym (arch : TargetArch) (n : Nat) :
    natRuntimeTable arch (bigNatLitSym n) = none := by
  cases h : natRuntimeTable arch (bigNatLitSym n) with
  | none => rfl
  | some e =>
    obtain ⟨r, -, hr⟩ := natRuntimeTable_closed h
    exact absurd hr (natRtSym_not_bigNatLitSym r n)

theorem natRuntimeTableFull_sym (arch : TargetArch) (r : NatRtSym) :
    natRuntimeTableFull arch r.sym = some (r.entry arch) := by
  simp [natRuntimeTableFull, natRuntimeTable_sym]

theorem natRuntimeTableFull_bigNatLitSym {arch : TargetArch} {n : Nat}
    (hbig : n > maxSmallNat arch) :
    ∃ e, natRuntimeTableFull arch (bigNatLitSym n) = some e ∧
      ∀ st, e.sem [] st = .ok (encodeNat arch st n) := by
  have hnone := natRuntimeTable_none_of_bigNatLitSym arch n
  refine ⟨{ sym := bigNatLitSym n
            shim := bigNatLitSym n
            sig := ⟨[], .owned⟩
            sem := fun args st =>
              match args with
              | [] => .ok (encodeNat arch st n)
              | _ => .error (.typeError s!"{bigNatLitSym n} expects 0 arguments") },
          ?_, fun _ => rfl⟩
  unfold natRuntimeTableFull
  rw [hnone]
  change (natLitEntry? arch (bigNatLitSym n) <|> leanRuntimeTable (bigNatLitSym n)) = _
  unfold natLitEntry?
  rw [decodeBigNatLitSym?_bigNatLitSym]
  simp only [hbig, ↓reduceIte]
  rfl

end LeanNative.Proofs.H3.Nat
