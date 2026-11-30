import LeanNative.Proofs.H3.HashMapLookup
import Std.Data.DHashMap.Internal.Defs

/-!
# H3.2-A2 slice 3: `insert` refines `Std` (`docs/H3_RUNTIME_OBJECTS.md` §3.3)

The lowered `insertCode` (bucket selection, borrowed `contains` walk, fail-closed size guard,
load-factor test, `lean_inc` + `cons` + `lean_array_fset`, `Raw.mk`) computes, for **every**
`Std.DHashMap.Internal.Raw₀ UInt64 (fun _ => β)` with an exclusive represented bucket array
(count `1`; the chain cells may be shared: the new cell only takes one more reference to the old
bucket, which the `fset`'s release of the slot cancels), an absent key and a size below both
`sizeCap` and the resize threshold, exactly
`Raw₀.insert m k b` (`insert_refines`): the size field is `lean_box` of the `Std` size and the
bucket array (updated in place) represents the `Std` buckets. RC framing: pre-existing counts are
unchanged, the two new cells have count `1`.

`mutantInsertNoBump_killed`: dropping the size increment is observably wrong on every such input.

The key-present `replace` branch is proved in `HashMapReplace.lean`; the resize branch
(`resizeCode`) in `HashMapResize.lean` (`insert_refines_grow`, from the shared prefix
`insertWith_pre` and `commitThen_run` here). Not refined: sizes at/over `sizeCap` (fail closed,
`unreachable`).

**Shared bucket array (rc > 1), absent key, no resize: NOT fail-closed and NOT covered here.**
`commitCode` has no exclusivity test; it calls the A1 `lean_array_fset`, whose `ensureExclusive`
copies the shared array (`ArraySoundness.rt_fset_shared`: a fresh array with the update, the old
array unchanged with its count decremented, every shared element's count raised for the copy).
`insert_refines` assumes `rc a = 1` and says nothing about that path; the `#guard`s in
`Tests/H3HashMapTests.lean` ("Shared bucket array, absent key") are **evaluator examples** of the
COW behaviour on one fixture (not a G2 / native result, not a theorem). A refinement theorem for
it is still open.
-/

namespace LeanNative.Proofs.H3.HashMapInsert

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime LeanNative.Runtime.HashMap
open LeanNative.Proofs.H3.HashMapSoundness LeanNative.Proofs.H3.HashMapLookup
open LeanNative.Proofs.H3.ArraySoundness
open Std.DHashMap.Internal

/-! ### Heap framing for `allocHeapCtor` and `incRefObj` (no boundedness needed for `id ≠ new`). -/

theorem find_filter_ne {refs : List (Bool × Nat × Nat)} {t id : Nat} (h : id ≠ t) :
    (refs.filter (fun (isObj, x, _) => !isObj || x != t)).find? (fun (isObj, x, _) => isObj && x == id) =
      refs.find? (fun (isObj, x, _) => isObj && x == id) := by
  induction refs with
  | nil => rfl
  | cons e rs ih =>
    obtain ⟨o, x, r⟩ := e
    by_cases hx : o = true ∧ x = t
    · obtain ⟨rfl, rfl⟩ := hx
      have : (x == id) = false := beq_false_of_ne (Ne.symm h)
      simp [List.filter, List.find?, this, ih]
    · have hp : (!o || x != t) = true := by
        cases o <;> simp_all
      simp only [List.filter, hp, List.find?]
      split <;> simp_all

theorem find_objs_filter_ne {objs : List HeapObj} {t id : Nat} (h : id ≠ t) :
    (objs.filter (fun o => o.id != t)).find? (fun o => o.id == id) = objs.find? (fun o => o.id == id) := by
  induction objs with
  | nil => rfl
  | cons o os ih =>
    have hp : (o.id != t) = !(o.id == t) := rfl
    by_cases hx : o.id = t
    · have : (o.id == id) = false := beq_false_of_ne (by omega)
      rw [List.filter_cons_of_neg (by simp [hx]), ih, List.find?_cons_of_neg (by simp [this])]
    · rw [List.filter_cons_of_pos (by simp [hx])]
      by_cases hi : o.id = id
      · rw [List.find?_cons_of_pos (by simp [hi]), List.find?_cons_of_pos (by simp [hi])]
      · rw [List.find?_cons_of_neg (by simp [hi]), List.find?_cons_of_neg (by simp [hi]), ih]

theorem alloc_rc_ne (st : HeapState) (t : Nat) (os ss : List Val) {id : Nat}
    (h : id ≠ st.nextId + 1) :
    (st.allocHeapCtor t os ss).2.getObjRefCount id = st.getObjRefCount id := by
  have hb : (st.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm h)
  simp only [HeapState.allocHeapCtor, HeapState.getObjRefCount, List.find?, Bool.true_and, hb]
  rw [find_filter_ne h]

theorem alloc_find_ne (st : HeapState) (t : Nat) (os ss : List Val) {id : Nat}
    (h : id ≠ st.nextId + 1) :
    (st.allocHeapCtor t os ss).2.findHeapObj id = st.findHeapObj id := by
  have hb : (st.nextId + 1 == id) = false := beq_false_of_ne (Ne.symm h)
  simp only [HeapState.allocHeapCtor, HeapState.findHeapObj, List.find?, hb]
  exact find_objs_filter_ne h

theorem alloc_live_ne (st : HeapState) (t : Nat) (os ss : List Val) {id : Nat}
    (h : id ≠ st.nextId + 1) :
    (st.allocHeapCtor t os ss).2.liveHeapObj id = st.liveHeapObj id := by
  simp only [HeapState.liveHeapObj, alloc_rc_ne st t os ss h, alloc_find_ne st t os ss h]

theorem alloc_live_self (st : HeapState) (t : Nat) (os ss : List Val) :
    (st.allocHeapCtor t os ss).2.liveHeapObj (st.nextId + 1) = .ok ⟨st.nextId + 1, t, os, ss⟩ := by
  simp [HeapState.allocHeapCtor, HeapState.liveHeapObj, HeapState.getObjRefCount, HeapState.findHeapObj]

theorem alloc_fst (st : HeapState) (t : Nat) (os ss : List Val) :
    (st.allocHeapCtor t os ss).1 = st.nextId + 1 := rfl

theorem alloc_nextId (st : HeapState) (t : Nat) (os ss : List Val) :
    (st.allocHeapCtor t os ss).2.nextId = st.nextId + 1 := rfl

theorem alloc_readArr_ne (st : HeapState) (t : Nat) (os ss : List Val) {id : Nat}
    (h : id ≠ st.nextId + 1) :
    (st.allocHeapCtor t os ss).2.readArr id = st.readArr id := by
  simp only [HeapState.readArr, alloc_rc_ne st t os ss h, alloc_find_ne st t os ss h]

/-- `lean_inc` of a live object: count `+1`, all objects still live with the same payload. -/
theorem incRef_live {st : HeapState} {p : Nat} (hp : st.getObjRefCount p ≠ 0) :
    ∃ st₁, st.incRefObj p 1 = .ok st₁ ∧ st₁.nextId = st.nextId ∧
      st₁.getObjRefCount p = st.getObjRefCount p + 1 ∧
      (∀ x, x ≠ p → st₁.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ id, st₁.findHeapObj id = st.findHeapObj id) ∧
      (∀ id o, st.liveHeapObj id = .ok o → st₁.liveHeapObj id = .ok o) := by
  obtain ⟨st₁, h, hn, hh, _, hself, hother⟩ :=
    LeanNative.Proofs.H3.Closure.incRefObj_ok_of_rc_ne_zero hp
  have hf : ∀ id, st₁.findHeapObj id = st.findHeapObj id := fun id => by
    simp [HeapState.findHeapObj, hh]
  refine ⟨st₁, h, hn, hself, hother, hf, fun id o ho => ?_⟩
  obtain ⟨hrc, hfo⟩ := liveHeapObj_inv ho
  refine liveHeapObj_of ?_ (by rw [hf]; exact hfo)
  by_cases hx : id = p
  · subst hx; omega
  · rw [hother id hx]; exact hrc

/-- `ListRep` only reads live tag-`1` cells, so it survives any heap step preserving them. -/
theorem ListRep_mono {β : Type} {ev : β → Val} {st st' : HeapState}
    (hpres : ∀ id o, o.tag = 1 → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) :
    ∀ (l : AssocList UInt64 (fun _ => β)) (v : Val), ListRep ev st l v → ListRep ev st' l v
  | .nil, _, h => h
  | .cons _ _ t, _, ⟨p, o, tv, hv, ho, htag, hf, ht⟩ =>
    ⟨p, o, tv, hv, hpres p o htag ho, htag, hf, ListRep_mono hpres t tv ht⟩

/-- A represented cell is never the bucket array (tags `1` vs `arrTag`). -/
theorem cell_ne_arr {st : HeapState} {a p : Nat} {o : HeapObj} {es : List Val} {c : UInt64}
    (hr : st.readArr a = .ok (es, c)) (ho : st.liveHeapObj p = .ok o) (ht : o.tag = 1) : p ≠ a := by
  rintro rfl
  obtain ⟨_, oa, hfa, hoa⟩ := readArr_inv hr
  have := (liveHeapObj_inv ho).2
  rw [hfa] at this; cases this
  have := (arr?_tag hoa).1
  rw [ht] at this; exact absurd this (by decide)

/-! ### Step lemmas for `evalCodeRt` -/

theorem evalCodeRt_ite_bool {rt : RuntimeTable} {fuel : Nat} {env : VarEnv} {st : HeapState}
    {funcs : FuncTable} {c : VarId} {t e : LNIRCode} {b : Bool} (h : env c = some (.bool b)) :
    evalCodeRt rt fuel env st (.ite c t e) funcs =
      if b then evalCodeRt rt fuel env st t funcs else evalCodeRt rt fuel env st e funcs := by
  cases b <;> simp [evalCodeRt, h]

theorem evalCodeRt_incRef {rt : RuntimeTable} {fuel : Nat} {env : VarEnv} {st st' : HeapState}
    {funcs : FuncTable} {x : VarId} {n : Nat} {k : LNIRCode} (h : st.evalIncRef env x n = .ok st') :
    evalCodeRt rt fuel env st (.incRef x n k) funcs = evalCodeRt rt fuel env st' k funcs := by
  rw [evalCodeRt, h]

theorem evalExprRt_allocCtor {rt : RuntimeTable} {env : VarEnv} {st : HeapState} {funcs : FuncTable}
    {tag : Nat} {xs : List VarId} {vs : List Val} (hv : evalVarList env xs = .ok vs)
    (hne : vs ≠ []) (hwf : vs.all Val.wfField = true) :
    evalExprRt rt env st (.allocCtor tag xs []) funcs =
      .ok (.objPtr (st.allocHeapCtor tag vs []).1, (st.allocHeapCtor tag vs []).2) := by
  have he : vs.isEmpty = false := by cases vs <;> simp_all
  simp [evalExprRt, evalExpr, hv, evalVarList, he, hwf]

/-- `fset` on a unique array, given the release of the overwritten slot. -/
theorem fset_excl_explicit {arch : TargetArch} {st st₂ : HeapState} {a : Nat} {es : List Val}
    {c : UInt64} (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1) {i v : Val}
    {n : Nat} (hi : idxOf arch i = some n) (hn : n < es.length)
    (hdec : decRefVal st (es.getD n .unit) = .ok st₂) :
    ArrSym.fset.sem arch [.objPtr a, i, v] st = .ok (.objPtr a, st₂.writeArr a (es.set n v) c) := by
  simp only [ArrSym.sem, withArr, h, hi, hn, ↓reduceIte, fsetCore, ensureExclusive_excl st h1, hdec]

/-! ### Scalar arithmetic of the size path -/

theorem bop_add (x y : UInt64) : evalBinOp .add (.u64 x) (.u64 y) = .ok (.u64 (x + y)) := rfl
theorem bop_shr (x y : UInt64) : evalBinOp .shr (.u64 x) (.u64 y) = .ok (.u64 (x >>> y)) := rfl
theorem bop_mul (x y : UInt64) : evalBinOp .mul (.u64 x) (.u64 y) = .ok (.u64 (x * y)) := rfl
theorem bop_div (x y : UInt64) : evalBinOp .div (.u64 x) (.u64 y) = .ok (.u64 (x / y)) := rfl
theorem bop_le (x y : UInt64) : evalBinOp .le (.u64 x) (.u64 y) = .ok (.bool (decide (x ≤ y))) := rfl

theorem unbox_tag {arch : TargetArch} {n : Nat} (hs : n ≤ maxSmallNat arch) :
    (tagSmallWord n >>> 1).toNat = n := by
  rw [UInt64.toNat_shiftRight, LeanNative.Proofs.H3.Nat.tagSmallWord_toNat hs]
  show (2 * n + 1) >>> 1 = n
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem sizeCap_le (arch : TargetArch) : sizeCap arch ≤ 2 ^ 61 := Nat.min_le_right _ _

theorem sizeCap_le_small (arch : TargetArch) : sizeCap arch ≤ maxSmallNat arch := Nat.min_le_left _ _

/-! ### The commit segment of `insert` -/

theorem live_congr {st st' : HeapState} {id : Nat} (hr : st'.getObjRefCount id = st.getObjRefCount id)
    (hf : st'.findHeapObj id = st.findHeapObj id) : st'.liveHeapObj id = st.liveHeapObj id := by
  simp only [HeapState.liveHeapObj, hr, hf]

theorem readArr_congr {st st' : HeapState} {id : Nat} (hr : st'.getObjRefCount id = st.getObjRefCount id)
    (hf : st'.findHeapObj id = st.findHeapObj id) : st'.readArr id = st.readArr id := by
  simp only [HeapState.readArr, hr, hf]

theorem ListRep_wf {β : Type} {ev : β → Val} {st : HeapState} :
    ∀ {l : AssocList UInt64 (fun _ => β)} {v : Val}, ListRep ev st l v → v.wfField = true
  | .nil, _, h => by simp only [ListRep] at h; subst h; simp [Val.wfField, Val.owns]
  | .cons .., _, ⟨_, _, _, h, _⟩ => by subst h; rfl

theorem ListRep_ptr {β : Type} {ev : β → Val} {st : HeapState} :
    ∀ {l : AssocList UInt64 (fun _ => β)} {p : Nat}, ListRep ev st l (.objPtr p) →
      ∃ o, st.liveHeapObj p = .ok o ∧ o.tag = 1
  | .nil, _, h => by simp only [ListRep] at h; cases h
  | .cons .., _, ⟨_, o, _, h, ho, ht, _⟩ => by cases h; exact ⟨o, ho, ht⟩

theorem box_eval {env : VarEnv} {w : UInt64} (hw : env 13 = some (.u64 w)) :
    evalScalarExpr env (.binOp .bitOr (.binOp .shl (.var 13) (.constU64 1)) (.constU64 1)) =
      .ok (.u64 (tagSmallWord w.toNat)) := by
  have hw' : w.toNat.toUInt64 = w := UInt64.ofNat_toNat
  simp only [evalScalarExpr, hw]
  rw [tagSmallWord, hw']; rfl

/-- The heap effect of `lean_inc(bkt)` followed by the `fset`'s `lean_dec` of the same slot:
net zero on every pre-existing count; `k` continues with `11` the cell, `12` the array, `16` the
boxed size. Stated for both bucket shapes and any continuation (commit and resize branches). -/
theorem commitThen_run {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat)
    (funcs : FuncTable) {E : VarEnv} {st : HeapState} (hb : HeapIdsBounded st)
    {l : AssocList UInt64 (fun _ => β)} {v vb : Val} {k w : UInt64} {a n : Nat} {es : List Val}
    {c : UInt64} (hv : E bkt = some v) (hl : ListRep ev st l v) (hk : E key = some (.u64 k))
    (hvb : E val = some vb) (hwf : vb.wfField = true) (ha : E bkts = some (.objPtr a))
    (hrd : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    (hi : E idxB = some (.u64 (tagSmallWord n))) (hn : n < es.length) (hns : n ≤ maxSmallNat arch)
    (hes : es[n] = v) (hw : E 13 = some (.u64 w)) (kc : LNIRCode) :
    ∃ st₃, evalCodeRt (withArrays arch rt) fuel E st (commitThen kc) funcs =
        evalCodeRt (withArrays arch rt) fuel (((E.bind 11 (.objPtr (st.nextId + 1))).bind 12 (.objPtr a)).bind
          16 (.u64 (tagSmallWord w.toNat))) st₃ kc funcs ∧ HeapIdsBounded st₃ ∧
      st₃.liveHeapObj (st.nextId + 1) = .ok ⟨st.nextId + 1, 1, [.u64 k, vb, v], []⟩ ∧
      st₃.readArr a = .ok (es.set n (.objPtr (st.nextId + 1)), c) ∧
      st₃.getObjRefCount (st.nextId + 1) = 1 ∧ st₃.nextId = st.nextId + 1 ∧
      (∀ x, x ≤ st.nextId → st₃.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ id o, id ≤ st.nextId → id ≠ a → st.liveHeapObj id = .ok o → st₃.liveHeapObj id = .ok o) := by
  have hc := (arr?_tag (readArr_inv hrd).2.choose_spec.2).2.2.2
  have haN : a ≤ st.nextId := rc_ne_zero_le_nextId hb (by omega)
  have hgetD : es.getD n .unit = v := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, hes]
  -- the incRef step, uniformly: `st₀` with the same objects and `nextId`, `rc p` bumped if any
  obtain ⟨st₀, hinc, hn₀, hb₀, hrc₀, hfind₀, hdec₀⟩ : ∃ st₀, st.evalIncRef E bkt 1 = .ok st₀ ∧
      st₀.nextId = st.nextId ∧ HeapIdsBounded st₀ ∧
      (∀ x, (∀ p, v = .objPtr p → x ≠ p) → st₀.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ id, st₀.findHeapObj id = st.findHeapObj id) ∧
      (∀ st₁ : HeapState, st₁.nextId = st₀.nextId + 1 → HeapIdsBounded st₁ →
        (∀ x, x ≤ st.nextId → st₁.getObjRefCount x = st₀.getObjRefCount x) →
        (∀ id, id ≤ st.nextId → st₁.findHeapObj id = st₀.findHeapObj id) →
        ∃ st₂, decRefVal st₁ v = .ok st₂ ∧ st₂.nextId = st₁.nextId ∧ HeapIdsBounded st₂ ∧
          (∀ x, x ≤ st.nextId → st₂.getObjRefCount x = st.getObjRefCount x) ∧
          (∀ x, st.nextId < x → st₂.getObjRefCount x = st₁.getObjRefCount x) ∧
          (∀ id, st₂.findHeapObj id = st₁.findHeapObj id)) := by
    cases l with
    | nil =>
      simp only [ListRep] at hl; subst hl
      refine ⟨st, by simp [HeapState.evalIncRef, hv], rfl, hb, fun _ _ => rfl, fun _ => rfl, ?_⟩
      intro st₁ _ hb₁ hrc₁ _
      refine ⟨st₁, by simp [decRefVal, Val.owns], rfl, hb₁, fun x hx => ?_, fun _ _ => rfl, fun _ => rfl⟩
      rw [hrc₁ x hx]
    | cons k' b' t =>
      obtain ⟨p, o, tv, rfl, ho, _, _, _⟩ := hl
      have hp := (liveHeapObj_inv ho).1
      have hpN : p ≤ st.nextId := rc_ne_zero_le_nextId hb hp
      obtain ⟨st₀, hi0, hn0, hself, hother, hf0, -⟩ := incRef_live hp
      refine ⟨st₀, by simp [HeapState.evalIncRef, hv, hi0], hn0,
        incRefVals_heapIdsBounded hb (es := [.objPtr p]) (by simp [incRefVals, incRefVal, hi0]),
        fun x hx => hother x (hx p rfl), hf0, ?_⟩
      intro st₁ hn₁ hb₁ hrc₁ _
      have hgt : 1 < st₁.getObjRefCount p := by rw [hrc₁ p hpN, hself]; omega
      have hsub : st₁.getObjRefCount p - 1 ≠ 0 := by omega
      refine ⟨st₁.setObjRc p (st₁.getObjRefCount p - 1), by simp [decRefVal, decRefObj_shared hgt],
        by simp [HeapState.setObjRc, hsub], setObjRc_nonzero_heapIdsBounded hb₁ (by omega) hsub,
        fun x hx => ?_, fun x hx => ?_, fun id => ?_⟩
      · by_cases hxp : x = p
        · subst hxp; rw [LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_self _ _ _ hsub,
            hrc₁ x hx, hself]; omega
        · rw [LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_ne _ _ hxp, hrc₁ x hx, hother x hxp]
      · rw [LeanNative.Proofs.H3.StringSoundness.rc_setObjRc_ne _ _ (by omega)]
      · exact LeanNative.Proofs.H3.StringSoundness.find_setObjRc _ _ _ _ hsub
  have hpa : ∀ p, v = .objPtr p → a ≠ p := by
    rintro p rfl; obtain ⟨o, ho, ht⟩ := ListRep_ptr hl; exact (cell_ne_arr hrd ho ht).symm
  have hra₀ : st₀.getObjRefCount a = st.getObjRefCount a := hrc₀ a hpa
  -- cons cell
  have hvals₁ : evalVarList E [key, val, bkt] = .ok [.u64 k, vb, v] := by
    simp [evalVarList, hk, hvb, hv]
  have hwf₁ : [Val.u64 k, vb, v].all Val.wfField = true := by
    simp only [List.all, hwf, ListRep_wf hl, Bool.and_true]; rfl
  let st₁ := (st₀.allocHeapCtor 1 [.u64 k, vb, v] []).2
  have hid₁ : (st₀.allocHeapCtor 1 [.u64 k, vb, v] []).1 = st.nextId + 1 := by rw [alloc_fst, hn₀]
  have hn₁ : st₁.nextId = st₀.nextId + 1 := alloc_nextId ..
  have hne₁ : ∀ x, x ≤ st.nextId → x ≠ st₀.nextId + 1 := fun x hx => by omega
  have hrc₁ : ∀ x, x ≤ st.nextId → st₁.getObjRefCount x = st₀.getObjRefCount x :=
    fun x hx => alloc_rc_ne _ _ _ _ (hne₁ x hx)
  have hf₁ : ∀ id, id ≤ st.nextId → st₁.findHeapObj id = st₀.findHeapObj id :=
    fun x hx => alloc_find_ne _ _ _ _ (hne₁ x hx)
  obtain ⟨st₂, hdec, hn₂, hb₂, hrc₂, hrc₂', hf₂⟩ :=
    hdec₀ st₁ hn₁ (LeanNative.Proofs.H3.Nat.allocHeapCtor_preserves_bounded hb₀ ..) hrc₁ hf₁
  let E₁ := E.bind 11 (.objPtr (st.nextId + 1))
  have hr₁ : st₁.readArr a = .ok (es, c) := by
    rw [readArr_congr (hrc₁ a haN) (hf₁ a haN), readArr_congr hra₀ (hfind₀ a)]; exact hrd
  have hr₂ : st₂.readArr a = .ok (es, c) := by
    rw [readArr_congr (st := st₁) (by rw [hrc₂ a haN, hrc₁ a haN, hra₀]) (hf₂ a)]; exact hr₁
  have h1₁ : st₁.getObjRefCount a = 1 := by rw [hrc₁ a haN, hra₀, h1]
  have hfs : evalExprRt (withArrays arch rt) E₁ st₁ (lowerArrCall .fset [bkts, idxB, 11]) funcs =
      .ok (.objPtr a, st₂.writeArr a (es.set n (.objPtr (st.nextId + 1))) c) := by
    rw [evalExprRt_lowerArrCall arch rt .fset E₁ st₁ _ [.objPtr a, .u64 (tagSmallWord n), .objPtr (st.nextId + 1)]
      (by have ha0 : E 0 = some (.objPtr a) := ha
          have hi4 : E 4 = some (.u64 (tagSmallWord n)) := hi
          simp [evalVarList, E₁, ha0, hi4, bkts, idxB])]
    exact fset_excl_explicit hr₁ h1₁ (idxOf_box arch hns) hn (by rw [hgetD]; exact hdec)
  have hbox : evalScalarExpr (E₁.bind 12 (.objPtr a))
      (.binOp .bitOr (.binOp .shl (.var 13) (.constU64 1)) (.constU64 1)) =
      .ok (.u64 (tagSmallWord w.toNat)) := box_eval (by simp [E₁, hw])
  refine ⟨st₂.writeArr a (es.set n (.objPtr (st.nextId + 1))) c, ?_, writeArr_heapIdsBounded hb₂ a _ c,
    ?_, writeArr_read hr₂ (by simpa using hc), ?_, by show st₂.nextId = _; rw [hn₂, hn₁, hn₀], ?_, ?_⟩
  · rw [commitThen, evalCodeRt_incRef hinc,
      evalCodeRt_letBind_ok (evalExprRt_allocCtor hvals₁ (by simp) hwf₁), hid₁,
      evalCodeRt_letBind_ok hfs, evalCodeRt_letBind_ok (evalExprRt_scalar_ok hbox)]
  · -- the cons cell survives the fset (`≠ a`, rc untouched by the dec)
    have hl₁ : st₁.liveHeapObj (st.nextId + 1) = .ok ⟨st.nextId + 1, 1, [.u64 k, vb, v], []⟩ := by
      have := alloc_live_self st₀ 1 [.u64 k, vb, v] []; rw [hn₀] at this; exact this
    rw [writeArr_liveHeapObj_ne _ _ _ (by omega), live_congr (hrc₂' _ (by omega)) (hf₂ _)]; exact hl₁
  · rw [writeArr_rc, hrc₂' _ (by omega)]
    have := LeanNative.Proofs.H3.StringSoundness.rc_alloc_self st₀ 1 [.u64 k, vb, v] []
    rw [alloc_fst, hn₀] at this; exact this
  · intro x hx; rw [writeArr_rc, hrc₂ x hx]
  · intro id o hid hida ho
    rw [writeArr_liveHeapObj_ne _ _ _ hida,
      live_congr (st := st) (by rw [hrc₂ id hid]) (by rw [hf₂, hf₁ id hid, hfind₀])]
    exact ho

/-- The commit branch (`commitCode = commitThen (rawMk 12)`): the map cell is allocated last. -/
theorem commit_run {β : Type} (ev : β → Val) (arch : TargetArch) (rt : RuntimeTable) (fuel : Nat)
    (funcs : FuncTable) {E : VarEnv} {st : HeapState} (hb : HeapIdsBounded st)
    {l : AssocList UInt64 (fun _ => β)} {v vb : Val} {k w : UInt64} {a n : Nat} {es : List Val}
    {c : UInt64} (hv : E bkt = some v) (hl : ListRep ev st l v) (hk : E key = some (.u64 k))
    (hvb : E val = some vb) (hwf : vb.wfField = true) (ha : E bkts = some (.objPtr a))
    (hrd : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1)
    (hi : E idxB = some (.u64 (tagSmallWord n))) (hn : n < es.length) (hns : n ≤ maxSmallNat arch)
    (hes : es[n] = v) (hw : E 13 = some (.u64 w)) :
    ∃ st', evalCodeRt (withArrays arch rt) fuel E st commitCode funcs =
        .ok (.objPtr (st.nextId + 2), st') ∧
      st'.liveHeapObj (st.nextId + 1) = .ok ⟨st.nextId + 1, 1, [.u64 k, vb, v], []⟩ ∧
      st'.liveHeapObj (st.nextId + 2) =
        .ok ⟨st.nextId + 2, 0, [.u64 (tagSmallWord w.toNat), .objPtr a], []⟩ ∧
      st'.readArr a = .ok (es.set n (.objPtr (st.nextId + 1)), c) ∧
      st'.getObjRefCount (st.nextId + 1) = 1 ∧ st'.getObjRefCount (st.nextId + 2) = 1 ∧
      st'.nextId = st.nextId + 2 ∧
      (∀ x, x ≤ st.nextId → st'.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ id o, id ≤ st.nextId → id ≠ a → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) := by
  obtain ⟨st₃, hrun, -, hcell, hrd₃, hrc₃, hn₃, hrcx, hlive⟩ :=
    commitThen_run ev arch rt fuel funcs hb hv hl hk hvb hwf ha hrd h1 hi hn hns hes hw (rawMk 12)
  have hvals₂ : evalVarList (((E.bind 11 (.objPtr (st.nextId + 1))).bind 12 (.objPtr a)).bind
      16 (.u64 (tagSmallWord w.toNat))) [16, 12] = .ok [.u64 (tagSmallWord w.toNat), .objPtr a] := by
    simp [evalVarList]
  have hne : ∀ x, x ≤ st.nextId + 1 → x ≠ st₃.nextId + 1 := fun x hx => by omega
  refine ⟨(st₃.allocHeapCtor 0 [.u64 (tagSmallWord w.toNat), .objPtr a] []).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun x hx => ?_, fun id o hid hida ho => ?_⟩
  · rw [commitCode, hrun, rawMk,
      evalCodeRt_letBind_ok (evalExprRt_allocCtor hvals₂ (by simp) (by simp [Val.wfField])), alloc_fst, hn₃]
    simp [evalCodeRt]
  · rw [alloc_live_ne _ _ _ _ (hne _ (Nat.le_refl _))]; exact hcell
  · have := alloc_live_self st₃ 0 [.u64 (tagSmallWord w.toNat), .objPtr a] []; rw [hn₃] at this; exact this
  · rw [alloc_readArr_ne _ _ _ _ (hne a (by have := rc_ne_zero_le_nextId hb (id := a) (by omega); omega))]
    exact hrd₃
  · rw [alloc_rc_ne _ _ _ _ (hne _ (Nat.le_refl _))]; exact hrc₃
  · have := LeanNative.Proofs.H3.StringSoundness.rc_alloc_self st₃ 0 [.u64 (tagSmallWord w.toNat), .objPtr a] []
    rw [alloc_fst, hn₃] at this; exact this
  · rw [alloc_nextId, hn₃]
  · rw [alloc_rc_ne _ _ _ _ (hne x (by omega)), hrcx x hx]
  · rw [alloc_live_ne _ _ _ _ (hne id (by omega))]; exact hlive id o hid hida ho

/-! ### Full insert path (key absent, no resize), generic in the size increment -/

/-- Instantiate a bucket-selection frame at a concrete variable outside the scratch set. -/
theorem scratch_frame {env env' : VarEnv} (h : ∀ x, x ≠ sz → x ≠ idx → x ≠ idxB → x ≠ bkt → x ≠ hsh →
    env' x = env x) (x : VarId) (hx : x ∉ [sz, idx, idxB, bkt, hsh] := by decide) : env' x = env x := by
  simp only [List.mem_cons, List.not_mem_nil, not_or] at hx; exact h x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1

/-- Layer I: the shared prefix of `insertWith` / `eraseWith` (hash, bucket `i = mkIdx k` borrowed in
`bkt`, `hm_ac_contains` on it), for any continuation `kc`; the heap is untouched. -/
theorem selectThen_run {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (bs : Array (AssocList UInt64 (fun _ => β))) (hpos : 0 < bs.size)
    {st : HeapState} {a : Nat} {es : List Val} (hm : BucketsRep ev st arch bs a D es)
    (env : VarEnv) (k : UInt64) (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (kc : LNIRCode) (i : Nat) (hi_def : (mkIdx bs.size hpos k).1.toNat = i) (hi : i < bs.size)
    (hi' : i < es.length) :
    ∃ env' : VarEnv, (∀ x, x ≠ sz → x ≠ idx → x ≠ idxB → x ≠ bkt → x ≠ hsh → env' x = env x) ∧
      env' bkt = some (es[i]'hi') ∧ env' idxB = some (.u64 (tagSmallWord i)) ∧
      env' sz = some (.u64 (tagSmallWord bs.size)) ∧
      evalCodeRt (withArrays arch rt) fuel env st (.letBind hsh .i64 (.scalar (.var key)) <| bucketThen idxExpr <|
          .letBind 10 .i1 (.call acContainsName [bkt, key] .i1) kc) (T fuel (D + 1)) =
        evalCodeRt (withArrays arch rt) fuel (env'.bind 10 (.bool ((bs[i]'hi).contains k))) st kc (T fuel (D + 1)) := by
  subst hi_def
  obtain ⟨⟨c, hrd⟩, hlen, hel, hdep, hs, hU⟩ := hm
  have hpos' : 0 < es.length := hlen ▸ hpos
  rw [evalCodeRt_letBind_ok (evalExprRt_scalar_ok (by simp [evalScalarExpr, hk] : evalScalarExpr env
    (.var key) = .ok (.u64 k)))]
  obtain ⟨env', hfr, hbk', hrun, hsz', hidx'⟩ := bucketThen_refines arch rt fuel (T fuel (D + 1))
    (env := env.bind hsh (.u64 k)) (h := k) _ hpos' (hlen ▸ hs) (hlen ▸ hU) hrd
    (by rw [VarEnv.bind_ne _ _ _ _ rfl]; exact hbk) (VarEnv.bind_self _ _ _)
  rw [hrun]
  have hfr' : ∀ x, x ≠ sz → x ≠ idx → x ≠ idxB → x ≠ bkt → x ≠ hsh → env' x = env x :=
    fun x h1 h2 h3 h4 h5 => by rw [hfr x h1 h2 h3 h4, VarEnv.bind_ne _ _ _ _ (beq_false_of_ne h5)]
  have hidx : (mkIdx es.length hpos' k).1.toNat = (mkIdx bs.size hpos k).1.toNat := by simp only [mkIdx_toNat
    hpos' (hlen ▸ hU), mkIdx_toNat hpos hU, hlen]
  have hb : env' bkt = some (es[(mkIdx bs.size hpos k).1.toNat]'hi') := by rw [hbk']; simp only [hidx]
  have hcont : evalExprRt (withArrays arch rt) env' st (.call acContainsName [bkt, key] .i1)
      (T fuel (D + 1)) = .ok (.bool ((bs[(mkIdx bs.size hpos k).1.toNat]'hi).contains k), st) := by
    rw [evalExprRt_localCall, evalExpr_selfCall hb (scratch_frame hfr' key |>.trans hk) (by decide) (T_contains fuel D),
      acContains_run ev st fuel k _ _ D (hel _ hi hi') (hdep _ hi)]
  exact ⟨env', hfr', hb, hidx'.trans (by simp only [hidx]), hsz'.trans (by rw [hlen]), by rw [evalCodeRt_letBind_ok hcont]⟩

/-- The shared prefix of `insertWith` on an absent key below `cap`: bucket selection, `contains`,
the size and load-factor scalars; the run continues with the commit or the resize branch. -/
theorem insertWith_pre {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (bs : Array (AssocList UInt64 (fun _ => β))) (hpos : 0 < bs.size)
    {st : HeapState} {a : Nat} {es : List Val} (hm : BucketsRep ev st arch bs a D es)
    (env : VarEnv) (k : UInt64) (b : β) (size : Nat)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord size)))
    (hsmall : size ≤ maxSmallNat arch) (cap bump : UInt64) (hbump : bump.toNat ≤ 1)
    (hcap : cap.toNat ≤ 2 ^ 61) (i : Nat) (hi_def : (mkIdx bs.size hpos k).1.toNat = i) (hi : i < bs.size)
    (hn : (bs[i]'hi).contains k = false) (hle : size + bump.toNat ≤ cap.toNat) :
    ∃ (E : VarEnv) (w : UInt64), w.toNat = size + bump.toNat ∧ E 13 = some (.u64 w) ∧
      E bkt = some (es[i]'(by rw [hm.len]; exact hi)) ∧ E idxB = some (.u64 (tagSmallWord i)) ∧
      E key = some (.u64 k) ∧ E val = some (ev b) ∧ E bkts = some (.objPtr a) ∧
      evalCodeRt (withArrays arch rt) fuel env st (insertWith cap bump) (T fuel (D + 1)) =
        evalCodeRt (withArrays arch rt) fuel E st
          (if (size + bump.toNat) * 4 / 3 ≤ bs.size then commitCode else resizeCode) (T fuel (D + 1)) := by
  obtain ⟨env', hfr, hbkt, hidxB, hsz', hsel⟩ := selectThen_run arch rt fuel D ev bs hpos hm env k hbk hk _ i hi_def hi
    (by rw [hm.len]; exact hi)
  have hszv' : env' szv = some (.u64 (tagSmallWord size)) := (scratch_frame hfr szv).trans hsz
  -- size arithmetic
  let E₁ := env'.bind 10 (.bool false)
  have hU1 : (tagSmallWord size >>> 1).toNat = size := unbox_tag hsmall
  let w : UInt64 := tagSmallWord size >>> 1 + bump
  have hw : w.toNat = size + bump.toNat := by
    show (tagSmallWord size >>> 1 + bump).toNat = _
    rw [UInt64.toNat_add, hU1]; omega
  have h13 : evalScalarExpr E₁ (.binOp .add (.binOp .shr (.var szv) (.constU64 1)) (.constU64 bump)) =
      .ok (.u64 w) := by
    have : E₁ szv = some (.u64 (tagSmallWord size)) :=
      (VarEnv.bind_ne env' 10 szv _ (by decide)).trans hszv'
    simp only [evalScalarExpr, this, bop_shr, bop_add]; rfl
  let E₂ := E₁.bind 13 (.u64 w)
  have h15 : evalScalarExpr E₂ (.binOp .le (.var 13) (.constU64 cap)) = .ok (.bool true) := by
    simp only [evalScalarExpr, E₂, VarEnv.bind_self, bop_le, UInt64.le_iff_toNat_le, hw, hle,
      decide_true]
  let E₃ := E₂.bind 15 (.bool true)
  let q : UInt64 := w * 4 / 3
  have hq : q.toNat = (size + bump.toNat) * 4 / 3 := by
    show (w * 4 / 3).toNat = _
    rw [UInt64.toNat_div, UInt64.toNat_mul, hw]
    have : (size + bump.toNat) * 4 < 2 ^ 64 := by omega
    simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt this]
  have h18 : evalScalarExpr E₃ (.binOp .div (.binOp .mul (.var 13) (.constU64 4)) (.constU64 3)) =
      .ok (.u64 q) := by
    have : E₃ 13 = some (.u64 w) :=
      (VarEnv.bind_ne E₂ 15 13 _ (by decide)).trans (VarEnv.bind_self _ _ _)
    simp only [evalScalarExpr, this, bop_mul, bop_div]; rfl
  let E₄ := E₃.bind 18 (.u64 q)
  have h19 : evalScalarExpr E₄ (.binOp .le (.var 18) (.binOp .shr (.var sz) (.constU64 1))) =
      .ok (.bool (decide ((size + bump.toNat) * 4 / 3 ≤ bs.size))) := by
    have hs2 : E₄ sz = some (.u64 (tagSmallWord bs.size)) := by
      simpa [E₄, E₃, E₂, E₁, VarEnv.bind, sz] using hsz'
    have h18' : E₄ 18 = some (.u64 q) := VarEnv.bind_self _ _ _
    simp only [evalScalarExpr, hs2, h18', bop_shr, bop_le, UInt64.le_iff_toNat_le, hq, unbox_tag hm.small]
  let E₅ := E₄.bind 19 (.bool (decide ((size + bump.toNat) * 4 / 3 ≤ bs.size)))
  have nb : ∀ x, x ≠ 10 → x ≠ 13 → x ≠ 15 → x ≠ 18 → x ≠ 19 → E₅ x = env' x := by
    intro x h1 h2 h3 h4 h5
    simp [E₅, E₄, E₃, E₂, E₁, VarEnv.bind, h1, h2, h3, h4, h5]
  have h13' : E₅ 13 = some (.u64 w) := by simp [E₅, E₄, E₃, E₂, E₁, VarEnv.bind]
  refine ⟨E₅, w, hw, h13', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nb bkt (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hbkt
  · rw [nb idxB (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hidxB
  · rw [nb key (by decide) (by decide) (by decide) (by decide) (by decide)]; exact (scratch_frame hfr key).trans hk
  · rw [nb val (by decide) (by decide) (by decide) (by decide) (by decide)]; exact (scratch_frame hfr val).trans hv
  · rw [nb bkts (by decide) (by decide) (by decide) (by decide) (by decide)]; exact (scratch_frame hfr bkts).trans hbk
  rw [insertWith, hsel, hn, evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [evalCodeRt_letBind_ok (evalExprRt_scalar_ok h13), evalCodeRt_letBind_ok (evalExprRt_scalar_ok h15),
    evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  simp only [↓reduceIte]
  rw [evalCodeRt_letBind_ok (evalExprRt_scalar_ok h18), evalCodeRt_letBind_ok (evalExprRt_scalar_ok h19),
    evalCodeRt_ite_bool (VarEnv.bind_self _ _ _)]
  by_cases hP : (size + bump.toNat) * 4 / 3 ≤ bs.size <;> simp [hP, E₅]

theorem insertWith_run {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (bs : Array (AssocList UInt64 (fun _ => β))) (hpos : 0 < bs.size)
    {st : HeapState} (hhb : HeapIdsBounded st) {a : Nat} {es : List Val}
    (hm : BucketsRep ev st arch bs a D es) (h1 : st.getObjRefCount a = 1)
    (env : VarEnv) (k : UInt64) (b : β) (hwf : (ev b).wfField = true) (size : Nat)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord size)))
    (hsmall : size ≤ maxSmallNat arch)
    (cap bump : UInt64) (_hbump : bump.toNat ≤ 1) (hcap : cap.toNat ≤ 2 ^ 61)
    (i : Nat) (hi_def : (mkIdx bs.size hpos k).1.toNat = i) (hi : i < bs.size)
    (hn : (bs[i]'hi).contains k = false)
    (hle : size + bump.toNat ≤ cap.toNat) (hc : (size + bump.toNat) * 4 / 3 ≤ bs.size) :
    ∃ st', evalCodeRt (withArrays arch rt) fuel env st (insertWith cap bump) (T fuel (D + 1)) =
        .ok (.objPtr (st.nextId + 2), st') ∧
      st'.liveHeapObj (st.nextId + 2) =
        .ok ⟨st.nextId + 2, 0, [.u64 (tagSmallWord (size + bump.toNat)), .objPtr a], []⟩ ∧
      BucketsRep ev st' arch
        (bs.set i (AssocList.cons k b (bs[i]'hi)) hi) a (D + 1)
        (es.set i (.objPtr (st.nextId + 1))) ∧
      st'.getObjRefCount a = 1 ∧ st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.getObjRefCount (st.nextId + 2) = 1 ∧ st'.nextId = st.nextId + 2 ∧
      (∀ x, x ≤ st.nextId → st'.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ id o, id ≠ a → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) := by
  obtain ⟨E, w, hw, h13, hbkt, hidxB, hk', hv', hbk', hpre⟩ := insertWith_pre arch rt fuel D ev bs hpos hm env k b
    size hbk hk hv hsz hsmall cap bump _hbump hcap i hi_def hi hn hle
  obtain ⟨⟨c, hrd⟩, hlen, hel, hdep, hs, hU⟩ := hm
  have hi' : i < es.length := by rw [hlen]; exact hi
  have hrep : ListRep ev st (bs[i]'hi) (es[i]'hi') := hel _ hi hi'
  obtain ⟨st', hrun', hcell, hraw, hrd', hrc1, hrc2, hnx, hrcx, hlive⟩ :=
    commit_run ev arch rt fuel (T fuel (D + 1)) (E := E) hhb (l := bs[i]'hi) hbkt hrep hk' hv' hwf hbk'
      hrd h1 hidxB hi' (by omega) rfl h13
  have haN : a ≤ st.nextId := rc_ne_zero_le_nextId hhb (by omega)
  have hpres : ∀ id o, id ≠ a → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o :=
    fun id o hne ho => hlive id o (LeanNative.Proofs.H3.Closure.liveHeapObj_id_le_nextId hhb ho) hne ho
  have hmono : ∀ id o, o.tag = 1 → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o :=
    fun id o ht ho => hpres id o (cell_ne_arr hrd ho ht) ho
  have hrun : _ := hpre
  simp only [hc, ↓reduceIte] at hrun
  refine ⟨st', hrun.trans hrun', by rw [← hw]; exact hraw,
    ⟨⟨c, hrd'⟩, by simp [hlen], ?_, ?_, ?_, ?_⟩, by rw [hrcx a haN, h1], hrc1, hrc2, hnx, hrcx, hpres⟩
  · intro j hj₁ hj₂
    by_cases hj : j = i
    · subst hj
      simp only [Array.getElem_set_self, List.getElem_set_self]
      exact ⟨st.nextId + 1, _, _, rfl, hcell, rfl, rfl, ListRep_mono hmono _ _ hrep⟩
    · rw [Array.getElem_set_ne hi (by simpa using hj₁) (Ne.symm hj)]; simp only [List.getElem_set_ne (Ne.symm hj)]
      exact ListRep_mono hmono _ _ (hel j (by simpa using hj₁) (by simpa using hj₂))
  · intro j hj
    by_cases hji : j = i
    · subst hji
      simp only [Array.getElem_set_self, AssocList.length_eq, AssocList.toList_cons, List.length_cons]
      have := hdep j hi; rw [AssocList.length_eq] at this; omega
    · rw [Array.getElem_set_ne hi (by simpa using hj) (Ne.symm hji)]
      have := hdep j (by simpa using hj); omega
  · simpa using hs
  · simpa using hU

/-! ### `Std` side: `Raw₀.insert` on an absent key below the load threshold -/

theorem std_insert_absent {β : Type} (size : Nat) (bs : Array (AssocList UInt64 (fun _ => β))) (hpos : 0 < bs.size)
    (k : UInt64) (b : β)
    (hn : (bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2).contains k = false)
    (hc : (size + 1) * 4 / 3 ≤ bs.size) :
    (Raw₀.insert ⟨⟨size, bs⟩, hpos⟩ k b).1 =
      ⟨size + 1, bs.set (mkIdx bs.size hpos (hash k)).1.toNat
        (AssocList.cons k b (bs[(mkIdx bs.size hpos (hash k)).1.toNat]'(mkIdx bs.size hpos (hash k)).2))
        (mkIdx bs.size hpos (hash k)).2⟩ := by
  simp only [Raw₀.insert, Array.uset, Array.ugetElem_eq_getElem]
  simp only [hn, Bool.false_eq_true, ite_false]
  unfold Raw₀.expandIfNecessary
  simp only [Array.size_set]
  split
  · rfl
  · next h => exact absurd hc h
theorem sizeCap_toNat (arch : TargetArch) : (sizeCap arch).toUInt64.toNat = sizeCap arch := by
  have := sizeCap_le arch
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- **`Raw₀.insert` refinement** (`UInt64` keys; key absent, no resize, size below `sizeCap`):
the lowered `insertCode`, run on an *exclusive* represented bucket array, returns a fresh `Raw`
cell whose size field is `lean_box((Raw₀.insert m k b).1.size)` and whose bucket array — the same
object, updated in place — represents `(Raw₀.insert m k b).1.buckets`. RC framing: the new cell
and the map cell have count `1`, the array stays unique, every pre-existing count is unchanged
(the bucket's `lean_inc` and the `fset`'s `lean_dec` cancel), every other live object is kept. -/
theorem insert_refines {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} (hm : BucketsRep ev st arch m.1.buckets a D es)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64) (b : β)
    (hwf : (ev b).wfField = true)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord m.1.size)))
    (hn : m.contains k = false) (hle : m.1.size + 1 ≤ sizeCap arch)
    (hc : (m.1.size + 1) * 4 / 3 ≤ m.1.buckets.size) :
    ∃ st' es', evalCodeRt (withArrays arch rt) fuel env st (insertCode arch) (T fuel (D + 1)) =
        .ok (.objPtr (st.nextId + 2), st') ∧
      st'.liveHeapObj (st.nextId + 2) =
        .ok ⟨st.nextId + 2, 0, [.u64 (tagSmallWord (m.insert k b).1.size), .objPtr a], []⟩ ∧
      BucketsRep ev st' arch (m.insert k b).1.buckets a (D + 1) es' ∧
      st'.getObjRefCount a = 1 ∧ st'.getObjRefCount (st.nextId + 1) = 1 ∧
      st'.getObjRefCount (st.nextId + 2) = 1 ∧ st'.nextId = st.nextId + 2 ∧
      (∀ x, x ≤ st.nextId → st'.getObjRefCount x = st.getObjRefCount x) ∧
      (∀ id o, id ≠ a → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o) := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  have hsmall : size ≤ maxSmallNat arch := by have := sizeCap_le_small arch; simp at hle; omega
  have hn' : (bs[(mkIdx bs.size hpos k).1.toNat]'(mkIdx bs.size hpos k).2).contains k = false := hn
  obtain ⟨st', hrun, hraw, hrep, hr1, hr2, hr3, hnx, hrcx, hlive⟩ :=
    insertWith_run arch rt fuel D ev bs hpos hhb hm h1 env k b hwf size hbk hk hv hsz hsmall
      (sizeCap arch).toUInt64 1 (by decide) (by rw [sizeCap_toNat]; exact sizeCap_le arch)
      _ rfl (mkIdx bs.size hpos k).2 hn'
      (by rw [sizeCap_toNat]; simpa using hle) (by simpa using hc)
  have hstd := std_insert_absent size bs hpos k b hn' (by simpa using hc)
  refine ⟨st', es.set (mkIdx bs.size hpos k).1.toNat (.objPtr (st.nextId + 1)), hrun, ?_, ?_,
    hr1, hr2, hr3, hnx, hrcx, hlive⟩
  · rw [hstd]; exact hraw
  · rw [hstd]; exact hrep

/-- **Mutant killed**: an `insert` that drops the size increment returns a map cell whose size
field differs from `lean_box((Raw₀.insert m k b).1.size)` on every input of the theorem above. -/
theorem mutantInsertNoBump_killed {β : Type} (arch : TargetArch) (rt : RuntimeTable) (fuel D : Nat)
    (ev : β → Val) (m : Raw₀ UInt64 (fun _ => β)) {st : HeapState} (hhb : HeapIdsBounded st)
    {a : Nat} {es : List Val} (hm : BucketsRep ev st arch m.1.buckets a D es)
    (h1 : st.getObjRefCount a = 1) (env : VarEnv) (k : UInt64) (b : β)
    (hwf : (ev b).wfField = true)
    (hbk : env bkts = some (.objPtr a)) (hk : env key = some (.u64 k))
    (hv : env val = some (ev b)) (hsz : env szv = some (.u64 (tagSmallWord m.1.size)))
    (hn : m.contains k = false) (hle : m.1.size + 1 ≤ sizeCap arch)
    (hc : (m.1.size + 1) * 4 / 3 ≤ m.1.buckets.size) :
    ∃ p st' f, evalCodeRt (withArrays arch rt) fuel env st (mutantInsertNoBump arch) (T fuel (D + 1)) =
        .ok (.objPtr p, st') ∧ st'.liveHeapObj p = .ok ⟨p, 0, [.u64 f, .objPtr a], []⟩ ∧
      f ≠ tagSmallWord (m.insert k b).1.size := by
  obtain ⟨⟨size, bs⟩, hpos⟩ := m
  have hsmall : size ≤ maxSmallNat arch := by have := sizeCap_le_small arch; simp at hle; omega
  have hn' : (bs[(mkIdx bs.size hpos k).1.toNat]'(mkIdx bs.size hpos k).2).contains k = false := hn
  obtain ⟨st', hrun, hraw, -⟩ :=
    insertWith_run arch rt fuel D ev bs hpos hhb hm h1 env k b hwf size hbk hk hv hsz hsmall
      (sizeCap arch).toUInt64 0 (by decide) (by rw [sizeCap_toNat]; exact sizeCap_le arch)
      _ rfl (mkIdx bs.size hpos k).2 hn'
      (by rw [sizeCap_toNat]; simp at hle ⊢; omega)
      (by simp at hc ⊢; omega)
  have hstd := std_insert_absent size bs hpos k b hn' (by simpa using hc)
  refine ⟨_, st', _, hrun, hraw, ?_⟩
  rw [hstd]
  show tagSmallWord (size + (0 : UInt64).toNat) ≠ tagSmallWord (size + 1)
  intro heq
  have h2 := congrArg UInt64.toNat heq
  have hs1 : size + 1 ≤ maxSmallNat arch := by have := sizeCap_le_small arch; simp at hle; omega
  rw [LeanNative.Proofs.H3.Nat.tagSmallWord_toNat (arch := arch) (by simpa using hsmall),
    LeanNative.Proofs.H3.Nat.tagSmallWord_toNat hs1] at h2
  have h3 : 2 * size = 2 * (size + 1) := by simpa using h2
  omega

/-- **`Raw.size` refinement**: on a represented map cell `⟨lean_box s, buckets⟩`, `sizeCode`
returns the boxed size `lean_box s` (borrowed) and leaves the heap unchanged. -/
theorem size_refines (rt : RuntimeTable) (fuel : Nat) (funcs : FuncTable) {env : VarEnv}
    {st : HeapState} {p : Nat} {s : Nat} {bv : Val} (hmv : env mv = some (.objPtr p))
    (ho : st.liveHeapObj p = .ok ⟨p, 0, [.u64 (tagSmallWord s), bv], []⟩) :
    evalCodeRt rt fuel env st sizeCode funcs = .ok (.u64 (tagSmallWord s), st) := by
  rw [sizeCode, evalCodeRt_letBind_ok (by simpa [evalExprRt] using
    LeanNative.Proofs.H3.HashMapLookup.evalExpr_ctorGetObj (funcs := funcs) (i := 0) hmv ho rfl)]
  simp [evalCodeRt]

end LeanNative.Proofs.H3.HashMapInsert
