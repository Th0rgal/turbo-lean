import LeanNative.Proofs.H3.HashMapLookup
import LeanNative.Proofs.H3.HashMapInsert
import LeanNative.Proofs.H3.HashMapResize

/-!
# H3.2-A2 HashMap tests (slices 1-5: bucket selection, `contains` / `get?`, `insert`, `erase`; 6b resize)

Kernel-checked `#guard` evaluator examples (LNIR `evalCodeRt` on concrete heaps; none of them is
a G2 / native-run result). Bucket selection first uses an 8-bucket array: `Std`'s
`emptyWithCapacity 6` has 8 buckets, while `emptyWithCapacity 8` and the default `∅` have **16**
(`(8 * 4 / 3).nextPowerOfTwo`; pinned by `#guard`s below). Empty buckets are `lean_box(0)`
(`AssocList.nil`), bucket `5` is the live cons cell `1`.
-/

namespace LeanNative.Tests.H3HashMapTests

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime LeanNative.Runtime.HashMap
open LeanNative.Proofs.H3.HashMapSoundness
open Std.DHashMap.Internal (mkIdx scrambleHash)

/-- Bucket `5` holds a live cons cell `c`, the other seven are `lean_box(0)` (= `.u64 1`). -/
private def hc : Nat × HeapState := HeapState.empty.allocHeapCtor 1 [] []

private def hb : Nat × HeapState :=
  hc.2.allocArr ((List.replicate 8 (Val.u64 1)).set 5 (.objPtr hc.1)) 8

private def run (h : UInt64) (code : LNIRCode := bucketGetCode) : Except UBError (Val × HeapState) :=
  evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
    ((VarEnv.empty.bind bkts (.objPtr hb.1)).bind hsh (.u64 h)) hb.2 code

private def readsCell (r : Except UBError (Val × HeapState)) : Bool :=
  match r with
  | .ok (.objPtr p, st) => p == hc.1 && st.getObjRefCount hc.1 == hb.2.getObjRefCount hc.1 &&
      st.getObjRefCount hb.1 == hb.2.getObjRefCount hb.1
  | _ => false

private def readsEmpty (r : Except UBError (Val × HeapState)) : Bool :=
  match r with
  | .ok (.u64 1, st) => st.getObjRefCount hc.1 == hb.2.getObjRefCount hc.1
  | _ => false

/-- `Std`'s `mkIdx 8 _ 13` is bucket `5` (via `mkIdx_toNat`). -/
theorem std_mkIdx_13 : (mkIdx 8 (by decide) 13).1.toNat = 5 := by
  rw [mkIdx_toNat _ (Nat.lt_of_lt_of_le (by decide) USize.le_size)]; decide

-- Positive heap witness: hash `13` reads the live cell borrowed, no count moves —
-- `buckets.uget (mkIdx 8 _ 13)`.
#guard readsCell (run 13)

/-- `0x500000000`: low bits select bucket `0`; the scramble folds the high word down to bucket `5`. -/
theorem scramble_uses_high_bits : (scrambleHash 0x500000000).toNat &&& 7 = 5 ∧
    (0x500000000 : UInt64).toNat &&& 7 = 0 := by decide

#guard readsCell (run 0x500000000)

-- G5 must-agree mutant (`lean_hashmap_mk_idx`, no scramble): a *different* yet in-bounds bucket
-- (`0`, empty), no fault and no RC change; on low-entropy hashes it coincides. Not a `_killed` fact.
#guard readsEmpty (run 0x500000000 mutantBucketGetCode)
#guard readsCell (run 13 mutantBucketGetCode)

/-- No new runtime entry: the slice only calls A1 array symbols. -/
theorem no_new_entries : arrayRuntimeTable .x86_64 "lean_hashmap_mk_idx" = none ∧
    inRuntimeTable "lean_hashmap_mk_idx" = false := by decide

/-! ## Slice 2: `contains` / `get?` on a real bucket chain

Bucket `5` holds `[(0x500000000, 7), (13, 42)]` (both keys hash to bucket `5` under `mkIdx 8`),
empty buckets are `AssocList.nil` (`.tuple [.u64 0]`).

**Capacity fixture.** This is exactly `Std`'s `(emptyWithCapacity 6).insert 13 42 |>.insert
0x500000000 7`: `emptyWithCapacity 6` has `(6 * 4 / 3).nextPowerOfTwo = 8` buckets. (The
default `∅ = emptyWithCapacity 8` has **16** buckets, not 8: the guards below pin both.) -/

private def stdFx : Std.DHashMap.Internal.Raw₀ UInt64 (fun _ => Nat) :=
  ((Std.DHashMap.Internal.Raw₀.emptyWithCapacity 6).insert 13 42).insert 0x500000000 7

#guard (Std.DHashMap.Internal.Raw₀.emptyWithCapacity (α := UInt64) (β := fun _ => Nat) 6).1.buckets.size == 8
#guard (∅ : Std.HashMap UInt64 Nat).inner.1.buckets.size == 16
#guard stdFx.1.size == 2 && stdFx.1.buckets.size == 8
#guard stdFx.1.buckets.toList.map (·.toList.map fun p => (p.1, p.2)) ==
  (List.replicate 8 []).set 5 [(0x500000000, 7), (13, 42)]

open LeanNative.Proofs.H3.HashMapLookup (T)

private def nilV : Val := .tuple [.u64 0]
private def c₂ : Nat × HeapState := HeapState.empty.allocHeapCtor 1 [.u64 13, .u64 42, nilV] []
private def c₁ : Nat × HeapState := c₂.2.allocHeapCtor 1 [.u64 0x500000000, .u64 7, .objPtr c₂.1] []
private def hm : Nat × HeapState := c₁.2.allocArr ((List.replicate 8 nilV).set 5 (.objPtr c₁.1)) 8

private def look (code : LNIRCode) (k : UInt64) : Except UBError (Val × HeapState) :=
  evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
    ((VarEnv.empty.bind bkts (.objPtr hm.1)).bind key (.u64 k)) hm.2 code (T 8 4)

private def isBool (b : Bool) : Except UBError (Val × HeapState) → Bool
  | .ok (.bool b', st) => b' == b && st.getObjRefCount c₁.1 == 1 && st.getObjRefCount hm.1 == 1
  | _ => false

-- `contains`: second link hit, first link hit, same-bucket miss, empty-bucket miss.
#guard isBool true (look containsCode 13)
#guard isBool true (look containsCode 0x500000000)
#guard isBool false (look containsCode 21)
#guard isBool false (look containsCode 3)

-- `get?` hit: a fresh `some` cell owning `42`; miss: `lean_box(0)`; the chain is untouched.
#guard match look getCode 13 with
  | .ok (.objPtr p, st) => (st.liveHeapObj p).toOption.map (·.objFields) == some [.u64 42] &&
      st.getObjRefCount c₂.1 == 1
  | _ => false
#guard match look getCode 21 with
  | .ok (v, _) => v == nilV
  | _ => false

/-! ## Slice 3: `insert` (key absent, no resize) on the same heap

The map has size `n`, buckets as above; `insertCode` is given `bkts` (owned, unique), the boxed
size `szv`, `key` and `val = 99`. -/

private def ins (code : LNIRCode) (k : UInt64) (n : Nat) : Except UBError (Val × HeapState) :=
  evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
    ((((VarEnv.empty.bind bkts (.objPtr hm.1)).bind szv (.u64 (tagSmallWord n))).bind key
      (.u64 k)).bind val (.u64 99)) hm.2 code (T 8 4)

/-- The `Raw` cell: size field, bucket slot `j` of the (same) array, and the old counts. -/
private def insOk (sizeOut : Nat) (j : Nat) (oldHead : Val) :
    Except UBError (Val × HeapState) → Bool
  | .ok (.objPtr p, st) =>
    match st.liveHeapObj p with
    | .ok o =>
      o.tag == 0 && o.objFields.head? == some (.u64 (tagSmallWord sizeOut)) &&
      o.objFields[1]? == some (.objPtr hm.1) &&
      (match st.readArr hm.1 with
        | .ok (es, _) => es.length == 8 &&
          (match es[j]? with
            | some (.objPtr q) => (st.liveHeapObj q).toOption.isSome && oldHead != .objPtr q
            | _ => false)
        | .error _ => false) &&
      st.getObjRefCount hm.1 == 1 && st.getObjRefCount c₁.1 == 1 && st.getObjRefCount c₂.1 == 1
    | .error _ => false
  | _ => false

/-- The new head cell of bucket `j` is `cons k 99 oldHead` with count `1`. -/
private def headIs (k : UInt64) (j : Nat) (oldHead : Val) :
    Except UBError (Val × HeapState) → Bool
  | .ok (_, st) =>
    match st.readArr hm.1 with
    | .ok (es, _) =>
      match es[j]? with
      | some (.objPtr q) => (st.liveHeapObj q).toOption.map (fun c => (c.tag, c.objFields)) ==
          some (1, [.u64 k, .u64 99, oldHead]) && st.getObjRefCount q == 1
      | _ => false
    | .error _ => false
  | _ => false

private def failsClosed : Except UBError (Val × HeapState) → Bool
  | .error (.typeError "reached unreachable code") => true
  | _ => false

-- `21` collides into bucket `5` (cons onto the 2-chain), `3` lands in empty bucket `3`;
-- size `2 ↦ 3`, the array is updated in place, no pre-existing count moves.
#guard insOk 3 5 (.objPtr c₁.1) (ins (insertCode .x86_64) 21 2)
#guard headIs 21 5 (.objPtr c₁.1) (ins (insertCode .x86_64) 21 2)
#guard insOk 3 3 nilV (ins (insertCode .x86_64) 3 2)
#guard headIs 3 3 nilV (ins (insertCode .x86_64) 3 2)
-- Fail closed: size cap. (Resize at size `6` on a size-`2` heap is slice 6b, below.)
#guard failsClosed (ins (insertCode .x86_64) 3 (sizeCap .x86_64))
-- Below the threshold: `(5+1)*4/3 = 8 ≤ 8` still inserts in place.
#guard insOk 6 3 nilV (ins (insertCode .x86_64) 3 5)
-- Mutant `insert` without the size increment: same buckets, wrong size field (killed).
#guard insOk 2 3 nilV (ins (mutantInsertNoBump .x86_64) 3 2)
#guard !insOk 3 3 nilV (ins (mutantInsertNoBump .x86_64) 3 2)

/-! ## Slice 4: `insert` on a present key (`AssocList.replace` in place) -/

/-- The `Raw` cell keeps size `n`, the array is the same object, bucket `5`'s chain is
`[(0x500000000, v₁), (13, v₂)]` in the same two cells (`c₁`, `c₂`), all counts `1`. -/
private def replOk (n : Nat) (v₁ v₂ : Val) : Except UBError (Val × HeapState) → Bool
  | .ok (.objPtr p, st) =>
    (st.liveHeapObj p).toOption.map (fun o => (o.tag, o.objFields)) ==
        some (0, [.u64 (tagSmallWord n), .objPtr hm.1]) &&
      (match st.readArr hm.1 with
        | .ok (es, _) => es == (List.replicate 8 nilV).set 5 (.objPtr c₁.1)
        | .error _ => false) &&
      (st.liveHeapObj c₁.1).toOption.map (·.objFields) ==
        some [.u64 0x500000000, v₁, .objPtr c₂.1] &&
      (st.liveHeapObj c₂.1).toOption.map (·.objFields) == some [.u64 13, v₂, nilV] &&
      st.getObjRefCount hm.1 == 1 && st.getObjRefCount c₁.1 == 1 && st.getObjRefCount c₂.1 == 1 &&
      st.getObjRefCount p == 1 && st.nextId == hm.2.nextId + 1
  | _ => false

-- Hit in the second link and in the head link; the size field stays `2`.
#guard replOk 2 (.u64 7) (.u64 99) (ins (insertCode .x86_64) 13 2)
#guard replOk 2 (.u64 99) (.u64 42) (ins (insertCode .x86_64) 0x500000000 2)
-- `Std` agrees: replacing keeps the size and `get?` returns the new value.
#guard ((((∅ : Std.HashMap UInt64 Nat).insert 0x500000000 7).insert 13 42).insert 13 99).size = 2
#guard ((((∅ : Std.HashMap UInt64 Nat).insert 0x500000000 7).insert 13 42).insert 13 99).get? (13 : UInt64) = some 99
-- After the lowered replace, the lowered `get?` returns the new value (`some 99`).
#guard match ins (insertCode .x86_64) 13 2 with
  | .ok (_, st) =>
    match evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
        ((VarEnv.empty.bind bkts (.objPtr hm.1)).bind key (.u64 13)) st getCode (T 8 4) with
    | .ok (.objPtr q, st') => (st'.liveHeapObj q).toOption.map (·.objFields) == some [.u64 99]
    | _ => false
  | _ => false

/-! Owned values: bucket `5` is `[(13, o)]` with `o` a unique heap object; replacing `13` by a
fresh unique object `n` moves `n` into the cell and frees `o` (the `lean_dec`). -/

private def ov : Nat × HeapState := HeapState.empty.allocHeapCtor 0 [.u64 1] []
private def nv : Nat × HeapState := ov.2.allocHeapCtor 0 [.u64 2] []
private def oc : Nat × HeapState := nv.2.allocHeapCtor 1 [.u64 13, .objPtr ov.1, nilV] []
private def om : Nat × HeapState := oc.2.allocArr ((List.replicate 8 nilV).set 5 (.objPtr oc.1)) 8

private def insO (st : HeapState) : Except UBError (Val × HeapState) :=
  evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
    ((((VarEnv.empty.bind bkts (.objPtr om.1)).bind szv (.u64 (tagSmallWord 1))).bind key
      (.u64 13)).bind val (.objPtr nv.1)) st (insertCode .x86_64) (T 8 4)

#guard match insO om.2 with
  | .ok (.objPtr p, st) =>
    st.getObjRefCount ov.1 == 0 && st.getObjRefCount nv.1 == 1 && st.getObjRefCount oc.1 == 1 &&
      st.getObjRefCount om.1 == 1 && st.getObjRefCount p == 1 &&
      (st.liveHeapObj oc.1).toOption.map (·.objFields) == some [.u64 13, .objPtr nv.1, nilV]
  | _ => false
-- Shared old value (count `2`): the release only lowers it to `1`.
#guard match (om.2.incRefObj ov.1 1) with
  | .ok st0 => match insO st0 with
    | .ok (_, st) => st.getObjRefCount ov.1 == 1 && (st.liveHeapObj ov.1).toOption.isSome
    | _ => false
  | _ => false
/-! Recursive release (evaluator example, not a theorem): the replaced value `r` is a unique cell owning a unique child `g`, which
owns a grandchild `gg` that is **also** held elsewhere (count `2`). `lean_dec r` frees `r` and
`g` (both reach `0`) and lowers `gg` to `1`, where it stays live. -/

private def gg : Nat × HeapState := HeapState.empty.allocHeapCtor 0 [.u64 3] []
private def gc : Nat × HeapState := gg.2.allocHeapCtor 0 [.objPtr gg.1] []
private def rv : Nat × HeapState := gc.2.allocHeapCtor 0 [.objPtr gc.1] []
private def nv' : Nat × HeapState := rv.2.allocHeapCtor 0 [.u64 2] []
private def rc' : Nat × HeapState := nv'.2.allocHeapCtor 1 [.u64 13, .objPtr rv.1, nilV] []
private def rm : Nat × HeapState := rc'.2.allocArr ((List.replicate 8 nilV).set 5 (.objPtr rc'.1)) 8
private def rm0 : HeapState := match rm.2.incRefObj gg.1 1 with | .ok s => s | .error _ => rm.2

#guard rm0.getObjRefCount gg.1 == 2
#guard match evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
    ((((VarEnv.empty.bind bkts (.objPtr rm.1)).bind szv (.u64 (tagSmallWord 1))).bind key
      (.u64 13)).bind val (.objPtr nv'.1)) rm0 (insertCode .x86_64) (T 8 4) with
  | .ok (.objPtr p, st) =>
    st.getObjRefCount rv.1 == 0 && (st.liveHeapObj rv.1).toOption.isNone &&
      st.getObjRefCount gc.1 == 0 && (st.liveHeapObj gc.1).toOption.isNone &&
      st.getObjRefCount gg.1 == 1 &&
      (st.liveHeapObj gg.1).toOption.map (·.objFields) == some [.u64 3] &&
      (st.liveHeapObj rc'.1).toOption.map (·.objFields) == some [.u64 13, .objPtr nv'.1, nilV] &&
      st.getObjRefCount nv'.1 == 1 && st.getObjRefCount rm.1 == 1 && st.getObjRefCount p == 1
  | _ => false

/-! Self-replacement `insert 13 ov` where `ov` is the value already stored under `13`.

* **Under-owned probe (missing premise, not a valid call):** `ov` passed with count `1`, i.e. the
  caller hands over a reference it does not own beyond the map's. The release of the old value
  frees `ov`, and the map cell now stores a dangling pointer. No theorem claims otherwise:
  `replace_refines` states the heap *before* the release only.
* **Valid caller:** owning `ov` besides the map means count `2`; the release lowers it to `1`,
  `ov` stays live and is stored under `13` (`replace_refines_sharedOld`). -/

private def selfIns (st : HeapState) : Except UBError (Val × HeapState) :=
  evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
    ((((VarEnv.empty.bind bkts (.objPtr om.1)).bind szv (.u64 (tagSmallWord 1))).bind key
      (.u64 13)).bind val (.objPtr ov.1)) st (insertCode .x86_64) (T 8 4)

#guard match selfIns om.2 with
  | .ok (_, st) => st.getObjRefCount ov.1 == 0 && (st.liveHeapObj ov.1).toOption.isNone &&
      (st.liveHeapObj oc.1).toOption.map (·.objFields) == some [.u64 13, .objPtr ov.1, nilV]
  | _ => false
#guard match (om.2.incRefObj ov.1 1) with
  | .ok st0 => match selfIns st0 with
    | .ok (_, st) => st.getObjRefCount ov.1 == 1 &&
        (st.liveHeapObj ov.1).toOption.map (·.objFields) == some [.u64 1] &&
        (st.liveHeapObj oc.1).toOption.map (·.objFields) == some [.u64 13, .objPtr ov.1, nilV]
    | _ => false
  | _ => false

-- Fail closed: a shared bucket array, or a shared cell, is never written in place.
#guard match (om.2.incRefObj om.1 1) with
  | .ok st0 => failsClosed (insO st0)
  | _ => false
#guard match (om.2.incRefObj oc.1 1) with
  | .ok st0 => failsClosed (insO st0)
  | _ => false

/-! ## Shared bucket array, absent key, no resize: copy-on-write (not fail-closed)

*Evaluator examples on one fixture* (LNIR `evalCodeRt`), not a G2 / native-run result and not a
theorem.

`commitCode` calls the A1 `lean_array_fset`, whose `ensureExclusive` copies a shared array
(`rt_fset_shared`). With the array of `hm` at count `2` (a second owner keeps the old map), the
lowered insert returns a `Raw` over a **fresh** array; the old array keeps its contents and drops
to count `1`; every chain cell referenced by both arrays has its count raised by exactly the new
reference. This path is *not* covered by `insert_refines` (which assumes count `1`). -/

private def hmS : HeapState := match hm.2.incRefObj hm.1 1 with | .ok s => s | .error _ => hm.2

/-- `ins` (size `2`, value `99`) from an arbitrary pre-state. -/
private def ins' (st : HeapState) (k : UInt64) : Except UBError (Val × HeapState) :=
  evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
    ((((VarEnv.empty.bind bkts (.objPtr hm.1)).bind szv (.u64 (tagSmallWord 2))).bind key
      (.u64 k)).bind val (.u64 99)) st (insertCode .x86_64) (T 8 4)

private def get (a : Nat) (st : HeapState) (k : UInt64) : Option Val :=
  match evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
      ((VarEnv.empty.bind bkts (.objPtr a)).bind key (.u64 k)) st getCode (T 8 4) with
  | .ok (.objPtr q, st') => (st'.liveHeapObj q).toOption.bind (·.objFields.head?)
  | .ok _ => none
  | .error _ => some .unit

/-- COW outcome: fresh array `q ≠ hm.1` with count `1`; old array unchanged at count `1`; size
`3`; `c₁`'s count is `rcC₁`; the new map has `k ↦ 99`, `13 ↦ 42`; the old map still lacks `k`. -/
private def cowOk (k : UInt64) (rcC₁ : Nat) : Except UBError (Val × HeapState) → Bool
  | .ok (.objPtr p, st) =>
    match (st.liveHeapObj p).toOption.map (fun o : HeapObj => o.objFields) with
    | some [Val.u64 s, Val.objPtr q] =>
      s == tagSmallWord 3 && q != hm.1 && st.getObjRefCount q == 1 &&
        st.getObjRefCount hm.1 == 1 && st.getObjRefCount c₁.1 == rcC₁ &&
        st.getObjRefCount c₂.1 == 1 &&
        (match st.readArr hm.1 with
          | .ok (es, _) => es == (List.replicate 8 nilV).set 5 (.objPtr c₁.1)
          | .error _ => false) &&
        get q st k == some (.u64 99) && get q st 13 == some (.u64 42) &&
        get hm.1 st k == none && get hm.1 st 13 == some (.u64 42)
    | _ => false
  | _ => false

-- Pre-state: array count `2`.
#guard hmS.getObjRefCount hm.1 == 2
-- Collision into the shared chain (bucket `5`): `c₁` is held by the old array and the new cell.
#guard cowOk 21 2 (ins' hmS 21)
-- Empty bucket `3`: `c₁` is held by both arrays.
#guard cowOk 3 2 (ins' hmS 3)
-- The checker discriminates: the in-place outcome (exclusive array) is not a COW outcome.
#guard !cowOk 3 2 (ins' hm.2 3)

/-! ## Shared tail after an exclusive prefix (key-present `replace`)

Bucket `5` is `c₁ → c₂` with `c₁` exclusive and `c₂` at count `2`. Replacing `13` (held in the
shared `c₂`) fails closed (`acSet_shared_suffix_failClosed`: the exclusive miss on `c₁` only
reads, `acSet_excl_miss`). Replacing `0x500000000` (held in the exclusive `c₁`) writes only `c₁`;
the shared `c₂` keeps its payload and count. -/

private def c2S : HeapState := match hm.2.incRefObj c₂.1 1 with | .ok s => s | .error _ => hm.2

#guard failsClosed (ins' c2S 13)
#guard match ins' c2S 0x500000000 with
  | .ok (_, st) =>
    (st.liveHeapObj c₁.1).toOption.map (·.objFields) == some [.u64 0x500000000, .u64 99, .objPtr c₂.1] &&
      (st.liveHeapObj c₂.1).toOption.map (·.objFields) == some [.u64 13, .u64 42, nilV] &&
      st.getObjRefCount c₂.1 == 2 && st.getObjRefCount c₁.1 == 1
  | _ => false

/-! ## Slice 5: `erase` (`AssocList.erase` in place on the detached bucket)

On the fixture (size `2`, bucket `5` = `c₁ → c₂`): erasing a present key frees exactly the
matching cell's shell, relinks the chain in place, stores it back into the same array and boxes
`size - 1`; the removed (scalar) value needs no release. `Std`'s `Raw₀.erase` on `stdFx` gives
the same buckets. A miss returns `Raw.mk szv buckets` unchanged. -/

private def er (code : LNIRCode) (st : HeapState) (k : UInt64) : Except UBError (Val × HeapState) :=
  evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
    (((VarEnv.empty.bind bkts (.objPtr hm.1)).bind szv (.u64 (tagSmallWord 2))).bind key (.u64 k))
    st code (T 8 4)

/-- Size field `n`, the same array with bucket 5 = `b5`, the freed cell `dead` (if any). -/
private def erOk (n : Nat) (b5 : Val) (dead : Option Nat) : Except UBError (Val × HeapState) → Bool
  | .ok (.objPtr p, st) =>
    (st.liveHeapObj p).toOption.map (fun o : HeapObj => o.objFields) ==
        some [.u64 (tagSmallWord n), .objPtr hm.1] &&
      (match st.readArr hm.1 with
        | .ok (es, _) => es == (List.replicate 8 nilV).set 5 b5
        | .error _ => false) &&
      st.getObjRefCount hm.1 == 1 &&
      (match dead with
        | some d => st.getObjRefCount d == 0 && (st.liveHeapObj d).toOption.isNone
        | none => true)
  | _ => false

private def stdBuckets (m : Std.DHashMap.Internal.Raw₀ UInt64 (fun _ => Nat)) :=
  m.1.buckets.toList.map (·.toList.map fun p => (p.1, p.2))

-- Tail hit `13`: `c₂` freed, `c₁`'s tail relinked to `nil`, size `1`.
#guard erOk 1 (.objPtr c₁.1) (some c₂.1) (er eraseCode hm.2 13)
#guard match er eraseCode hm.2 13 with
  | .ok (_, st) => (st.liveHeapObj c₁.1).toOption.map (·.objFields) == some [.u64 0x500000000, .u64 7, nilV] &&
      st.getObjRefCount c₁.1 == 1
  | _ => false
#guard stdBuckets (stdFx.erase 13) == (List.replicate 8 []).set 5 [(0x500000000, 7)] &&
  (stdFx.erase 13).1.size == 1
-- Head hit `0x500000000`: `c₁` freed, bucket 5 is now `c₂` (unchanged, count `1`).
#guard erOk 1 (.objPtr c₂.1) (some c₁.1) (er eraseCode hm.2 0x500000000)
#guard match er eraseCode hm.2 0x500000000 with
  | .ok (_, st) => (st.liveHeapObj c₂.1).toOption.map (·.objFields) == some [.u64 13, .u64 42, nilV] &&
      st.getObjRefCount c₂.1 == 1
  | _ => false
#guard stdBuckets (stdFx.erase 0x500000000) == (List.replicate 8 []).set 5 [(13, 42)]
-- Misses (collision `21`, empty bucket `3`): the map is unchanged, size `2`.
#guard erOk 2 (.objPtr c₁.1) none (er eraseCode hm.2 21)
#guard erOk 2 (.objPtr c₁.1) none (er eraseCode hm.2 3)
#guard stdBuckets (stdFx.erase 21) == stdBuckets stdFx && (stdFx.erase 21).1.size == 2
-- Mutant `erase` without the size decrement: same buckets, wrong size field (killed).
#guard erOk 2 (.objPtr c₁.1) (some c₂.1) (er mutantEraseNoDec hm.2 13)
#guard !erOk 1 (.objPtr c₁.1) (some c₂.1) (er mutantEraseNoDec hm.2 13)
-- Fail closed: a shared bucket array, or a shared cell on the walk, is never written.
#guard failsClosed (er eraseCode hmS 13)
#guard failsClosed (er eraseCode c2S 13)
-- Only *visited* cells must be exclusive: a shared tail `c₂` beyond the head hit survives,
-- moved into the bucket untouched (count still `2`), while `c₁`'s shell is freed.
#guard erOk 1 (.objPtr c₂.1) (some c₁.1) (er eraseCode c2S 0x500000000)
#guard match er eraseCode c2S 0x500000000 with
  | .ok (_, st) => st.getObjRefCount c₂.1 == 2 &&
      (st.liveHeapObj c₂.1).toOption.map (·.objFields) == some [.u64 13, .u64 42, nilV]
  | _ => false

/-! ## Slice 6b: `insert` past the load factor (`expand`)

Generic fixtures: `enc` lays out any `Std` map `Raw₀ UInt64 (fun _ => Nat)` on the heap (one
cell per entry, values as scalars, all counts `1`), `dec` reads a bucket array back. The lowered
`insert` on a map at the threshold returns a `Raw` whose bucket array is **exactly** `Std`'s
`Raw₀.insert` (same bucket count, same per-bucket order), every cell count `1`, the old array
freed. Evaluator examples, not a theorem. -/

private abbrev SM := Std.DHashMap.Internal.Raw₀ UInt64 (fun _ => Nat)

private def encL (st : HeapState) : List ((_ : UInt64) × Nat) → Val × HeapState
  | [] => (nilV, st)
  | ⟨k, v⟩ :: t => let (tv, st) := encL st t; let (p, st) := st.allocHeapCtor 1 [.u64 k, .u64 v.toUInt64, tv] []
    (.objPtr p, st)

private def enc (m : SM) : Nat × HeapState :=
  let (vs, st) := m.1.buckets.toList.foldl (fun (acc : List Val × HeapState) b =>
    let (v, st) := encL acc.2 b.toList; (acc.1 ++ [v], st)) ([], HeapState.empty)
  st.allocArr vs vs.length.toUInt64

private def decL (st : HeapState) : Nat → Val → Option (List (UInt64 × Nat))
  | _, .tuple [.u64 0] => some []
  | n + 1, .objPtr p => match (st.liveHeapObj p).toOption.map (fun o : HeapObj => o.objFields) with
    | some [Val.u64 k, Val.u64 v, t] => if st.getObjRefCount p == 1 then (decL st n t).map ((k, v.toNat) :: ·) else none
    | _ => none
  | _, _ => none

private def insR (m : SM) (k : UInt64) (code : LNIRCode := insertCode .x86_64) :=
  let (a, st) := enc m
  (a, evalCodeRt (withArrays .x86_64 leanRuntimeTable) 64
    ((((VarEnv.empty.bind bkts (.objPtr a)).bind szv (.u64 (tagSmallWord m.1.size))).bind key
      (.u64 k)).bind val (.u64 99)) st code (T 64 64))

/-- Lowered `insert m k 99` agrees with `Std` bucket-for-bucket; the old array is freed. -/
private def resizeOk (m : SM) (k : UInt64) : Bool :=
  match insR m k with
  | (a, .ok (.objPtr p, st)) =>
    match (st.liveHeapObj p).toOption.map (fun o : HeapObj => o.objFields) with
    | some [Val.u64 s, Val.objPtr q] =>
      s == tagSmallWord (m.insert k 99).1.size && q != a && st.getObjRefCount a == 0 &&
        st.getObjRefCount q == 1 && st.getObjRefCount p == 1 &&
        (match st.readArr q with
          | .ok (es, _) => es.mapM (decL st 64) == some (stdBuckets (m.insert k 99))
          | .error _ => false)
    | _ => false
  | _ => false

private def fromList (n : Nat) (ks : List UInt64) : SM :=
  ks.foldl (fun m k => m.insert k k.toNat) (Std.DHashMap.Internal.Raw₀.emptyWithCapacity n)

-- `stdFx` grown to size `6` (8 buckets, `7 * 4 / 3 = 9 > 8`): the 7th insert doubles to 16.
private def m6 : SM := fromList 6 [13, 0x500000000, 1, 2, 3, 4]
#guard m6.1.size == 6 && m6.1.buckets.size == 8 && (m6.insert 21 99).1.buckets.size == 16
#guard resizeOk m6 21
#guard resizeOk m6 0x700000005
-- Chains of length `> 1` that split across the doubled table (keys `≡ 5 mod 8`, high bits differ).
private def mC : SM := fromList 6 [5, 13, 21, 29, 37, 0x500000000]
#guard mC.1.buckets.toList.any (·.length == 6)
#guard resizeOk mC 45
-- Default `∅` (16 buckets): 12 inserts fit, the 13th resizes to 32, then 25th to 64 (chained).
private def m12 : SM := fromList 8 ((List.range 12).map (·.toUInt64 * 0x10000001))
#guard m12.1.buckets.size == 16 && (m12.insert 7 99).1.buckets.size == 32
#guard resizeOk m12 7
private def ks24 : List UInt64 := (List.range 24).map (·.toUInt64 * 0x9E3779B9)
private def m24 : SM := fromList 8 ks24
#guard m24.1.buckets.size == 32 && (m24.insert 3 99).1.buckets.size == 64
#guard resizeOk m24 3
-- Through the lowering, then `contains` (only; `get?` is not run here) on the grown map
-- returns the `Std` answers.
#guard match insR m24 3 with
  | (_, .ok (.objPtr p, st)) =>
    match (st.liveHeapObj p).toOption.map (fun o : HeapObj => o.objFields) with
    | some [_, Val.objPtr q] => (ks24 ++ [3, 4]).all fun k =>
        let r := evalCodeRt (withArrays .x86_64 leanRuntimeTable) 64
          ((VarEnv.empty.bind bkts (.objPtr q)).bind key (.u64 k)) st containsCode (T 64 64)
        (match r with | .ok (.bool b, _) => b == (m24.insert 3 99).contains k | _ => false)
    | _ => false
  | _ => false
-- 6c bridge sanity: `expandModel` (the public model of `Std`'s private `expand.go`) equals
-- `Raw₀.expand` bucket-for-bucket, as ordered (key, value) pairs, on the resized maps above
-- (proved: `expand_eq_model`).
private def modelOk (m : SM) : Bool :=
  let e := (Std.DHashMap.Internal.Raw₀.expand ⟨m.1.buckets, m.2⟩).1
  let r := (LeanNative.Proofs.H3.HashMapResize.expandModel m.1.buckets.toList
    ⟨Array.replicate (m.1.buckets.size * 2) .nil, by simp; exact m.2⟩).1
  e.size == r.size && (e.toList.zip r.toList).all fun (x, y) =>
    x.toList.map (fun p => (p.1, p.2)) == y.toList.map (fun p => (p.1, p.2))
#guard [m6, mC, m12, m24].all modelOk
-- Fail closed on the resize path: a shared chain cell is never relinked in place.
#guard match insR m6 21 with
  | _ => let (a, st) := enc m6
    match st.readArr a with
    | .ok (es, _) => match es.find? (· != nilV) with
      | some (.objPtr c) => match st.incRefObj c 1 with
        | .ok st0 => failsClosed (evalCodeRt (withArrays .x86_64 leanRuntimeTable) 64
            ((((VarEnv.empty.bind bkts (.objPtr a)).bind szv (.u64 (tagSmallWord 6))).bind key
              (.u64 21)).bind val (.u64 99)) st0 (insertCode .x86_64) (T 64 64))
        | .error _ => false
      | _ => false
    | .error _ => false

-- Handoff (`takeThen`, proved: `insert_grow_take_insert`): a growing insert, then the caller consumes
-- the returned cell and inserts again. The result is `Std`'s double insert, its array is the grown
-- array `q` (moved, still count `1`), and the first cell is freed. A shared cell fails closed.
private def takeIns (st : HeapState) (p : Nat) (k : UInt64) :=
  evalCodeRt (withArrays .x86_64 leanRuntimeTable) 64
    (((VarEnv.empty.bind mv (.objPtr p)).bind key (.u64 k)).bind val (.u64 99)) st (takeThen (insertCode .x86_64)) (T 64 64)
private def handoffOk (m : SM) (k k₂ : UInt64) : Bool :=
  match insR m k with
  | (_, .ok (.objPtr p, st)) =>
    match (st.liveHeapObj p).toOption.map (fun o : HeapObj => o.objFields), takeIns st p k₂ with
    | some [_, Val.objPtr q], .ok (.objPtr p₂, st₂) =>
      let m₂ := (m.insert k 99).insert k₂ 99
      st₂.getObjRefCount p == 0 && st₂.getObjRefCount q == 1 && st₂.getObjRefCount p₂ == 1 &&
        (match (st₂.liveHeapObj p₂).toOption.map (fun o : HeapObj => o.objFields), st₂.readArr q with
          | some [Val.u64 s, Val.objPtr q₂], .ok (es, _) => s == tagSmallWord m₂.1.size && q₂ == q &&
              es.mapM (decL st₂ 64) == some (stdBuckets m₂)
          | _, _ => false)
    | _, _ => false
  | _ => false
#guard (m6.insert 21 99).1.buckets.size == ((m6.insert 21 99).insert 22 99).1.buckets.size
#guard handoffOk m6 21 22 && handoffOk mC 45 53 && handoffOk m12 7 8
-- Handoff before a second *growing* insert (proved: `insert_grow_take_grow`), on the reachable
-- `emptyWithCapacity 0` trace: size 1 / 1 bucket → 2 / 2 → 3 / 4; both arrays `a`, `q` are released.
private def handoffGrowOk (m : SM) (k k₂ : UInt64) : Bool :=
  match insR m k with
  | (a, .ok (.objPtr p, st)) =>
    match (st.liveHeapObj p).toOption.map (fun o : HeapObj => o.objFields), takeIns st p k₂ with
    | some [_, Val.objPtr q], .ok (.objPtr p₂, st₂) =>
      let m₂ := (m.insert k 99).insert k₂ 99
      st₂.getObjRefCount a == 0 && st₂.getObjRefCount p == 0 && st₂.getObjRefCount q == 0 &&
        st₂.getObjRefCount p₂ == 1 &&
        (match (st₂.liveHeapObj p₂).toOption.map (fun o : HeapObj => o.objFields) with
          | some [Val.u64 s, Val.objPtr q₂] => s == tagSmallWord m₂.1.size && st₂.getObjRefCount q₂ == 1 &&
              (match st₂.readArr q₂ with
                | .ok (es, _) => es.mapM (decL st₂ 64) == some (stdBuckets m₂)
                | .error _ => false)
          | _ => false)
    | _, _ => false
  | _ => false
private def m1 : SM := fromList 0 [1]
#guard m1.1.buckets.size == 1 && (m1.insert 2 99).1.buckets.size == 2 &&
  ((m1.insert 2 99).insert 3 99).1.buckets.size == 4
#guard handoffGrowOk m1 2 3 && handoffGrowOk (fromList 0 [1, 2]) 3 4
#guard !handoffGrowOk m6 21 22

#guard match insR m6 21 with
  | (_, .ok (.objPtr p, st)) => match st.incRefObj p 1 with
    | .ok st0 => failsClosed (takeIns st0 p 22)
    | .error _ => false
  | _ => false

/-- Why every size theorem carries `size ≤ maxSmallNat`: `lean_box` wraps on `UInt64`, so an
unbounded size word does not determine the size (`2^63` and `0` box to the same word). -/
example : tagSmallWord (2 ^ 63) = tagSmallWord 0 := by decide

/-- `sizeCap` on LP64 is `2^61` (the `s * 4` overflow guard binds before `LEAN_MAX_SMALL_NAT`). -/
example : sizeCap .x86_64 = 2 ^ 61 := by decide

/-! Base-API clients (`89f88b56`): the original `inc_dec_bucket` destructuring, `MoveInv` constructor
and qualified `HashMapErase.scratch_frame` still typecheck (they fail at `735db288`..`f1dc39cd`). -/
section BaseApi
open LeanNative.Proofs.H3.HashMapResize LeanNative.Proofs.H3.HashMapReplace

example {st : HeapState} {E : VarEnv} {x : VarId} {v : Val} (hx : E x = some v)
    (hv : v = .tuple [.u64 0] ∨ ∃ q, v = .objPtr q ∧ st.getObjRefCount q ≠ 0) :
    ∃ st₀, st.evalIncRef E x 1 = .ok st₀ ∧ ∃ σ', decRefVal st₀ v = .ok σ' ∧ σ'.nextId = st₀.nextId := by
  obtain ⟨st₀, hinc, -, -, -, hdec₀⟩ := inc_dec_bucket hx hv
  obtain ⟨σ, hdec, hnσ, -, -⟩ := hdec₀ st₀ (fun _ => rfl)
  exact ⟨st₀, hinc, σ, hdec, hnσ⟩

example {β : Type} (ev : β → Val) (arch : TargetArch) {st : HeapState} {S A : Nat} {cS : UInt64}
    {src : Array (Std.DHashMap.Internal.AssocList UInt64 (fun _ => β))} {ses ets : List Val} {scs : List (List Nat)}
    {t0 : Bkts β} (hrd : st.readArr S = .ok (ses, cS)) (hS1 : st.getObjRefCount S = 1)
    (hch : ∀ j (h₁ : j < src.size) (h₂ : j < ses.length) (h₃ : j < scs.length), ChainRep ev st src[j] ses[j] scs[j])
    (hT : TgtRep ev arch st t0.1 A ets (ets.map fun _ => [])) : MoveInv ev arch st S A cS src ses scs t0 0 st :=
  ⟨⟨ses, hrd, rfl, fun j _ => by simp⟩, hS1, fun j h₁ h₂ h₃ _ => hch j h₁ h₂ h₃,
    ⟨ets, _, by simpa [expandModel] using hT, by simp⟩, rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

example {env env' : VarEnv} (h : ∀ x, x ≠ sz → x ≠ idx → x ≠ idxB → x ≠ bkt → x ≠ hsh → env' x = env x) :
    env' key = env key := LeanNative.Proofs.H3.HashMapErase.scratch_frame h key

end BaseApi

end LeanNative.Tests.H3HashMapTests
