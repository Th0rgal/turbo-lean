import LeanNative.Proofs.H3.HashMapLookup

/-!
# H3.2-A2 HashMap tests (slices 1-2: bucket selection, `contains` / `get?`)

Concrete kernel witnesses for `LeanNative.Runtime.HashMap.bucketGetCode` on an 8-bucket array
(`Std.HashMap.emptyWithCapacity 8` has 8 buckets): empty buckets are `lean_box(0)`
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
empty buckets are `AssocList.nil` (`.tuple [.u64 0]`). -/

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

end LeanNative.Tests.H3HashMapTests
