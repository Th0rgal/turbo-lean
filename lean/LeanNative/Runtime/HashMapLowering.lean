import LeanNative.Runtime.ArrayRuntime

/-!
# H3.2-A2 `HashMap` bucket selection (`docs/H3_RUNTIME_OBJECTS.md` §3.3) — first slice

`Std.HashMap` has no runtime of its own (§3.3 "HashMap / HashSet"): it is Lean code over an
`Array` of `AssocList` buckets. In pinned `v4.35.0` the compiler inlines
`Std.DHashMap.Internal.mkIdx` (`Std/Data/DHashMap/Internal/Index.lean:51`) into every
`contains` / `get?` / `insert` / `erase` as the IR sequence

```
x_4  : tagged := Array.size ◾ buckets
x_8  := UInt64.xor h (h >>> 32); x_11 := UInt64.xor x_8 (x_8 >>> 16)   -- scrambleHash
x_12 : usize := UInt64.toUSize x_11
x_15 : usize := USize.sub (USize.ofNat x_4) 1
x_16 : usize := USize.land x_12 x_15
x_17 : tobj  := Array.ugetBorrowed ◾ buckets x_16 ◾
```

so no `lean_hashmap_mk_idx` call appears and A2 needs **no new table entry**. `bucketGetCode`
is that sequence in LNIR over the existing A1 entries only: `lean_array_get_size`, then scalar
`shr`/`xor`/`sub`/`bitAnd` (`lean_unbox` of the size is `>>> 1`), and `Array.ugetBorrowed`
(`lean_array_uget_borrowed a i = lean_array_get_core a i`) as `lean_array_fget_borrowed` on the
re-boxed index `(i <<< 1) ||| 1` (`lean_array_fget_borrowed a (lean_box i)` is the same
`lean_array_get_core a i`).

**Mutant (G5 must-agree).** `mutantIdxExpr` drops `scrambleHash`, i.e. ignores the high hash
bits; it is exactly `lean.h:3418` `lean_hashmap_mk_idx` (`hash & (lean_unbox(sz) - 1)`). It is
still always in bounds, so a map built and queried with it is still correct: the differential
must **agree**. No `*_killed` theorem is stated for it.

Slices: (1) bucket selection; (2) borrowed recursive `AssocList` walks `hmDecls` and the
`contains` / `get?` lookups (`LeanNative.Proofs.H3.HashMapLookup`); (3-5) `insert` / `erase` /
`size`; (6b) the `insert` resize branch (`expandThen`).
-/

namespace LeanNative.Runtime.HashMap

open LeanNative.IR LeanNative.Semantics LeanNative.Runtime

/-- Variable layout of `bucketGetCode`: inputs `bkts` (the bucket array), `hsh` (the `UInt64`
hash); locals `sz` (boxed size), `idx` (bucket index), `idxB` (boxed index), `bkt` (result). -/
def bkts : VarId := 0
def hsh : VarId := 1
def sz : VarId := 2
def idx : VarId := 3
def idxB : VarId := 4
def bkt : VarId := 5

/-- `scrambleHash h = (h ^^^ (h >>> 32)) ^^^ ((h ^^^ (h >>> 32)) >>> 16)` as a scalar tree. -/
def scrambleExpr (h : ScalarExpr) : ScalarExpr :=
  let fold := .binOp .bitXor h (.binOp .shr h (.constU64 32))
  .binOp .bitXor fold (.binOp .shr fold (.constU64 16))

/-- `(hash &&& (lean_unbox(sz) - 1))` for a given (possibly scrambled) hash tree. -/
def maskExpr (h : ScalarExpr) : ScalarExpr :=
  .binOp .bitAnd h (.binOp .sub (.binOp .shr (.var sz) (.constU64 1)) (.constU64 1))

/-- The inlined `Std.DHashMap.Internal.mkIdx`. -/
def idxExpr : ScalarExpr := maskExpr (scrambleExpr (.var hsh))

/-- G5 must-agree mutant: bucket index ignores the high hash bits (`lean_hashmap_mk_idx`). -/
def mutantIdxExpr : ScalarExpr := maskExpr (.var hsh)

/-- `lean_box` of a `usize` index. -/
def boxIdxExpr : ScalarExpr := .binOp .bitOr (.binOp .shl (.var idx) (.constU64 1)) (.constU64 1)

/-- Select bucket `buckets[ie]` (borrowed) into `bkt`, then continue with `k`. -/
def bucketThen (ie : ScalarExpr) (k : LNIRCode) : LNIRCode :=
  .letBind sz .taggedPtr (lowerArrCall .getSize [bkts]) <|
  .letBind idx .usize (.scalar ie) <|
  .letBind idxB .taggedPtr (.scalar boxIdxExpr) <|
  .letBind bkt .taggedPtr (lowerArrCall .fgetBorrowed [bkts, idxB]) k

/-- `buckets[mkIdx buckets.size _ hash]` (borrowed), parameterised by the index expression. -/
def bucketGetWith (ie : ScalarExpr) : LNIRCode := bucketThen ie (.ret bkt)

def bucketGetCode : LNIRCode := bucketGetWith idxExpr

def mutantBucketGetCode : LNIRCode := bucketGetWith mutantIdxExpr

/-! ## `AssocList` bucket walks (`Std.DHashMap.Internal.AssocList.contains` / `get?`)

`AssocList.nil` is the field-less constructor (`lean_box(0)`, the evaluator's `.tuple [.u64 0]`),
`AssocList.cons k v t` a heap constructor with tag `1` and object fields `[k, v, t]`. Both walks
borrow the list (`lean_obj_tag`, `lean_ctor_get`) and recurse through the module call table, as
the compiled `AssocList.contains` / `AssocList.get?` do. Keys are `UInt64` (`hash k = k`, `BEq`
is `==` on the unboxed word). Local layout: `lv` list, `kv` key, then scratch. -/

def lv : VarId := 0
def kv : VarId := 1

def acContainsName : String := "hm_ac_contains"
def acGetName : String := "hm_ac_get?"

/-- Shared head of both walks: `nil` branch `onNil`, matching-head branch `onHit`, otherwise a
tail call of `self` on `(t, k)`. -/
def acWalk (self : String) (retTy : LNIRType) (onNil onHit : LNIRCode) : LNIRCode :=
  .letBind 2 .i64 (.call "lean_native_ctor_tag" [lv] .i64) <|
  .letBind 3 .i1 (.scalar (.binOp .eq (.var 2) (.constU64 0))) <|
  .ite 3 onNil <|
  .letBind 4 .i64 (.ctorGetObj lv 0) <|
  .letBind 5 .i1 (.scalar (.binOp .eq (.var 4) (.var kv))) <|
  .ite 5 onHit <|
  .letBind 6 .taggedPtr (.ctorGetObj lv 2) <|
  .letBind 7 retTy (.call self [6, kv] retTy) (.ret 7)

def acContainsBody : LNIRCode :=
  acWalk acContainsName .i1 (.letBind 8 .i1 (.scalar (.constBool false)) (.ret 8))
    (.letBind 8 .i1 (.scalar (.constBool true)) (.ret 8))

/-- On a hit: `v := lean_ctor_get(l, 1)` (borrowed), `lean_inc(v)`, return `some v`. -/
def acGetBody : LNIRCode :=
  acWalk acGetName .taggedPtr (.letBind 8 .taggedPtr (.allocCtor 0 [] []) (.ret 8))
    (.letBind 9 .taggedPtr (.ctorGetObj lv 1) <| .incRef 9 1 <|
      .letBind 8 .objPtr (.allocCtor 1 [9] []) (.ret 8))

def acParams : List LNIRParam :=
  [⟨lv, "l", .taggedPtr, true⟩, ⟨kv, "k", .i64, false⟩]

def acContainsDecl : LNIRDecl :=
  { name := acContainsName, params := acParams, retTy := .i1, body := acContainsBody }

def acGetDecl : LNIRDecl :=
  { name := acGetName, params := acParams, retTy := .taggedPtr, body := acGetBody }

/-! ## In-place `AssocList.replace` on an exclusive chain (the key-present `insert` branch)

`Std.DHashMap.Internal.Raw₀.insert` on a present key detaches the bucket (`uset i .nil`) so that
it is unique, then `AssocList.replace a b` rebuilds it with reset/reuse: on a unique chain every
cell is reused in place, and the only heap effect is that the matching cell's value slot now holds
`b` and the old value loses the cell's reference. `acSetBody` is that effect: walk the chain, check
`lean_is_exclusive` on every visited cell (a shared cell fails closed with `unreachable`: the
copying path is not lowered), and at the hit `v₀ := lean_ctor_get(l, 1)`,
`lean_ctor_set(l, 1, v)` (consuming `v`), returning the old value `v₀`, which is now owned. A `nil`
bucket (no hit) fails closed too. Keys are `UInt64`, so `k' == k` means the cell already holds the key
`Std` writes. -/

def vv : VarId := 2

def acSetName : String := "hm_ac_set"

def acSetBody : LNIRCode :=
  .letBind 3 .i64 (.call "lean_native_ctor_tag" [lv] .i64) <|
  .letBind 4 .i1 (.scalar (.binOp .eq (.var 3) (.constU64 0))) <|
  .ite 4 .unreachable <|
  .letBind 5 .i1 (.isExclusive lv) <|
  .ite 5 (
    .letBind 6 .i64 (.ctorGetObj lv 0) <|
    .letBind 7 .i1 (.scalar (.binOp .eq (.var 6) (.var kv))) <|
    .ite 7 (
      .letBind 8 .taggedPtr (.ctorGetObj lv 1) <|
      .letBind 9 .i64 (.scalar (.constU64 1)) <|
      .letBind 10 .i64 (.call "lean_native_ctor_set" [lv, 9, vv] .i64) (.ret 8))
    (.letBind 11 .taggedPtr (.ctorGetObj lv 2) <|
      .letBind 12 .taggedPtr (.call acSetName [11, kv, vv] .taggedPtr) (.ret 12)))
  .unreachable

def acSetDecl : LNIRDecl :=
  { name := acSetName
    params := [⟨lv, "l", .taggedPtr, true⟩, ⟨kv, "k", .i64, false⟩, ⟨vv, "v", .taggedPtr, false⟩]
    retTy := .taggedPtr, body := acSetBody }

/-! ## In-place `AssocList.erase` on an exclusive chain (the key-present `erase` branch)

`AssocList.erase a (cons k v l) = bif k == a then l else cons k v (l.erase a)`. On a unique
chain the compiled code reuses every visited cell and frees the matching one. `acEraseBody` walks
the chain (each cell `lean_is_exclusive`, else fail closed) and returns the pair
`(chain', v₀)`: at the hit, `t := lean_ctor_get(l, 2)`, `v₀ := lean_ctor_get(l, 1)`,
`lean_del_object(l)` (the shell only: `t` and `v₀` are now owned by the caller); on a miss
`lean_ctor_set(l, 2, erase t)` and the cell `l` itself is returned. The old value `v₀` is released
once by the caller, after the bucket is stored back. -/

def acEraseName : String := "hm_ac_erase"

def acEraseBody : LNIRCode :=
  .letBind 3 .i64 (.call "lean_native_ctor_tag" [lv] .i64) <|
  .letBind 4 .i1 (.scalar (.binOp .eq (.var 3) (.constU64 0))) <|
  .ite 4 .unreachable <|
  .letBind 5 .i1 (.isExclusive lv) <|
  .ite 5 (
    .letBind 6 .i64 (.ctorGetObj lv 0) <|
    .letBind 7 .i1 (.scalar (.binOp .eq (.var 6) (.var kv))) <|
    .ite 7 (
      .letBind 8 .taggedPtr (.ctorGetObj lv 1) <|
      .letBind 9 .taggedPtr (.ctorGetObj lv 2) <|
      .letBind 10 .i64 (.call "lean_native_del_obj" [lv] .i64) <|
      .letBind 11 .taggedPtr (.mkTuple [9, 8]) (.ret 11))
    (.letBind 12 .taggedPtr (.ctorGetObj lv 2) <|
      .letBind 13 .taggedPtr (.call acEraseName [12, kv] .taggedPtr) <|
      .letBind 14 .taggedPtr (.projTuple 13 0) <|
      .letBind 15 .taggedPtr (.projTuple 13 1) <|
      .letBind 16 .i64 (.scalar (.constU64 2)) <|
      .letBind 17 .i64 (.call "lean_native_ctor_set" [lv, 16, 14] .i64) <|
      .letBind 18 .taggedPtr (.mkTuple [lv, 15]) (.ret 18)))
  .unreachable

def acEraseDecl : LNIRDecl :=
  { name := acEraseName
    params := [⟨lv, "l", .taggedPtr, false⟩, ⟨kv, "k", .i64, false⟩]
    retTy := .taggedPtr, body := acEraseBody }

/-! ## Borrowed `AssocList.length` (the trip count of the `expand` relink loop) -/

def acLenName : String := "hm_ac_len"

def acLenBody : LNIRCode :=
  .letBind 2 .i64 (.call "lean_native_ctor_tag" [lv] .i64) <|
  .letBind 3 .i1 (.scalar (.binOp .eq (.var 2) (.constU64 0))) <|
  .ite 3 (.letBind 4 .i64 (.scalar (.constU64 0)) (.ret 4)) <|
  .letBind 5 .taggedPtr (.ctorGetObj lv 2) <|
  .letBind 6 .i64 (.call acLenName [5] .i64) <|
  .letBind 7 .i64 (.scalar (.binOp .add (.var 6) (.constU64 1))) (.ret 7)

def acLenDecl : LNIRDecl :=
  { name := acLenName, params := [⟨lv, "l", .taggedPtr, true⟩], retTy := .i64, body := acLenBody }

/-- The (self-recursive) HashMap helper module (`hm_ac_len` last: earlier lookups are unchanged). -/
def hmDecls : List LNIRDecl := [acContainsDecl, acGetDecl, acSetDecl, acEraseDecl, acLenDecl]

/-! ## `Raw₀.contains` / `Raw₀.Const.get?` on `UInt64` keys

Inputs `bkts` (the `buckets` array, borrowed) and `key`; `hash k = k` so `hsh := key`. -/

def key : VarId := 6
def res : VarId := 7

def lookupWith (ie : ScalarExpr) (fn : String) (retTy : LNIRType) : LNIRCode :=
  .letBind hsh .i64 (.scalar (.var key)) <|
  bucketThen ie (.letBind res retTy (.call fn [bkt, key] retTy) (.ret res))

def containsCode : LNIRCode := lookupWith idxExpr acContainsName .i1
def getCode : LNIRCode := lookupWith idxExpr acGetName .taggedPtr

/-! ## `Raw₀.insert` on `UInt64` keys (slice 3: key absent, no resize)

Inputs: `bkts` (the owned `buckets` array), `szv` (the boxed `Nat` size), `key`, `val` (owned);
i.e. the caller has already projected `m.size` / `m.buckets` and passes ownership of `buckets`.
Output: a fresh `Raw` cell (tag `0`, fields `[lean_box size', buckets']`).

Path, mirroring `Std.DHashMap.Internal.Raw₀.insert`:
1. bucket selection (`bucketThen`), then the borrowed `contains` walk;
2. `s' := lean_unbox(szv) + bump`, with a **fail-closed** guard `s' ≤ sizeCap arch`
   (`= min LEAN_MAX_SMALL_NAT 2^61`: `lean_box s'` stays a valid scalar and `s' * 4` cannot wrap);
3. the resize test `numBucketsForCapacity s' = s' * 4 / 3 ≤ buckets.size`;
4. `lean_inc(bkt)`; `cell := cons key val bkt`; `buckets' := lean_array_fset(bkts, idx, cell)`
   (in place when `buckets` is unique; the `fset`'s `lean_dec` of the old slot cancels the inc);
5. `Raw.mk (lean_box s') buckets'`.

Key present (`replace`, `replaceCode`): `lean_is_exclusive(buckets)` (else fail closed), the
in-place `hm_ac_set` walk, `Raw.mk szv buckets` (the size is unchanged), then `lean_dec` of the
replaced value.

Resize (`expandIfNecessary`, test failed): the same commit, then `expandThen` on the stored
array (below). The over-cap branch is **not lowered**: it fails closed (`unreachable`). -/

def val : VarId := 8
def szv : VarId := 9

/-- Largest size the scalar path accepts: `min LEAN_MAX_SMALL_NAT 2^61`. -/
def sizeCap (arch : TargetArch) : Nat := min (maxSmallNat arch) (2 ^ 61)

/-- Step 4: cons the new cell onto the bucket, store it (array `12`), box `s'` (`16`), then `k`. -/
def commitThen (k : LNIRCode) : LNIRCode :=
  .incRef bkt 1 <|
  .letBind 11 .objPtr (.allocCtor 1 [key, val, bkt] []) <|
  .letBind 12 .objPtr (lowerArrCall .fset [bkts, idxB, 11]) <|
  .letBind 16 .taggedPtr (.scalar (.binOp .bitOr (.binOp .shl (.var 13) (.constU64 1))
    (.constU64 1))) k

/-- Step 5: `Raw.mk (lean_box s') b`. -/
def rawMk (b : VarId) : LNIRCode := .letBind 17 .objPtr (.allocCtor 0 [16, b] []) (.ret 17)

def commitCode : LNIRCode := commitThen (rawMk 12)

/-! ## `expand` (`Std.DHashMap.Internal.expand`, pinned `Defs.lean:182-203`)

On the exclusive array `12` (`n` buckets), over the A1 entries only (no `lean_mk_array`):

1. `fill`: `lean_mk_empty_array`, then `2n` × `lean_array_push(_, lean_box(0))`
   (`Array.replicate (n * 2) .nil`; `propagateMark` is the identity on the heap);
2. `go`: for `i < n` (`seqFor`, accumulator the pair `(source, target)`): detach
   `source[i]` (`lean_inc`, `lean_array_fset(source, i, lean_box(0))`), then `es.foldl reinsertAux`
   as a `seqFor` over `hm_ac_len es` cells: each exclusive cell `c = cons k v t` is relinked
   **in place** onto `target[mkIdx (2n) k]` (`lean_inc` of the old target bucket,
   `lean_ctor_set(c, 2, _)`, `lean_array_fset(target, j, c)`); a shared cell fails closed;
3. `lean_dec(source)` (every slot is `lean_box(0)` by then) and continue with `k` on `30 := target`.

The relink reuses the visited cells (Lean's reset/reuse of the unique chain). Abstract bucket
contents and order agree with `Std`; physical heap observations differ: allocation identity, and
the pushed target's capacity (`expandCap` growth, e.g. 8 → 16 buckets gives capacity 30). -/

/-- One relink step: accumulator `50 = (target, cell)`; `bucketThen` selects `target[mkIdx k]`. -/
def relinkStep : LNIRCode :=
  .letBind bkts .objPtr (.projTuple 50 0) <|
  .letBind 53 .taggedPtr (.projTuple 50 1) <|
  .letBind 54 .i1 (.isExclusive 53) <|
  .ite 54 (
    .letBind hsh .i64 (.ctorGetObj 53 0) <|
    bucketThen idxExpr <|
    .incRef bkt 1 <|
    .letBind 55 .taggedPtr (.ctorGetObj 53 2) <|
    .letBind 56 .i64 (.scalar (.constU64 2)) <|
    .letBind 57 .i64 (.call "lean_native_ctor_set" [53, 56, bkt] .i64) <|
    .letBind 58 .objPtr (lowerArrCall .fset [bkts, idxB, 53]) <|
    .letBind 59 .taggedPtr (.mkTuple [58, 55]) (.ret 59))
  .unreachable

/-- One `go` step on source bucket `39`: accumulator `40 = (source, target)`. -/
def moveStep : LNIRCode :=
  .letBind bkts .objPtr (.projTuple 40 0) <|
  .letBind 44 .objPtr (.projTuple 40 1) <|
  .letBind idx .usize (.scalar (.var 39)) <|
  .letBind idxB .taggedPtr (.scalar boxIdxExpr) <|
  .letBind bkt .taggedPtr (lowerArrCall .fgetBorrowed [bkts, idxB]) <|
  .incRef bkt 1 <|
  .letBind 45 .taggedPtr (.allocCtor 0 [] []) <|
  .letBind 46 .objPtr (lowerArrCall .fset [bkts, idxB, 45]) <|
  .letBind 47 .i64 (.call acLenName [bkt] .i64) <|
  .letBind 48 .taggedPtr (.mkTuple [44, bkt]) <|
  .seqFor 49 34 47 50 48 .taggedPtr relinkStep <|
  .letBind 51 .objPtr (.projTuple 50 0) <|
  .letBind 52 .taggedPtr (.mkTuple [46, 51]) (.ret 52)

/-- `fill` step: push one `AssocList.nil` onto the accumulator array `37`. -/
def fillStep : LNIRCode :=
  .letBind 42 .taggedPtr (.allocCtor 0 [] []) <|
  .letBind 43 .objPtr (lowerArrCall .push [37, 42]) (.ret 43)

/-- `expand` of the exclusive array `12` into `30`, then `k`. -/
def expandThen (k : LNIRCode) : LNIRCode :=
  .letBind 31 .taggedPtr (lowerArrCall .getSize [12]) <|
  .letBind 32 .i64 (.scalar (.binOp .shr (.var 31) (.constU64 1))) <|
  .letBind 33 .i64 (.scalar (.binOp .shl (.var 32) (.constU64 1))) <|
  .letBind 34 .i64 (.scalar (.constU64 0)) <|
  .letBind 35 .objPtr (lowerArrCall .mkEmpty []) <|
  .seqFor 36 34 33 37 35 .objPtr fillStep <|
  .letBind 38 .taggedPtr (.mkTuple [12, 37]) <|
  .seqFor 39 34 32 40 38 .taggedPtr moveStep <|
  .letBind 41 .objPtr (.projTuple 40 0) <|
  .letBind 30 .objPtr (.projTuple 40 1) <|
  .decRef 41 1 k

/-- Resize branch: commit, then `expand`, then `Raw.mk (lean_box s') buckets'`. -/
def resizeCode : LNIRCode := commitThen (expandThen (rawMk 30))

/-- Key-present branch: exclusive array check, in-place replace, `Raw.mk szv buckets`, release
of the old value (`22`). -/
def replaceCode : LNIRCode :=
  .letBind 24 .i1 (.isExclusive bkts) <|
  .ite 24 (
    .letBind 22 .taggedPtr (.call acSetName [bkt, key, val] .taggedPtr) <|
    .letBind 23 .objPtr (.allocCtor 0 [szv, bkts] []) <|
    .decRef 22 1 (.ret 23))
  .unreachable

/-- `insert` with size cap `cap` and size increment `bump` (`1` is `Std`; `0` is the A2 mutant
"insert drops the size increment", which must be killed). -/
def insertWith (cap bump : UInt64) : LNIRCode :=
  .letBind hsh .i64 (.scalar (.var key)) <|
  bucketThen idxExpr <|
  .letBind 10 .i1 (.call acContainsName [bkt, key] .i1) <|
  .ite 10 replaceCode <|
  .letBind 13 .i64 (.scalar (.binOp .add (.binOp .shr (.var szv) (.constU64 1)) (.constU64 bump))) <|
  .letBind 15 .i1 (.scalar (.binOp .le (.var 13) (.constU64 cap))) <|
  .ite 15 (
    .letBind 18 .i64 (.scalar (.binOp .div (.binOp .mul (.var 13) (.constU64 4)) (.constU64 3))) <|
    .letBind 19 .i1 (.scalar (.binOp .le (.var 18) (.binOp .shr (.var sz) (.constU64 1)))) <|
    .ite 19 commitCode resizeCode)
  .unreachable

def insertCode (arch : TargetArch) : LNIRCode := insertWith (sizeCap arch).toUInt64 1

/-- Mutant: `insert` drops the size increment (`size' := size`). Must be killed. -/
def mutantInsertNoBump (arch : TargetArch) : LNIRCode := insertWith (sizeCap arch).toUInt64 0

/-- `Raw.size` (field `0`, borrowed boxed `Nat`) of the map cell `mv`. -/
def mv : VarId := 20
def sizeCode : LNIRCode := .letBind 21 .taggedPtr (.ctorGetObj mv 0) (.ret 21)

/-- Consume the owned `Raw` cell `mv`, then run `k` on its fields: when exclusive, its size and
bucket array are *moved* into `szv` / `bkts` (no `lean_inc`) and only the shell is freed
(`lean_del_object`), so `k` owns the array. A shared cell fails closed. -/
def takeThen (k : LNIRCode) : LNIRCode :=
  .letBind 60 .i1 (.isExclusive mv) <|
  .ite 60 (
    .letBind szv .taggedPtr (.ctorGetObj mv 0) <|
    .letBind bkts .objPtr (.ctorGetObj mv 1) <|
    .letBind 61 .i64 (.call "lean_native_del_obj" [mv] .i64) k)
  .unreachable

/-! ## `Raw₀.erase` on `UInt64` keys

Inputs as for `insert` (owned `bkts`, boxed size `szv`, `key`); output a fresh `Raw` cell.
Mirroring `Std.DHashMap.Internal.Raw₀.erase`:

* key absent: `Raw.mk szv buckets` (the map is unchanged);
* key present: `lean_is_exclusive(buckets)` (else fail closed), then `Std`'s detach
  `buckets.uset i .nil` (`lean_inc(bkt)`; `lean_array_fset(bkts, i, lean_box(0))`, whose
  `lean_dec` of the old slot cancels the inc, so the chain is unique), the in-place `hm_ac_erase`
  walk, `lean_array_fset(_, i, chain')`, the size `lean_box(size - 1)` (`Nat` truncated: `szv`
  itself when `size = 0`, else `szv - 2`), `Raw.mk`, and finally `lean_dec` of the removed value. -/

/-- `lean_box(lean_unbox(szv) - 1)` with `Nat` truncation, on the boxed word. -/
def predBoxExpr : ScalarExpr :=
  .select (.binOp .eq (.var szv) (.constU64 1)) (.var szv) (.binOp .sub (.var szv) (.constU64 2))

/-- Key-present branch of `erase`, parameterised by the new boxed size expression `se`. -/
def eraseHitWith (se : ScalarExpr) : LNIRCode :=
  .letBind 24 .i1 (.isExclusive bkts) <|
  .ite 24 (
    .incRef bkt 1 <|
    .letBind 25 .taggedPtr (.allocCtor 0 [] []) <|
    .letBind 26 .objPtr (lowerArrCall .fset [bkts, idxB, 25]) <|
    .letBind 27 .taggedPtr (.call acEraseName [bkt, key] .taggedPtr) <|
    .letBind 28 .taggedPtr (.projTuple 27 0) <|
    .letBind 22 .taggedPtr (.projTuple 27 1) <|
    .letBind 29 .objPtr (lowerArrCall .fset [26, idxB, 28]) <|
    .letBind 16 .taggedPtr (.scalar se) <|
    .letBind 23 .objPtr (.allocCtor 0 [16, 29] []) <|
    .decRef 22 1 (.ret 23))
  .unreachable

def eraseWith (hit : LNIRCode) : LNIRCode :=
  .letBind hsh .i64 (.scalar (.var key)) <|
  bucketThen idxExpr <|
  .letBind 10 .i1 (.call acContainsName [bkt, key] .i1) <|
  .ite 10 hit <|
  .letBind 23 .objPtr (.allocCtor 0 [szv, bkts] []) (.ret 23)

def eraseCode : LNIRCode := eraseWith (eraseHitWith predBoxExpr)

/-- Mutant: `erase` keeps the size (`size' := size`). Must be killed. -/
def mutantEraseNoDec : LNIRCode := eraseWith (eraseHitWith (.var szv))

end LeanNative.Runtime.HashMap
