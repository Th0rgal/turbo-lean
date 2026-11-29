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
`contains` / `get?` lookups (`LeanNative.Proofs.H3.HashMapLookup`). `insert` / `erase` / `size`,
bucket COW and resize are later A2 slices.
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

/-- The (self-recursive) HashMap helper module. -/
def hmDecls : List LNIRDecl := [acContainsDecl, acGetDecl]

/-! ## `Raw₀.contains` / `Raw₀.Const.get?` on `UInt64` keys

Inputs `bkts` (the `buckets` array, borrowed) and `key`; `hash k = k` so `hsh := key`. -/

def key : VarId := 6
def res : VarId := 7

def lookupWith (ie : ScalarExpr) (fn : String) (retTy : LNIRType) : LNIRCode :=
  .letBind hsh .i64 (.scalar (.var key)) <|
  bucketThen ie (.letBind res retTy (.call fn [bkt, key] retTy) (.ret res))

def containsCode : LNIRCode := lookupWith idxExpr acContainsName .i1
def getCode : LNIRCode := lookupWith idxExpr acGetName .taggedPtr

end LeanNative.Runtime.HashMap
