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

Scope of this slice: the bucket-selection step only. `AssocList` traversal, `insert` / `erase` /
`size` / resize, and bucket COW are listed as remaining gaps in
`LeanNative.Proofs.H3.HashMapSoundness`.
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

/-- `buckets[mkIdx buckets.size _ hash]` (borrowed), parameterised by the index expression. -/
def bucketGetWith (ie : ScalarExpr) : LNIRCode :=
  .letBind sz .taggedPtr (lowerArrCall .getSize [bkts]) <|
  .letBind idx .usize (.scalar ie) <|
  .letBind idxB .taggedPtr (.scalar boxIdxExpr) <|
  .letBind bkt .taggedPtr (lowerArrCall .fgetBorrowed [bkts, idxB]) (.ret bkt)

def bucketGetCode : LNIRCode := bucketGetWith idxExpr

def mutantBucketGetCode : LNIRCode := bucketGetWith mutantIdxExpr

end LeanNative.Runtime.HashMap
