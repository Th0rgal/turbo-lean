import LeanNative.Runtime.RuntimeTable
import LeanNative.Runtime.CShim

/-!
# H3.2-N1 `Nat` runtime representation, tagged/GMP invariants, and `RuntimeTable` entries

Formal model of Lean 4's tagged-scalar / `LeanMPZ` representation of arbitrary-precision `Nat`
values (`include/lean/lean.h`, v4.36.0, lines 120, 361–363, 1670–1831; `docs/H3_RUNTIME_OBJECTS.md`
§3.1) directly over `LeanNative.Semantics.Val` and `LeanNative.Semantics.HeapState`:

* **Small `Nat`** (`n ≤ maxSmallNat arch`, where `maxSmallNat` is `2^63 - 1` on LP64 and
  `2^31 - 1` on ILP32): encoded as a tagged immediate `.u64 ((n <<< 1) ||| 1)` (`lean_box`).
  No heap allocation occurs, `Val.owns` is `false`, and RC operations are no-ops.
* **Big `Nat`** (`n > maxSmallNat arch`): boxed as `.objPtr objId` pointing to a live
  `HeapObj` in `HeapState` with `tag = leanMPZTag` (`250`), `objFields = []` (zero owning
  edges), and `scalarFields` holding canonical little-endian base-`2^64` GMP limbs.
* **Runtime entries (`NatRtSym`)**: closed enumeration of the 9 H3.2-N1 `lean_nat_*` ABI
  functions (`succ`, `add`, `sub`, `mul`, `div`, `mod`, `dec_eq`, `dec_lt`, `dec_le`).
  Every entry borrows all arguments (`b_lean_obj_arg`), mirrors the `lean.h` scalar fast path
  and `lean_nat_big_*` slow path, and extends `leanRuntimeTable` disjointly.
* **Big-`Nat` literal codec**: decimal codec (`encodeNatDec` / `decodeNatDec?`) modeling
  `lean_cstr_to_nat` / `lean_native_rt_nat_lit_*` for literals above `maxSmallNat arch`.

All proofs live in `LeanNative.Proofs.H3.NatSoundness` so `audit-spec --policy strict-proofs`
sees zero `inductive` declarations inside `Proofs/`.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## Architecture thresholds & `lean.h` constants (`v4.36.0`) -/

/-- `LeanMaxCtorTag` (`lean.h:101`): maximum ordinary constructor tag (`0..243`). -/
def leanMaxCtorTag : Nat := 243

/-- `LeanMPZ` (`lean.h:108`): heap object tag for arbitrary-precision boxed `Nat`s. -/
def leanMPZTag : Nat := 250

/-- Pointer / `size_t` width in bits for `arch` (`32` for ILP32, `64` for LP64). -/
def wordBits (arch : TargetArch) : Nat :=
  if arch.isILP32 then 32 else 64

/-- `2 ^ wordBits arch` (`SIZE_MAX + 1`). -/
def sizeMod (arch : TargetArch) : Nat :=
  2 ^ wordBits arch

/-- `SIZE_MAX` for `arch`: `2^32 - 1` on ILP32, `2^64 - 1` on LP64. -/
def sizeMax (arch : TargetArch) : Nat :=
  sizeMod arch - 1

/-- `LEAN_MAX_SMALL_NAT = SIZE_MAX >> 1` (`lean.h:1615`):
    `2^63 - 1` on LP64 and `2^31 - 1` on ILP32. -/
def maxSmallNat (arch : TargetArch) : Nat :=
  sizeMax arch / 2

/-- Decidable small-vs-big classification for a mathematical `Nat`. -/
def isSmallNat (arch : TargetArch) (n : Nat) : Bool :=
  decide (n ≤ maxSmallNat arch)

/-! ## Tagged scalar word encoding (`lean_box` / `lean_unbox` / `lean_is_scalar`) -/

/-- `lean_box(n)` (`lean.h:349`): `((size_t)(n) << 1) | 1`. -/
def tagSmallWord (n : Nat) : UInt64 :=
  (n.toUInt64 <<< 1) ||| 1

/-- `lean_unbox(o)` (`lean.h:350`): `(size_t)(o) >> 1`. -/
def untagSmallWord (w : UInt64) : Nat :=
  (w >>> 1).toNat

/-- `lean_is_scalar(o)` (`lean.h:348`): `((size_t)(o) & 1) == 1`. -/
def isTaggedScalarWord (w : UInt64) : Bool :=
  (w &&& 1) == 1

/-- Valid tagged small-`Nat` word on `arch`: low tag bit is `1`, unboxed payload is
    `≤ maxSmallNat arch`, and the tagged word fits in `size_t` (`≤ sizeMax arch`). -/
def isValidSmallWordBool (arch : TargetArch) (w : UInt64) : Bool :=
  isTaggedScalarWord w && decide (untagSmallWord w ≤ maxSmallNat arch) &&
    decide (w.toNat ≤ sizeMax arch)

/-- Propositional form of `isValidSmallWordBool`. -/
def IsValidSmallWord (arch : TargetArch) (w : UInt64) : Prop :=
  isTaggedScalarWord w = true ∧ untagSmallWord w ≤ maxSmallNat arch ∧ w.toNat ≤ sizeMax arch

/-! ## Base-`2^64` GMP limb representation (`LeanMPZ`) -/

/-- Base of each 64-bit GMP limb word (`2^64`). -/
def limbBase : Nat := 2 ^ 64

/-- Evaluate little-endian base-`2^64` GMP limbs to their mathematical `Nat`. -/
def limbsToNat : List UInt64 → Nat
  | [] => 0
  | l :: ls => l.toNat + limbBase * limbsToNat ls

/-- Decompose a mathematical `Nat` into canonical little-endian base-`2^64` limbs. -/
def natToLimbs (n : Nat) : List UInt64 :=
  if _h : n = 0 then []
  else UInt64.ofNat (n % limbBase) :: natToLimbs (n / limbBase)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide : 1 < limbBase)

/-- Canonical limb invariant: no trailing zero limb (unique normal form). -/
def CanonicalLimbs : List UInt64 → Prop
  | [] => True
  | [l] => l ≠ 0
  | _ :: l' :: ls => CanonicalLimbs (l' :: ls)

/-- Decidable check for `CanonicalLimbs`. -/
def canonicalLimbsBool : List UInt64 → Bool
  | [] => true
  | [l] => l != 0
  | _ :: l' :: ls => canonicalLimbsBool (l' :: ls)

/-- Extract `UInt64` limb words from `HeapObj.scalarFields`. -/
def extractLimbs? : List Val → Option (List UInt64)
  | [] => some []
  | .u64 w :: rest => (extractLimbs? rest).map (w :: ·)
  | _ :: _ => none

/-! ## Heap framing invariants over `Value.lean`'s `HeapState` -/

/-- Every object ID in `refCounts` (`isObj = true`) and `heapObjs` is bounded by `st.nextId`.
    Maintained by `HeapState.empty` and `HeapState.allocHeapCtor`. -/
def HeapIdsBounded (st : HeapState) : Prop :=
  (∀ isObj id rc, (isObj, id, rc) ∈ st.refCounts → isObj = true → id ≤ st.nextId) ∧
  (∀ o, o ∈ st.heapObjs → o.id ≤ st.nextId)

/-- Monotonic heap extension: `st'` preserves all previously live heap objects and their
    reference counts, and does not decrease `nextId`. -/
def HeapExtends (st st' : HeapState) : Prop :=
  st.nextId ≤ st'.nextId ∧
  (∀ id, st.getObjRefCount id ≠ 0 → st'.getObjRefCount id = st.getObjRefCount id) ∧
  (∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o)

/-- Reflexivity of `HeapExtends`. -/
theorem heapExtends_refl (st : HeapState) : HeapExtends st st :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h⟩

/-! ## Representation invariant, encoding, and decoding (`Val` ↔ `Nat`) -/

/-- Core H3.2-N1 representation invariant: `v` in heap `st` represents the mathematical
    natural number `n` on target architecture `arch`.
    - Small `Nat` (`n ≤ maxSmallNat arch`): unallocated tagged scalar `.u64 (tagSmallWord n)`.
    - Big `Nat` (`n > maxSmallNat arch`): live `LeanMPZ` heap object (`tag = 250`,
      `objFields = []`, canonical little-endian limbs summing to `n`). -/
def ValRepresentsNat (arch : TargetArch) (st : HeapState) (v : Val) (n : Nat) : Prop :=
  if n ≤ maxSmallNat arch then
    v = .u64 (tagSmallWord n)
  else
    ∃ objId o limbs,
      v = .objPtr objId ∧
      st.liveHeapObj objId = .ok o ∧
      o.tag = leanMPZTag ∧
      o.objFields = [] ∧
      o.scalarFields = limbs.map Val.u64 ∧
      CanonicalLimbs limbs ∧
      limbsToNat limbs = n

/-- Encode a mathematical `Nat` into its runtime representation on `arch`:
    tags small values without allocating, or allocates a canonical `LeanMPZ` cell. -/
def encodeNat (arch : TargetArch) (st : HeapState) (n : Nat) : Val × HeapState :=
  if n ≤ maxSmallNat arch then
    (.u64 (tagSmallWord n), st)
  else
    let (objId, st') := st.allocHeapCtor leanMPZTag [] ((natToLimbs n).map Val.u64)
    (.objPtr objId, st')

/-- Decode a runtime `Val` in `st` to its mathematical `Nat`, rejecting malformed tags,
    unboxed non-scalars, freed pointers, non-MPZ heap objects, or non-canonical limbs. -/
def decodeNat (arch : TargetArch) (st : HeapState) (v : Val) : Except UBError Nat :=
  match v with
  | .u64 w =>
    if isValidSmallWordBool arch w then
      .ok (untagSmallWord w)
    else
      .error (.typeError "decodeNat: invalid tagged small-Nat word")
  | .objPtr objId =>
    match st.liveHeapObj objId with
    | .error err => .error err
    | .ok o =>
      if o.tag != leanMPZTag then
        .error (.typeError "decodeNat: heap object is not LeanMPZ")
      else if !o.objFields.isEmpty then
        .error (.typeError "decodeNat: LeanMPZ object must have no objFields")
      else
        match extractLimbs? o.scalarFields with
        | none => .error (.typeError "decodeNat: LeanMPZ scalarFields must be u64 limbs")
        | some limbs =>
          if !canonicalLimbsBool limbs then
            .error (.typeError "decodeNat: non-canonical LeanMPZ limbs")
          else
            let n := limbsToNat limbs
            if n ≤ maxSmallNat arch then
              .error (.typeError "decodeNat: boxed LeanMPZ value fits in small Nat")
            else
              .ok n
  | _ => .error (.typeError "decodeNat: expected tagged scalar or LeanMPZ objPtr")

/-! ## `lean_nat_*` reference semantics (scalar fast path + `lean_nat_big_*` slow path) -/

/-- `lean_nat_succ` (`lean.h:1651-1656`): fast path unboxes scalar and calls `lean_usize_to_nat(n + 1)`. -/
def rtNatSucc (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v] =>
    match v with
    | .u64 w =>
      if isValidSmallWordBool arch w then
        .ok (encodeNat arch st (untagSmallWord w + 1))
      else
        .error (.typeError "lean_nat_succ: invalid tagged scalar")
    | _ =>
      (decodeNat arch st v).map fun a => encodeNat arch st (a + 1)
  | _ => .error (.typeError "lean_nat_succ expects 1 argument")

/-- `lean_nat_add` (`lean.h:1658-1663`): scalar fast path adds unboxed `size_t` values without
    wrapping (`2 * maxSmallNat < 2^wordBits`) and promotes to `LeanMPZ` iff sum exceeds `maxSmallNat`. -/
def rtNatAdd (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match v1, v2 with
    | .u64 w1, .u64 w2 =>
      if isValidSmallWordBool arch w1 && isValidSmallWordBool arch w2 then
        let n1 := untagSmallWord w1
        let n2 := untagSmallWord w2
        .ok (encodeNat arch st (n1 + n2))
      else
        .error (.typeError "lean_nat_add: invalid tagged scalar")
    | _, _ =>
      match decodeNat arch st v1, decodeNat arch st v2 with
      | .ok a, .ok b => .ok (encodeNat arch st (a + b))
      | .error e, _ => .error e
      | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_add expects 2 arguments")

/-- `lean_nat_sub` (`lean.h:1665-1676`): saturating subtraction (`a < b → 0`); scalar fast path
    never allocates; slow path demotes big→small when `a - b ≤ maxSmallNat arch`. -/
def rtNatSub (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match v1, v2 with
    | .u64 w1, .u64 w2 =>
      if isValidSmallWordBool arch w1 && isValidSmallWordBool arch w2 then
        let n1 := untagSmallWord w1
        let n2 := untagSmallWord w2
        if n1 < n2 then .ok (.u64 (tagSmallWord 0), st)
        else .ok (.u64 (tagSmallWord (n1 - n2)), st)
      else
        .error (.typeError "lean_nat_sub: invalid tagged scalar")
    | _, _ =>
      match decodeNat arch st v1, decodeNat arch st v2 with
      | .ok a, .ok b => .ok (encodeNat arch st (a - b))
      | .error e, _ => .error e
      | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_sub expects 2 arguments")

/-- `lean_nat_mul` (`lean.h:1678-1692`): scalar fast path uses the exact C overflow guard
    `r = (n1 * n2) mod 2^W; r ≤ maxSmallNat && r / n1 == n2`, falling back to `lean_nat_overflow_mul`. -/
def rtNatMul (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match v1, v2 with
    | .u64 w1, .u64 w2 =>
      if isValidSmallWordBool arch w1 && isValidSmallWordBool arch w2 then
        let n1 := untagSmallWord w1
        if n1 == 0 then
          .ok (.u64 w1, st)
        else
          let n2 := untagSmallWord w2
          let r := (n1 * n2) % sizeMod arch
          if r ≤ maxSmallNat arch && r / n1 == n2 then
            .ok (.u64 (tagSmallWord r), st)
          else
            .ok (encodeNat arch st (n1 * n2))
      else
        .error (.typeError "lean_nat_mul: invalid tagged scalar")
    | _, _ =>
      match decodeNat arch st v1, decodeNat arch st v2 with
      | .ok a, .ok b => .ok (encodeNat arch st (a * b))
      | .error e, _ => .error e
      | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_mul expects 2 arguments")

/-- `lean_nat_div` (`lean.h:1694-1705`): total division with `n / 0 = 0`; scalar fast path never allocates. -/
def rtNatDiv (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match v1, v2 with
    | .u64 w1, .u64 w2 =>
      if isValidSmallWordBool arch w1 && isValidSmallWordBool arch w2 then
        let n1 := untagSmallWord w1
        let n2 := untagSmallWord w2
        if n2 == 0 then .ok (.u64 (tagSmallWord 0), st)
        else .ok (.u64 (tagSmallWord (n1 / n2)), st)
      else
        .error (.typeError "lean_nat_div: invalid tagged scalar")
    | _, _ =>
      match decodeNat arch st v1, decodeNat arch st v2 with
      | .ok a, .ok b => .ok (encodeNat arch st (a / b))
      | .error e, _ => .error e
      | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_div expects 2 arguments")

/-- `lean_nat_mod` (`lean.h:1721-1731`): total remainder with `n % 0 = n`; scalar fast path never allocates. -/
def rtNatMod (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match v1, v2 with
    | .u64 w1, .u64 w2 =>
      if isValidSmallWordBool arch w1 && isValidSmallWordBool arch w2 then
        let n1 := untagSmallWord w1
        let n2 := untagSmallWord w2
        if n2 == 0 then .ok (.u64 (tagSmallWord n1), st)
        else .ok (.u64 (tagSmallWord (n1 % n2)), st)
      else
        .error (.typeError "lean_nat_mod: invalid tagged scalar")
    | _, _ =>
      match decodeNat arch st v1, decodeNat arch st v2 with
      | .ok a, .ok b => .ok (encodeNat arch st (a % b))
      | .error e, _ => .error e
      | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_mod expects 2 arguments")

/-- `lean_nat_dec_eq` (`lean.h:1733-1744`): scalar fast path compares tagged words directly (`w1 == w2`). -/
def rtNatDecEq (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match v1, v2 with
    | .u64 w1, .u64 w2 =>
      if isValidSmallWordBool arch w1 && isValidSmallWordBool arch w2 then
        .ok (.bool (w1 == w2), st)
      else
        .error (.typeError "lean_nat_dec_eq: invalid tagged scalar")
    | _, _ =>
      match decodeNat arch st v1, decodeNat arch st v2 with
      | .ok a, .ok b => .ok (.bool (a == b), st)
      | .error e, _ => .error e
      | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_dec_eq expects 2 arguments")

/-- `lean_nat_dec_lt` (`lean.h:1765-1776`): scalar fast path compares tagged words directly (`w1 < w2`). -/
def rtNatDecLt (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match v1, v2 with
    | .u64 w1, .u64 w2 =>
      if isValidSmallWordBool arch w1 && isValidSmallWordBool arch w2 then
        .ok (.bool (decide (w1 < w2)), st)
      else
        .error (.typeError "lean_nat_dec_lt: invalid tagged scalar")
    | _, _ =>
      match decodeNat arch st v1, decodeNat arch st v2 with
      | .ok a, .ok b => .ok (.bool (decide (a < b)), st)
      | .error e, _ => .error e
      | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_dec_lt expects 2 arguments")

/-- `lean_nat_dec_le` (`lean.h:1750-1761`): scalar fast path compares tagged words directly (`w1 ≤ w2`). -/
def rtNatDecLe (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match v1, v2 with
    | .u64 w1, .u64 w2 =>
      if isValidSmallWordBool arch w1 && isValidSmallWordBool arch w2 then
        .ok (.bool (decide (w1 ≤ w2)), st)
      else
        .error (.typeError "lean_nat_dec_le: invalid tagged scalar")
    | _, _ =>
      match decodeNat arch st v1, decodeNat arch st v2 with
      | .ok a, .ok b => .ok (.bool (decide (a ≤ b)), st)
      | .error e, _ => .error e
      | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_dec_le expects 2 arguments")

/-! ## H3.2-N3 bitwise `lean_nat_*` entries (`lean.h:1780-1820`) -/

/-- Shared shape of the H3.2-N3 bitwise entries: on two valid tagged scalars, the `lean.h` fast path
    computes `fast n1 n2` on the unboxed words; otherwise both arguments are decoded and the
    `lean_nat_big_*` slow path returns `slow a b`. Both arguments are borrowed, and the result is
    an owned `Nat` (tagged when it fits, a fresh `LeanMPZ` cell otherwise). -/
def rtNatBin (arch : TargetArch) (name : String) (fast slow : Nat → Nat → Nat) : FnSem :=
  fun args st =>
  match args with
  | [v1, v2] =>
    match v1, v2 with
    | .u64 w1, .u64 w2 =>
      if isValidSmallWordBool arch w1 && isValidSmallWordBool arch w2 then
        .ok (encodeNat arch st (fast (untagSmallWord w1) (untagSmallWord w2)))
      else
        .error (.typeError s!"{name}: invalid tagged scalar")
    | _, _ =>
      match decodeNat arch st v1, decodeNat arch st v2 with
      | .ok a, .ok b => .ok (encodeNat arch st (slow a b))
      | .error e, _ => .error e
      | .ok _, .error e => .error e
  | _ => .error (.typeError s!"{name} expects 2 arguments")

/-- `lean_nat_shiftr` scalar fast path (`lean.h:1813-1820`): `s2 < sizeof(size_t)*8 ? s1 >> s2 : 0`.
    A shift by the word width or more yields `0`, never a masked shift. -/
def natShiftrFast (arch : TargetArch) (n1 n2 : Nat) : Nat :=
  if n2 < wordBits arch then n1 >>> n2 else 0

/-- `lean_nat_shiftr` (`lean.h:1813-1820`, slow path `lean_nat_big_shiftr`). -/
def rtNatShiftr (arch : TargetArch) : FnSem :=
  rtNatBin arch "lean_nat_shiftr" (natShiftrFast arch) (· >>> ·)

/-- `lean_nat_shiftl` (`lean.h:1804`, `LEAN_EXPORT`): an exact shift; a result above `maxSmallNat`
    is allocated as an owned `LeanMPZ`, never truncated to a word. -/
def rtNatShiftl (arch : TargetArch) : FnSem :=
  rtNatBin arch "lean_nat_shiftl" (· <<< ·) (· <<< ·)

/-- `lean_nat_land` (`lean.h:1780-1786`, slow path `lean_nat_big_land`). -/
def rtNatLand (arch : TargetArch) : FnSem :=
  rtNatBin arch "lean_nat_land" (· &&& ·) (· &&& ·)

/-- `lean_nat_lor` (`lean.h:1788-1794`, slow path `lean_nat_big_lor`). -/
def rtNatLor (arch : TargetArch) : FnSem :=
  rtNatBin arch "lean_nat_lor" (· ||| ·) (· ||| ·)

/-- `lean_nat_lxor` (`lean.h:1796-1802`, slow path `lean_nat_big_xor`). -/
def rtNatLxor (arch : TargetArch) : FnSem :=
  rtNatBin arch "lean_nat_lxor" (· ^^^ ·) (· ^^^ ·)

/-! ## Closed H3.2-N1/N3 `NatRtSym` enumeration & `RuntimeTable` integration -/

/-- Closed enumeration of the 9 H3.2-N1 and 5 H3.2-N3 `lean_nat_*` ABI entry points. -/
inductive NatRtSym where
  | succ | add | sub | mul | div | mod | decEq | decLt | decLe
  | shiftr | shiftl | land | lor | lxor
  deriving Repr, DecidableEq, Inhabited

namespace NatRtSym

/-- The `lean.h` name without its `lean_` prefix. -/
def stem : NatRtSym → String
  | .succ  => "nat_succ"
  | .add   => "nat_add"
  | .sub   => "nat_sub"
  | .mul   => "nat_mul"
  | .div   => "nat_div"
  | .mod   => "nat_mod"
  | .decEq => "nat_dec_eq"
  | .decLt => "nat_dec_lt"
  | .decLe => "nat_dec_le"
  | .shiftr => "nat_shiftr"
  | .shiftl => "nat_shiftl"
  | .land  => "nat_land"
  | .lor   => "nat_lor"
  | .lxor  => "nat_lxor"

/-- The `lean.h` entry name, e.g. `lean_nat_add`. -/
def sym (r : NatRtSym) : String := "lean_" ++ r.stem

/-- Linkable shim forwarder symbol: `lean_nat_<x>` ↦ `lean_native_rt_nat_<x>`. -/
def shim (r : NatRtSym) : String := "lean_native_rt_" ++ r.stem

/-- `lean.h` (v4.36.0) ABI signature of each `lean_nat_*` entry.
    Every argument is `b_lean_obj_arg` (`.borrowed`). -/
def sig : NatRtSym → AbiSig
  | .succ => ⟨[.borrowed], .owned⟩
  | .add | .sub | .mul | .div | .mod => ⟨[.borrowed, .borrowed], .owned⟩
  | .decEq | .decLt | .decLe => ⟨[.borrowed, .borrowed], .scalar .u8⟩
  | .shiftr | .shiftl | .land | .lor | .lxor => ⟨[.borrowed, .borrowed], .owned⟩

/-- Complete list of H3.2-N1/N3 entries in emission order. -/
def all : List NatRtSym :=
  [.succ, .add, .sub, .mul, .div, .mod, .decEq, .decLt, .decLe, .shiftr, .shiftl, .land, .lor, .lxor]

/-- Lookup a `NatRtSym` by its `lean.h` symbol name. -/
def ofSym? (s : String) : Option NatRtSym :=
  all.find? (·.sym == s)

/-- Reference semantics of a `NatRtSym` parameterized by `TargetArch`. -/
def sem (arch : TargetArch) : NatRtSym → FnSem
  | .succ  => rtNatSucc arch
  | .add   => rtNatAdd arch
  | .sub   => rtNatSub arch
  | .mul   => rtNatMul arch
  | .div   => rtNatDiv arch
  | .mod   => rtNatMod arch
  | .decEq => rtNatDecEq arch
  | .decLt => rtNatDecLt arch
  | .decLe => rtNatDecLe arch
  | .shiftr => rtNatShiftr arch
  | .shiftl => rtNatShiftl arch
  | .land  => rtNatLand arch
  | .lor   => rtNatLor arch
  | .lxor  => rtNatLxor arch

/-- Full `RuntimeEntry` record compatible with `RuntimeTable.lean`. -/
def entry (arch : TargetArch) (r : NatRtSym) : RuntimeEntry :=
  ⟨r.sym, r.shim, r.sig, r.sem arch⟩

/-- C shim prototype head matching `CShim.lean`. -/
def cHead (r : NatRtSym) : String :=
  s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

/-- Forwarded `lean.h` call matching `CShim.lean`. -/
def cCall (r : NatRtSym) : String :=
  s!"{r.sym}({cArgs r.sig.args.length})"

/-- One-line C shim forwarder definition matching `CShim.lean`. -/
def cDef (r : NatRtSym) : String :=
  match r.sig.ret with
  | .void => s!"{r.cHead} \{ {r.cCall}; }"
  | _ => s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py`. -/
def json (r : NatRtSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], " ++
    s!"\"ret\": {q r.sig.ret.cName}}"

end NatRtSym

/-- Closed `RuntimeTable` of the 9 H3.2-N1 `lean_nat_*` operations. -/
def natRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (NatRtSym.ofSym? s).map (NatRtSym.entry arch)

/-- Decidable membership in `natRuntimeTable`. -/
def inNatRuntimeTable (s : String) : Bool :=
  (NatRtSym.ofSym? s).isSome

/-! ## Decimal codec & constant-pool runtime entries for big `Nat` literals (`lean_cstr_to_nat`) -/

/-- Convert a decimal digit `0..9` to its ASCII character. -/
def decDigitChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- Parse a single ASCII decimal digit `'0'..'9'`. -/
def parseDecDigit? : Char → Option Nat
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _ => none

/-- Render a natural number as a non-empty list of ASCII decimal digits (most significant first). -/
def natToDecChars (n : Nat) : List Char :=
  if _h : n < 10 then [decDigitChar n]
  else natToDecChars (n / 10) ++ [decDigitChar (n % 10)]
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

/-- Render a natural number to its canonical decimal string. -/
def encodeNatDec (n : Nat) : String :=
  String.ofList (natToDecChars n)

/-- Left-fold ASCII decimal digits into `acc`. -/
def parseDecCharsAcc (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match parseDecDigit? c with
    | some d => parseDecCharsAcc (acc * 10 + d) cs
    | none => none

/-- Parse a non-empty ASCII decimal string into a `Nat`. -/
def decodeNatDec? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | c :: cs =>
    match parseDecDigit? c with
    | some d => parseDecCharsAcc d cs
    | none => none

/-- Prefix for big-`Nat` literal runtime symbols (backed by `lean_cstr_to_nat` in LLVM). -/
def bigNatLitPrefix : String := "lean_native_rt_nat_lit_"

/-- Deterministic runtime symbol for a big-`Nat` literal `n > maxSmallNat arch`. -/
def bigNatLitSym (n : Nat) : String :=
  bigNatLitPrefix ++ encodeNatDec n

/-- Strip `pre` from `s` if `s` starts with `pre` (list-level, kernel-reducible). -/
def stripPrefixChars : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs => if p == c then stripPrefixChars ps cs else none
  | _ :: _, [] => none

/-- Decode a big-`Nat` literal symbol back to its `Nat` payload. -/
def decodeBigNatLitSym? (s : String) : Option Nat :=
  match stripPrefixChars bigNatLitPrefix.toList s.toList with
  | some rest => decodeNatDec? (String.ofList rest)
  | none => none

/-- Runtime entry for a big-`Nat` literal (`n > maxSmallNat arch`): allocates a `LeanMPZ` cell. -/
def natLitEntry? (arch : TargetArch) (s : String) : Option RuntimeEntry :=
  match decodeBigNatLitSym? s with
  | some n =>
    if n > maxSmallNat arch then
      some
        { sym := s
          shim := s
          sig := ⟨[], .owned⟩
          sem := fun args st =>
            match args with
            | [] => .ok (encodeNat arch st n)
            | _ => .error (.typeError s!"{s} expects 0 arguments") }
    else
      none
  | none => none

/-- Combined H3.2-0 + H3.2-N1 `RuntimeTable` (all `lean_nat_*` ops, big literals, and base entries). -/
def natRuntimeTableFull (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => natRuntimeTable arch s <|> natLitEntry? arch s <|> leanRuntimeTable s

end LeanNative.Runtime
