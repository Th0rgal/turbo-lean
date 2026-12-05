import LeanNative.Runtime.CShim
import LeanNative.Runtime.ClosureRuntime
import LeanNative.Runtime.NatLowering

/-!
# H3.2-A1 `Array` runtime entries (`docs/H3_RUNTIME_OBJECTS.md` §3.3)

Arrays of boxed objects: `lean_mk_empty_array`, `lean_array_{get_size,fget,fget_borrowed,
get_borrowed,fset,set,push}` and `lean_copy_expand_array` (pinned `lean.h` / `object.cpp` of
`v4.36.0`).

**Representation.** An `Array α` value is `.objPtr id` of a heap object with the `lean.h` tag
`LeanArray = 246` (never `.sarray`: only `ByteArray`/`FloatArray` are scalar arrays). Its
elements are the object fields (`objFields`, owning edges, so `decRefValsFuel` releases them
without new code) and its single scalar slot is `m_capacity` (`.u64`, `size_t`). `m_size` is
`objFields.length`. `HeapObj.arr?` reads an object back and fails closed unless the tag is `246`,
the scalar payload is one capacity word and `m_size ≤ m_capacity`.

**Copy-on-write.** `copyArr` is `lean_copy_expand_array` (`object.cpp`): an exclusive source
transfers its elements (`memcpy`, shell freed with `setObjRc _ 0`, no element `dec`); a shared
source increments every element (`lean_inc`) and decrements the source once (`lean_dec`). The
copy is the fresh object `nextId + 1` with `rc = 1`. `ensureExclusive` is
`lean_ensure_exclusive_array`: identity at `rc = 1`, else `copyArr` without expansion.

**Entries** (`ArrSym`). `sig` is the `lean.h` prototype (`lean.h:1058-1200`):
* `fget` (`b, b → owned`) returns the element with one fresh reference (`lean_inc`);
  `fget_borrowed` (`b, b → lean_obj_res` in `lean.h:1084`) returns it unchanged (semantically
  borrowed, no `lean_inc`); `get_borrowed` (`b, b, b → lean_object *` in `lean.h:1105`) returns
  it unchanged in bounds (out of bounds: `lean_inc(def)`, the panic returns `def`).
* `fset`/`set` (`owned, b, owned → owned`): `ensureExclusive`, `lean_dec` of the old element,
  store. `set` out of bounds is `lean_array_set_panic`: `lean_dec(v)`, return the array.
* `push` (`owned, owned → owned`): exclusive with spare capacity mutates in place; exclusive and
  full copies with `expand`; shared copies with `expand := cap < 2 * size + 1`. Then
  `m_size + 1`. Capacity expansion that wraps `size_t` (`¬ (c.toNat < c'.toNat)`) fails closed
  with `.arithmeticOverflow` in both `copy_expand_array` and `push`.
* `get_size` returns `lean_box(m_size)` (tagged small `Nat`, fail-closed above
  `LEAN_MAX_SMALL_NAT`). Indices are arch-validated tagged small `Nat`s (`isValidSmallWordBool`).

**Table and evaluation.** `arrayRuntimeTable arch` is the closed lookup, `withArrays arch rt`
extends any table with it, evaluation reuses the R1 rule `evalExprRt` of
`LeanNative.Runtime.NatLowering`, and `lowerArrCall` is the lowering of an `Array` `Init` call.

**Mutants.** `mutantFsetNoCow`, `mutantFgetNoInc`, `mutantPushNoGrow`, `mutantCopyNoInc` and
`mutantFsetNoDec` are the five seeded non-trivial faults refuted by kernel proof in
`LeanNative.Proofs.H3.ArraySoundness`.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Representation -/

/-- `lean.h` `LeanArray`: the `m_tag` of an array of boxed objects. -/
def arrTag : Nat := 246

/-- Elements and `m_capacity` of a well-formed array object (`m_size ≤ m_capacity`). -/
def _root_.LeanNative.Semantics.HeapObj.arr? (o : HeapObj) : Option (List Val × UInt64) :=
  if o.tag = arrTag then
    match o.scalarFields with
    | [.u64 c] => if o.objFields.length ≤ c.toNat then some (o.objFields, c) else none
    | _ => none
  else none

/-- `lean_copy_expand_array` growth: `(cap + 1) * 2` in `size_t`. -/
def expandCap (c : UInt64) : UInt64 := (c + 1) * 2

/-- Every element can be `lean_inc`ed: a non-owning immediate or a live object. -/
def ArrElemsLive (st : HeapState) (es : List Val) : Prop :=
  ∀ v ∈ es, v.owns = false ∨ ∃ id, v = .objPtr id ∧ st.getObjRefCount id ≠ 0

end LeanNative.Runtime

namespace LeanNative.Semantics.HeapState

open LeanNative.Runtime

/-- `lean_alloc_array`: a fresh `rc = 1` array object. -/
def allocArr (st : HeapState) (es : List Val) (c : UInt64) : Nat × HeapState :=
  st.allocHeapCtor arrTag es [.u64 c]

/-- The elements and capacity of live array `id`; `.typeError` if it is not a well-formed array. -/
def readArr (st : HeapState) (id : Nat) : Except UBError (List Val × UInt64) :=
  if st.getObjRefCount id = 0 then .error (.useAfterFree id)
  else match st.findHeapObj id with
    | none => .error (.useAfterFree id)
    | some o => match o.arr? with
      | some r => .ok r
      | none => .error (.typeError "expected a well-formed array object")

/-- Overwrite the elements and capacity of array `id` in place (only after `ensureExclusive`). -/
def writeArr (st : HeapState) (id : Nat) (es : List Val) (c : UInt64) : HeapState :=
  { st with heapObjs := st.heapObjs.map fun o =>
      if o.id == id then { o with objFields := es, scalarFields := [.u64 c] } else o }

end LeanNative.Semantics.HeapState

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Copy-on-write -/

/-- `lean_copy_expand_array a` with target capacity `c'` (`es` are the elements of `a`). -/
def copyArr (st : HeapState) (a : Nat) (es : List Val) (c' : UInt64) :
    Except UBError (Nat × HeapState) :=
  if st.getObjRefCount a = 1 then .ok ((st.setObjRc a 0).allocArr es c')
  else match incRefVals st es with
    | .ok st₁ => .ok ((st₁.setObjRc a (st₁.getObjRefCount a - 1)).allocArr es c')
    | .error e => .error e

/-- `lean_ensure_exclusive_array`: identity at `rc = 1`, else a copy of the same capacity. -/
def ensureExclusive (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) :
    Except UBError (Nat × HeapState) :=
  if st.getObjRefCount a = 1 then .ok (a, st) else copyArr st a es c

/-- `lean_array_uset` after the bounds check: exclusive copy, `lean_dec` the old slot, store. -/
def fsetCore (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) (n : Nat) (v : Val) :
    Except UBError (Val × HeapState) :=
  match ensureExclusive st a es c with
  | .ok (r, st₁) =>
    match decRefVal st₁ (es.getD n .unit) with
    | .ok st₂ => .ok (.objPtr r, st₂.writeArr r (es.set n v) c)
    | .error e => .error e
  | .error e => .error e

/-- The array `lean_array_push` writes into, with its capacity.
Fails closed with `.arithmeticOverflow` if capacity expansion wraps `size_t`. -/
def pushTarget (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) :
    Except UBError (Nat × HeapState × UInt64) :=
  if st.getObjRefCount a = 1 ∧ es.length < c.toNat then .ok (a, st, c)
  else
    let expand := st.getObjRefCount a = 1 ∨ c.toNat < 2 * es.length + 1
    let c' := if expand then expandCap c else c
    if expand ∧ ¬ (c.toNat < c'.toNat) then
      .error (.arithmeticOverflow "lean_array_push: capacity overflow")
    else
      (copyArr st a es c').map fun (r, st') => (r, st', c')

/-- `lean_array_push`: write into `pushTarget`, `m_size + 1`. -/
def pushCore (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) (v : Val) :
    Except UBError (Val × HeapState) :=
  match pushTarget st a es c with
  | .ok (r, st₁, c') =>
    if es.length < c'.toNat then .ok (.objPtr r, st₁.writeArr r (es ++ [v]) c')
    else .error (.arithmeticOverflow "lean_array_push: capacity overflow")
  | .error e => .error e

/-- `lean_array_pop` after `ensureExclusive`: `lean_dec` the last element, `m_size - 1`. -/
def popCore (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) :
    Except UBError (Val × HeapState) :=
  match ensureExclusive st a es c with
  | .ok (r, st₁) =>
    if es = [] then .ok (.objPtr r, st₁)
    else
      match decRefVal st₁ (es.getLastD .unit) with
      | .ok st₂ => .ok (.objPtr r, st₂.writeArr r es.dropLast c)
      | .error e => .error e
  | .error e => .error e

/-- `lean_inc_n(v, k)`: `k` successive `lean_inc` of `v`. -/
def incRefValN (st : HeapState) (v : Val) : Nat → Except UBError HeapState
  | 0 => .ok st
  | k + 1 =>
    match incRefVal st v with
    | .ok st₁ => incRefValN st₁ v k
    | .error e => .error e

/-- `lean_mk_array(n, v)` on an unboxed size `sz` (`object.cpp`): `sz` copies of `v` with
capacity `sz`; `lean_dec(v)` when `sz = 0`, `lean_inc_n(v, sz - 1)` when `sz > 1`. -/
def mkArrayCore (st : HeapState) (sz : Nat) (v : Val) : Except UBError (Val × HeapState) :=
  let st₁ : Except UBError HeapState :=
    if sz = 0 then decRefVal st v else incRefValN st v (sz - 1)
  match st₁ with
  | .ok st₂ => let (id, st₃) := st₂.allocArr (List.replicate sz v) sz.toUInt64; .ok (.objPtr id, st₃)
  | .error e => .error e

/-- `List.nil` nullary constructor representation in `RealLCNFBridge` (`cidx = 0`). -/
def listNilVal : Val := .u64 0

/-- `List.cons` heap constructor tag (`cidx = 1`). -/
def listConsTag : Nat := 1

/-- Allocate a fresh exclusive `List α` spine from `es` (right-to-left, preserving order). -/
def allocListFromElems (st : HeapState) : List Val → Val × HeapState
  | [] => (listNilVal, st)
  | e :: rest =>
    let (tl, st₁) := allocListFromElems st rest
    let (id, st₂) := st₁.allocHeapCtor listConsTag [e, tl] []
    (.objPtr id, st₂)

/-- `lean_array_to_list` (`lean.h:1048`, `object.cpp:508`): consumes an owned array and builds
a fresh `List α` preserving element order and ownership. Exclusive arrays transfer element
ownership and free the array shell; shared arrays `lean_inc` each element and decrement the
source array's refcount by one. -/
def toListCore (st : HeapState) (a : Nat) (es : List Val) : Except UBError (Val × HeapState) :=
  if st.getObjRefCount a = 1 then
    .ok (allocListFromElems (st.setObjRc a 0) es)
  else
    match incRefVals st es with
    | .ok st₁ =>
      .ok (allocListFromElems (st₁.setObjRc a (st₁.getObjRefCount a - 1)) es)
    | .error e => .error e

/-- Consume an owned `List α` chain into its elements (total fuel-bounded structural walk):
exclusive `List.cons` cells transfer their head/tail and free their shell; shared cells
`lean_inc` head and tail and decrement the shared cell's refcount by one. -/
def consumeListFuel : Nat → HeapState → Val → List Val → Except UBError (List Val × HeapState)
  | 0, _, _, _ => .error (.typeError "lean_array_mk: cyclic or unbounded list")
  | _ + 1, st, .u64 0, acc => .ok (acc.reverse, st)
  | _ + 1, st, .tuple [.u64 0], acc => .ok (acc.reverse, st)
  | fuel + 1, st, .objPtr id, acc =>
    let rc := st.getObjRefCount id
    if rc = 0 then .error (.useAfterFree id)
    else match st.findHeapObj id with
      | none => .error (.useAfterFree id)
      | some o =>
        if o.tag == listConsTag && o.scalarFields.isEmpty then
          match o.objFields with
          | [hd, tl] =>
            if rc = 1 then
              consumeListFuel fuel (st.setObjRc id 0) tl (hd :: acc)
            else
              match incRefVal st hd with
              | .ok st₁ =>
                match incRefVal st₁ tl with
                | .ok st₂ =>
                  consumeListFuel fuel (st₂.setObjRc id (st₂.getObjRefCount id - 1)) tl (hd :: acc)
                | .error e => .error e
              | .error e => .error e
          | _ => .error (.typeError "lean_array_mk: malformed list cons cell")
        else
          .error (.typeError "lean_array_mk: expected list cons cell")
  | _ + 1, _, _, _ => .error (.typeError "lean_array_mk: expected list")

/-- `lean_array_mk` (`lean.h:1047`, `object.cpp:504`): consumes an owned `List α` and allocates
a fresh exclusive `Array α` with the same elements in order and capacity `es.length`. -/
def arrayMkCore (st : HeapState) (lst : Val) : Except UBError (Val × HeapState) :=
  match consumeListFuel (st.heapObjs.length + 1) st lst [] with
  | .ok (es, st₁) =>
    let (id, st₂) := st₁.allocArr es es.length.toUInt64
    .ok (.objPtr id, st₂)
  | .error e => .error e

/-! ## Arguments -/

/-- `lean_unbox` of a tagged small `Nat` index on `arch`; `none` for a non-scalar (big) or
out-of-range word (e.g. `≥ 2^31` on ILP32 `wasm32`). -/
def idxOf (arch : TargetArch) : Val → Option Nat
  | .u64 w => if isValidSmallWordBool arch w then some (untagSmallWord w) else none
  | _ => none

/-- `lean_box` of `m_size`: a small `Nat` only. -/
def boxSize (arch : TargetArch) (n : Nat) : Except UBError Val :=
  if n ≤ maxSmallNat arch then .ok (.u64 (tagSmallWord n))
  else .error (.arithmeticOverflow "array size exceeds small nat")

/-- `lean_array_size` result: the raw `size_t` `m_size` (never boxed); it fits the target word. -/
def rawSize (arch : TargetArch) (n : Nat) : Except UBError Val :=
  if n < sizeMod arch then .ok (.u64 n.toUInt64)
  else .error (.arithmeticOverflow "array size exceeds size_t")

/-- A raw `size_t` index (`USize`, never a tagged `Nat`). -/
def rawIdx : Val → Option Nat
  | .u64 w => some w.toNat
  | _ => none

/-- Continue with the elements and capacity of array `a` (errors propagate). -/
def withArr (st : HeapState) (a : Nat)
    (k : List Val → UInt64 → Except UBError (Val × HeapState)) : Except UBError (Val × HeapState) :=
  match st.readArr a with
  | .ok (es, c) => k es c
  | .error e => .error e

/-! ## Entries -/

/-- Closed enumeration of the H3.2-A1 array entries, H3.2-A2 raw-`size_t` / allocation entries
(`mkEmptyCap` … `pop`), and H3.2-A3 entries (`propagateMark` … `isExclusiveObj`). -/
inductive ArrSym where
  | mkEmpty | getSize | fget | fgetBorrowed | getBorrowed | fset | set | push | copyExpand
  | mkEmptyCap | usize | uget | ugetBorrowed | uset | mkArray | pop
  | propagateMark | markLinear | toList | arrayMk | isExclusiveObj
  deriving Repr, DecidableEq, Inhabited

namespace ArrSym

/-- `lean.h` name without the `lean_` prefix. -/
def stem : ArrSym → String
  | .mkEmpty => "mk_empty_array" | .getSize => "array_get_size" | .fget => "array_fget"
  | .fgetBorrowed => "array_fget_borrowed" | .getBorrowed => "array_get_borrowed"
  | .fset => "array_fset" | .set => "array_set" | .push => "array_push"
  | .copyExpand => "copy_expand_array"
  | .mkEmptyCap => "mk_empty_array_with_capacity" | .usize => "array_size"
  | .uget => "array_uget" | .ugetBorrowed => "array_uget_borrowed" | .uset => "array_uset"
  | .mkArray => "mk_array" | .pop => "array_pop"
  | .propagateMark => "array_propagate_mark" | .markLinear => "array_mark_linear"
  | .toList => "array_to_list" | .arrayMk => "array_mk"
  | .isExclusiveObj => "is_exclusive_obj"

def sym (r : ArrSym) : String := "lean_" ++ r.stem

def shim (r : ArrSym) : String := "lean_native_rt_" ++ r.stem

/-- `lean.h` prototype (pinned `v4.35.0`).
Note: `lean_array_fget_borrowed` (`lean.h:1084`) and `lean_array_get_borrowed` (`lean.h:1105`)
declare `lean_obj_res` / `lean_object *` in `lean.h`, so their C-ABI return mode is `.owned`
for R4 header parity even though their in-bounds semantics return a borrowed element without
`lean_inc`. -/
def sig : ArrSym → AbiSig
  | .mkEmpty => ⟨[], .owned⟩
  | .getSize => ⟨[.borrowed], .owned⟩
  | .fget | .fgetBorrowed => ⟨[.borrowed, .borrowed], .owned⟩
  | .getBorrowed => ⟨[.borrowed, .borrowed, .borrowed], .owned⟩
  | .fset | .set => ⟨[.owned, .borrowed, .owned], .owned⟩
  | .push => ⟨[.owned, .owned], .owned⟩
  | .copyExpand => ⟨[.owned, .scalar .bool], .owned⟩
  | .mkEmptyCap => ⟨[.borrowed], .owned⟩
  | .usize => ⟨[.borrowed], .scalar .usize⟩
  | .uget => ⟨[.borrowed, .scalar .usize], .owned⟩
  | .ugetBorrowed => ⟨[.borrowed, .scalar .usize], .borrowed⟩
  | .uset => ⟨[.owned, .scalar .usize, .owned], .owned⟩
  | .mkArray => ⟨[.owned, .owned], .owned⟩
  | .pop => ⟨[.owned], .owned⟩
  | .propagateMark => ⟨[.borrowed, .owned], .owned⟩
  | .markLinear => ⟨[.owned], .owned⟩
  | .toList => ⟨[.owned], .owned⟩
  | .arrayMk => ⟨[.owned], .owned⟩
  | .isExclusiveObj => ⟨[.borrowed], .scalar .u8⟩

/-- LNIR result type of the lowered call. -/
def retTy : ArrSym → LNIRType
  | .getSize | .fget | .fgetBorrowed | .getBorrowed | .uget | .ugetBorrowed | .toList => .taggedPtr
  | .usize => .usize
  | .isExclusiveObj => .i8
  | _ => .objPtr

/-- Reference semantics: the `lean.h` / `object.cpp` bodies on the heap model. -/
def sem (arch : TargetArch) : ArrSym → FnSem
  | .mkEmpty, [], st => let (id, st') := st.allocArr [] 0; .ok (.objPtr id, st')
  | .getSize, [.objPtr a], st => withArr st a fun es _ => (boxSize arch es.length).map (·, st)
  | .fget, [.objPtr a, i], st => withArr st a fun es _ =>
    match idxOf arch i with
    | some n => if n < es.length then (incRefVal st (es.getD n .unit)).map (es.getD n .unit, ·)
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "lean_array_fget: non-scalar index")
  | .fgetBorrowed, [.objPtr a, i], st => withArr st a fun es _ =>
    match idxOf arch i with
    | some n => if n < es.length then .ok (es.getD n .unit, st)
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "lean_array_fget_borrowed: non-scalar index")
  | .getBorrowed, [d, .objPtr a, i], st => withArr st a fun es _ =>
    match idxOf arch i with
    | some n => if n < es.length then .ok (es.getD n .unit, st) else (incRefVal st d).map (d, ·)
    | none => (incRefVal st d).map (d, ·)
  | .fset, [.objPtr a, i, v], st => withArr st a fun es c =>
    match idxOf arch i with
    | some n => if n < es.length then fsetCore st a es c n v
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "lean_array_fset: non-scalar index")
  | .set, [.objPtr a, i, v], st => withArr st a fun es c =>
    match idxOf arch i with
    | some n => if n < es.length then fsetCore st a es c n v
      else (decRefVal st v).map (.objPtr a, ·)
    | none => (decRefVal st v).map (.objPtr a, ·)
  | .push, [.objPtr a, v], st => withArr st a fun es c => pushCore st a es c v
  | .copyExpand, [.objPtr a, .bool e], st => withArr st a fun es c =>
    let c' := if e then expandCap c else c
    if e = true ∧ ¬ (c.toNat < c'.toNat) then
      .error (.arithmeticOverflow "lean_copy_expand_array: capacity overflow")
    else
      (copyArr st a es c').map fun (r, st') => (.objPtr r, st')
  | .mkEmptyCap, [n], st =>
    match idxOf arch n with
    | some c => let (id, st') := st.allocArr [] c.toUInt64; .ok (.objPtr id, st')
    | none => .error (.typeError "lean_mk_empty_array_with_capacity: non-scalar capacity")
  | .usize, [.objPtr a], st => withArr st a fun es _ => (rawSize arch es.length).map (·, st)
  | .uget, [.objPtr a, i], st => withArr st a fun es _ =>
    match rawIdx i with
    | some n => if n < es.length then (incRefVal st (es.getD n .unit)).map (es.getD n .unit, ·)
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "lean_array_uget: non-size_t index")
  | .ugetBorrowed, [.objPtr a, i], st => withArr st a fun es _ =>
    match rawIdx i with
    | some n => if n < es.length then .ok (es.getD n .unit, st)
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "lean_array_uget_borrowed: non-size_t index")
  | .uset, [.objPtr a, i, v], st => withArr st a fun es c =>
    match rawIdx i with
    | some n => if n < es.length then fsetCore st a es c n v
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "lean_array_uset: non-size_t index")
  | .mkArray, [n, v], st =>
    match idxOf arch n with
    | some sz => mkArrayCore st sz v
    | none => .error (.typeError "lean_mk_array: non-scalar size")
  | .pop, [.objPtr a], st => withArr st a fun es c => popCore st a es c
  | .propagateMark, [.objPtr src, .objPtr dst], st =>
    withArr st src fun _ _ =>
      withArr st dst fun _ _ => .ok (.objPtr dst, st)
  | .markLinear, [.objPtr a], st =>
    withArr st a fun es c => (ensureExclusive st a es c).map fun (r, st') => (.objPtr r, st')
  | .toList, [.objPtr a], st => withArr st a fun es _ => toListCore st a es
  | .arrayMk, [l], st => arrayMkCore st l
  | .isExclusiveObj, [.objPtr a], st =>
    let rc := st.getObjRefCount a
    if rc = 0 then .error (.useAfterFree a)
    else .ok (.u64 (if rc = 1 then 1 else 0), st)
  | r, _, _ => .error (.typeError s!"{r.sym}: bad arguments")

def entry (arch : TargetArch) (r : ArrSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem arch⟩

def all : List ArrSym :=
  [.mkEmpty, .getSize, .fget, .fgetBorrowed, .getBorrowed, .fset, .set, .push, .copyExpand,
    .mkEmptyCap, .usize, .uget, .ugetBorrowed, .uset, .mkArray, .pop,
    .propagateMark, .markLinear, .toList, .arrayMk, .isExclusiveObj]

theorem mem_all (r : ArrSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option ArrSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : ArrSym) : ofSym? r.sym = some r := by cases r <;> decide

theorem ofSym?_eq_some {s : String} {r : ArrSym} (h : ofSym? s = some r) : r.sym = s := by
  simpa using List.find?_some h

/-! ### C shim lines (same forwarder shape as `RtSym.cDef`) -/

def cHead (r : ArrSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : ArrSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : ArrSym) : String := s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record of one entry for the R4 signature check (`scripts/h3_runtime_sig_check.py`). -/
def json (r : ArrSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], " ++
    s!"\"ret\": {q r.sig.ret.cName}}"

end ArrSym

/-- The closed array table (R1). -/
def arrayRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (ArrSym.ofSym? s).map (·.entry arch)

/-- `rt` extended with the array entries (array entries first; the names are disjoint). -/
def withArrays (arch : TargetArch) (rt : RuntimeTable) : RuntimeTable :=
  fun s => (arrayRuntimeTable arch s).or (rt s)

/-- Lowering of an `Array` `Init` call to its runtime entry (R2: `isExtern` only for table names). -/
def lowerArrCall (r : ArrSym) (args : List VarId) : LNIRExpr := .call r.sym args r.retTy true

/-! ## Observations and seeded mutants -/

/-- The array `id` after a runtime step (for differential checks). -/
def arrAfter (r : Except UBError (Val × HeapState)) (id : Nat) : Option (List Val × UInt64) :=
  match r with
  | .ok (_, st) => (st.readArr id).toOption
  | .error _ => none

/-- The reference count of `id` after a runtime step. -/
def rcAfter (r : Except UBError (Val × HeapState)) (id : Nat) : Option Nat :=
  match r with
  | .ok (_, st) => some (st.getObjRefCount id)
  | .error _ => none

/-- Mutant 1: `fset` mutates in place without `lean_ensure_exclusive_array`. -/
def mutantFsetNoCow (arch : TargetArch) : FnSem
  | [.objPtr a, i, v], st => withArr st a fun es c =>
    match idxOf arch i with
    | some n =>
      if n < es.length then
        match decRefVal st (es.getD n .unit) with
        | .ok st₂ => .ok (.objPtr a, st₂.writeArr a (es.set n v) c)
        | .error e => .error e
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "mutant")
  | _, _ => .error (.typeError "mutant")

/-- Mutant 2: `fget` returns the element without `lean_inc` (an owned result with no reference). -/
def mutantFgetNoInc (arch : TargetArch) : FnSem
  | [.objPtr a, i], st => withArr st a fun es _ =>
    match idxOf arch i with
    | some n => if n < es.length then .ok (es.getD n .unit, st) else .error (.outOfBounds n es.length)
    | none => .error (.typeError "mutant")
  | _, _ => .error (.typeError "mutant")

/-- Mutant 3 (non-trivial): `push` performs COW and writes `es ++ [v]` when there is spare
capacity, but forgets capacity expansion (`expandCap c`) when full. -/
def mutantPushNoGrow : FnSem
  | [.objPtr a, v], st => withArr st a fun es c =>
    match ensureExclusive st a es c with
    | .ok (r, st₁) =>
      if es.length < c.toNat then .ok (.objPtr r, st₁.writeArr r (es ++ [v]) c)
      else .error (.arithmeticOverflow "mutant: missing expandCap")
    | .error e => .error e
  | _, _ => .error (.typeError "mutant")

/-- Mutant 4 (non-trivial): `copy_expand_array` on a shared array decrements the source and
allocates the fresh copy, but forgets `lean_inc` on the copied elements. -/
def mutantCopyNoInc : FnSem
  | [.objPtr a, .bool e], st => withArr st a fun es c =>
    let c' := if e then expandCap c else c
    if e = true ∧ ¬ (c.toNat < c'.toNat) then
      .error (.arithmeticOverflow "mutant: capacity overflow")
    else if st.getObjRefCount a = 1 then
      let (r, st') := (st.setObjRc a 0).allocArr es c'
      .ok (.objPtr r, st')
    else
      let (r, st') := (st.setObjRc a (st.getObjRefCount a - 1)).allocArr es c'
      .ok (.objPtr r, st')
  | _, _ => .error (.typeError "mutant")

/-- Mutant 5 (non-trivial): `fset` performs COW via `ensureExclusive` and stores `es.set n v`,
but forgets `lean_dec` on the overwritten slot (leaking its reference). -/
def mutantFsetNoDec (arch : TargetArch) : FnSem
  | [.objPtr a, i, v], st => withArr st a fun es c =>
    match idxOf arch i with
    | some n =>
      if n < es.length then
        match ensureExclusive st a es c with
        | .ok (r, st₁) => .ok (.objPtr r, st₁.writeArr r (es.set n v) c)
        | .error e => .error e
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "mutant")
  | _, _ => .error (.typeError "mutant")

/-! ## Bridge callee table (H3.2-A1 in the real LCNF bridge)

`buildRealBridgeCtxM` records each admitted `Array` operation that a declaration calls as a
`localCallees` entry `fn ↦ shim` and an `erasedDropCallees` entry `fn`: the lowered
`.call shim … false` passes only the runtime (`.fvar`) arguments, the exact `lean.h` arity of
`ArrSym.sem`. `arrBridgeFuncTable` maps every shim to its reference semantics. Only names whose
`@[extern]` symbol is an `ArrSym` entry with the same argument convention are admitted; H3.2-A2
adds `Array.mkEmpty`/`emptyWithCapacity` (borrowed tagged capacity), `Array.usize` (raw `size_t`
result), `Array.uget`/`ugetBorrowed`/`uset` (raw `size_t` index), `Array.replicate` (`(n, v)`)
and `Array.pop`; H3.2-A3 adds `Array.propagateMark`, `Array.markLinear`, `Array.toList`,
`Array.mk`, and `isExclusiveUnsafe`. `Array.get!Internal` (`lean_array_get`) and `ptrAddrUnsafe`
stay fail-closed. -/

/-- Closed classification table from `Init` LCNF constant names to H3.2-A1/A2/A3 `ArrSym`. -/
def arrLCNFTable : List (Lean.Name × ArrSym) :=
  [ (``Array.size,                 .getSize)
  , (``Array.getInternal,          .fget)
  , (``Array.getInternalBorrowed,  .fgetBorrowed)
  , (``Array.get!InternalBorrowed, .getBorrowed)
  , (``Array.set,                  .fset)
  , (``Array.set!,                 .set)
  , (``Array.push,                 .push)
  , (``Array.mkEmpty,              .mkEmptyCap)
  , (``Array.emptyWithCapacity,    .mkEmptyCap)
  , (``Array.usize,                .usize)
  , (``Array.uget,                 .uget)
  , (``Array.ugetBorrowed,         .ugetBorrowed)
  , (``Array.uset,                 .uset)
  , (``Array.replicate,            .mkArray)
  , (``Array.pop,                  .pop)
  , (``Array.propagateMark,        .propagateMark)
  , (``Array.markLinear,           .markLinear)
  , (``Array.toList,               .toList)
  , (``Array.mk,                   .arrayMk)
  , (``isExclusiveUnsafe,          .isExclusiveObj)
  ]

/-- Look up the H3.2-A1 `ArrSym` of an `Init` LCNF constant (`none` = fail-closed). -/
def arrSymOfLCNFName? (n : Lean.Name) : Option ArrSym :=
  (arrLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted `Array` operation (`none` = fail-closed). -/
def arrRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (arrSymOfLCNFName? n).map ArrSym.shim

/-- Reference semantics of an admitted `Array` operation, on its runtime arguments only. -/
def arrRuntimeCalleeSem? (arch : TargetArch) (n : Lean.Name) : Option FnSem :=
  (arrSymOfLCNFName? n).map (ArrSym.sem arch)

/-- H3.2-A2: the `lean.h` arity of an admitted `Array` operation (`none` = not admitted). -/
def arrRuntimeArity? (n : Lean.Name) : Option Nat :=
  (arrSymOfLCNFName? n).map (·.sig.args.length)

/-- H3.2-A2 arity gate: an admitted call passes exactly its `lean.h` arity in runtime arguments
(after the erased/type drop); any other name is unconstrained here. -/
def arrCallArityOk (n : Lean.Name) (runtimeArgs : Nat) : Bool :=
  match arrRuntimeArity? n with
  | some k => runtimeArgs == k
  | none => true

/-- LNIR call table of the `Array` shims. -/
def arrBridgeFuncTable (arch : TargetArch) : String → Option FnSem := fun s =>
  (ArrSym.all.find? (·.shim == s)).map (ArrSym.sem arch)

end LeanNative.Runtime
