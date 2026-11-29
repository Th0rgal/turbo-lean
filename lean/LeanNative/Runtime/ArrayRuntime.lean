import LeanNative.Runtime.CShim
import LeanNative.Runtime.ClosureRuntime
import LeanNative.Runtime.NatLowering

/-!
# H3.2-A1 `Array` runtime entries (`docs/H3_RUNTIME_OBJECTS.md` §3.3)

Arrays of boxed objects: `lean_mk_empty_array`, `lean_array_{get_size,fget,get_borrowed,fset,set,
push}` and `lean_copy_expand_array` (pinned `lean.h` / `object.cpp` of `v4.35.0`).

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
  `get_borrowed` (`b, b, b → borrowed`) returns it unchanged (out of bounds: `lean_inc(def)`, the
  panic returns `def`).
* `fset`/`set` (`owned, b, owned → owned`): `ensureExclusive`, `lean_dec` of the old element,
  store. `set` out of bounds is `lean_array_set_panic`: `lean_dec(v)`, return the array.
* `push` (`owned, owned → owned`): exclusive with spare capacity mutates in place; exclusive and
  full copies with `expand`; shared copies with `expand := cap < 2 * size + 1`. Then
  `m_size + 1`. A capacity that does not exceed the size after the copy (a `size_t` wrap) fails
  closed.
* `get_size` returns `lean_box(m_size)` (tagged small `Nat`, fail-closed above
  `LEAN_MAX_SMALL_NAT`). Indices are tagged small `Nat`s (`lean_unbox`).

**Table and evaluation.** `arrayRuntimeTable arch` is the closed lookup, `withArrays arch rt`
extends any table with it, evaluation reuses the R1 rule `evalExprRt` of
`LeanNative.Runtime.NatLowering`, and `lowerArrCall` is the lowering of an `Array` `Init` call.

**Mutants.** `mutantFsetNoCow`, `mutantFgetNoInc` and `mutantPushNoGrow` are the three seeded
faults refuted by kernel proof in `LeanNative.Proofs.H3.ArraySoundness`.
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

/-- The array `lean_array_push` writes into, with its capacity. -/
def pushTarget (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) :
    Except UBError (Nat × HeapState × UInt64) :=
  if st.getObjRefCount a = 1 ∧ es.length < c.toNat then .ok (a, st, c)
  else
    let c' := if st.getObjRefCount a = 1 ∨ c.toNat < 2 * es.length + 1 then expandCap c else c
    (copyArr st a es c').map fun (r, st') => (r, st', c')

/-- `lean_array_push`: write into `pushTarget`, `m_size + 1`. -/
def pushCore (st : HeapState) (a : Nat) (es : List Val) (c : UInt64) (v : Val) :
    Except UBError (Val × HeapState) :=
  match pushTarget st a es c with
  | .ok (r, st₁, c') =>
    if es.length < c'.toNat then .ok (.objPtr r, st₁.writeArr r (es ++ [v]) c')
    else .error (.arithmeticOverflow "lean_array_push: capacity overflow")
  | .error e => .error e

/-! ## Arguments -/

/-- `lean_unbox` of a tagged small `Nat` index; `none` for a non-scalar (big) index. -/
def idxOf : Val → Option Nat
  | .u64 w => if isTaggedScalarWord w then some (untagSmallWord w) else none
  | _ => none

/-- `lean_box` of `m_size`: a small `Nat` only. -/
def boxSize (arch : TargetArch) (n : Nat) : Except UBError Val :=
  if n ≤ maxSmallNat arch then .ok (.u64 (tagSmallWord n))
  else .error (.arithmeticOverflow "array size exceeds small nat")

/-- Continue with the elements and capacity of array `a` (errors propagate). -/
def withArr (st : HeapState) (a : Nat)
    (k : List Val → UInt64 → Except UBError (Val × HeapState)) : Except UBError (Val × HeapState) :=
  match st.readArr a with
  | .ok (es, c) => k es c
  | .error e => .error e

/-! ## Entries -/

/-- Closed enumeration of the H3.2-A1 array entries. -/
inductive ArrSym where
  | mkEmpty | getSize | fget | getBorrowed | fset | set | push | copyExpand
  deriving Repr, DecidableEq, Inhabited

namespace ArrSym

/-- `lean.h` name without the `lean_` prefix. -/
def stem : ArrSym → String
  | .mkEmpty => "mk_empty_array" | .getSize => "array_get_size" | .fget => "array_fget"
  | .getBorrowed => "array_get_borrowed" | .fset => "array_fset" | .set => "array_set"
  | .push => "array_push" | .copyExpand => "copy_expand_array"

def sym (r : ArrSym) : String := "lean_" ++ r.stem

def shim (r : ArrSym) : String := "lean_native_rt_" ++ r.stem

/-- `lean.h` prototype (pinned `v4.35.0`). -/
def sig : ArrSym → AbiSig
  | .mkEmpty => ⟨[], .owned⟩
  | .getSize => ⟨[.borrowed], .owned⟩
  | .fget => ⟨[.borrowed, .borrowed], .owned⟩
  | .getBorrowed => ⟨[.borrowed, .borrowed, .borrowed], .borrowed⟩
  | .fset | .set => ⟨[.owned, .borrowed, .owned], .owned⟩
  | .push => ⟨[.owned, .owned], .owned⟩
  | .copyExpand => ⟨[.owned, .scalar .bool], .owned⟩

/-- LNIR result type of the lowered call. -/
def retTy : ArrSym → LNIRType
  | .getSize | .fget | .getBorrowed => .taggedPtr
  | _ => .objPtr

/-- Reference semantics: the `lean.h` / `object.cpp` bodies on the heap model. -/
def sem (arch : TargetArch) : ArrSym → FnSem
  | .mkEmpty, [], st => let (id, st') := st.allocArr [] 0; .ok (.objPtr id, st')
  | .getSize, [.objPtr a], st => withArr st a fun es _ => (boxSize arch es.length).map (·, st)
  | .fget, [.objPtr a, i], st => withArr st a fun es _ =>
    match idxOf i with
    | some n => if n < es.length then (incRefVal st (es.getD n .unit)).map (es.getD n .unit, ·)
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "lean_array_fget: non-scalar index")
  | .getBorrowed, [d, .objPtr a, i], st => withArr st a fun es _ =>
    match idxOf i with
    | some n => if n < es.length then .ok (es.getD n .unit, st) else (incRefVal st d).map (d, ·)
    | none => (incRefVal st d).map (d, ·)
  | .fset, [.objPtr a, i, v], st => withArr st a fun es c =>
    match idxOf i with
    | some n => if n < es.length then fsetCore st a es c n v
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "lean_array_fset: non-scalar index")
  | .set, [.objPtr a, i, v], st => withArr st a fun es c =>
    match idxOf i with
    | some n => if n < es.length then fsetCore st a es c n v
      else (decRefVal st v).map (.objPtr a, ·)
    | none => (decRefVal st v).map (.objPtr a, ·)
  | .push, [.objPtr a, v], st => withArr st a fun es c => pushCore st a es c v
  | .copyExpand, [.objPtr a, .bool e], st => withArr st a fun es c =>
    (copyArr st a es (if e then expandCap c else c)).map fun (r, st') => (.objPtr r, st')
  | r, _, _ => .error (.typeError s!"{r.sym}: bad arguments")

def entry (arch : TargetArch) (r : ArrSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem arch⟩

def all : List ArrSym := [.mkEmpty, .getSize, .fget, .getBorrowed, .fset, .set, .push, .copyExpand]

theorem mem_all (r : ArrSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option ArrSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : ArrSym) : ofSym? r.sym = some r := by cases r <;> decide

theorem ofSym?_eq_some {s : String} {r : ArrSym} (h : ofSym? s = some r) : r.sym = s := by
  simpa using List.find?_some h

/-! ### C shim lines (same forwarder shape as `RtSym.cDef`) -/

def cHead (r : ArrSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : ArrSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : ArrSym) : String := s!"{r.cHead} \{ return {r.cCall}; }"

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

/-- Mutant: `fset` mutates in place without `lean_ensure_exclusive_array`. -/
def mutantFsetNoCow : FnSem
  | [.objPtr a, i, v], st => withArr st a fun es c =>
    match idxOf i with
    | some n => match decRefVal st (es.getD n .unit) with
      | .ok st₂ => .ok (.objPtr a, st₂.writeArr a (es.set n v) c)
      | .error e => .error e
    | none => .error (.typeError "mutant")
  | _, _ => .error (.typeError "mutant")

/-- Mutant: `fget` returns the element without `lean_inc` (an owned result with no reference). -/
def mutantFgetNoInc : FnSem
  | [.objPtr a, i], st => withArr st a fun es _ =>
    match idxOf i with
    | some n => .ok (es.getD n .unit, st)
    | none => .error (.typeError "mutant")
  | _, _ => .error (.typeError "mutant")

/-- Mutant: `push` forgets `m_size + 1` (the value is dropped). -/
def mutantPushNoGrow : FnSem
  | [.objPtr a, _], st => withArr st a fun _ _ => .ok (.objPtr a, st)
  | _, _ => .error (.typeError "mutant")

end LeanNative.Runtime
