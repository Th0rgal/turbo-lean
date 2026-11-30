import LeanNative.Runtime.NatRuntime

/-!
# H3.3 Step 1: Closure & Partial Application (`PAP`) Runtime Model (`ClosureRuntime.lean`)

Formal model of Lean 4's runtime closure objects (`lean_closure_object`, `tag = 245` `LeanClosure`,
`include/lean/lean.h`, v4.35.0, lines 31, 103, 233–239, 953–1002; `docs/H3_RUNTIME_OBJECTS.md` §3.5)
directly over `LeanNative.Semantics.Val` and `LeanNative.Semantics.HeapState`:

* **Object layout (`lean_closure_object`)**:
  - `m_header.m_tag = leanClosureTag` (`245`), disjoint from ordinary constructors (`≤ 243`)
    and `LeanMPZ` (`250`).
  - `m_fun`, `m_arity` (`uint16_t`, `0 < m_arity ≤ 65535`), `m_num_fixed` (`uint16_t`,
    `m_num_fixed < m_arity`) stored in `HeapObj.scalarFields`.
  - `m_objs[]` stored directly in `HeapObj.objFields` (`length = m_num_fixed`, all `Val.wfField`),
    so `Value.lean`'s `HeapState.decRefObj` / `decRefValsFuel` releases owned fixed arguments
    automatically on exclusive deallocation.
* **Allocation & slot initialization**:
  - Two-phase C ABI: `allocClosureRaw` (`lean_alloc_closure`) allocates an exclusive (`rc = 1`)
    closure shell with `num_fixed` placeholder slots, and `closureSetSlot` (`lean_closure_set`)
    populates each slot in place requiring exclusivity (`u_lean_obj_arg`).
  - Borrowed read: `closureGetSlot` (`lean_closure_get`) reads a fixed slot without modifying RC.
  - Atomic helper: `allocClosureWithFixed` allocates a populated closure in one step.
* **Application semantics (`applyClosure`)**:
  - **Under-application** (`m_num_fixed + n < m_arity`): releases the input closure (exclusive
    shell transfer or shared `incRef` of `fixed` + `decRef` of closure) and allocates an extended
    PAP with `m_num_fixed' = m_num_fixed + n < m_arity` and `m_objs' = fixed ++ args`.
  - **Exact-application** (`m_num_fixed + n = m_arity`): releases the input closure and invokes
    the boxed entry `m_fun` with all `m_arity` owned arguments `fixed ++ args`.
  - **Over-application** (`m_num_fixed + n > m_arity`): saturates `m_fun` with the first
    `m_arity - m_num_fixed` arguments, then recursively applies the returned closure to the
    remaining arguments (fuel-bounded, total-or-error).
 * **Closed `ClosureRtSym` enumeration**:
    - Covers `lean_alloc_closure`, `lean_closure_set`, `lean_closure_get`, `lean_apply_1`..`16`,
      `lean_apply_n`, and `lean_apply_m`, with `lean.h` ABI signatures, C shim helpers, and
      `RuntimeTable` integration. H3.3-C1 (`#528`) restricted lowering to `k + n = a` and left
      `lean_apply_n` / `lean_apply_m` fail-closed. H3.3-C2 removes that restriction:
      `lean_apply_1`..`16` run the full `applyClosure` model (under, exact, and over), and
      `lean_apply_n` (`n ≤ 16`) / `lean_apply_m` (`n > 16`) unpack a `lean_object**` argument
      array (`lean.h:1000-1002`) into the same model. Arity above `leanClosureMaxArity` stays
      `Unsupported`.

All proofs live in `LeanNative.Proofs.H3.ClosureSoundness` so `audit-spec --policy strict-proofs`
sees zero `inductive` or spec declarations inside `Proofs/`.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## `lean.h` (`v4.35.0`) Closure ABI constants & byte-size layout -/

/-- `LeanClosure` (`lean.h:103`): heap object tag for closures and partial applications. -/
def leanClosureTag : Nat := 245

/-- `LEAN_CLOSURE_MAX_ARGS` (`lean.h:31`): maximum arity of direct `lean_apply_1..16` entries. -/
def leanClosureMaxArgs : Nat := 16

/-- Maximum `uint16_t` value for `m_arity` and `m_num_fixed` (`lean.h:236-237`). -/
def leanClosureMaxArity : Nat := 65535

/-- Pointer size in bytes on `arch` (`4` on ILP32, `8` on LP64). -/
def ptrBytes (arch : TargetArch) : Nat :=
  if arch.isILP32 then 4 else 8

/-- `sizeof(lean_closure_object)` on `arch` (`lean.h:233-239`):
    8-byte `lean_object` header + `void* m_fun` + `uint16_t m_arity` + `uint16_t m_num_fixed`
    (+ 4 bytes alignment padding on LP64 before flexible array `lean_object* m_objs[]`). -/
def closureHeaderBytes (arch : TargetArch) : Nat :=
  if arch.isILP32 then 16 else 24

/-- `lean_closure_byte_size` (`lean.h:974-976`):
    `sizeof(lean_closure_object) + sizeof(void*) * m_num_fixed`. -/
def closureByteSize (arch : TargetArch) (numFixed : Nat) : Nat :=
  closureHeaderBytes arch + ptrBytes arch * numFixed

/-! ## Heap object encoding & decoding for `lean_closure_object` -/

/-- Decoded view of a live `lean_closure_object` in `HeapState`. -/
structure ClosureView where
  objId    : Nat
  funId    : Nat
  arity    : Nat
  numFixed : Nat
  fixed    : List Val
  deriving Repr, DecidableEq, Inhabited

/-- Encode `(m_fun, m_arity, m_num_fixed)` into `HeapObj.scalarFields`. -/
def encodeClosureScalars (funId arity numFixed : Nat) : List Val :=
  [.u64 funId.toUInt64, .u64 arity.toUInt64, .u64 numFixed.toUInt64]

/-- Representation invariant: `v` in heap `st` is a valid live `lean_closure_object`
    (`tag = 245`, `0 < arity ≤ 65535`, `fixed.length < arity`, `m_objs = fixed`). -/
def ValRepresentsClosure (st : HeapState) (v : Val) (funId arity : Nat) (fixed : List Val) : Prop :=
  0 < arity ∧
  arity ≤ leanClosureMaxArity ∧
  fixed.length < arity ∧
  funId < 2 ^ 64 ∧
  fixed.all Val.wfField = true ∧
  ∃ objId o,
    v = .objPtr objId ∧
    st.liveHeapObj objId = .ok o ∧
    o.tag = leanClosureTag ∧
    o.objFields = fixed ∧
    o.scalarFields = encodeClosureScalars funId arity fixed.length

/-- Decode a runtime `Val` in `st` to its `ClosureView`, rejecting non-pointers, freed
    objects, non-`LeanClosure` tags, malformed scalar headers, or invalid arity/fixed invariants. -/
def decodeClosure (st : HeapState) (v : Val) : Except UBError ClosureView :=
  match v with
  | .objPtr objId =>
    match st.liveHeapObj objId with
    | .error err => .error err
    | .ok o =>
      if o.tag != leanClosureTag then
        .error (.typeError "decodeClosure: heap object is not LeanClosure (tag 245)")
      else
        match o.scalarFields with
        | [.u64 funW, .u64 arityW, .u64 numFixedW] =>
          let funId := funW.toNat
          let arity := arityW.toNat
          let numFixed := numFixedW.toNat
          if arity == 0 || arity > leanClosureMaxArity then
            .error (.typeError "decodeClosure: invalid closure arity")
          else if numFixed ≥ arity then
            .error (.typeError "decodeClosure: num_fixed must be strictly less than arity")
          else if o.objFields.length != numFixed then
            .error (.typeError "decodeClosure: objFields length does not match m_num_fixed")
          else if !o.objFields.all Val.wfField then
            .error (.typeError "decodeClosure: fixed field violates Val.wfField")
          else
            .ok { objId, funId, arity, numFixed, fixed := o.objFields }
        | _ => .error (.typeError "decodeClosure: malformed closure scalar header")
  | _ => .error (.typeError "decodeClosure: expected objPtr")

/-! ## Heap framing & RC invariants for closures -/

/-- Monotonic live-heap extension: `st'` never decreases `nextId`, never decreases any
    object's reference count, and keeps every previously live `HeapObj` intact.
    Strictly weaker than `HeapExtends` (`HeapExtends st st' → HeapLiveExtends st st'`),
    permitting new owning captures (`incRef`) while prohibiting premature release or mutation
    of previously live objects. -/
def HeapLiveExtends (st st' : HeapState) : Prop :=
  st.nextId ≤ st'.nextId ∧
  (∀ id, st.getObjRefCount id ≤ st'.getObjRefCount id) ∧
  (∀ id o, st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o)

/-- Framed heap preservation outside `targetId`: every live object `id ≠ targetId` keeps its
    exact reference count and `HeapObj` payload, and `nextId` does not decrease.
    Captures in-place mutation (`lean_closure_set`) and exclusive closure shell release. -/
def HeapPreservesOther (targetId : Nat) (st st' : HeapState) : Prop :=
  st.nextId ≤ st'.nextId ∧
  (∀ id, id ≠ targetId → st.getObjRefCount id ≠ 0 → st'.getObjRefCount id = st.getObjRefCount id) ∧
  (∀ id o, id ≠ targetId → st.liveHeapObj id = .ok o → st'.liveHeapObj id = .ok o)

/-- Acyclic allocation-order heap invariant: every owning `.objPtr` stored in a heap object's
    `objFields` points to an older object (`id < o.id`). Maintained by `HeapState.empty`,
    `allocHeapCtor`, `incRef`, `decRef`, `delObjShell`, and `closure_set` on prior bindings. -/
def HeapAcyclic (st : HeapState) : Prop :=
  ∀ o, o ∈ st.heapObjs → ∀ id, (.objPtr id) ∈ o.objFields → id < o.id

/-- Closed heap invariant: every live object (`getObjRefCount id ≠ 0`) has a backing `HeapObj`
    in `heapObjs`, and every `.objPtr childId` stored in its `objFields` is also live. -/
def HeapClosed (st : HeapState) : Prop :=
  ∀ id, st.getObjRefCount id ≠ 0 →
    ∃ o, st.liveHeapObj id = .ok o ∧
      ∀ cid, (.objPtr cid) ∈ o.objFields → st.getObjRefCount cid ≠ 0

/-- Surviving-cell preservation and no-resurrection framing:
    1. `nextId` never decreases (`st.nextId ≤ st'.nextId`);
    2. Freed/dead IDs `≤ st.nextId` are never resurrected;
    3. Every live object in `st` whose reference count stays nonzero in `st'` keeps its exact `HeapObj`. -/
def HeapPreservesSurviving (st st' : HeapState) : Prop :=
  st.nextId ≤ st'.nextId ∧
  (∀ id, id ≤ st.nextId → st.getObjRefCount id = 0 → st'.getObjRefCount id = 0) ∧
  (∀ id o, st.liveHeapObj id = .ok o → st'.getObjRefCount id ≠ 0 → st'.liveHeapObj id = .ok o)

/-- Ownership credit relative to a caller-protected baseline heap `st0`: an owned `.objPtr`
    in `st` has strictly higher reference count than in `st0` (either freshly allocated with
    `rc_0 = 0 < 1 = rc`, or caller-incremented with `rc_0 < rc`), so consuming it once cannot
    prematurely free any object live in `st0`. Non-pointer immediates are always owned. -/
def OwnedAbove (st0 st : HeapState) : Val → Prop
  | .objPtr objId => st0.getObjRefCount objId < st.getObjRefCount objId
  | _ => True

/-- Multiplicity of `.objPtr objId` in a value list `vs`. -/
def objPtrCount (objId : Nat) : List Val → Nat
  | [] => 0
  | .objPtr id :: rest => (if id == objId then 1 else 0) + objPtrCount objId rest
  | _ :: rest => objPtrCount objId rest

/-- Number of owning edges from `parentId` to `childId` when `parentId` is live in `st`
    and was not live in baseline `st0` (freshly allocated since `st0`). -/
def freshEdgeCount (st0 st : HeapState) (parentId childId : Nat) : Nat :=
  if st0.getObjRefCount parentId == 0 && st.getObjRefCount parentId != 0 then
    match st.findHeapObj parentId with
    | some o => objPtrCount childId o.objFields
    | none => 0
  else 0

/-- Total owning edges to `childId` held by all objects live in `st` that are fresh
    relative to baseline `st0` (`st0.getObjRefCount p = 0 ∧ st.getObjRefCount p ≠ 0`). -/
def freshInternalRefs (st0 st : HeapState) (childId : Nat) : Nat :=
  ((List.range (st.nextId + 1)).map (fun p => freshEdgeCount st0 st p childId)).sum

/-- Multiplicity-aware, frame-polymorphic ownership credit accounting for owned values `vs`
    in heap `st` relative to caller-protected baseline `st0` and extra caller credit frame `frame`:
    every object `id` has enough reference count in `st` to simultaneously cover `st0`, `frame`,
    all fresh internal heap edges since `st0`, and all occurrences of `.objPtr id` in `vs`. -/
def OwnedWithFrame (st0 st : HeapState) (frame : Nat → Nat) (vs : List Val) : Prop :=
  ∀ id, st0.getObjRefCount id + frame id + freshInternalRefs st0 st id + objPtrCount id vs ≤
        st.getObjRefCount id

/-- Value-level `incRef` by 1 (`lean_inc`): no-op on non-owning immediates, increments
    `.objPtr` / `.sarrayId`, rejects owning tuples per HEAPOBJ_CONTRACT C5.2. -/
def incRefVal (st : HeapState) (v : Val) : Except UBError HeapState :=
  match v with
  | .objPtr objId => st.incRefObj objId 1
  | .sarrayId bufId => st.incRefBuf bufId 1
  | .tuple vs =>
    if (Val.tuple vs).owns then .error (.typeError "incRefVal: nested tuple ownership")
    else .ok st
  | _ => .ok st

/-- Increment the reference count of every value in `vs` by 1 (in list order). -/
def incRefVals (st : HeapState) : List Val → Except UBError HeapState
  | [] => .ok st
  | v :: vs =>
    match incRefVal st v with
    | .ok st1 => incRefVals st1 vs
    | .error err => .error err

/-- Value-level `decRef` by 1 (`lean_dec`): no-op on non-owning immediates, decrements
    `.objPtr` / `.sarrayId`, rejects owning tuples per HEAPOBJ_CONTRACT C5.2. -/
def decRefVal (st : HeapState) (v : Val) : Except UBError HeapState :=
  match v with
  | .objPtr objId => st.decRefObj objId 1
  | .sarrayId bufId => st.decRefBuf bufId 1
  | .tuple vs =>
    if (Val.tuple vs).owns then .error (.typeError "decRefVal: nested tuple ownership")
    else .ok st
  | _ => .ok st

/-- Decrement the reference count of every value in `vs` by 1 (in list order). -/
def decRefVals (st : HeapState) : List Val → Except UBError HeapState
  | [] => .ok st
  | v :: vs =>
    match decRefVal st v with
    | .ok st1 => decRefVals st1 vs
    | .error err => .error err

/-- Predicate stating that every owning `.objPtr` / `.sarrayId` in `v` is currently live in `st`
    and `v` obeys `Val.wfField`. -/
def ValLiveIn (st : HeapState) : Val → Prop
  | .objPtr objId => ∃ o, st.liveHeapObj objId = .ok o
  | .sarrayId bufId => ∃ b, st.findBuffer bufId = some b
  | .tuple vs => (Val.tuple vs).owns = false
  | _ => True

/-- Element-wise `ValLiveIn` for a list of values. -/
def ValListLiveIn (st : HeapState) : List Val → Prop
  | [] => True
  | v :: vs => ValLiveIn st v ∧ ValListLiveIn st vs

/-! ## Closure allocation, initialization, and slot access (`lean.h:957-973`) -/

/-- `lean_alloc_closure(fun, arity, num_fixed)` (`lean.h:957-966`):
    allocates an exclusive (`rc = 1`) `LeanClosure` shell with `num_fixed` uninitialized
    (`.unit`) object slots, validating `0 < arity ≤ 65535` and `num_fixed < arity`. -/
def allocClosureRaw (st : HeapState) (funId arity numFixed : Nat) :
    Except UBError (Nat × HeapState) :=
  if arity == 0 || arity > leanClosureMaxArity then
    .error (.typeError "lean_alloc_closure: arity must be in 1..65535")
  else if numFixed ≥ arity then
    .error (.typeError "lean_alloc_closure: num_fixed must be strictly less than arity")
  else if funId ≥ 2 ^ 64 then
    .error (.typeError "lean_alloc_closure: funId must fit in 64 bits")
  else
    let (objId, st') :=
      st.allocHeapCtor leanClosureTag (List.replicate numFixed .unit)
        (encodeClosureScalars funId arity numFixed)
    .ok (objId, st')

/-- `lean_closure_set(o, i, a)` (`lean.h:971-973`):
    overwrites fixed slot `i` of an **exclusive** (`rc == 1`, `u_lean_obj_arg`) closure in place,
    consuming ownership of `arg` into `m_objs[i]`. Fails with `.nonExclusiveWrite` if shared. -/
def closureSetSlot (st : HeapState) (clVal : Val) (idx : Nat) (arg : Val) :
    Except UBError HeapState :=
  match decodeClosure st clVal with
  | .error err => .error err
  | .ok cv =>
    if idx < cv.numFixed then
      st.writeHeapObjFieldExclusive cv.objId idx arg true
    else
      .error (.outOfBounds idx cv.numFixed)

/-- `lean_closure_get(o, i)` (`lean.h:967-970`):
    borrows closure `o` (`b_lean_obj_arg`) and returns a borrowed reference (`b_lean_obj_res`)
    to `m_objs[i]` without modifying `HeapState`. -/
def closureGetSlot (st : HeapState) (clVal : Val) (idx : Nat) : Except UBError Val :=
  match decodeClosure st clVal with
  | .error err => .error err
  | .ok cv =>
    match cv.fixed[idx]? with
    | some v => .ok v
    | none => .error (.outOfBounds idx cv.numFixed)

/-- Populate consecutive closure slots `idx, idx + 1, ...` via `closureSetSlot`. -/
def closureSetLoop (st : HeapState) (clVal : Val) (idx : Nat) :
    List Val → Except UBError HeapState
  | [] => .ok st
  | arg :: rest =>
    match closureSetSlot st clVal idx arg with
    | .ok st1 => closureSetLoop st1 clVal (idx + 1) rest
    | .error err => .error err

/-- Atomic allocation of a populated `LeanClosure` (`rc = 1`) holding `fixed` in `m_objs[]`. -/
def allocClosureWithFixed (st : HeapState) (funId arity : Nat) (fixed : List Val) :
    Except UBError (Nat × HeapState) :=
  if arity == 0 || arity > leanClosureMaxArity then
    .error (.typeError "allocClosureWithFixed: arity must be in 1..65535")
  else if fixed.length ≥ arity then
    .error (.typeError "allocClosureWithFixed: num_fixed must be strictly less than arity")
  else if funId ≥ 2 ^ 64 then
    .error (.typeError "allocClosureWithFixed: funId must fit in 64 bits")
  else if !fixed.all Val.wfField then
    .error (.typeError "allocClosureWithFixed: fixed field violates Val.wfField")
  else
    let (objId, st') :=
      st.allocHeapCtor leanClosureTag fixed (encodeClosureScalars funId arity fixed.length)
    .ok (objId, st')

/-! ## Exclusive vs shared closure release & `applyClosure` semantics -/

/-- Release an owned closure `objId` upon application and transfer ownership of its `fixed`
    arguments (matching `src/runtime/apply.cpp` and `docs/H3_RUNTIME_OBJECTS.md` §3.5):
    - **Exclusive (`rc == 1`)**: frees the closure shell directly (`delObjShell`) without
      incrementing/decrementing `fixed`, transferring ownership of `fixed` in O(1).
    - **Shared (`rc > 1`)**: increments every owning edge in `fixed` once (`incRefVals`) so the
      surviving shared closure retains its references, then decrements `objId`'s `rc` by 1. -/
def releaseClosureForApply (st : HeapState) (objId : Nat) (fixed : List Val) :
    Except UBError HeapState :=
  let rc := st.getObjRefCount objId
  if rc == 0 then
    .error (.useAfterFree objId)
  else if rc == 1 then
    st.delObjShell objId
  else
    match incRefVals st fixed with
    | .ok st1 => st1.decRefObj objId 1
    | .error err => .error err

/-- Boxed function entry registered in a `ClosureFnTable` (CC1: takes all `arity` args owned). -/
structure ClosureFnEntry where
  funId : Nat
  sym   : String
  arity : Nat
  sem   : FnSem

/-- Map from closure code-pointer ID (`m_fun`) to its boxed function entry. -/
abbrev ClosureFnTable := Nat → Option ClosureFnEntry

/-- Empty closure function table (fail-closed). -/
def ClosureFnTable.empty : ClosureFnTable := fun _ => none

/-- Prefix for closure `___boxed` entry point symbols (CC1). -/
def closureBoxedPrefix : String := "lean_closure_fn_"

/-- Suffix for closure `___boxed` entry point symbols (CC1). -/
def closureBoxedSuffix : String := "___boxed"

/-- Deterministic symbol name for a closure's `___boxed` entry point (CC1). -/
def closureBoxedSym (funId : Nat) : String :=
  closureBoxedPrefix ++ encodeNatDec funId ++ closureBoxedSuffix

/-- Decode a `closureBoxedSym` symbol back to its `funId`. -/
def decodeClosureBoxedSym? (s : String) : Option Nat :=
  match stripPrefixChars closureBoxedPrefix.toList s.toList with
  | none => none
  | some rest =>
    let digits := rest.takeWhile (· != '_')
    let suffix := rest.dropWhile (· != '_')
    if suffix == closureBoxedSuffix.toList then
      decodeNatDec? (String.ofList digits)
    else
      none

/-- Construct a `___boxed` wrapper (CC1, `docs/H3_RUNTIME_OBJECTS.md` §2.4) around a borrowing
    native function `nativeSem`: calls `nativeSem` on the arguments (leaving them live), then
    `decRef`s every owned argument to consume the caller's ownership transfer. -/
def mkBoxedWrapper (nativeSem : FnSem) : FnSem := fun args st =>
  match nativeSem args st with
  | .error err => .error err
  | .ok (res, st1) =>
    match decRefVals st1 args with
    | .error err => .error err
    | .ok st2 => .ok (res, st2)

/-- Core Lean 4 closure application semantics (`lean_apply_1..16`, `lean_apply_n`, `lean_apply_m`):
    - **Under-application (`k + n < a`)**: allocates an extended PAP with `m_num_fixed' = k + n < a`
      and `m_objs' = fixed ++ args`.
    - **Exact-application (`k + n = a`)**: invokes `m_fun` with all `a` owned args `fixed ++ args`.
    - **Over-application (`k + n > a`)**: saturates `m_fun` with the first `a - k` args, then
      recursively applies the returned closure to the remaining `k + n - a` args (1 fuel unit). -/
def applyClosure (fuel : Nat) (fns : ClosureFnTable) (st : HeapState)
    (clVal : Val) (args : List Val) : Except UBError (Val × HeapState) :=
  if args.isEmpty then
    .error (.typeError "applyClosure: expects at least 1 argument")
  else if !args.all Val.wfField then
    .error (.typeError "applyClosure: argument violates Val.wfField")
  else
    match decodeClosure st clVal with
    | .error err => .error err
    | .ok cv =>
      let k := cv.numFixed
      let a := cv.arity
      let n := args.length
      match releaseClosureForApply st cv.objId cv.fixed with
      | .error err => .error err
      | .ok st1 =>
        if k + n < a then
          match allocClosureWithFixed st1 cv.funId a (cv.fixed ++ args) with
          | .ok (newId, st2) => .ok (.objPtr newId, st2)
          | .error err => .error err
        else if k + n == a then
          match fns cv.funId with
          | none => .error (.unsupportedCall (closureBoxedSym cv.funId))
          | some fnEntry =>
            if fnEntry.arity != a then
              .error (.typeError "applyClosure: function table arity mismatch")
            else
              fnEntry.sem (cv.fixed ++ args) st1
        else
          match fuel with
          | 0 => .error .fuelExhausted
          | fuel' + 1 =>
            let needed := a - k
            let firstArgs := args.take needed
            let restArgs := args.drop needed
            match fns cv.funId with
            | none => .error (.unsupportedCall (closureBoxedSym cv.funId))
            | some fnEntry =>
              if fnEntry.arity != a then
                .error (.typeError "applyClosure: function table arity mismatch")
              else
                match fnEntry.sem (cv.fixed ++ firstArgs) st1 with
                | .error err => .error err
                | .ok (resVal, st2) =>
                  applyClosure fuel' fns st2 resVal restArgs

/-! ## Runtime entry semantics (`rtAllocClosure`, `rtClosureSet`, `rtClosureGet`, `rtApply*`) -/

/-- `lean_alloc_closure(fun, arity, num_fixed)` runtime entry semantics. -/
def rtAllocClosure : FnSem := fun args st =>
  match args with
  | [.u64 funW, .u64 arityW, .u64 numFixedW] =>
    match allocClosureRaw st funW.toNat arityW.toNat numFixedW.toNat with
    | .ok (objId, st') => .ok (.objPtr objId, st')
    | .error err => .error err
  | _ => .error (.typeError "lean_alloc_closure expects 3 u64 arguments (fun, arity, num_fixed)")

/-- `lean_closure_set(o, i, a)` runtime entry semantics. -/
def rtClosureSet : FnSem := fun args st =>
  match args with
  | [clVal, .u64 idxW, argVal] =>
    match closureSetSlot st clVal idxW.toNat argVal with
    | .ok st' => .ok (.unit, st')
    | .error err => .error err
  | _ => .error (.typeError "lean_closure_set expects (closure, u64 idx, arg)")

/-- `lean_closure_get(o, i)` runtime entry semantics (borrowed closure, borrowed result). -/
def rtClosureGet : FnSem := fun args st =>
  match args with
  | [clVal, .u64 idxW] =>
    match closureGetSlot st clVal idxW.toNat with
    | .ok v => .ok (v, st)
    | .error err => .error err
  | _ => .error (.typeError "lean_closure_get expects (closure, u64 idx)")

/-- `lean_apply_k(f, a1, ..., ak)` (`1 ≤ k ≤ 16`) runtime entry semantics. -/
def rtApplyK (k : Nat) (fuel : Nat) (fns : ClosureFnTable) : FnSem := fun args st =>
  match args with
  | clVal :: callArgs =>
    if callArgs.length == k then
      applyClosure fuel fns st clVal callArgs
    else
      .error (.typeError s!"lean_apply_{k} expects {k} arguments after closure")
  | [] => .error (.typeError s!"lean_apply_{k} expects a closure argument")

/-- Unpack a `lean_object**` argument array. The LNIR model carries the array as
    `.tuple` of owning field values (no edge of its own, so `Val.wfField` holds and the
    tuple is not an extra RC root). Anything else is a type error. -/
def unpackApplyArgs? : Val → Option (List Val)
  | .tuple vs => if vs.all Val.wfField then some vs else none
  | _ => none

/-- `lean_apply_n(f, n, args)` (`lean.h:1000`): `(lean_object*, unsigned, lean_object**)`.
    H3.3-C2 admits it for `1 ≤ n ≤ 16` and dispatches through `applyClosure`. `n = 0` and
    `n > 16` stay `Unsupported` (`lean_apply_m` owns the `n > 16` ABI). -/
def rtApplyN (fuel : Nat) (fns : ClosureFnTable) : FnSem := fun args st =>
  match args with
  | [clVal, .u64 nW, arr] =>
    let n := nW.toNat
    if _h : n = 0 ∨ n > leanClosureMaxArgs then
      .error (.unsupportedCall "lean_apply_n")
    else
      match unpackApplyArgs? arr with
      | none => .error (.typeError "lean_apply_n: args is not a lean_object** array")
      | some callArgs =>
        if _hlen : callArgs.length = n then
          applyClosure fuel fns st clVal callArgs
        else
          .error (.typeError "lean_apply_n: array length disagrees with n")
  | _ => .error (.typeError "lean_apply_n expects (closure, u64 n, arg array)")

/-- `lean_apply_m(f, n, args)` (`lean.h:1002`, `Pre: n > 16`): same 3-argument ABI.
    H3.3-C2 admits it only for `n > 16` (and `n ≤ leanClosureMaxArity`) and dispatches
    through `applyClosure`. `n ≤ 16` stays `Unsupported`. -/
def rtApplyM (fuel : Nat) (fns : ClosureFnTable) : FnSem := fun args st =>
  match args with
  | [clVal, .u64 nW, arr] =>
    let n := nW.toNat
    if _h : n ≤ leanClosureMaxArgs ∨ n > leanClosureMaxArity then
      .error (.unsupportedCall "lean_apply_m")
    else
      match unpackApplyArgs? arr with
      | none => .error (.typeError "lean_apply_m: args is not a lean_object** array")
      | some callArgs =>
        if _hlen : callArgs.length = n then
          applyClosure fuel fns st clVal callArgs
        else
          .error (.typeError "lean_apply_m: array length disagrees with n")
  | _ => .error (.typeError "lean_apply_m expects (closure, u64 n, arg array)")

/-! ## Closed H3.3 `ClosureRtSym` enumeration & `RuntimeTable` integration -/

/-- Closed enumeration of the 21 H3.3 closure/PAP `lean.h` ABI entry points. -/
inductive ClosureRtSym where
  | allocClosure
  | closureSet
  | closureGet
  | apply1 | apply2 | apply3 | apply4
  | apply5 | apply6 | apply7 | apply8
  | apply9 | apply10 | apply11 | apply12
  | apply13 | apply14 | apply15 | apply16
  | applyN
  | applyM
  deriving Repr, DecidableEq, Inhabited

namespace ClosureRtSym

/-- The `lean.h` name without its `lean_` prefix. -/
def stem : ClosureRtSym → String
  | .allocClosure => "alloc_closure"
  | .closureSet   => "closure_set"
  | .closureGet   => "closure_get"
  | .apply1       => "apply_1"
  | .apply2       => "apply_2"
  | .apply3       => "apply_3"
  | .apply4       => "apply_4"
  | .apply5       => "apply_5"
  | .apply6       => "apply_6"
  | .apply7       => "apply_7"
  | .apply8       => "apply_8"
  | .apply9       => "apply_9"
  | .apply10      => "apply_10"
  | .apply11      => "apply_11"
  | .apply12      => "apply_12"
  | .apply13      => "apply_13"
  | .apply14      => "apply_14"
  | .apply15      => "apply_15"
  | .apply16      => "apply_16"
  | .applyN       => "apply_n"
  | .applyM       => "apply_m"

/-- The `lean.h` symbol name, e.g. `lean_apply_1`. -/
def sym (r : ClosureRtSym) : String := "lean_" ++ r.stem

/-- Linkable shim forwarder symbol: `lean_<stem>` ↦ `lean_native_rt_<stem>`. -/
def shim (r : ClosureRtSym) : String := "lean_native_rt_" ++ r.stem

/-- Exact `lean_apply_k` arity (`some k` for `apply1..apply16`, `none` otherwise). -/
def fixedApplyArity? : ClosureRtSym → Option Nat
  | .apply1  => some 1  | .apply2  => some 2  | .apply3  => some 3  | .apply4  => some 4
  | .apply5  => some 5  | .apply6  => some 6  | .apply7  => some 7  | .apply8  => some 8
  | .apply9  => some 9  | .apply10 => some 10 | .apply11 => some 11 | .apply12 => some 12
  | .apply13 => some 13 | .apply14 => some 14 | .apply15 => some 15 | .apply16 => some 16
  | _ => none

/-- Look up `apply1..apply16` by call-site argument count `k ∈ 1..16`. -/
def applyOfArity? : Nat → Option ClosureRtSym
  | 1  => some .apply1  | 2  => some .apply2  | 3  => some .apply3  | 4  => some .apply4
  | 5  => some .apply5  | 6  => some .apply6  | 7  => some .apply7  | 8  => some .apply8
  | 9  => some .apply9  | 10 => some .apply10 | 11 => some .apply11 | 12 => some .apply12
  | 13 => some .apply13 | 14 => some .apply14 | 15 => some .apply15 | 16 => some .apply16
  | _ => none

/-- `lean.h` (v4.35.0) ABI signature of each closure runtime entry.
    - `alloc_closure`: `(void*, unsigned, unsigned) -> lean_obj_res`
    - `closure_set`: `(u_lean_obj_arg, unsigned, lean_obj_arg) -> void`
    - `closure_get`: `(b_lean_obj_arg, unsigned) -> b_lean_obj_res`
    - `apply_k`: `k + 1` owned `lean_obj_arg`s `(f, a1, ..., ak) -> lean_obj_res`
    - `apply_n` / `apply_m`: `(lean_obj_arg, unsigned, void*) -> lean_obj_res` -/
def sig : ClosureRtSym → AbiSig
  | .allocClosure => ⟨[.scalar .voidPtr, .scalar .uint, .scalar .uint], .owned⟩
  | .closureSet   => ⟨[.unique, .scalar .uint, .owned], .void⟩
  | .closureGet   => ⟨[.borrowed, .scalar .uint], .borrowed⟩
  | .apply1       => ⟨List.replicate 2 .owned, .owned⟩
  | .apply2       => ⟨List.replicate 3 .owned, .owned⟩
  | .apply3       => ⟨List.replicate 4 .owned, .owned⟩
  | .apply4       => ⟨List.replicate 5 .owned, .owned⟩
  | .apply5       => ⟨List.replicate 6 .owned, .owned⟩
  | .apply6       => ⟨List.replicate 7 .owned, .owned⟩
  | .apply7       => ⟨List.replicate 8 .owned, .owned⟩
  | .apply8       => ⟨List.replicate 9 .owned, .owned⟩
  | .apply9       => ⟨List.replicate 10 .owned, .owned⟩
  | .apply10      => ⟨List.replicate 11 .owned, .owned⟩
  | .apply11      => ⟨List.replicate 12 .owned, .owned⟩
  | .apply12      => ⟨List.replicate 13 .owned, .owned⟩
  | .apply13      => ⟨List.replicate 14 .owned, .owned⟩
  | .apply14      => ⟨List.replicate 15 .owned, .owned⟩
  | .apply15      => ⟨List.replicate 16 .owned, .owned⟩
  | .apply16      => ⟨List.replicate 17 .owned, .owned⟩
  | .applyN       => ⟨[.owned, .scalar .uint, .scalar .voidPtr], .owned⟩
  | .applyM       => ⟨[.owned, .scalar .uint, .scalar .voidPtr], .owned⟩

/-- Complete list of all 21 H3.3 closure entries in emission order. -/
def all : List ClosureRtSym :=
  [ .allocClosure, .closureSet, .closureGet
  , .apply1, .apply2, .apply3, .apply4
  , .apply5, .apply6, .apply7, .apply8
  , .apply9, .apply10, .apply11, .apply12
  , .apply13, .apply14, .apply15, .apply16
  , .applyN, .applyM ]

/-- Lookup a `ClosureRtSym` by its `lean.h` symbol name. -/
def ofSym? (s : String) : Option ClosureRtSym :=
  all.find? (·.sym == s)

/-- Reference semantics of a `ClosureRtSym` parameterized by `fuel` and `fns`. -/
def sem (fuel : Nat) (fns : ClosureFnTable) : ClosureRtSym → FnSem
  | .allocClosure => rtAllocClosure
  | .closureSet   => rtClosureSet
  | .closureGet   => rtClosureGet
  | .apply1       => rtApplyK 1 fuel fns
  | .apply2       => rtApplyK 2 fuel fns
  | .apply3       => rtApplyK 3 fuel fns
  | .apply4       => rtApplyK 4 fuel fns
  | .apply5       => rtApplyK 5 fuel fns
  | .apply6       => rtApplyK 6 fuel fns
  | .apply7       => rtApplyK 7 fuel fns
  | .apply8       => rtApplyK 8 fuel fns
  | .apply9       => rtApplyK 9 fuel fns
  | .apply10      => rtApplyK 10 fuel fns
  | .apply11      => rtApplyK 11 fuel fns
  | .apply12      => rtApplyK 12 fuel fns
  | .apply13      => rtApplyK 13 fuel fns
  | .apply14      => rtApplyK 14 fuel fns
  | .apply15      => rtApplyK 15 fuel fns
  | .apply16      => rtApplyK 16 fuel fns
  | .applyN       => rtApplyN fuel fns
  | .applyM       => rtApplyM fuel fns

/-- Full `RuntimeEntry` record compatible with `RuntimeTable.lean`. -/
def entry (fuel : Nat) (fns : ClosureFnTable) (r : ClosureRtSym) : RuntimeEntry :=
  ⟨r.sym, r.shim, r.sig, r.sem fuel fns⟩

/-- C shim prototype head matching `CShim.lean`. -/
def cHead (r : ClosureRtSym) : String :=
  s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

/-- Forwarded `lean.h` call matching `CShim.lean`. -/
def cCall (r : ClosureRtSym) : String :=
  s!"{r.sym}({cArgs r.sig.args.length})"

/-- One-line C shim forwarder definition matching `CShim.lean`. -/
def cDef (r : ClosureRtSym) : String :=
  match r.sig.ret with
  | .void => s!"{r.cHead} \{ {r.cCall}; }"
  | _ => s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py`. -/
def json (r : ClosureRtSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], " ++
    s!"\"ret\": {q r.sig.ret.cName}}"

end ClosureRtSym

/-- Closed `RuntimeTable` of the 21 H3.3 closure/PAP operations. -/
def closureRuntimeTable (fuel : Nat) (fns : ClosureFnTable) : RuntimeTable :=
  fun s => (ClosureRtSym.ofSym? s).map (ClosureRtSym.entry fuel fns)

/-- Decidable membership in `closureRuntimeTable`. -/
def inClosureRuntimeTable (s : String) : Bool :=
  (ClosureRtSym.ofSym? s).isSome

/-- Combined H3.3 + H3.2-0 `RuntimeTable`: closure entries override the fail-closed H3.2-0
    `alloc_closure`/`closure_set` stubs and add `closure_get` and `apply_1..16`/`n`/`m`. -/
def closureRuntimeTableFull (fuel : Nat) (fns : ClosureFnTable) : RuntimeTable :=
  fun s => closureRuntimeTable fuel fns s <|> leanRuntimeTable s

/-- Direct `FuncTable` (`String → Option FnSem`) exposing every entry of `fns` under its
    `closureBoxedSym` name (for direct calls and known-closure specialization). -/
def closureDirectFuncs (fns : ClosureFnTable) : String → Option FnSem :=
  fun sym =>
    match decodeClosureBoxedSym? sym with
    | some funId => (fns funId).map ClosureFnEntry.sem
    | none => none

end LeanNative.Runtime
