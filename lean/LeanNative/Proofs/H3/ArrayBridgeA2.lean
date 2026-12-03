import LeanNative.Proofs.H3.ArrayBridge
import LeanNative.Proofs.H3.ArraySoundness
import LeanNative.Proofs.RealLCNFBridge.ArrA2Step

/-!
# H3.2-A2: the remaining `Array` runtime shims in the real LCNF bridge

Seven `ArrSym` entries extend `arrLCNFTable` (pinned `v4.35.0` `lean.h` / `object.cpp`):

| LCNF name | entry | `lean.h` | arguments |
|---|---|---|---|
| `Array.mkEmpty`, `Array.emptyWithCapacity` | `mkEmptyCap` | `lean_mk_empty_array_with_capacity` (1066) | borrowed tagged `Nat` |
| `Array.usize` | `usize` | `lean_array_size` (1012) | borrowed array → raw `size_t` |
| `Array.uget` | `uget` | `lean_array_uget` (1071) | borrowed array, raw `size_t` |
| `Array.ugetBorrowed` | `ugetBorrowed` | `lean_array_uget_borrowed` (1076) | borrowed array, raw `size_t` → borrowed |
| `Array.uset` | `uset` | `lean_array_uset` (1141) | owned array, raw `size_t`, owned value |
| `Array.replicate` | `mkArray` | `lean_mk_array` (1199, `object.cpp`) | owned `n`, owned `v` |
| `Array.pop` | `pop` | `lean_array_pop` (1164) | owned array |

**Reference semantics.** Each `rt_*` theorem states the entry's body on the heap model: the
capacity of `mkEmptyCap` is the unboxed tagged `Nat` (a non-scalar capacity panics); `usize` is the
raw `m_size` (never boxed); `uget` is the element plus one `lean_inc`; `ugetBorrowed` returns it
with the heap unchanged; `uset` is `fsetCore` (`lean_ensure_exclusive_array`, `lean_dec` of the old
slot, store) and copies a shared source; `mkArray` is `sz` copies of `v` with `lean_inc_n(v, sz - 1)`
(or `lean_dec(v)` at `sz = 0`); `pop` is `lean_ensure_exclusive_array`, then `lean_dec` of the last
element and `m_size - 1` (identity on an exclusive empty array).

**Bridge.** The A2 names map to their own shims (`arrA2_shim`), the shim table resolves each to its
`ArrSym.sem` (`arrA2_bridgeFuncTable`), and `lowerRealLCNFDecl_sound_nat_arr_a2` is
`lowerRealLCNFDecl_sound_nat_arr` at a context using A2 callees. `RealLCNFBridgeProofs` is unchanged.

**Mutants.** `mutantUgetBoxed` (M1), `mutantReplicateSwapped` (M2), `mutantUgetBorrowedInc` and
`mutantUsetNoCow` (M3) are refuted on concrete heaps; `ptrAddrUnsafe` and the other excluded names
stay outside the table (M4); the capacity and erased-argument arity mismatches (M5, M6) fail closed.
-/

namespace LeanNative.Proofs.H3.ArrayBridgeA2

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.ArrayBridge
open LeanNative.Proofs.H3.NatBridge (NatCalleesWF)
open LeanNative.Proofs.H3.ArraySoundness (readArr_allocArr)

/-! ## Table -/

theorem arrA2_lcnf :
    arrSymOfLCNFName? ``Array.mkEmpty = some .mkEmptyCap ∧
    arrSymOfLCNFName? ``Array.emptyWithCapacity = some .mkEmptyCap ∧
    arrSymOfLCNFName? ``Array.usize = some .usize ∧
    arrSymOfLCNFName? ``Array.uget = some .uget ∧
    arrSymOfLCNFName? ``Array.ugetBorrowed = some .ugetBorrowed ∧
    arrSymOfLCNFName? ``Array.uset = some .uset ∧
    arrSymOfLCNFName? ``Array.replicate = some .mkArray ∧
    arrSymOfLCNFName? ``Array.pop = some .pop :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shim/table sync: each A2 name maps to its entry's shim, which the shim table resolves to the
same reference semantics the source table gives the name. -/
theorem arrA2_shim (arch : TargetArch) {fn : Lean.Name} {r : ArrSym}
    (h : arrSymOfLCNFName? fn = some r) :
    arrRuntimeCalleeShim? fn = some r.shim ∧ arrRuntimeCalleeSem? arch fn = some (r.sem arch) ∧
      arrBridgeFuncTable arch r.shim = some (r.sem arch) := by
  refine ⟨?_, ?_, arrBridgeFuncTable_sym arch r⟩ <;>
    simp [arrRuntimeCalleeShim?, arrRuntimeCalleeSem?, h]

theorem arrA2_bridgeFuncTable (arch : TargetArch) :
    arrBridgeFuncTable arch "lean_native_rt_mk_empty_array_with_capacity" = some (ArrSym.mkEmptyCap.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_array_size" = some (ArrSym.usize.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_array_uget" = some (ArrSym.uget.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_array_uget_borrowed" = some (ArrSym.ugetBorrowed.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_array_uset" = some (ArrSym.uset.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_mk_array" = some (ArrSym.mkArray.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_array_pop" = some (ArrSym.pop.sem arch) :=
  ⟨arrBridgeFuncTable_sym arch .mkEmptyCap, arrBridgeFuncTable_sym arch .usize,
    arrBridgeFuncTable_sym arch .uget, arrBridgeFuncTable_sym arch .ugetBorrowed,
    arrBridgeFuncTable_sym arch .uset, arrBridgeFuncTable_sym arch .mkArray,
    arrBridgeFuncTable_sym arch .pop⟩

/-- `lean.h` prototypes of the A2 entries: argument modes and result mode. -/
theorem arrA2_sigs :
    ArrSym.mkEmptyCap.sig = ⟨[.borrowed], .owned⟩ ∧
    ArrSym.usize.sig = ⟨[.borrowed], .scalar .usize⟩ ∧
    ArrSym.uget.sig = ⟨[.borrowed, .scalar .usize], .owned⟩ ∧
    ArrSym.ugetBorrowed.sig = ⟨[.borrowed, .scalar .usize], .borrowed⟩ ∧
    ArrSym.uset.sig = ⟨[.owned, .scalar .usize, .owned], .owned⟩ ∧
    ArrSym.mkArray.sig = ⟨[.owned, .owned], .owned⟩ ∧
    ArrSym.pop.sig = ⟨[.owned], .owned⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `size_t` operand of `usize`/`uget`/`ugetBorrowed`/`uset` is never a boxed object. -/
theorem arrA2_usize_slots :
    ArrSym.uget.sig.args[1]? = some (.scalar .usize) ∧
    ArrSym.ugetBorrowed.sig.args[1]? = some (.scalar .usize) ∧
    ArrSym.uset.sig.args[1]? = some (.scalar .usize) ∧
    ArrSym.usize.retTy = .usize :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Fail-closed names (M4): no shim, no semantics, no arity. -/
theorem arrA2_excluded (arch : TargetArch) :
    ∀ n ∈ [``ptrAddrUnsafe, ``Array.toList, ``Array.mk, ``Array.propagateMark, ``Array.get!Internal],
      arrRuntimeCalleeShim? n = none ∧ arrRuntimeCalleeSem? arch n = none ∧
        arrRuntimeArity? n = none := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- Arity gate (M5, M6): the A2 `lean.h` arities, so a dropped capacity or a kept erased argument
is rejected. -/
theorem arrA2_arity :
    arrRuntimeArity? ``Array.mkEmpty = some 1 ∧ arrRuntimeArity? ``Array.emptyWithCapacity = some 1 ∧
    arrRuntimeArity? ``Array.usize = some 1 ∧ arrRuntimeArity? ``Array.uget = some 2 ∧
    arrRuntimeArity? ``Array.ugetBorrowed = some 2 ∧ arrRuntimeArity? ``Array.uset = some 3 ∧
    arrRuntimeArity? ``Array.replicate = some 2 ∧ arrRuntimeArity? ``Array.pop = some 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem arrA2_mkEmpty_no_capacity_rejected : arrCallArityOk ``Array.mkEmpty 0 = false := rfl

theorem arrA2_uget_erased_rejected : arrCallArityOk ``Array.uget 4 = false := rfl

/-! ## Reference semantics against `lean.h` -/

section Sem

variable {arch : TargetArch} {st : HeapState} {a : Nat} {es : List Val} {c : UInt64}

/-- `lean_mk_empty_array_with_capacity`: a fresh empty array of the unboxed capacity. -/
theorem rt_mkEmptyCap {n : Val} {k : Nat} (hk : idxOf arch n = some k) :
    ArrSym.mkEmptyCap.sem arch [n] st =
      .ok (.objPtr (st.allocArr [] k.toUInt64).1, (st.allocArr [] k.toUInt64).2) ∧
    (st.allocArr [] k.toUInt64).2.readArr (st.allocArr [] k.toUInt64).1 = .ok ([], k.toUInt64) := by
  refine ⟨?_, (readArr_allocArr st (Nat.zero_le _)).1⟩
  simp [ArrSym.sem, hk]

/-- A non-scalar capacity panics (`lean_internal_panic_out_of_memory`). -/
theorem rt_mkEmptyCap_big {n : Val} (hk : idxOf arch n = none) :
    ∃ e, ArrSym.mkEmptyCap.sem arch [n] st = .error e := by
  simp [ArrSym.sem, hk]

/-- `lean_array_size`: the raw `m_size`, unboxed, with the heap unchanged. -/
theorem rt_usize (h : st.readArr a = .ok (es, c)) (hs : es.length < sizeMod arch) :
    ArrSym.usize.sem arch [.objPtr a] st = .ok (.u64 es.length.toUInt64, st) := by
  simp [ArrSym.sem, withArr, h, rawSize, hs, Except.map]

/-- `lean_array_uget`: the element plus one `lean_inc`. -/
theorem rt_uget (h : st.readArr a = .ok (es, c)) {n : Nat} (hn : n < es.length) :
    ArrSym.uget.sem arch [.objPtr a, .u64 n.toUInt64] st =
      (incRefVal st (es.getD n .unit)).map (es.getD n .unit, ·) ∨ n ≥ UInt64.size := by
  by_cases hsz : n < UInt64.size
  · left
    have : (n.toUInt64).toNat = n := by simp [Nat.mod_eq_of_lt hsz]
    simp [ArrSym.sem, withArr, h, rawIdx, this, hn]
  · right; omega

/-- `lean_array_uget` on a raw index word. -/
theorem rt_uget_word (h : st.readArr a = .ok (es, c)) {w : UInt64} (hn : w.toNat < es.length) :
    ArrSym.uget.sem arch [.objPtr a, .u64 w] st =
      (incRefVal st (es.getD w.toNat .unit)).map (es.getD w.toNat .unit, ·) := by
  simp [ArrSym.sem, withArr, h, rawIdx, hn]

/-- `lean_array_uget_borrowed`: the element, with the heap unchanged (no `lean_inc`). -/
theorem rt_ugetBorrowed (h : st.readArr a = .ok (es, c)) {w : UInt64} (hn : w.toNat < es.length) :
    ArrSym.ugetBorrowed.sem arch [.objPtr a, .u64 w] st = .ok (es.getD w.toNat .unit, st) := by
  simp [ArrSym.sem, withArr, h, rawIdx, hn]

/-- `lean_array_uset`: `lean_ensure_exclusive_array`, `lean_dec` of the old slot, store. -/
theorem rt_uset (h : st.readArr a = .ok (es, c)) {w : UInt64} {v : Val} (hn : w.toNat < es.length) :
    ArrSym.uset.sem arch [.objPtr a, .u64 w, v] st = fsetCore st a es c w.toNat v := by
  simp [ArrSym.sem, withArr, h, rawIdx, hn]

/-- `lean_array_uset` on a shared array copies first (`lean_copy_expand_array` without expansion). -/
theorem rt_uset_shared_cow (h1 : st.getObjRefCount a ≠ 1) :
    ensureExclusive st a es c = copyArr st a es c := by
  simp [ensureExclusive, h1]

/-- `lean_array_uset` agrees with `lean_array_fset` at the boxed index (same body after unboxing). -/
theorem rt_uset_eq_fset (h : st.readArr a = .ok (es, c)) {i : Val} {n : Nat}
    (hi : idxOf arch i = some n) (hn : n < es.length) (hw : n < UInt64.size) {v : Val} :
    ArrSym.uset.sem arch [.objPtr a, .u64 n.toUInt64, v] st = ArrSym.fset.sem arch [.objPtr a, i, v] st := by
  have : (n.toUInt64).toNat = n := by simp [Nat.mod_eq_of_lt hw]
  simp [ArrSym.sem, withArr, h, rawIdx, this, hn, hi]

/-- Out of bounds, `uget`/`ugetBorrowed`/`uset` fail closed. -/
theorem rt_uget_oob (h : st.readArr a = .ok (es, c)) {w : UInt64} (hn : es.length ≤ w.toNat) {v : Val} :
    ArrSym.uget.sem arch [.objPtr a, .u64 w] st = .error (.outOfBounds w.toNat es.length) ∧
    ArrSym.ugetBorrowed.sem arch [.objPtr a, .u64 w] st = .error (.outOfBounds w.toNat es.length) ∧
    ArrSym.uset.sem arch [.objPtr a, .u64 w, v] st = .error (.outOfBounds w.toNat es.length) := by
  simp [ArrSym.sem, withArr, h, rawIdx, Nat.not_lt.mpr hn]

/-- A boxed object index is not a `size_t` (M1 at the semantics level). -/
theorem rt_uget_obj_index_rejected (h : st.readArr a = .ok (es, c)) (i : Nat) :
    ∃ e, ArrSym.uget.sem arch [.objPtr a, .objPtr i] st = .error e := by
  simp [ArrSym.sem, withArr, h, rawIdx]

/-- `lean_mk_array(n, v)`: `mkArrayCore` on the unboxed size. -/
theorem rt_mkArray {n v : Val} {sz : Nat} (hk : idxOf arch n = some sz) :
    ArrSym.mkArray.sem arch [n, v] st = mkArrayCore st sz v := by
  simp [ArrSym.sem, hk]

/-- `lean_mk_array(0, v)` drops `v` and allocates an empty array. -/
theorem mkArrayCore_zero (v : Val) :
    mkArrayCore st 0 v = (decRefVal st v).map fun st₂ =>
      (.objPtr (st₂.allocArr [] 0).1, (st₂.allocArr [] 0).2) := by
  unfold mkArrayCore
  cases hd : decRefVal st v <;> simp [Except.map]

/-- `lean_mk_array(n, v)` with `n > 0` adds `n - 1` references to `v` and stores `n` copies. -/
theorem mkArrayCore_pos {sz : Nat} (hsz : sz ≠ 0) (v : Val) :
    mkArrayCore st sz v = (incRefValN st v (sz - 1)).map fun st₂ =>
      (.objPtr (st₂.allocArr (List.replicate sz v) sz.toUInt64).1,
        (st₂.allocArr (List.replicate sz v) sz.toUInt64).2) := by
  unfold mkArrayCore
  simp only [hsz, ↓reduceIte]
  cases incRefValN st v (sz - 1) <;> simp [Except.map]

/-- `lean_inc_n` on a non-owning immediate is the identity. -/
theorem incRefValN_imm (w : UInt64) : ∀ k, incRefValN st (.u64 w) k = .ok st
  | 0 => rfl
  | k + 1 => by simp only [incRefValN, incRefVal]; exact incRefValN_imm w k

/-- `lean_array_pop`: `popCore` after reading the array. -/
theorem rt_pop (h : st.readArr a = .ok (es, c)) :
    ArrSym.pop.sem arch [.objPtr a] st = popCore st a es c := by
  simp [ArrSym.sem, withArr, h]

/-- An exclusive empty array is returned unchanged by `pop`. -/
theorem rt_pop_excl_empty (h : st.readArr a = .ok ([], c)) (h1 : st.getObjRefCount a = 1) :
    ArrSym.pop.sem arch [.objPtr a] st = .ok (.objPtr a, st) := by
  simp [ArrSym.sem, withArr, h, popCore, ensureExclusive, h1]

/-- An exclusive non-empty array: `lean_dec` the last element, keep the prefix in place. -/
theorem rt_pop_excl (h : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1) (hne : es ≠ [])
    {st₂ : HeapState} (hd : decRefVal st (es.getLastD .unit) = .ok st₂) :
    ArrSym.pop.sem arch [.objPtr a] st = .ok (.objPtr a, st₂.writeArr a es.dropLast c) := by
  simp only [ArrSym.sem, withArr, h, popCore, ensureExclusive, h1, ↓reduceIte, hne]
  rw [hd]

end Sem

/-! ## Declaration theorem -/

/-- H3.2-A2 declaration theorem: `lowerRealLCNFDecl_sound_nat_arr` covers declarations calling the
A2 entries, since their names are `arrLCNFTable` entries with their own shims (`ArrCalleesWF`). -/
theorem lowerRealLCNFDecl_sound_nat_arr_a2 (fuel : Nat) (ctx : RealBridgeCtx)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natArrCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (natArrBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_nat_arr fuel ctx hn ha decl args hst hst' v d mangled h_lower h_eval

/-- A context that maps every admitted name it calls to `arrRuntimeCalleeShim?` (what
`buildRealBridgeCtxM` records, A1 and A2 alike) satisfies `ArrCalleesWF`. -/
theorem arrCalleesWF_of_shims (ctx : RealBridgeCtx)
    (h : ∀ fn sym, ctx.findLocalCallee? fn = some sym → (arrSymOfLCNFName? fn).isSome →
      arrRuntimeCalleeShim? fn = some sym) :
    ArrCalleesWF ctx := by
  intro fn sym hloc hs
  apply h fn sym hloc
  simpa [arrRuntimeCalleeSem?] using hs

/-- The union source table resolves every A2 name to its entry's semantics. -/
theorem natArrCalleeSem?_a2 (arch : TargetArch) {fn : Lean.Name} {r : ArrSym}
    (h : arrSymOfLCNFName? fn = some r) : natArrCalleeSem? arch fn = some (r.sem arch) := by
  simp [natArrCalleeSem?, natRuntimeCalleeSem?_of_arr arch h, arrRuntimeCalleeSem?, h]

/-- The union shim table resolves every A2 shim to its entry's semantics. -/
theorem natArrBridgeFuncTable_a2 (arch : TargetArch) (r : ArrSym) :
    natArrBridgeFuncTable arch r.shim = some (r.sem arch) := by
  simp [natArrBridgeFuncTable, natBridgeFuncTable_arr_none, arrBridgeFuncTable_sym]

/-! ## Seeded mutants -/

/-- M1: `uget` that unboxes its index as a tagged `Nat` (`lean_unbox`). -/
def mutantUgetBoxed (arch : TargetArch) : FnSem
  | [.objPtr a, i], st => withArr st a fun es _ =>
    match idxOf arch i with
    | some n => if n < es.length then (incRefVal st (es.getD n .unit)).map (es.getD n .unit, ·)
      else .error (.outOfBounds n es.length)
    | none => .error (.typeError "mutant")
  | _, _ => .error (.typeError "mutant")

/-- M2: `replicate` with `(n, v)` swapped. -/
def mutantReplicateSwapped (arch : TargetArch) : FnSem
  | [n, v], st => ArrSym.mkArray.sem arch [v, n] st
  | _, _ => .error (.typeError "mutant")

/-- M3a: `ugetBorrowed` that adds a reference (an owned result where `lean.h` returns borrowed). -/
def mutantUgetBorrowedInc (arch : TargetArch) : FnSem
  | args, st => ArrSym.uget.sem arch args st

/-- M3b: `uset` that writes in place without `lean_ensure_exclusive_array`. -/
def mutantUsetNoCow : FnSem
  | [.objPtr a, .u64 w, v], st => withArr st a fun es c =>
    if w.toNat < es.length then
      match decRefVal st (es.getD w.toNat .unit) with
      | .ok st₂ => .ok (.objPtr a, st₂.writeArr a (es.set w.toNat v) c)
      | .error e => .error e
    else .error (.outOfBounds w.toNat es.length)
  | _, _ => .error (.typeError "mutant")

section Concrete

local notation "σ₂" => HeapState.mk [] 2 [] [(Bool.true, 2, 2), (Bool.true, 1, 1)]
  [HeapObj.mk 2 arrTag [Val.u64 5, Val.objPtr 1] [Val.u64 4], HeapObj.mk 1 0 [] []]

local notation "σ₁" => HeapState.mk [] 2 [] [(Bool.true, 2, 1), (Bool.true, 1, 1)]
  [HeapObj.mk 2 arrTag [Val.u64 5, Val.objPtr 1] [Val.u64 4], HeapObj.mk 1 0 [] []]

/-- Positive witnesses on `σ₁`/`σ₂`: `usize = 2` raw, `uget 1` adds a reference to object `1`,
`ugetBorrowed 1` does not, shared `uset` preserves the source, `pop` drops the last element,
`replicate 3 x` stores three copies, `mkEmpty 8` has capacity 8. -/
theorem arrA2_witnesses :
    (ArrSym.usize.sem .x86_64 [.objPtr 2] σ₂).toOption.map (·.1) = some (.u64 2) ∧
    rcAfter (ArrSym.uget.sem .x86_64 [.objPtr 2, .u64 1] σ₂) 1 = some 2 ∧
    rcAfter (ArrSym.ugetBorrowed.sem .x86_64 [.objPtr 2, .u64 1] σ₂) 1 = some 1 ∧
    arrAfter (ArrSym.uset.sem .x86_64 [.objPtr 2, .u64 0, .u64 7] σ₂) 2 =
      some ([.u64 5, .objPtr 1], 4) ∧
    arrAfter (ArrSym.uset.sem .x86_64 [.objPtr 2, .u64 0, .u64 7] σ₂) 3 =
      some ([.u64 7, .objPtr 1], 4) ∧
    arrAfter (ArrSym.pop.sem .x86_64 [.objPtr 2] σ₁) 2 = some ([.u64 5], 4) ∧
    rcAfter (ArrSym.pop.sem .x86_64 [.objPtr 2] σ₁) 1 = some 0 ∧
    arrAfter (ArrSym.mkArray.sem .x86_64 [.u64 (tagSmallWord 3), .objPtr 1] σ₁) 3 =
      some ([.objPtr 1, .objPtr 1, .objPtr 1], 3) ∧
    rcAfter (ArrSym.mkArray.sem .x86_64 [.u64 (tagSmallWord 3), .objPtr 1] σ₁) 1 = some 3 ∧
    arrAfter (ArrSym.mkEmptyCap.sem .x86_64 [.u64 (tagSmallWord 8)] σ₁) 3 = some ([], 8) := by
  decide

/-- M1 killed: the boxed reading of raw index `0` is tagged `Nat` `0`'s word, so the mutant
rejects a raw index the reference accepts. -/
theorem mutantUgetBoxed_killed :
    (mutantUgetBoxed .x86_64 [.objPtr 2, .u64 0] σ₂).toOption.map (·.1) ≠
      (ArrSym.uget.sem .x86_64 [.objPtr 2, .u64 0] σ₂).toOption.map (·.1) := by
  decide

/-- M2 killed: swapping `(n, v)` builds a different array. -/
theorem mutantReplicateSwapped_killed :
    arrAfter (mutantReplicateSwapped .x86_64 [.u64 (tagSmallWord 2), .u64 (tagSmallWord 1)] σ₁) 3 ≠
      arrAfter (ArrSym.mkArray.sem .x86_64 [.u64 (tagSmallWord 2), .u64 (tagSmallWord 1)] σ₁) 3 := by
  decide

/-- M3a killed: `ugetBorrowed` with an extra `lean_inc` changes the element's count. -/
theorem mutantUgetBorrowedInc_killed :
    rcAfter (mutantUgetBorrowedInc .x86_64 [.objPtr 2, .u64 1] σ₂) 1 ≠
      rcAfter (ArrSym.ugetBorrowed.sem .x86_64 [.objPtr 2, .u64 1] σ₂) 1 := by
  decide

/-- M3b killed: in-place `uset` on a shared array is observed by the other holder. -/
theorem mutantUsetNoCow_killed :
    arrAfter (mutantUsetNoCow [.objPtr 2, .u64 0, .u64 7] σ₂) 2 ≠
      arrAfter (ArrSym.uset.sem .x86_64 [.objPtr 2, .u64 0, .u64 7] σ₂) 2 := by
  decide

/-- M3b non-triviality: on an exclusive array the mutant agrees with the reference. -/
theorem mutantUsetNoCow_agrees_excl :
    arrAfter (mutantUsetNoCow [.objPtr 2, .u64 0, .u64 7] σ₁) 2 =
      arrAfter (ArrSym.uset.sem .x86_64 [.objPtr 2, .u64 0, .u64 7] σ₁) 2 := by
  decide

end Concrete

end LeanNative.Proofs.H3.ArrayBridgeA2
