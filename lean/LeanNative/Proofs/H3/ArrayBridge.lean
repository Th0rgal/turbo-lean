import LeanNative.Proofs.H3.NatBridge
import LeanNative.Runtime.ArrayRuntime

/-!
# H3.2-A1: `Array` in the real LCNF bridge

An admitted `Array` operation (`arrLCNFTable`) is a local callee `fn ↦ shim` that also sits in
`erasedDropCallees` (`buildRealBridgeCtxM`): the lowered non-extern `.call shim` passes only the
runtime (`.fvar`) arguments (`localCallArgs`), the exact `lean.h` arity of `ArrSym.sem`, and the
source semantics `evalLetValue` evaluates the same filtered list.

The source table `arrRuntimeCalleeSem? arch` gives each admitted name its reference semantics
(`ArrSym.sem`, proved against `lean.h` in `ArraySoundness`); the LNIR table `arrBridgeFuncTable arch`
gives each shim the same `FnSem`, so the refinement is reflexive. `lowerRealLCNFDecl_sound_arr` is the
declaration theorem under these two tables and `lowerRealLCNFDecl_sound_nat_arr` the one under the
union with the `Nat` tables, both derived from `lowerRealLCNFDecl_sound_with` without changing
`lowerRealLCNFDecl_sound`. The side condition `ArrCalleesWF` says the context maps each admitted
`Array` name to its own shim, which `buildRealBridgeCtxM` establishes.
-/

namespace LeanNative.Proofs.H3.ArrayBridge

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.NatBridge

/-- The context maps every admitted `Array` operation it calls to that name's shim. -/
def ArrCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (arrRuntimeCalleeSem? ctx.arch fn).isSome →
    arrRuntimeCalleeShim? fn = some sym

theorem arrSym_shim_not_builtin (r : ArrSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [ArrSym.shim, ArrSym.stem, builtinCallNames]

theorem arrSym_find_shim (r : ArrSym) : ArrSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem arrBridgeFuncTable_sym (arch : TargetArch) (r : ArrSym) :
    arrBridgeFuncTable arch r.shim = some (r.sem arch) := by
  simp only [arrBridgeFuncTable, arrSym_find_shim, Option.map_some]

/-- No `Array` shim is a `Nat` operation shim. -/
theorem arrSym_shim_not_natRt (r : ArrSym) : NatRtSym.all.find? (·.shim == r.shim) = none := by
  cases r <;> decide

/-- No `Array` shim is a `Nat` conversion shim. -/
theorem arrSym_shim_not_natConv (r : ArrSym) : NatConvSym.all.find? (·.shim == r.shim) = none := by
  cases r <;> decide

theorem natBridgeFuncTable_arr_none (arch : TargetArch) (r : ArrSym) :
    natBridgeFuncTable arch r.shim = none := by
  simp only [natBridgeFuncTable, arrSym_shim_not_natRt, arrSym_shim_not_natConv, Option.map_none]

/-- No `Array` LCNF name is an admitted `Nat` operation or conversion. -/
theorem natRuntimeCalleeSem?_of_arr (arch : TargetArch) {fn : Lean.Name} {r : ArrSym}
    (h : arrSymOfLCNFName? fn = some r) : natRuntimeCalleeSem? arch fn = none := by
  have hmem : (fn, r) ∈ arrLCNFTable := by
    unfold arrSymOfLCNFName? at h
    cases hf : arrLCNFTable.find? (fun p => p.1 == fn) with
    | none => rw [hf] at h; exact nomatch h
    | some p =>
      rw [hf] at h; injection h with hr
      have hp := List.find?_some hf
      have hm := List.mem_of_find?_eq_some hf
      have : p.1 = fn := by simpa using hp
      rcases p with ⟨a, b⟩
      dsimp only at this hr
      subst this
      subst hr
      exact hm
  simp only [arrLCNFTable, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

/-- `arrBridgeFuncTable` refines `arrRuntimeCalleeSem?` (with equal semantics) at every local callee. -/
theorem funcsRel_arr (ctx : RealBridgeCtx) (hwf : ArrCalleesWF ctx) :
    FuncsRel ctx (arrRuntimeCalleeSem? ctx.arch) (arrBridgeFuncTable ctx.arch) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold arrRuntimeCalleeSem? at hsf
  unfold arrRuntimeCalleeShim? at hshim
  cases hr : arrSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨arrSym_shim_not_builtin r, _, arrBridgeFuncTable_sym ctx.arch r, fun _ _ _ h => h⟩

/-- H3.2-A1 declaration theorem: a declaration that lowers (with admitted `Array` calls on their
    runtime arguments) and runs under the `Array` reference semantics is reproduced by the lowered
    body under the shim table `arrBridgeFuncTable`. -/
theorem lowerRealLCNFDecl_sound_arr (fuel : Nat) (ctx : RealBridgeCtx) (hwf : ArrCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (arrRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (arrBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_arr ctx hwf) h_lower h_eval

/-- The runtime-table form: the same run under every runtime table `rt`. -/
theorem lowerRealLCNFDecl_sound_arr_rt (fuel : Nat) (ctx : RealBridgeCtx) (hwf : ArrCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d) (rt : RuntimeTable)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (arrRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalCodeRt rt fuel ((d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
      hst d.body (arrBridgeFuncTable ctx.arch) = .ok (v, hst') :=
  StrLit.lowerRealLCNFDecl_sound_str fuel ctx decl d mangled h_lower rt _ _ (funcsRel_arr ctx hwf)
    args hst hst' v h_eval

/-- Source table of the admitted `Nat` and `Array` runtime callees (disjoint names). -/
def natArrCalleeSem? (arch : TargetArch) (fn : Lean.Name) : Option FnSem :=
  (natRuntimeCalleeSem? arch fn).or (arrRuntimeCalleeSem? arch fn)

/-- LNIR call table of the `Nat` and `Array` shims (disjoint symbols). -/
def natArrBridgeFuncTable (arch : TargetArch) (s : String) : Option FnSem :=
  (natBridgeFuncTable arch s).or (arrBridgeFuncTable arch s)

/-- The union table refines the union source table, given both well-formedness conditions. -/
theorem funcsRel_nat_arr (ctx : RealBridgeCtx) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) :
    FuncsRel ctx (natArrCalleeSem? ctx.arch) (natArrBridgeFuncTable ctx.arch) := by
  intro fn sym f hloc hsf
  unfold natArrCalleeSem? at hsf
  cases hns : natRuntimeCalleeSem? ctx.arch fn with
  | some fn' =>
    rw [hns] at hsf; simp only [Option.some_or] at hsf
    injection hsf with hf; subst hf
    rcases funcsRel_nat ctx hn fn sym _ hloc hns with ⟨hb, g, hg, hfg⟩
    exact ⟨hb, g, by simp only [natArrBridgeFuncTable, hg, Option.some_or], hfg⟩
  | none =>
    rw [hns] at hsf; simp only [Option.none_or] at hsf
    have hshim := ha fn sym hloc (by rw [hsf]; rfl)
    unfold arrRuntimeCalleeSem? at hsf
    unfold arrRuntimeCalleeShim? at hshim
    cases hr : arrSymOfLCNFName? fn with
    | none => rw [hr] at hsf; exact nomatch hsf
    | some r =>
      rw [hr] at hsf hshim
      injection hsf with hf; injection hshim with hs
      subst hf; subst hs
      refine ⟨arrSym_shim_not_builtin r, r.sem ctx.arch, ?_, fun _ _ _ h => h⟩
      simp only [natArrBridgeFuncTable, natBridgeFuncTable_arr_none, arrBridgeFuncTable_sym,
        Option.none_or]

/-- H3.2-N1 + A1 declaration theorem: admitted `Nat` and `Array` runtime calls together. -/
theorem lowerRealLCNFDecl_sound_nat_arr (fuel : Nat) (ctx : RealBridgeCtx)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natArrCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (natArrBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_nat_arr ctx hn ha)
    h_lower h_eval

/-- The runtime-table form of `lowerRealLCNFDecl_sound_nat_arr`. -/
theorem lowerRealLCNFDecl_sound_nat_arr_rt (fuel : Nat) (ctx : RealBridgeCtx)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d) (rt : RuntimeTable)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natArrCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalCodeRt rt fuel ((d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
      hst d.body (natArrBridgeFuncTable ctx.arch) = .ok (v, hst') :=
  StrLit.lowerRealLCNFDecl_sound_str fuel ctx decl d mangled h_lower rt _ _ (funcsRel_nat_arr ctx hn ha)
    args hst hst' v h_eval

/-- A context with no `Array` callee is well formed. -/
theorem arrCalleesWF_of_none (ctx : RealBridgeCtx)
    (h : ∀ fn, (arrRuntimeCalleeSem? ctx.arch fn).isSome → ctx.findLocalCallee? fn = none) :
    ArrCalleesWF ctx := by
  intro fn sym hloc hs; rw [h fn hs] at hloc; exact nomatch hloc

/-- `localCallArgs` keeps every argument of a callee outside `erasedDropCallees`. -/
theorem localCallArgs_of_not_drop (ctx : RealBridgeCtx) (fn : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (h : ctx.dropsErasedArgs fn = false) :
    localCallArgs ctx fn args = args := by
  simp [localCallArgs, h]

/-- For an `erasedDropCallees` runtime shim, `localCallArgs` passes only variables, so the source
    evaluates exactly the runtime arguments (no erased placeholder reaches `ArrSym.sem`). -/
theorem localCallArgs_drop_runtime (ctx : RealBridgeCtx) (fn : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (h : ctx.dropsErasedArgs fn = true) :
    ∀ a ∈ localCallArgs ctx fn args, isRuntimeArg a = true := by
  intro a ha
  simp only [localCallArgs, h, ↓reduceIte, List.mem_filter] at ha
  exact ha.2

/-- `Array.size` evaluates to the boxed size on its single runtime argument. -/
theorem arr_getSize_sem (arch : TargetArch) (st : HeapState) (a : Nat) (es : List Val) (c : UInt64)
    (h : st.readArr a = .ok (es, c)) :
    arrRuntimeCalleeSem? arch ``Array.size = some (ArrSym.getSize.sem arch) ∧
      ArrSym.getSize.sem arch [.objPtr a] st = (boxSize arch es.length).map (·, st) := by
  refine ⟨rfl, ?_⟩
  simp only [ArrSym.sem, withArr, h]

/-- Mutant (erased-arg drop): passing the erased type argument `[0, a]` to `lean_array_get_size`
    fails closed, so the drop is necessary. -/
theorem arr_getSize_erased_arity_rejected (arch : TargetArch) (st : HeapState) (a : Nat) :
    ∃ e, ArrSym.getSize.sem arch [.u64 0, .objPtr a] st = .error e :=
  ⟨_, rfl⟩

/-- Mutant (table): `ptrAddrUnsafe` is not an admitted `Array` callee (no shim, no semantics). -/
theorem ptrAddrUnsafe_not_admitted (arch : TargetArch) :
    arrRuntimeCalleeShim? ``ptrAddrUnsafe = none ∧ arrRuntimeCalleeSem? arch ``ptrAddrUnsafe = none :=
  ⟨rfl, rfl⟩

/-! ## H3.2-A3: remaining Array shims (`propagateMark`, `markLinear`, `toList`, `mk`) & `isExclusiveUnsafe` -/

theorem arrA3_lcnf :
    arrSymOfLCNFName? ``Array.propagateMark = some .propagateMark ∧
    arrSymOfLCNFName? ``Array.markLinear = some .markLinear ∧
    arrSymOfLCNFName? ``Array.toList = some .toList ∧
    arrSymOfLCNFName? ``Array.mk = some .arrayMk ∧
    arrSymOfLCNFName? ``isExclusiveUnsafe = some .isExclusiveObj :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem arrA3_shim (arch : TargetArch) :
    arrRuntimeCalleeShim? ``Array.propagateMark = some "lean_native_rt_array_propagate_mark" ∧
    arrRuntimeCalleeShim? ``Array.markLinear = some "lean_native_rt_array_mark_linear" ∧
    arrRuntimeCalleeShim? ``Array.toList = some "lean_native_rt_array_to_list" ∧
    arrRuntimeCalleeShim? ``Array.mk = some "lean_native_rt_array_mk" ∧
    arrRuntimeCalleeShim? ``isExclusiveUnsafe = some "lean_native_rt_is_exclusive_obj" ∧
    arrBridgeFuncTable arch "lean_native_rt_array_propagate_mark" = some (ArrSym.propagateMark.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_array_mark_linear" = some (ArrSym.markLinear.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_array_to_list" = some (ArrSym.toList.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_array_mk" = some (ArrSym.arrayMk.sem arch) ∧
    arrBridgeFuncTable arch "lean_native_rt_is_exclusive_obj" = some (ArrSym.isExclusiveObj.sem arch) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    arrBridgeFuncTable_sym arch .propagateMark, arrBridgeFuncTable_sym arch .markLinear,
    arrBridgeFuncTable_sym arch .toList, arrBridgeFuncTable_sym arch .arrayMk,
    arrBridgeFuncTable_sym arch .isExclusiveObj⟩

/-- Exact `lean.h` ABI prototypes for the five H3.2-A3 entries. -/
theorem arrA3_sigs :
    ArrSym.propagateMark.sig = ⟨[.borrowed, .owned], .owned⟩ ∧
    ArrSym.markLinear.sig = ⟨[.owned], .owned⟩ ∧
    ArrSym.toList.sig = ⟨[.owned], .owned⟩ ∧
    ArrSym.arrayMk.sig = ⟨[.owned], .owned⟩ ∧
    ArrSym.isExclusiveObj.sig = ⟨[.borrowed], .scalar .u8⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `lean.h` runtime arities for the five H3.2-A3 entries. -/
theorem arrA3_arity :
    arrRuntimeArity? ``Array.propagateMark = some 2 ∧
    arrRuntimeArity? ``Array.markLinear = some 1 ∧
    arrRuntimeArity? ``Array.toList = some 1 ∧
    arrRuntimeArity? ``Array.mk = some 1 ∧
    arrRuntimeArity? ``isExclusiveUnsafe = some 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- M5: `arrCallArityOk` rejects un-dropped erased arguments on H3.2-A3 callees. -/
theorem arrA3_erased_arity_rejected :
    arrCallArityOk ``Array.propagateMark 4 = false ∧
    arrCallArityOk ``Array.markLinear 2 = false ∧
    arrCallArityOk ``Array.toList 2 = false ∧
    arrCallArityOk ``Array.mk 2 = false ∧
    arrCallArityOk ``isExclusiveUnsafe 2 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `lean_array_propagate_mark` on live `src` and exclusive `dst` returns `dst` with heap unchanged
(so `src` is borrowed and never consumed, and `dst` stays exclusive). -/
theorem rt_propagateMark_excl (arch : TargetArch) (st : HeapState) {src dst : Nat}
    {es₁ es₂ : List Val} {c₁ c₂ : UInt64}
    (hs : st.readArr src = .ok (es₁, c₁)) (hd : st.readArr dst = .ok (es₂, c₂))
    (h1 : st.getObjRefCount dst = 1) :
    ArrSym.propagateMark.sem arch [.objPtr src, .objPtr dst] st = .ok (.objPtr dst, st) ∧
      ArrSym.isExclusiveObj.sem arch [.objPtr dst] st = .ok (.u64 1, st) := by
  exact ⟨by simp [ArrSym.sem, withArr, hs, hd], by simp [ArrSym.sem, h1]⟩

/-- `lean_array_propagate_mark` on unmarked `src` and shared `dst` (`rc ≥ 2`) returns `dst`
unchanged (`lean.h:1153-1156`), preserving pointer identity and refcount so
`lean_is_exclusive_obj` still observes `0`. -/
theorem rt_propagateMark_shared_preserves (arch : TargetArch) (st : HeapState) {src dst : Nat}
    {es₁ es₂ : List Val} {c₁ c₂ : UInt64}
    (hs : st.readArr src = .ok (es₁, c₁)) (hd : st.readArr dst = .ok (es₂, c₂))
    (h0 : st.getObjRefCount dst ≠ 0) (h1 : st.getObjRefCount dst ≠ 1) :
    ArrSym.propagateMark.sem arch [.objPtr src, .objPtr dst] st = .ok (.objPtr dst, st) ∧
      ArrSym.isExclusiveObj.sem arch [.objPtr dst] st = .ok (.u64 0, st) := by
  exact ⟨by simp [ArrSym.sem, withArr, hs, hd], by simp [ArrSym.sem, h0, h1]⟩

/-- `lean_array_mark_linear` on an exclusive array returns it unchanged. -/
theorem rt_markLinear_excl (arch : TargetArch) (st : HeapState) {a : Nat}
    {es : List Val} {c : UInt64}
    (ha : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a = 1) :
    ArrSym.markLinear.sem arch [.objPtr a] st = .ok (.objPtr a, st) := by
  simp [ArrSym.sem, withArr, ha, ensureExclusive, h1, Except.map]

/-- `lean_array_mark_linear` on a shared array copies via `copyArr` (`lean_ensure_exclusive_array`). -/
theorem rt_markLinear_shared_cow (arch : TargetArch) (st : HeapState) {a : Nat}
    {es : List Val} {c : UInt64}
    (ha : st.readArr a = .ok (es, c)) (h1 : st.getObjRefCount a ≠ 1) :
    ArrSym.markLinear.sem arch [.objPtr a] st =
      (copyArr st a es c).map fun (r, st') => (.objPtr r, st') := by
  simp [ArrSym.sem, withArr, ha, ensureExclusive, h1]

/-- `lean_array_to_list` on an exclusive empty array frees its shell and returns `List.nil`. -/
theorem rt_toList_empty_excl (arch : TargetArch) (st : HeapState) {a : Nat} {c : UInt64}
    (ha : st.readArr a = .ok ([], c)) (h1 : st.getObjRefCount a = 1) :
    ArrSym.toList.sem arch [.objPtr a] st = .ok (listNilVal, st.setObjRc a 0) := by
  simp [ArrSym.sem, withArr, ha, toListCore, h1, allocListFromElems]

/-- `lean_array_mk` on `List.nil` allocates a fresh empty array of capacity `0`. -/
theorem rt_arrayMk_nil (arch : TargetArch) (st : HeapState) :
    ArrSym.arrayMk.sem arch [listNilVal] st =
      .ok (.objPtr (st.allocArr [] 0).1, (st.allocArr [] 0).2) := by
  simp [ArrSym.sem, arrayMkCore, listNilVal, consumeListFuel]

/-- `lean_is_exclusive_obj` on a live exclusive object returns `1` with the heap unchanged. -/
theorem rt_isExclusiveObj_excl (arch : TargetArch) (st : HeapState) {a : Nat}
    (h1 : st.getObjRefCount a = 1) :
    ArrSym.isExclusiveObj.sem arch [.objPtr a] st = .ok (.u64 1, st) := by
  simp [ArrSym.sem, h1]

/-- `lean_is_exclusive_obj` on a shared object (`rc > 1`) returns `0` with the heap unchanged. -/
theorem rt_isExclusiveObj_shared (arch : TargetArch) (st : HeapState) {a : Nat}
    (h0 : st.getObjRefCount a ≠ 0) (h1 : st.getObjRefCount a ≠ 1) :
    ArrSym.isExclusiveObj.sem arch [.objPtr a] st = .ok (.u64 0, st) := by
  simp [ArrSym.sem, h0, h1]

/-- `lean_is_exclusive_obj` on a freed object (`rc = 0`) fails closed with `.useAfterFree`. -/
theorem rt_isExclusiveObj_uaf (arch : TargetArch) (st : HeapState) {a : Nat}
    (h0 : st.getObjRefCount a = 0) :
    ArrSym.isExclusiveObj.sem arch [.objPtr a] st = .error (.useAfterFree a) := by
  simp [ArrSym.sem, h0]

/-- H3.2-A3 declaration soundness theorem: declarations calling `Array.propagateMark`,
`Array.markLinear`, `Array.toList`, `Array.mk`, or `isExclusiveUnsafe` are covered by
`lowerRealLCNFDecl_sound_nat_arr` without modifying core bridge proofs. -/
theorem lowerRealLCNFDecl_sound_nat_arr_a3 (fuel : Nat) (ctx : RealBridgeCtx)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natArrCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (natArrBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_nat_arr fuel ctx hn ha decl args hst hst' v d mangled h_lower h_eval

/-- M1 mutant: `propagateMark` that consumes `src` (owned instead of borrowed). -/
def mutantPropagateMarkConsumeSrc (arch : TargetArch) : FnSem
  | [.objPtr src, .objPtr dst], st =>
    match ArrSym.propagateMark.sem arch [.objPtr src, .objPtr dst] st with
    | .ok (res, st₁) => (decRefVal st₁ (.objPtr src)).map (res, ·)
    | .error e => .error e
  | _, _ => .error (.typeError "mutant")

/-- M2 mutant: `markLinear` as plain identity without `lean_ensure_exclusive_array`. -/
def mutantMarkLinearIdentity : FnSem
  | [.objPtr a], st => withArr st a fun _ _ => .ok (.objPtr a, st)
  | _, _ => .error (.typeError "mutant")

section A3Concrete

private def a3HeapPair : HeapState :=
  HeapState.mk [] 2 [] [(true, 2, 1), (true, 1, 1)]
    [HeapObj.mk 2 arrTag [.u64 11, .u64 22] [.u64 4], HeapObj.mk 1 arrTag [.u64 9] [.u64 2]]

private def a3HeapShared : HeapState :=
  HeapState.mk [] 2 [] [(true, 2, 2), (true, 1, 1)]
    [HeapObj.mk 2 arrTag [.u64 11, .objPtr 1] [.u64 4], HeapObj.mk 1 0 [] []]

/-- M1 killed: consuming `src` drops its RC to `0`, whereas `propagateMark` leaves `src` live. -/
theorem mutantPropagateMarkConsumeSrc_killed :
    rcAfter (mutantPropagateMarkConsumeSrc .x86_64 [.objPtr 1, .objPtr 2] a3HeapPair) 1 ≠
      rcAfter (ArrSym.propagateMark.sem .x86_64 [.objPtr 1, .objPtr 2] a3HeapPair) 1 := by
  decide

/-- M2 killed: plain-identity `markLinear` fails to allocate a fresh exclusive copy on a shared array. -/
theorem mutantMarkLinearIdentity_killed :
    (mutantMarkLinearIdentity [.objPtr 2] a3HeapShared).toOption.map (·.1) ≠
      (ArrSym.markLinear.sem .x86_64 [.objPtr 2] a3HeapShared).toOption.map (·.1) := by
  decide

/-- M3 witness: `toList` followed by `Array.mk` preserves element order and length. -/
theorem arrA3_toList_arrayMk_roundtrip :
    (match ArrSym.toList.sem .x86_64 [.objPtr 2] a3HeapPair with
     | .ok (lst, st₁) =>
       match ArrSym.arrayMk.sem .x86_64 [lst] st₁ with
       | .ok (.objPtr r, st₂) => (st₂.readArr r).toOption
       | _ => none
     | .error _ => none) = some ([.u64 11, .u64 22], 2) := by
  decide

/-- M4 witness: `isExclusiveUnsafe` distinguishes exclusive (`1`) vs shared (`0`) heap objects. -/
theorem arrA3_isExclusiveObj_witness :
    (ArrSym.isExclusiveObj.sem .x86_64 [.objPtr 1] a3HeapShared).toOption.map (·.1) = some (.u64 1) ∧
    (ArrSym.isExclusiveObj.sem .x86_64 [.objPtr 2] a3HeapShared).toOption.map (·.1) = some (.u64 0) := by
  decide

end A3Concrete

end LeanNative.Proofs.H3.ArrayBridge
