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

end LeanNative.Proofs.H3.ArrayBridge
