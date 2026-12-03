import LeanNative.Proofs.H3.ArrayBridge
import LeanNative.Runtime.ClosureRuntime

/-!
# H3.2-C1a: closures in the real LCNF bridge

With `allowClosures` (non-exported Stage-1D heap declarations only), `lowerImpureStepPure` lowers
`let x := f a₁ … aₙ` (`f` a closure variable, `1 ≤ n ≤ 16`) to `lean_apply_n(f, a₁, …, aₙ)` and
`let x := pap g a₁ … aₙ` (`g` a local declaration of arity `m > n`) to `lean_alloc_closure(g, m, n)`
followed by `lean_closure_set(x, i, aᵢ)`. Erased arguments are passed as `lean_box(0)`, as stock
`EmitC` does and as `evalJpArg` evaluates them; an external `pap` target fails closed.

The calls go through the synthetic local callees `closureApplyCallee n`, `closureAllocCallee` and
`closureSetCallee`, which `buildRealBridgeCtxM` maps to the shims `ClosureRtSym.shim`. The source
table `closureCalleeSem? fuel fns` gives each callee the reference semantics `ClosureRtSym.sem`; the
LNIR table `closureBridgeFuncTable fuel fns` gives each shim the same `FnSem`, so the refinement is
reflexive. `lowerRealLCNFDecl_sound_closure` and `lowerRealLCNFDecl_sound_nat_arr_closure` are
derived from `lowerRealLCNFDecl_sound_with` without changing `lowerRealLCNFDecl_sound`.
-/

namespace LeanNative.Proofs.H3.ClosureBridge

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.NatBridge
open LeanNative.Proofs.H3.ArrayBridge

/-- The closure runtime entry a synthetic closure callee stands for. -/
def closureSymOfCallee? (n : Lean.Name) : Option ClosureRtSym :=
  if n == closureAllocCallee then some .allocClosure
  else if n == closureSetCallee then some .closureSet
  else match n with
    | .num p k => if p == `_lean_native.closure.apply then ClosureRtSym.applyOfArity? k else none
    | _ => none

/-- Source table of the closure callees: each one's reference semantics. -/
def closureCalleeSem? (fuel : Nat) (fns : ClosureFnTable) (n : Lean.Name) : Option FnSem :=
  (closureSymOfCallee? n).map (ClosureRtSym.sem fuel fns)

/-- The shim each closure callee lowers to. -/
def closureCalleeShim? (n : Lean.Name) : Option String :=
  (closureSymOfCallee? n).map ClosureRtSym.shim

/-- LNIR call table of the closure shims. -/
def closureBridgeFuncTable (fuel : Nat) (fns : ClosureFnTable) : String → Option FnSem := fun s =>
  (ClosureRtSym.all.find? (·.shim == s)).map (ClosureRtSym.sem fuel fns)

/-- The context maps every closure callee it calls to that callee's shim. -/
def ClosureCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (closureSymOfCallee? fn).isSome →
    closureCalleeShim? fn = some sym

theorem closureRtSym_shim_not_builtin (r : ClosureRtSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [ClosureRtSym.shim, ClosureRtSym.stem, builtinCallNames]

theorem closureRtSym_find_shim (r : ClosureRtSym) : ClosureRtSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem closureBridgeFuncTable_sym (fuel : Nat) (fns : ClosureFnTable) (r : ClosureRtSym) :
    closureBridgeFuncTable fuel fns r.shim = some (r.sem fuel fns) := by
  simp only [closureBridgeFuncTable, closureRtSym_find_shim, Option.map_some]

/-- No closure shim is a `Nat` operation shim. -/
theorem closureRtSym_shim_not_natRt (r : ClosureRtSym) : NatRtSym.all.find? (·.shim == r.shim) = none := by
  cases r <;> decide

/-- No closure shim is a `Nat` conversion shim. -/
theorem closureRtSym_shim_not_natConv (r : ClosureRtSym) :
    NatConvSym.all.find? (·.shim == r.shim) = none := by
  cases r <;> decide

/-- No closure shim is an `Array` shim. -/
theorem closureRtSym_shim_not_arr (r : ClosureRtSym) : ArrSym.all.find? (·.shim == r.shim) = none := by
  cases r <;> decide

theorem natArrBridgeFuncTable_closure_none (arch : TargetArch) (r : ClosureRtSym) :
    natArrBridgeFuncTable arch r.shim = none := by
  simp only [natArrBridgeFuncTable, natBridgeFuncTable, arrBridgeFuncTable, closureRtSym_shim_not_natRt,
    closureRtSym_shim_not_natConv, closureRtSym_shim_not_arr, Option.map_none, Option.none_or]

theorem closureBridgeFuncTable_shim {fuel : Nat} {fns : ClosureFnTable} {s : String} {g : FnSem}
    (h : closureBridgeFuncTable fuel fns s = some g) : ∃ r : ClosureRtSym, s = r.shim := by
  unfold closureBridgeFuncTable at h
  cases hf : ClosureRtSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `closureBridgeFuncTable` refines `closureCalleeSem?` (with equal semantics) at every local callee. -/
theorem funcsRel_closure (ctx : RealBridgeCtx) (fuel : Nat) (fns : ClosureFnTable) (hwf : ClosureCalleesWF ctx) :
    FuncsRel ctx (closureCalleeSem? fuel fns) (closureBridgeFuncTable fuel fns) := by
  intro fn sym f hloc hsf
  unfold closureCalleeSem? at hsf
  cases hr : closureSymOfCallee? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    have hshim := hwf fn sym hloc (by rw [hr]; rfl)
    unfold closureCalleeShim? at hshim
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨closureRtSym_shim_not_builtin r, _, closureBridgeFuncTable_sym fuel fns r, fun _ _ _ h => h⟩

/-- H3.2-C1a declaration theorem: a declaration that lowers (with closure applications and partial
    applications) and runs under the closure reference semantics is reproduced by the lowered body
    under the shim table `closureBridgeFuncTable`. -/
theorem lowerRealLCNFDecl_sound_closure (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (hwf : ClosureCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (closureCalleeSem? cfuel fns) = .ok (v, hst')) :
    evalDeclWith fuel (closureBridgeFuncTable cfuel fns) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_closure ctx cfuel fns hwf)
    h_lower h_eval

/-- The runtime-table form of `lowerRealLCNFDecl_sound_closure`. -/
theorem lowerRealLCNFDecl_sound_closure_rt (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (hwf : ClosureCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d) (rt : RuntimeTable)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (closureCalleeSem? cfuel fns) = .ok (v, hst')) :
    evalCodeRt rt fuel ((d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
      hst d.body (closureBridgeFuncTable cfuel fns) = .ok (v, hst') :=
  StrLit.lowerRealLCNFDecl_sound_str fuel ctx decl d mangled h_lower rt _ _
    (funcsRel_closure ctx cfuel fns hwf) args hst hst' v h_eval

/-- Source table of the closure, `Nat` and `Array` runtime callees. -/
def natArrClosureCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (fn : Lean.Name) :
    Option FnSem :=
  (closureCalleeSem? cfuel fns fn).or (natArrCalleeSem? arch fn)

/-- LNIR call table of the closure, `Nat` and `Array` shims (disjoint symbols). -/
def natArrClosureBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (s : String) :
    Option FnSem :=
  (closureBridgeFuncTable cfuel fns s).or (natArrBridgeFuncTable arch s)

/-- The union table refines the union source table, given the three well-formedness conditions. -/
theorem funcsRel_nat_arr_closure (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) :
    FuncsRel ctx (natArrClosureCalleeSem? ctx.arch cfuel fns) (natArrClosureBridgeFuncTable ctx.arch cfuel fns) := by
  intro fn sym f hloc hsf
  unfold natArrClosureCalleeSem? at hsf
  cases hcs : closureCalleeSem? cfuel fns fn with
  | some f' =>
    rw [hcs] at hsf; simp only [Option.some_or] at hsf
    injection hsf with hf; subst hf
    rcases funcsRel_closure ctx cfuel fns hc fn sym _ hloc hcs with ⟨hb, g, hg, hfg⟩
    exact ⟨hb, g, by simp only [natArrClosureBridgeFuncTable, hg, Option.some_or], hfg⟩
  | none =>
    rw [hcs] at hsf; simp only [Option.none_or] at hsf
    rcases funcsRel_nat_arr ctx hn ha fn sym f hloc hsf with ⟨hb, g, hg, hfg⟩
    refine ⟨hb, g, ?_, hfg⟩
    unfold natArrClosureBridgeFuncTable
    cases hct : closureBridgeFuncTable cfuel fns sym with
    | none => simp only [Option.none_or, hg]
    | some g' =>
      rcases closureBridgeFuncTable_shim hct with ⟨r, rfl⟩
      rw [natArrBridgeFuncTable_closure_none] at hg; exact nomatch hg

/-- H3.2-N1 + A1 + C1a declaration theorem: admitted `Nat`, `Array` and closure runtime calls together. -/
theorem lowerRealLCNFDecl_sound_nat_arr_closure (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natArrClosureCalleeSem? ctx.arch cfuel fns) =
      .ok (v, hst')) :
    evalDeclWith fuel (natArrClosureBridgeFuncTable ctx.arch cfuel fns) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_nat_arr_closure ctx cfuel fns hn ha hc) h_lower h_eval

/-- The runtime-table form of `lowerRealLCNFDecl_sound_nat_arr_closure`. -/
theorem lowerRealLCNFDecl_sound_nat_arr_closure_rt (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d) (rt : RuntimeTable)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natArrClosureCalleeSem? ctx.arch cfuel fns) =
      .ok (v, hst')) :
    evalCodeRt rt fuel ((d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
      hst d.body (natArrClosureBridgeFuncTable ctx.arch cfuel fns) = .ok (v, hst') :=
  StrLit.lowerRealLCNFDecl_sound_str fuel ctx decl d mangled h_lower rt _ _
    (funcsRel_nat_arr_closure ctx cfuel fns hn ha hc) args hst hst' v h_eval

/-- A context with no closure callee is well formed. -/
theorem closureCalleesWF_of_none (ctx : RealBridgeCtx)
    (h : ∀ fn, (closureSymOfCallee? fn).isSome → ctx.findLocalCallee? fn = none) :
    ClosureCalleesWF ctx := by
  intro fn sym hloc hs; rw [h fn hs] at hloc; exact nomatch hloc

/-- The synthetic callees name the intended entries. -/
theorem closureSymOfCallee_alloc : closureSymOfCallee? closureAllocCallee = some .allocClosure := by decide

theorem closureSymOfCallee_set : closureSymOfCallee? closureSetCallee = some .closureSet := by decide

theorem closureSymOfCallee_apply1 : closureSymOfCallee? (closureApplyCallee 1) = some .apply1 := by decide

theorem closureSymOfCallee_apply16 : closureSymOfCallee? (closureApplyCallee 16) = some .apply16 := by decide

/-- `lean_apply_17` does not exist: arity 17 has no closure callee (fails closed). -/
theorem closureSymOfCallee_apply17 : closureSymOfCallee? (closureApplyCallee 17) = none := by decide

/-- An erased argument evaluates to `lean_box(0)`'s model `0` (stock `EmitC` boxes it). -/
theorem evalJpArg_erased_boxed (vals : Lean.FVarId → Option Val) : evalJpArg vals .erased = .ok (.u64 0) := rfl

/-- Mutant (drop erased): `lean_apply_2` on a closure and only the runtime argument, dropping the
    erased one, fails closed: the arity check of `rtApplyK` rejects it. -/
theorem apply2_drop_erased_rejected (fuel : Nat) (fns : ClosureFnTable) (st : HeapState) (f a : Val) :
    ∃ e, ClosureRtSym.apply2.sem fuel fns [f, a] st = .error e :=
  ⟨_, rfl⟩

/-- Mutant (builtin collision): no closure shim is an evaluator builtin, so no call is intercepted. -/
theorem closure_shims_not_builtin : ∀ r ∈ ClosureRtSym.all, r.shim ∉ builtinCallNames :=
  fun r _ => closureRtSym_shim_not_builtin r

end LeanNative.Proofs.H3.ClosureBridge
