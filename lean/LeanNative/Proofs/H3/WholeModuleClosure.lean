import LeanNative.IR.BridgeHelpers.WholeModuleClosure
import LeanNative.Proofs.H1.RecursionAndJoinPoints
import LeanNative.Proofs.H3.MtStTasksBridge

/-!
# H3.6 Whole-Module `FuncsRel` Closure Proofs (`WholeModuleClosure.lean`)

Kernel-checked heterogeneous-context, per-entry-fuel whole-module refinement theorems
(`0 sorryAx`, `0 native_decide`, `0` protected files modified):

1. **Per-entry `RealBridgeCtx` + symbol agreement**: `HetModuleCallees` requires only symbol
   safety, pairwise distinct `(decl.name, sym)`, and caller-to-callee symbol agreement on
   `ctx.localCallees`. Per-declaration fields (`paramTypeMap`, `knownFVarCtors`, `calleeParamAbi`,
   `typeOverrides`, `retIsHeapPtr`, `ctorLayouts`) may vary freely across entries.
2. **Per-entry recorded fuel, depth-indexed (`∀ depth`)**: every entry lowers and evaluates at
   its own recorded `fuel : Nat` (`codeAstFuel c + params + 64` in the driver), for successful
   runs only (`recRefinement` form, no coinduction or totality claim).
3. **Explicit closure-table separation**:
   - `wholeModuleHet_pure_sound`: zero runtime shims, zero closures, zero trusted pre-passes.
   - `wholeModuleHet_rt_no_closures_sound`: all 17 non-closure H3.2 runtime shim families, zero
     closure shims (discharged with `emptyClosureFnTable`, no `ClosureFnTable` hypothesis).
   - `wholeModuleHet_rt_modulo_closure_table_sound`: all 18 H3.2 runtime shim families explicitly
     parameterized by `(cfuel : Nat) (fns : ClosureFnTable)`.
4. **Symbol namespace disjointness**: `isSafeLocalSym` implies disjointness from `builtinCallNames`,
   all `"lean_*"` symbols, all closure shims (`alloc_closure`, `closure_set`, `apply_1..16`), and
   all 18 H3.2 runtime shim families (`rtMtStTasksBridgeFuncTable`).
5. **Real `con-leche` witness + Mutants M1–M5**: lifted from `ConLeche.Kernel.Core`
   (`ConLeche.Expr.getAppFn` + `ConLeche.Expr.headIsProj`) with distinct per-entry contexts and
   distinct recorded fuels (`93` vs `97`), plus kernel-proved mutant kills M1–M5 and an in-file
   `Lean.collectAxioms` gate.
-/

namespace LeanNative.Proofs.H3.WholeModuleClosure

open Lean
open Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.IR.WholeModuleClosure
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs (FuncsRel FnRefines funcsRel_empty lowerRealLCNFDecl_sound_with)
open LeanNative.Proofs.H1 (lowerRealLCNFDecl_name)
open LeanNative.Proofs.H3.NatBridge
open LeanNative.Proofs.H3.ArrayBridge
open LeanNative.Proofs.H3.ClosureBridge
open LeanNative.Proofs.H3.StrBridge
open LeanNative.Proofs.H3.PtrEqBridge
open LeanNative.Proofs.H3.ByteArrayBridge
open LeanNative.Proofs.H3.IntBridge
open LeanNative.Proofs.H3.ReprNameBridge
open LeanNative.Proofs.H3.ConvBaEmptyBridge
open LeanNative.Proofs.H3.PanicBridge
open LeanNative.Proofs.H3.ExprDataBridge
open LeanNative.Proofs.H3.PanicDefaultsBridge
open LeanNative.Proofs.H3.BaStrBridge
open LeanNative.Proofs.H3.StrExtBridge
open LeanNative.Proofs.H3.HostedIoFsBridge
open LeanNative.Proofs.H3.WaveBContainersBridge
open LeanNative.Proofs.H3.MtStTasksBridge

/-! ## 1. `FuncsRel` callee-only monotonicity & symbol namespace disjointness -/

/-- `FuncsRel` depends solely on `ctx.findLocalCallee?`: per-declaration context fields
    (`paramTypeMap`, `knownFVarCtors`, `calleeParamAbi`, `typeOverrides`, `retIsHeapPtr`, etc.)
    do not affect call-table refinement. -/
theorem funcsRel_of_callee_sub {ctx₁ ctx₂ : RealBridgeCtx}
    {sf : Name → Option FnSem} {tf : FuncTable}
    (hsub : ∀ fn sym, ctx₂.findLocalCallee? fn = some sym → ctx₁.findLocalCallee? fn = some sym)
    (hrel : FuncsRel ctx₁ sf tf) : FuncsRel ctx₂ sf tf :=
  fun fn sym f hloc hsf => hrel fn sym f (hsub fn sym hloc) hsf

theorem isSafeLocalSym_take5_ne {s : String} (h : isSafeLocalSym s = true) :
    s.toList.take 5 ≠ ['l', 'e', 'a', 'n', '_'] := by
  unfold isSafeLocalSym at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact h.2

private theorem leanPrefix_take5 (tail : String) :
    ("lean_" ++ tail).toList.take 5 = ['l', 'e', 'a', 'n', '_'] := by
  simp [String.toList_append]

private theorem rtShimPrefix_take5 (stem : String) :
    ("lean_native_rt_" ++ stem).toList.take 5 = ['l', 'e', 'a', 'n', '_'] := by
  simp [String.toList_append]

/-- No namespace-safe local symbol begins with `"lean_"`. -/
theorem isSafeLocalSym_ne_leanPrefix {s : String} (h : isSafeLocalSym s = true) (tail : String) :
    s ≠ "lean_" ++ tail := by
  intro he
  have h5 := congrArg (fun x => x.toList.take 5) he
  rw [leanPrefix_take5] at h5
  exact isSafeLocalSym_take5_ne h h5

/-- No namespace-safe local symbol is in `builtinCallNames`. -/
theorem isSafeLocalSym_not_builtin {s : String} (h : isSafeLocalSym s = true) :
    s ∉ builtinCallNames := by
  intro hmem
  have hne := isSafeLocalSym_take5_ne h
  simp only [builtinCallNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hne rfl

private theorem safe_find_none_of_take5 {α : Type} (shim : α → String) (xs : List α)
    (hp : ∀ a ∈ xs, (shim a).toList.take 5 = ['l', 'e', 'a', 'n', '_'])
    {s : String} (hs : isSafeLocalSym s = true) :
    xs.find? (fun a => shim a == s) = none := by
  rw [List.find?_eq_none]
  intro a ha he
  have h5 := congrArg (fun x => x.toList.take 5) (beq_iff_eq.mp he)
  rw [hp a ha] at h5
  exact isSafeLocalSym_take5_ne hs h5.symm

private theorem safe_beq_false_of_take5 {t s : String}
    (ht : t.toList.take 5 = ['l', 'e', 'a', 'n', '_']) (hs : isSafeLocalSym s = true) :
    (s == t) = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  have h5 := congrArg (fun x => x.toList.take 5) he
  rw [ht] at h5
  exact isSafeLocalSym_take5_ne hs h5

/-- No namespace-safe local symbol collides with any closure shim
    (`lean_native_rt_alloc_closure`, `lean_native_rt_closure_set`, `lean_native_rt_apply_1..16`). -/
theorem isSafeLocalSym_closure_none (cfuel : Nat) (fns : ClosureFnTable)
    {s : String} (hs : isSafeLocalSym s = true) :
    closureBridgeFuncTable cfuel fns s = none := by
  have h := safe_find_none_of_take5 ClosureRtSym.shim ClosureRtSym.all
    (fun a _ => rtShimPrefix_take5 _) hs
  simp only [closureBridgeFuncTable, h, Option.map_none]

/-- No namespace-safe local symbol collides with ANY shim across all 18 H3.2 runtime-shim
    families (`Nat`, `Array`, `Closure`, `String`, `mixHash`, `ptrEq`, `ByteArray`, `Int`,
    `ReprName`, `ConvBaEmpty`, `Panic`, `ExprData`, `PanicNullary`, `BaStr`, `StrExt`,
    `HostedIoFs`, `WaveBContainers`, `MtStTasks`). -/
theorem isSafeLocalSym_rtMtStTasks_none (arch : TargetArch) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle)
    (mo : MtStTasksOracle) {s : String} (hs : isSafeLocalSym s = true) :
    rtMtStTasksBridgeFuncTable arch cfuel fns o eo io mo s = none := by
  have h1 := safe_find_none_of_take5 NatRtSym.shim NatRtSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h2 := safe_find_none_of_take5 NatConvSym.shim NatConvSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h3 := safe_find_none_of_take5 ArrSym.shim ArrSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h4 := safe_find_none_of_take5 ClosureRtSym.shim ClosureRtSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h5 := safe_find_none_of_take5 StrSym.shim StrSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h6 := safe_beq_false_of_take5 (t := mixHashShim) rfl hs
  have h7 := safe_beq_false_of_take5 (t := ptrEqShim) rfl hs
  have h8 := safe_find_none_of_take5 BaSym.shim BaSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h9 := safe_find_none_of_take5 IntSym.shim IntSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h10 := safe_find_none_of_take5 RnSym.shim RnSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h11 := safe_find_none_of_take5 CbSym.shim CbSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h12 := safe_find_none_of_take5 PanicSym.shim PanicSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h13 := safe_find_none_of_take5 ExprDataSym.shim ExprDataSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h14 := safe_beq_false_of_take5 (t := panicNullaryShim) rfl hs
  have h15 := safe_find_none_of_take5 BaStrSym.shim BaStrSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h16 := safe_find_none_of_take5 StrExtSym.shim StrExtSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h17 := safe_find_none_of_take5 HostedIoFsSym.shim HostedIoFsSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h18 := safe_find_none_of_take5 WaveBContainersSym.shim WaveBContainersSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  have h19 := safe_find_none_of_take5 MtStTasksSym.shim MtStTasksSym.all (fun _ _ => rtShimPrefix_take5 _) hs
  simp only [rtMtStTasksBridgeFuncTable, rtWaveBBridgeFuncTable, rtHostedIoFsBridgeFuncTable,
    rtStrExtBridgeFuncTable, rtBaStrBridgeFuncTable, rtPanicNullaryBridgeFuncTable,
    rtExprDataBridgeFuncTable, rtPanicBridgeFuncTable, rtCbBridgeFuncTable, rtRnBridgeFuncTable,
    rtIntBridgeFuncTable, rtBaBridgeFuncTable, rtPtrBridgeFuncTable, rtBridgeFuncTable,
    natArrClosureBridgeFuncTable, natArrBridgeFuncTable, natBridgeFuncTable, arrBridgeFuncTable,
    closureBridgeFuncTable, strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable,
    ptrEqBridgeFuncTable, baBridgeFuncTable, intBridgeFuncTable, reprNameBridgeFuncTable,
    convBaEmptyBridgeFuncTable, panicBridgeFuncTable, exprDataBridgeFuncTable,
    panicNullaryBridgeFuncTable, baStrBridgeFuncTable, strExtBridgeFuncTable,
    hostedIoFsBridgeFuncTable, waveBBridgeFuncTable, mtStTasksBridgeFuncTable,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-! ## 2. `HetModuleCallees` & decidable checker soundness -/

/-- Semantic well-formedness for a heterogeneous-context whole module:
    1. Every entry has a namespace-safe symbol and `usesTrustedPrepass = false`.
    2. Entry declaration names and symbols are pairwise distinct (collision-free).
    3. Every caller's `ctx.localCallees` agrees with every entry's `(decl.name, sym)`.
    Per-declaration fields (`paramTypeMap`, `knownFVarCtors`, `calleeParamAbi`, `typeOverrides`,
    `retIsHeapPtr`, `ctorLayouts`, etc.) are completely unrestricted. -/
def HetModuleCallees (entries : List HetEntry) : Prop :=
  (∀ e ∈ entries, isSafeLocalSym e.sym = true ∧ e.usesTrustedPrepass = false) ∧
  entries.Pairwise (fun a b => a.decl.name ≠ b.decl.name ∧ a.sym ≠ b.sym) ∧
  (∀ caller ∈ entries, ∀ callee ∈ entries,
    (∀ fn, caller.ctx.findLocalCallee? fn = some callee.sym → fn = callee.decl.name) ∧
    (∀ s, caller.ctx.findLocalCallee? callee.decl.name = some s → s = callee.sym))

theorem checkHetPairwiseDistinct_sound :
    ∀ {entries : List HetEntry}, checkHetPairwiseDistinct entries = true →
      entries.Pairwise (fun a b => a.decl.name ≠ b.decl.name ∧ a.sym ≠ b.sym)
  | [], _ => .nil
  | e :: es, h => by
    unfold checkHetPairwiseDistinct at h
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact .cons h.1 (checkHetPairwiseDistinct_sound h.2)

private theorem findLocalCallee_mem_fst {ctx : RealBridgeCtx} {fn : Name} {s : String}
    (h : ctx.findLocalCallee? fn = some s) : ∃ p ∈ ctx.localCallees, p.1 = fn := by
  unfold RealBridgeCtx.findLocalCallee? at h
  cases hf : ctx.localCallees.find? (fun (n, _) => n == fn) with
  | none => rw [hf] at h; exact nomatch h
  | some p =>
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    exact ⟨p, hmem, beq_iff_eq.mp hp⟩

theorem checkHetCallerAgrees_sound {caller : HetEntry} {entries : List HetEntry}
    (h : checkHetCallerAgrees caller entries = true) :
    ∀ callee ∈ entries,
      (∀ fn, caller.ctx.findLocalCallee? fn = some callee.sym → fn = callee.decl.name) ∧
      (∀ s, caller.ctx.findLocalCallee? callee.decl.name = some s → s = callee.sym) := by
  unfold checkHetCallerAgrees at h
  rw [List.all_eq_true] at h
  intro callee hcallee
  have hc := h callee hcallee
  simp only [Bool.and_eq_true] at hc
  constructor
  · intro fn hloc
    obtain ⟨p, hpMem, hpFst⟩ := findLocalCallee_mem_fst hloc
    have hall := List.all_eq_true.mp hc.2 p hpMem
    rw [hpFst, hloc] at hall
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
    exact hall
  · intro s hloc
    have h1 := hc.1
    rw [hloc] at h1
    exact beq_iff_eq.mp h1

/-- The decidable `checkHetModuleCallees` check implies `HetModuleCallees`. -/
theorem checkHetModuleCallees_sound {entries : List HetEntry}
    (h : checkHetModuleCallees entries = true) : HetModuleCallees entries := by
  unfold checkHetModuleCallees at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, checkHetPairwiseDistinct_sound h.1.2,
    fun caller hcaller => checkHetCallerAgrees_sound (h.2 caller hcaller)⟩

/-- `lowerHetModule` preserves every entry's exact recorded `fuel` and `sym`. -/
theorem lowerHetModule_matches_fuels :
    ∀ {entries : List HetEntry} {ds : List HetLoweredDecl},
      lowerHetModule entries = .ok ds → checkHetLoweredMatchesFuels entries ds = true
  | [], ds, h => by
    unfold lowerHetModule at h
    injection h with h
    subst h
    rfl
  | e :: es, ds, h => by
    unfold lowerHetModule at h
    cases hpre : e.usesTrustedPrepass with
    | true => rw [hpre] at h; exact nomatch h
    | false =>
      simp only [hpre, Bool.false_eq_true, ↓reduceIte] at h
      cases hl : lowerRealLCNFDecl e.fuel e.ctx e.decl e.sym with
      | error _ => rw [hl] at h; exact nomatch h
      | ok d =>
        rw [hl] at h
        cases hrest : lowerHetModule es with
        | error _ => rw [hrest] at h; exact nomatch h
        | ok ds' =>
          rw [hrest] at h; injection h with h; subst h
          have hnm := lowerRealLCNFDecl_name hl
          simp only [checkHetLoweredMatchesFuels, hnm, beq_self_eq_true, Bool.true_and]
          exact lowerHetModule_matches_fuels hrest

/-! ## 3. Heterogeneous-context, per-entry-fuel recursive refinement -/

/-- One lowered heterogeneous entry `e` (evaluated under its own `e.fuel` and `e.ctx`), run under
    related inner tables, extends related call tables for any caller context `callerCtx` whose
    `localCallees` agrees with `(e.decl.name, e.sym)`. -/
theorem hetFuncsRel_cons_with (callerCtx : RealBridgeCtx) (e : HetEntry) (d : HetLoweredDecl)
    (sf rf : Name → Option FnSem) (tf rt : FuncTable)
    (hsafe : isSafeLocalSym e.sym = true)
    (hagree : (∀ fn, callerCtx.findLocalCallee? fn = some e.sym → fn = e.decl.name) ∧
              (∀ s, callerCtx.findLocalCallee? e.decl.name = some s → s = e.sym))
    (hf : d.fuel = e.fuel)
    (hd : lowerRealLCNFDecl e.fuel e.ctx e.decl e.sym = .ok d.decl)
    (hin : FuncsRel e.ctx sf tf) (hrest : FuncsRel callerCtx rf rt) :
    FuncsRel callerCtx
      (fun n => if n == e.decl.name then
          some (fun args st => evalRealLCNFDecl e.fuel e.ctx e.decl args st sf)
        else rf n)
      (fun s => if s == d.decl.name then some (evalDeclWith d.fuel tf d.decl) else rt s) := by
  intro fn s f hloc hsf
  have hname := lowerRealLCNFDecl_name hd
  by_cases hfn : fn = e.decl.name
  · subst hfn
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsf
    have hs : s = e.sym := hagree.2 s hloc
    subst hs; subst hsf
    refine ⟨isSafeLocalSym_not_builtin hsafe, evalDeclWith d.fuel tf d.decl,
      by simp [hname], fun args hst r h => ?_⟩
    rw [hf]
    exact lowerRealLCNFDecl_sound_with e.fuel e.ctx e.decl args hst r.2 r.1 d.decl e.sym sf tf hin hd h
  · simp only [beq_iff_eq, hfn, ↓reduceIte] at hsf
    rcases hrest fn s f hloc hsf with ⟨hb, g, hg, hfg⟩
    have hs : s ≠ d.decl.name := by
      rw [hname]
      intro hs
      subst hs
      exact hfn (hagree.1 fn hloc)
    exact ⟨hb, g, by simp [hs, hg], hfg⟩

/-- Heterogeneous module step: every entry `e ∈ entries` runs under its own `e.fuel` and `e.ctx`
    against related inner tables `(sf, tf)`, yielding related module tables for any agreeing
    `callerCtx`. -/
theorem hetFuncsRel_with (callerCtx : RealBridgeCtx) (sf : Name → Option FnSem) (tf : FuncTable) :
    ∀ (entries : List HetEntry) (ds : List HetLoweredDecl),
      (∀ e ∈ entries, isSafeLocalSym e.sym = true) →
      (∀ e ∈ entries,
        (∀ fn, callerCtx.findLocalCallee? fn = some e.sym → fn = e.decl.name) ∧
        (∀ s, callerCtx.findLocalCallee? e.decl.name = some s → s = e.sym)) →
      (∀ e ∈ entries, FuncsRel e.ctx sf tf) →
      lowerHetModule entries = .ok ds →
      FuncsRel callerCtx (hetModuleFuncEnvWith sf entries) (hetModuleFuncTableWith tf ds)
  | [], ds, _, _, _, hmod => by
    unfold lowerHetModule at hmod; injection hmod with hmod; subst hmod
    exact funcsRel_empty callerCtx _
  | e :: es, ds, hsafe, hagree, hin, hmod => by
    unfold lowerHetModule at hmod
    cases hpre : e.usesTrustedPrepass with
    | true => rw [hpre] at hmod; exact nomatch hmod
    | false =>
      simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hmod
      cases hl : lowerRealLCNFDecl e.fuel e.ctx e.decl e.sym with
      | error _ => rw [hl] at hmod; exact nomatch hmod
      | ok d =>
        rw [hl] at hmod
        cases hrest : lowerHetModule es with
        | error _ => rw [hrest] at hmod; exact nomatch hmod
        | ok ds' =>
          rw [hrest] at hmod; injection hmod with hmod; subst hmod
          exact hetFuncsRel_cons_with callerCtx e ⟨e.fuel, d⟩ sf _ tf _
            (hsafe e (.head _)) (hagree e (.head _)) rfl hl (hin e (.head _))
            (hetFuncsRel_with callerCtx sf tf es ds'
              (fun x hx => hsafe x (.tail _ hx))
              (fun x hx => hagree x (.tail _ hx))
              (fun x hx => hin x (.tail _ hx))
              hrest)

private theorem hetModuleFuncTableWith_isSome_name {inner : FuncTable} :
    ∀ {ds : List HetLoweredDecl} {s : String},
      (hetModuleFuncTableWith inner ds s).isSome → ∃ d ∈ ds, d.decl.name = s
  | [], _, h => nomatch h
  | d :: ds, s, h => by
    dsimp only [hetModuleFuncTableWith] at h
    by_cases hs : s == d.decl.name
    · exact ⟨d, .head _, (beq_iff_eq.mp hs).symm⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      rcases hetModuleFuncTableWith_isSome_name h with ⟨d', hd', hn⟩
      exact ⟨d', .tail _ hd', hn⟩

private theorem lowerHetModule_names :
    ∀ {entries : List HetEntry} {ds : List HetLoweredDecl},
      lowerHetModule entries = .ok ds → ∀ d ∈ ds, ∃ e ∈ entries, d.decl.name = e.sym
  | [], ds, h => by
    unfold lowerHetModule at h; injection h with h; subst h
    intro d hd; exact nomatch hd
  | e :: es, ds, h => by
    unfold lowerHetModule at h
    cases hpre : e.usesTrustedPrepass with
    | true => rw [hpre] at h; exact nomatch h
    | false =>
      simp only [hpre, Bool.false_eq_true, ↓reduceIte] at h
      cases hl : lowerRealLCNFDecl e.fuel e.ctx e.decl e.sym with
      | error _ => rw [hl] at h; exact nomatch h
      | ok d =>
        rw [hl] at h
        cases hrest : lowerHetModule es with
        | error _ => rw [hrest] at h; exact nomatch h
        | ok ds' =>
          rw [hrest] at h; injection h with h; subst h
          intro d' hd'
          rcases List.mem_cons.1 hd' with rfl | hd'
          · exact ⟨e, .head _, lowerRealLCNFDecl_name hl⟩
          · rcases lowerHetModule_names hrest d' hd' with ⟨e', he', hn⟩
            exact ⟨e', .tail _ he', hn⟩

/-- Whole-module depth-indexed recursive refinement (`RecRefinement` form, `∀ depth`, successful
    runs only): for every depth `k` and every entry `e ∈ entries`, the heterogeneous lowered table
    layered over `(sfBase, tfBase)` refines the heterogeneous source table under `e.ctx`. -/
theorem hetFuncsRel_rec (entries : List HetEntry) (ds : List HetLoweredDecl)
    (sfBase : Name → Option FnSem) (tfBase : FuncTable)
    (hbase : ∀ e ∈ entries, FuncsRel e.ctx sfBase tfBase)
    (hwf : HetModuleCallees entries)
    (hmod : lowerHetModule entries = .ok ds)
    (hdisj : ∀ e ∈ entries, tfBase e.sym = none) :
    ∀ depth, ∀ e ∈ entries,
      FuncsRel e.ctx (hetRecEnv sfBase entries depth) (hetRecTable tfBase ds depth)
  | 0 => hbase
  | depth + 1 => fun caller hcaller => by
    have ih := hetFuncsRel_rec entries ds sfBase tfBase hbase hwf hmod hdisj depth
    have hm := hetFuncsRel_with caller.ctx _ _ entries ds
      (fun x hx => (hwf.1 x hx).1) (hwf.2.2 caller hcaller) ih hmod
    exact MixHashBridge.funcsRel_or hm (hbase caller hcaller) fun s h₁ h₂ => by
      rcases hetModuleFuncTableWith_isSome_name h₁ with ⟨d, hd, rfl⟩
      rcases lowerHetModule_names hmod d hd with ⟨e, he, hn⟩
      rw [hn, hdisj e he] at h₂
      exact nomatch h₂

/-- Declaration-level soundness corollary over any base table `(sfBase, tfBase)`:
    any entry `e ∈ entries` lowered at its own recorded `e.fuel` and `e.ctx` is reproduced by its
    lowered declaration `d` at every call depth `depth`, for successful runs only. -/
theorem wholeModuleHet_over_base_sound (entries : List HetEntry) (ds : List HetLoweredDecl)
    (sfBase : Name → Option FnSem) (tfBase : FuncTable)
    (hbase : ∀ e ∈ entries, FuncsRel e.ctx sfBase tfBase)
    (hwf : HetModuleCallees entries)
    (hmod : lowerHetModule entries = .ok ds)
    (hdisj : ∀ e ∈ entries, tfBase e.sym = none)
    (depth : Nat) (e : HetEntry) (he : e ∈ entries) (d : LNIRDecl)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl e.fuel e.ctx e.decl e.sym = .ok d)
    (h_eval : evalRealLCNFDecl e.fuel e.ctx e.decl args hst (hetRecEnv sfBase entries depth) = .ok (v, hst')) :
    evalDeclWith e.fuel (hetRecTable tfBase ds depth) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with e.fuel e.ctx e.decl args hst hst' v d e.sym _ _
    (hetFuncsRel_rec entries ds sfBase tfBase hbase hwf hmod hdisj depth e he) hd h_eval

/-- **Pure whole-module soundness (`wholeModuleHet_pure_sound`)**:
    Zero runtime shims, zero closures, zero trusted pre-passes. Covers acyclic, self-recursive,
    and mutually recursive pure closed components with heterogeneous per-entry `RealBridgeCtx`
    and per-entry recorded `e.fuel`, at every call depth `depth`. -/
theorem wholeModuleHet_pure_sound (entries : List HetEntry) (ds : List HetLoweredDecl)
    (hwf : HetModuleCallees entries)
    (hmod : lowerHetModule entries = .ok ds)
    (depth : Nat) (e : HetEntry) (he : e ∈ entries) (d : LNIRDecl)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl e.fuel e.ctx e.decl e.sym = .ok d)
    (h_eval : evalRealLCNFDecl e.fuel e.ctx e.decl args hst
      (hetRecEnv (fun _ => none) entries depth) = .ok (v, hst')) :
    evalDeclWith e.fuel (hetRecTable (fun _ => none) ds depth) d args hst = .ok (v, hst') :=
  wholeModuleHet_over_base_sound entries ds (fun _ => none) (fun _ => none)
    (fun x _ => funcsRel_empty x.ctx _) hwf hmod (fun _ _ => rfl)
    depth e he d args hst hst' v hd h_eval

/-! ### Runtime-shim tiers (explicitly separating no-closures vs modulo closure-table) -/

/-- Per-entry H3.2 runtime-shim well-formedness WITHOUT closures: all 17 non-closure shim
    families are well-formed AND `ctx.localCallees` resolves NO synthetic closure callee. -/
structure RtNoClosuresCalleesWF (ctx : RealBridgeCtx) (eo : StrExtOracle)
    (io : HostedIoFsOracle) (mo : MtStTasksOracle) : Prop where
  nat        : NatCalleesWF ctx
  arr        : ArrCalleesWF ctx
  noClosures : ∀ fn sym, ctx.findLocalCallee? fn = some sym → closureSymOfCallee? fn = none
  str        : StrCalleesWF ctx
  mixHash    : MixHashBridge.MixHashCalleesWF ctx
  ptrEq      : PtrEqCalleesWF ctx
  ba         : BaCalleesWF ctx
  int        : IntCalleesWF ctx
  rn         : RnCalleesWF ctx
  cb         : CbCalleesWF ctx
  panic      : PanicCalleesWF ctx
  exprData   : ExprDataCalleesWF ctx
  panicNull  : PanicNullaryCalleesWF ctx
  baStr      : BaStrCalleesWF ctx
  strExt     : StrExtCalleesWF ctx eo
  hostedIoFs : HostedIoFsCalleesWF ctx io
  waveB      : WaveBCalleesWF ctx
  mtStTasks  : MtStTasksCalleesWF ctx mo

/-- Per-entry H3.2 runtime-shim well-formedness WITH closures (all 18 families). -/
structure RtWithClosuresCalleesWF (ctx : RealBridgeCtx) (eo : StrExtOracle)
    (io : HostedIoFsOracle) (mo : MtStTasksOracle) : Prop where
  nat        : NatCalleesWF ctx
  arr        : ArrCalleesWF ctx
  closure    : ClosureCalleesWF ctx
  str        : StrCalleesWF ctx
  mixHash    : MixHashBridge.MixHashCalleesWF ctx
  ptrEq      : PtrEqCalleesWF ctx
  ba         : BaCalleesWF ctx
  int        : IntCalleesWF ctx
  rn         : RnCalleesWF ctx
  cb         : CbCalleesWF ctx
  panic      : PanicCalleesWF ctx
  exprData   : ExprDataCalleesWF ctx
  panicNull  : PanicNullaryCalleesWF ctx
  baStr      : BaStrCalleesWF ctx
  strExt     : StrExtCalleesWF ctx eo
  hostedIoFs : HostedIoFsCalleesWF ctx io
  waveB      : WaveBCalleesWF ctx
  mtStTasks  : MtStTasksCalleesWF ctx mo

private theorem closureCalleesWF_of_noClosures {ctx : RealBridgeCtx}
    (h : ∀ fn sym, ctx.findLocalCallee? fn = some sym → closureSymOfCallee? fn = none) :
    ClosureCalleesWF ctx := by
  intro fn sym hloc hsome
  rw [h fn sym hloc] at hsome
  exact nomatch hsome

/-- **Whole-module runtime-shim soundness WITHOUT closures (`wholeModuleHet_rt_no_closures_sound`)**:
    Layered over all 17 non-closure H3.2 runtime-shim families (zero `ClosureFnTable` assumption;
    uses `ClosureFnTable.empty`, zero trusted pre-passes), heterogeneous per-entry `RealBridgeCtx`
    & recorded `e.fuel`, at every call depth `depth`. -/
theorem wholeModuleHet_rt_no_closures_sound (arch : TargetArch)
    (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle) (mo : MtStTasksOracle)
    (entries : List HetEntry) (ds : List HetLoweredDecl)
    (harch : ∀ e ∈ entries, e.ctx.arch = arch)
    (hrt : ∀ e ∈ entries, RtNoClosuresCalleesWF e.ctx eo io mo)
    (hwf : HetModuleCallees entries)
    (hmod : lowerHetModule entries = .ok ds)
    (depth : Nat) (e : HetEntry) (he : e ∈ entries) (d : LNIRDecl)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl e.fuel e.ctx e.decl e.sym = .ok d)
    (h_eval : evalRealLCNFDecl e.fuel e.ctx e.decl args hst
      (hetRecEnv (rtMtStTasksCalleeSem? arch 0 ClosureFnTable.empty o eo io mo) entries depth) =
      .ok (v, hst')) :
    evalDeclWith e.fuel
      (hetRecTable (rtMtStTasksBridgeFuncTable arch 0 ClosureFnTable.empty o eo io mo) ds depth)
      d args hst = .ok (v, hst') := by
  refine wholeModuleHet_over_base_sound entries ds
    (rtMtStTasksCalleeSem? arch 0 ClosureFnTable.empty o eo io mo)
    (rtMtStTasksBridgeFuncTable arch 0 ClosureFnTable.empty o eo io mo)
    (fun x hx => ?_) hwf hmod
    (fun x hx => isSafeLocalSym_rtMtStTasks_none arch 0 ClosureFnTable.empty o eo io mo (hwf.1 x hx).1)
    depth e he d args hst hst' v hd h_eval
  have ha := harch x hx
  have hr := hrt x hx
  rw [← ha]
  exact funcsRel_rt_mtStTasks x.ctx 0 ClosureFnTable.empty o eo io mo
    hr.nat hr.arr (closureCalleesWF_of_noClosures hr.noClosures) hr.str hr.mixHash hr.ptrEq
    hr.ba hr.int hr.rn hr.cb hr.panic hr.exprData hr.panicNull hr.baStr hr.strExt hr.hostedIoFs
    hr.waveB hr.mtStTasks

/-- **Whole-module runtime-shim soundness MODULO closure-table (`wholeModuleHet_rt_modulo_closure_table_sound`)**:
    Layered over all 18 H3.2 runtime-shim families, explicitly parameterized by `(cfuel : Nat)`
    and `(fns : ClosureFnTable)` for closure-table linkage honesty, zero trusted pre-passes. -/
theorem wholeModuleHet_rt_modulo_closure_table_sound (arch : TargetArch)
    (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (eo : StrExtOracle) (io : HostedIoFsOracle) (mo : MtStTasksOracle)
    (entries : List HetEntry) (ds : List HetLoweredDecl)
    (harch : ∀ e ∈ entries, e.ctx.arch = arch)
    (hrt : ∀ e ∈ entries, RtWithClosuresCalleesWF e.ctx eo io mo)
    (hwf : HetModuleCallees entries)
    (hmod : lowerHetModule entries = .ok ds)
    (depth : Nat) (e : HetEntry) (he : e ∈ entries) (d : LNIRDecl)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl e.fuel e.ctx e.decl e.sym = .ok d)
    (h_eval : evalRealLCNFDecl e.fuel e.ctx e.decl args hst
      (hetRecEnv (rtMtStTasksCalleeSem? arch cfuel fns o eo io mo) entries depth) =
      .ok (v, hst')) :
    evalDeclWith e.fuel
      (hetRecTable (rtMtStTasksBridgeFuncTable arch cfuel fns o eo io mo) ds depth)
      d args hst = .ok (v, hst') := by
  refine wholeModuleHet_over_base_sound entries ds
    (rtMtStTasksCalleeSem? arch cfuel fns o eo io mo)
    (rtMtStTasksBridgeFuncTable arch cfuel fns o eo io mo)
    (fun x hx => ?_) hwf hmod
    (fun x hx => isSafeLocalSym_rtMtStTasks_none arch cfuel fns o eo io mo (hwf.1 x hx).1)
    depth e he d args hst hst' v hd h_eval
  have ha := harch x hx
  have hr := hrt x hx
  rw [← ha]
  exact funcsRel_rt_mtStTasks x.ctx cfuel fns o eo io mo
    hr.nat hr.arr hr.closure hr.str hr.mixHash hr.ptrEq
    hr.ba hr.int hr.rn hr.cb hr.panic hr.exprData hr.panicNull hr.baStr hr.strExt hr.hostedIoFs
    hr.waveB hr.mtStTasks

/-! ## 4. Real `con-leche` Positive Witness (`ConLeche.Kernel.Core`) & Mutants M1–M5 -/

section RealConLecheWitness

private def clObjTy : Lean.Expr := ImpureType.object
private def clU8Ty : Lean.Expr := ImpureType.uint8
private def clFVar (n : Nat) : Lean.FVarId := ⟨.num `_cl n⟩

/-- Authentic `ConLeche.Expr.app` constructor layout (`cidx = 4`, 2 obj slots). -/
private def clAppLayout : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `ConLeche.Expr.app._impl, cidx := 4, objSlots := 2, usizeSlots := 0, scalarSlots := [] }

/-- Authentic `ConLeche.Expr.proj` constructor layout (`cidx = 9`, 3 obj slots). -/
private def clProjLayout : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `ConLeche.Expr.proj._impl, cidx := 9, objSlots := 3, usizeSlots := 0, scalarSlots := [] }

/-- Authentic `ConLeche.Expr.bvar` constructor layout (`cidx = 0`, 1 obj slot). -/
private def clBvarLayout : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `ConLeche.Expr.bvar._impl, cidx := 0, objSlots := 1, usizeSlots := 0, scalarSlots := [] }

/-- Exact impure LCNF AST of `ConLeche.Expr.getAppFn` lifted from `ConLeche.Kernel.Core`:
    self-recursively peels `ConLeche.Expr.app` (tag 4, `oproj[0]`) and returns the head `Expr`. -/
def conLecheGetAppFnDecl : Decl .impure :=
  let pX : Param .impure := ⟨clFVar 1, `x, clObjTy, true⟩
  let f2 : LetDecl .impure := ⟨clFVar 2, `f, clObjTy, .oproj 0 (clFVar 1) rfl⟩
  let r3 : LetDecl .impure := ⟨clFVar 3, `r, clObjTy, .fap `ConLeche.Expr.getAppFn #[.fvar (clFVar 2)] rfl⟩
  let appBranch : Code .impure := .let f2 (.let r3 (.return (clFVar 3)))
  let defBranch : Code .impure := .inc (clFVar 1) 1 true false (.return (clFVar 1)) rfl
  let appInfo : CtorInfo := { name := `ConLeche.Expr.app._impl, cidx := 4, size := 2, usize := 0, ssize := 0 }
  let body : Code .impure := .cases (Cases.mk `ConLeche.Expr clObjTy (clFVar 1)
    #[.ctorAlt appInfo appBranch rfl, .default defBranch])
  { name := `ConLeche.Expr.getAppFn, levelParams := [], type := clObjTy, params := #[pX],
    value := .code body, inlineAttr? := none }

/-- Exact impure LCNF AST of `ConLeche.Expr.headIsProj` lifted from `ConLeche.Kernel.Core`:
    calls `ConLeche.Expr.getAppFn`, inspects whether the head is `ConLeche.Expr.proj` (tag 9),
    and returns `UInt8` (`1` or `0`). -/
def conLecheHeadIsProjDecl : Decl .impure :=
  let pE : Param .impure := ⟨clFVar 10, `e, clObjTy, true⟩
  let h11 : LetDecl .impure := ⟨clFVar 11, `h, clObjTy, .fap `ConLeche.Expr.getAppFn #[.fvar (clFVar 10)] rfl⟩
  let one12 : LetDecl .impure := ⟨clFVar 12, `one, clU8Ty, .lit (.uint8 1)⟩
  let zero13 : LetDecl .impure := ⟨clFVar 13, `zero, clU8Ty, .lit (.uint8 0)⟩
  let projBranch : Code .impure := .dec (clFVar 11) 1 true false (some 3) (.let one12 (.return (clFVar 12))) rfl
  let defBranch : Code .impure := .dec (clFVar 11) 1 true false none (.let zero13 (.return (clFVar 13))) rfl
  let projInfo : CtorInfo := { name := `ConLeche.Expr.proj._impl, cidx := 9, size := 3, usize := 0, ssize := 0 }
  let body : Code .impure := .let h11 (.cases (Cases.mk `ConLeche.Expr clU8Ty (clFVar 11)
    #[.ctorAlt projInfo projBranch rfl, .default defBranch]))
  { name := `ConLeche.Expr.headIsProj, levelParams := [], type := clU8Ty, params := #[pE],
    value := .code body, inlineAttr? := none }

/-- Per-entry `RealBridgeCtx` for `ConLeche.Expr.getAppFn` (`retIsHeapPtr = true`, `app._impl`
    layout, self-call entry in `localCallees`). -/
def conLecheGetAppFnCtx : RealBridgeCtx :=
  { arch := .x86_64
  , allowStage1DHeap := true
  , ctorLayouts := [(`ConLeche.Expr.app._impl, clAppLayout)]
  , paramTypeMap := [(clFVar 1, .objPtr)]
  , localCallees := [(`ConLeche.Expr.getAppFn, "l_ConLeche_Expr_getAppFn")]
  , calleeParamAbi := [(`ConLeche.Expr.getAppFn, [(true, true)])]
  , retIsHeapPtr := true
  }

/-- Per-entry `RealBridgeCtx` for `ConLeche.Expr.headIsProj` (`retIsHeapPtr = false`, `proj._impl`
    layout, different `paramTypeMap` & `ctorLayouts` from `conLecheGetAppFnCtx`). -/
def conLecheHeadIsProjCtx : RealBridgeCtx :=
  { arch := .x86_64
  , allowStage1DHeap := true
  , ctorLayouts := [(`ConLeche.Expr.proj._impl, clProjLayout)]
  , paramTypeMap := [(clFVar 10, .objPtr)]
  , localCallees := [(`ConLeche.Expr.getAppFn, "l_ConLeche_Expr_getAppFn")]
  , calleeParamAbi := [(`ConLeche.Expr.getAppFn, [(true, true)])]
  , retIsHeapPtr := false
  }

/-- Heterogeneous entry for `ConLeche.Expr.getAppFn` with its real recorded fuel (`93`). -/
def conLecheGetAppFnEntry : HetEntry :=
  { fuel := 93
  , ctx := conLecheGetAppFnCtx
  , decl := conLecheGetAppFnDecl
  , sym := "l_ConLeche_Expr_getAppFn"
  , usesTrustedPrepass := false
  }

/-- Heterogeneous entry for `ConLeche.Expr.headIsProj` with its real recorded fuel (`97`). -/
def conLecheHeadIsProjEntry : HetEntry :=
  { fuel := 97
  , ctx := conLecheHeadIsProjCtx
  , decl := conLecheHeadIsProjDecl
  , sym := "l_ConLeche_Expr_headIsProj"
  , usesTrustedPrepass := false
  }

/-- Real `con-leche` two-declaration heterogeneous module (`ConLeche.Kernel.Core`). -/
def conLecheCoreWitness : List HetEntry :=
  [conLecheGetAppFnEntry, conLecheHeadIsProjEntry]

/-- Positive witness check 1: entries genuinely have distinct per-entry `RealBridgeCtx`s and
    distinct recorded fuels (`93 ≠ 97`), yet pass `checkHetModuleCallees` and `checkHetClosedOver`. -/
theorem conLecheCoreWitness_het_wf :
    checkHetModuleCallees conLecheCoreWitness = true ∧
    checkHetClosedOver (fun _ => false) conLecheCoreWitness = true ∧
    conLecheGetAppFnEntry.ctx.retIsHeapPtr ≠ conLecheHeadIsProjEntry.ctx.retIsHeapPtr ∧
    conLecheGetAppFnEntry.fuel ≠ conLecheHeadIsProjEntry.fuel := by
  refine ⟨rfl, rfl, by decide, by decide⟩

/-- Build a heap with nested `app (app (proj ...) arg1) arg2`. -/
private def mkNestedProjAppHeap : HeapState × Val :=
  let (pProj, h1) := HeapState.empty.allocHeapCtor clProjLayout.cidx [.u64 0, .u64 0, .u64 0] []
  let (pArg, h2) := h1.allocHeapCtor clBvarLayout.cidx [.u64 7] []
  let (pApp1, h3) := h2.allocHeapCtor clAppLayout.cidx [.objPtr pProj, .objPtr pArg] []
  let (pApp2, h4) := h3.allocHeapCtor clAppLayout.cidx [.objPtr pApp1, .objPtr pArg] []
  (h4, .objPtr pApp2)

/-- Build a heap with `app (bvar 0) (bvar 7)` (head is NOT `proj`). -/
private def mkBvarAppHeap : HeapState × Val :=
  let (pBvar, h1) := HeapState.empty.allocHeapCtor clBvarLayout.cidx [.u64 0] []
  let (pArg, h2) := h1.allocHeapCtor clBvarLayout.cidx [.u64 7] []
  let (pApp, h3) := h2.allocHeapCtor clAppLayout.cidx [.objPtr pBvar, .objPtr pArg] []
  (h3, .objPtr pApp)

/-- Positive witness check 2: `conLecheCoreWitness` lowers via `lowerHetModule` with matching
    per-entry fuels (`93`, `97`) and `wholeModuleHet_pure_sound` reproduces both `headIsProj = 1`
    (through 2 levels of self-recursive `getAppFn` into `proj`) and `headIsProj = 0` (into `bvar`). -/
theorem conLecheCoreWitness_end_to_end :
    ∃ ds dHead,
      lowerHetModule conLecheCoreWitness = .ok ds ∧
      checkHetLoweredMatchesFuels conLecheCoreWitness ds = true ∧
      lowerRealLCNFDecl 97 conLecheHeadIsProjCtx conLecheHeadIsProjDecl "l_ConLeche_Expr_headIsProj" = .ok dHead ∧
      (evalRealLCNFDecl 97 conLecheHeadIsProjCtx conLecheHeadIsProjDecl
        [mkNestedProjAppHeap.2] mkNestedProjAppHeap.1
        (hetRecEnv (fun _ => none) conLecheCoreWitness 4)).map Prod.fst = .ok (.u64 1) ∧
      (evalDeclWith 97 (hetRecTable (fun _ => none) ds 4) dHead
        [mkNestedProjAppHeap.2] mkNestedProjAppHeap.1).map Prod.fst = .ok (.u64 1) ∧
      (evalRealLCNFDecl 97 conLecheHeadIsProjCtx conLecheHeadIsProjDecl
        [mkBvarAppHeap.2] mkBvarAppHeap.1
        (hetRecEnv (fun _ => none) conLecheCoreWitness 4)).map Prod.fst = .ok (.u64 0) ∧
      (evalDeclWith 97 (hetRecTable (fun _ => none) ds 4) dHead
        [mkBvarAppHeap.2] mkBvarAppHeap.1).map Prod.fst = .ok (.u64 0) := by
  obtain ⟨dGet, hdGet⟩ : ∃ dGet,
      lowerRealLCNFDecl 93 conLecheGetAppFnCtx conLecheGetAppFnDecl "l_ConLeche_Expr_getAppFn" = .ok dGet :=
    ⟨_, rfl⟩
  obtain ⟨dHead, hdHead⟩ : ∃ dHead,
      lowerRealLCNFDecl 97 conLecheHeadIsProjCtx conLecheHeadIsProjDecl "l_ConLeche_Expr_headIsProj" = .ok dHead :=
    ⟨_, rfl⟩
  have hmod : lowerHetModule conLecheCoreWitness = .ok [⟨93, dGet⟩, ⟨97, dHead⟩] := by
    simp [lowerHetModule, conLecheCoreWitness, conLecheGetAppFnEntry, conLecheHeadIsProjEntry,
      hdGet, hdHead]
  obtain ⟨hst1, hev1⟩ : ∃ hst1, evalRealLCNFDecl 97 conLecheHeadIsProjCtx conLecheHeadIsProjDecl
      [mkNestedProjAppHeap.2] mkNestedProjAppHeap.1
      (hetRecEnv (fun _ => none) conLecheCoreWitness 4) = .ok (.u64 1, hst1) := ⟨_, rfl⟩
  obtain ⟨hst0, hev0⟩ : ∃ hst0, evalRealLCNFDecl 97 conLecheHeadIsProjCtx conLecheHeadIsProjDecl
      [mkBvarAppHeap.2] mkBvarAppHeap.1
      (hetRecEnv (fun _ => none) conLecheCoreWitness 4) = .ok (.u64 0, hst0) := ⟨_, rfl⟩
  have htgt1 := wholeModuleHet_pure_sound conLecheCoreWitness [⟨93, dGet⟩, ⟨97, dHead⟩]
    (checkHetModuleCallees_sound conLecheCoreWitness_het_wf.1) hmod 4
    conLecheHeadIsProjEntry (.tail _ (.head _)) dHead
    [mkNestedProjAppHeap.2] mkNestedProjAppHeap.1 hst1 (.u64 1) hdHead hev1
  have htgt0 := wholeModuleHet_pure_sound conLecheCoreWitness [⟨93, dGet⟩, ⟨97, dHead⟩]
    (checkHetModuleCallees_sound conLecheCoreWitness_het_wf.1) hmod 4
    conLecheHeadIsProjEntry (.tail _ (.head _)) dHead
    [mkBvarAppHeap.2] mkBvarAppHeap.1 hst0 (.u64 0) hdHead hev0
  dsimp only [conLecheHeadIsProjEntry] at htgt1 htgt0
  refine ⟨[⟨93, dGet⟩, ⟨97, dHead⟩], dHead, hmod, lowerHetModule_matches_fuels hmod, hdHead,
    ?_, ?_, ?_, ?_⟩
  · rw [hev1]; rfl
  · rw [htgt1]; rfl
  · rw [hev0]; rfl
  · rw [htgt0]; rfl

/-! ### Kernel Negative Witnesses (Mutants M1–M5) -/

/-- Mutant M1 (symbol mismatch): caller maps `ConLeche.Expr.getAppFn` to a wrong symbol. -/
def mutantM1Entries : List HetEntry :=
  [ conLecheGetAppFnEntry
  , { conLecheHeadIsProjEntry with
      ctx := { conLecheHeadIsProjCtx with
        localCallees := [(`ConLeche.Expr.getAppFn, "l_Wrong_Symbol")] } } ]

theorem mutant_M1_symbol_mismatch_killed : checkHetModuleCallees mutantM1Entries = false := rfl

/-- Mutant M2 (callee outside module): caller lists an external callee absent from the module. -/
def mutantM2Entries : List HetEntry :=
  [ conLecheGetAppFnEntry
  , { conLecheHeadIsProjEntry with
      ctx := { conLecheHeadIsProjCtx with
        localCallees := [(`ConLeche.Expr.getAppFn, "l_ConLeche_Expr_getAppFn"),
                         (`ConLeche.Expr.missingExternal, "l_ConLeche_Expr_missingExternal")] } } ]

theorem mutant_M2_callee_outside_module_killed :
    checkHetClosedOver (fun _ => false) mutantM2Entries = false := rfl

/-- Mutant M3 (builtin / runtime-shim / closure-shim namespace collision): symbols starting with
    `"lean_"` are rejected by `isSafeLocalSym` and `checkHetModuleCallees`. -/
theorem mutant_M3_namespace_collision_killed :
    isSafeLocalSym "lean_native_ctor_tag" = false ∧
    isSafeLocalSym "lean_native_rt_nat_add" = false ∧
    isSafeLocalSym "lean_native_rt_apply_1" = false ∧
    checkHetModuleCallees [{ conLecheGetAppFnEntry with sym := "lean_native_rt_nat_add" }] = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Mutant M4 (trusted pre-pass smuggling): an entry flagged `usesTrustedPrepass := true` is
    rejected by both `checkHetModuleCallees` and `lowerHetModule`. -/
def mutantM4Entries : List HetEntry :=
  [ { conLecheGetAppFnEntry with usesTrustedPrepass := true }
  , conLecheHeadIsProjEntry ]

theorem mutant_M4_trusted_prepass_smuggling_killed :
    checkHetModuleCallees mutantM4Entries = false ∧
    ∀ ds, lowerHetModule mutantM4Entries ≠ .ok ds := by
  refine ⟨rfl, ?_⟩
  intro ds h
  unfold lowerHetModule mutantM4Entries conLecheGetAppFnEntry at h
  exact nomatch h

/-- Mutant M5 (fuel mismatch): tampering a lowered entry's recorded fuel (`93 → 0`) breaks
    `checkHetLoweredMatchesFuels`, and lowering or evaluating at mismatched fuel `0` fails closed. -/
theorem mutant_M5_fuel_mismatch_killed :
    ∃ d0 d1,
      lowerHetModule conLecheCoreWitness = .ok [d0, d1] ∧
      checkHetLoweredMatchesFuels conLecheCoreWitness [{ d0 with fuel := 0 }, d1] = false ∧
      (lowerRealLCNFDecl 0 conLecheGetAppFnCtx conLecheGetAppFnDecl "l_ConLeche_Expr_getAppFn").isOk = false ∧
      evalRealLCNFDecl 0 conLecheGetAppFnCtx conLecheGetAppFnDecl
        [mkNestedProjAppHeap.2] mkNestedProjAppHeap.1
        (hetRecEnv (fun _ => none) conLecheCoreWitness 4) = .error .fuelExhausted := by
  obtain ⟨dGet, hdGet⟩ : ∃ dGet,
      lowerRealLCNFDecl 93 conLecheGetAppFnCtx conLecheGetAppFnDecl "l_ConLeche_Expr_getAppFn" = .ok dGet :=
    ⟨_, rfl⟩
  obtain ⟨dHead, hdHead⟩ : ∃ dHead,
      lowerRealLCNFDecl 97 conLecheHeadIsProjCtx conLecheHeadIsProjDecl "l_ConLeche_Expr_headIsProj" = .ok dHead :=
    ⟨_, rfl⟩
  have hmod : lowerHetModule conLecheCoreWitness = .ok [⟨93, dGet⟩, ⟨97, dHead⟩] := by
    simp [lowerHetModule, conLecheCoreWitness, conLecheGetAppFnEntry, conLecheHeadIsProjEntry,
      hdGet, hdHead]
  refine ⟨⟨93, dGet⟩, ⟨97, dHead⟩, hmod, ?_, rfl, rfl⟩
  simp [checkHetLoweredMatchesFuels, conLecheCoreWitness, conLecheGetAppFnEntry,
    conLecheHeadIsProjEntry]

end RealConLecheWitness

/-! ## 5. In-Kernel Transitive Axiom Gate (`Lean.collectAxioms`, 0 protected files) -/

/-- Complete list of H3.6 whole-module closure theorems audited by `Lean.collectAxioms`. -/
def wholeModuleClosureAuditedTheorems : List Lean.Name :=
  [ ``funcsRel_of_callee_sub
  , ``isSafeLocalSym_take5_ne
  , ``isSafeLocalSym_ne_leanPrefix
  , ``isSafeLocalSym_not_builtin
  , ``isSafeLocalSym_closure_none
  , ``isSafeLocalSym_rtMtStTasks_none
  , ``checkHetPairwiseDistinct_sound
  , ``checkHetCallerAgrees_sound
  , ``checkHetModuleCallees_sound
  , ``lowerHetModule_matches_fuels
  , ``hetFuncsRel_cons_with
  , ``hetFuncsRel_with
  , ``hetFuncsRel_rec
  , ``wholeModuleHet_over_base_sound
  , ``wholeModuleHet_pure_sound
  , ``wholeModuleHet_rt_no_closures_sound
  , ``wholeModuleHet_rt_modulo_closure_table_sound
  , ``conLecheCoreWitness_het_wf
  , ``conLecheCoreWitness_end_to_end
  , ``mutant_M1_symbol_mismatch_killed
  , ``mutant_M2_callee_outside_module_killed
  , ``mutant_M3_namespace_collision_killed
  , ``mutant_M4_trusted_prepass_smuggling_killed
  , ``mutant_M5_fuel_mismatch_killed
  ]

elab "#verify_whole_module_closure_axioms" : command => do
  Lean.Elab.Command.liftCoreM do
    let allowed : List Lean.Name := [``propext, ``Quot.sound, ``Classical.choice]
    let env ← Lean.getEnv
    for declName in wholeModuleClosureAuditedTheorems do
      if !env.contains declName then
        Lean.throwError s!"[WholeModuleClosure] missing theorem {declName}"
      let axs := (← Lean.collectAxioms declName).toList
      let disallowed := axs.filter (!allowed.contains ·)
      if !disallowed.isEmpty then
        Lean.throwError s!"[WholeModuleClosure] theorem {declName} uses disallowed axioms: {disallowed}"

#verify_whole_module_closure_axioms

end LeanNative.Proofs.H3.WholeModuleClosure
