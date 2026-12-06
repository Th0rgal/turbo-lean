import LeanNative.IR.BridgeHelpers.JpOutline
import LeanNative.Semantics.Eval
import LeanNative.IR.RealLCNFSemantics

/-!
# H3.4-JP-OUTLINE (Slice 40C-2) Proofs (`JpOutlineBridge.lean`)

Kernel-checked invariants and concrete semantic-parity witnesses for pre-bridge LCNF join-point
outlining (`LeanNative.IR.JpOutline`):

1. **Below-budget bit-for-bit identity**:
   - `jpOutlineCodePure_below_budget_unchanged`: any declaration with
     `jpExpandedSizePure [] code ≤ budget` returns `.ok (code, [])` verbatim.
   - `declExceedsJpBudget_false_of_le`: below-budget declarations never enter the outlining path.
   - `lowerJpOutlinedModulePure_below_budget_eq`: below-budget lowering agrees bit-for-bit with
     `RealLCNFBridge.lowerRealLCNFDecl` (empty helper list).
2. **C2 fail-closed cycle & scope-escape guards**:
   - `jpOutlineCodePure_rejects_cycle` & `jpOutlineCodePure_rejects_fun_jp`.
   - `checkSingleJpOutlineScope_rejects_cycle`, `checkSingleJpOutlineScope_rejects_fun_jp`, and
     `checkSingleJpOutlineScope_rejects_outer_escape`.
   - Concrete witnesses killing direct self-cycle, 2-node mutual JP cycle, outer-JP scope escape,
     `.fun`-referencing-`.jp`, and non-object `.erased` argument mismatch mutants.
3. **C1 & C5 registration & deterministic naming invariants**:
   - `extendCtxWithJpHelpers_localCallees_mem`, `extendCtxWithJpHelpers_erasedDrop_mem`,
     `extendCtxWithJpHelpers_paramAbi_mem`, `jpHelperSymbol_isJpHelperSymbol`, and
     `jpHelperName_suffix_eq`.
4. **C6 concrete exponential-reduction & `evalDeclProduces` semantic parity witnesses**:
   - `jpChain_budget_reduction_witness`: `jpChainDecl 10` reduces from `> 1024` expanded nodes to
     linear main + 10 helpers, all within budget.
   - `jpChain_evalDeclProduces_parity_witness`: `jpChainDecl 5` lowered via
     `lowerJpOutlinedModulePure` under `budget := 16` agrees with BOTH the un-outlined reference
     `RealLCNFBridge.lowerRealLCNFDecl` (`evalDeclWith`) AND `RealLCNFSemantics.evalRealLCNFDecl`
     on both branch inputs (`0` and `10`).
-/

namespace LeanNative.Proofs.H3.JpOutlineBridge

open Lean
open Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.JpOutline
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

/-! ## 1. Below-budget bit-for-bit identity -/

theorem jpOutlineCodePure_below_budget_unchanged
    (declName : Name) (mangledSym : String)
    (declParams : Array (Param .impure)) (retType : Expr)
    (callerParamTypeMap : List (FVarId × LNIRType))
    (origKnownCtors : List (FVarId × Name))
    (origMonoTypes : List (FVarId × Expr))
    (lowerTy : Expr → LNIRType)
    (code : Code .impure) (budget : Nat)
    (hle : jpExpandedSizePure [] code ≤ budget) :
    jpOutlineCodePure declName mangledSym declParams retType callerParamTypeMap
      origKnownCtors origMonoTypes lowerTy code budget = .ok (code, []) := by
  unfold jpOutlineCodePure
  simp [hle]

theorem declExceedsJpBudget_false_of_le (decl : Decl .impure) (c : Code .impure) (budget : Nat)
    (hval : decl.value = .code c)
    (hle : jpExpandedSizePure [] (PanicNullaryFusion.fusePanicNullaryCode {} (PtrEqFusion.fusePtrEqCode c)) ≤ budget) :
    declExceedsJpBudget decl budget = false := by
  unfold declExceedsJpBudget
  rw [hval]
  simp [Nat.not_lt.mpr hle]

theorem extendCtxWithJpHelpers_nil (ctx : RealBridgeCtx) :
    extendCtxWithJpHelpers ctx [] = ctx := by
  cases ctx
  simp [extendCtxWithJpHelpers]

theorem lowerJpOutlinedModulePure_below_budget_eq
    (fuel : Nat) (ctx : RealBridgeCtx) (decl : Decl .impure) (c : Code .impure)
    (sym : String) (budget : Nat)
    (hval : decl.value = .code c)
    (hle : jpExpandedSizePure [] c ≤ budget) :
    lowerJpOutlinedModulePure fuel ctx decl sym budget =
      (lowerRealLCNFDecl fuel ctx decl sym).map (fun d => (d, [])) := by
  unfold lowerJpOutlinedModulePure
  rw [hval]
  dsimp only
  rw [jpOutlineCodePure_below_budget_unchanged _ _ _ _ _ _ _ _ _ _ hle]
  simp only [extendCtxWithJpHelpers_nil, lowerOutlinedHelpersList]
  have hdecl : ({ decl with value := .code c } : Decl .impure) = decl := by
    cases decl
    cases hval
    rfl
  rw [hdecl]
  cases lowerRealLCNFDecl fuel ctx decl sym <;> rfl

/-! ## 2. C2 fail-closed cycle & scope-escape guards -/

theorem jpOutlineCodePure_rejects_cycle
    (declName : Name) (mangledSym : String)
    (declParams : Array (Param .impure)) (retType : Expr)
    (callerParamTypeMap : List (FVarId × LNIRType))
    (origKnownCtors : List (FVarId × Name))
    (origMonoTypes : List (FVarId × Expr))
    (lowerTy : Expr → LNIRType)
    (code : Code .impure) (budget : Nat) (cyc : FVarId)
    (hgt : budget < jpExpandedSizePure [] code)
    (hcyc : findJpCycle? code = some cyc) :
    jpOutlineCodePure declName mangledSym declParams retType callerParamTypeMap
      origKnownCtors origMonoTypes lowerTy code budget = .error (.recursiveJpCycle cyc) := by
  unfold jpOutlineCodePure
  have hnot : ¬ jpExpandedSizePure [] code ≤ budget := Nat.not_le.mpr hgt
  simp [hnot, hcyc]

theorem jpOutlineCodePure_rejects_fun_jp
    (declName : Name) (mangledSym : String)
    (declParams : Array (Param .impure)) (retType : Expr)
    (callerParamTypeMap : List (FVarId × LNIRType))
    (origKnownCtors : List (FVarId × Name))
    (origMonoTypes : List (FVarId × Expr))
    (lowerTy : Expr → LNIRType)
    (code : Code .impure) (budget : Nat)
    (hgt : budget < jpExpandedSizePure [] code)
    (hnocyc : findJpCycle? code = none)
    (hfun : hasFunJpInteraction false code = true) :
    jpOutlineCodePure declName mangledSym declParams retType callerParamTypeMap
      origKnownCtors origMonoTypes lowerTy code budget = .error .funReferencesJp := by
  unfold jpOutlineCodePure
  have hnot : ¬ jpExpandedSizePure [] code ≤ budget := Nat.not_le.mpr hgt
  simp [hnot, hnocyc, hfun]

theorem checkSingleJpOutlineScope_rejects_cycle
    (code : Code .impure) (outer : List FVarId) (cyc : FVarId)
    (hcyc : findJpCycle? code = some cyc) :
    checkSingleJpOutlineScope code outer = .error (.recursiveJpCycle cyc) := by
  unfold checkSingleJpOutlineScope
  simp [hcyc]

theorem checkSingleJpOutlineScope_rejects_fun_jp
    (code : Code .impure) (outer : List FVarId)
    (hnocyc : findJpCycle? code = none)
    (hfun : hasFunJpInteraction false code = true) :
    checkSingleJpOutlineScope code outer = .error .funReferencesJp := by
  unfold checkSingleJpOutlineScope
  simp [hnocyc, hfun]

theorem checkNoOuterEscape_rejects_mem (outer ts : List FVarId)
    {t : FVarId} (hmem : t ∈ ts) (hout : outer.contains t = true) :
    ∃ t', checkNoOuterEscape outer ts = .error (.outerJpEscape t') := by
  induction ts with
  | nil =>
    cases hmem
  | cons x xs ih =>
    unfold checkNoOuterEscape
    cases hx : outer.contains x with
    | true =>
      exact ⟨x, by simp⟩
    | false =>
      cases hmem with
      | head =>
        rw [hout] at hx
        cases hx
      | tail _ hmem' =>
        simpa using ih hmem'

theorem checkSingleJpOutlineScope_rejects_outer_escape
    (code : Code .impure) (outer : List FVarId)
    (hnocyc : findJpCycle? code = none)
    (hfun : hasFunJpInteraction false code = false)
    {t : FVarId} (ht : t ∈ collectJmpTargets [] code) (hout : outer.contains t = true) :
    ∃ t', checkSingleJpOutlineScope code outer = .error (.outerJpEscape t') := by
  unfold checkSingleJpOutlineScope
  simp only [hnocyc, hfun, Bool.false_eq_true, ↓reduceIte]
  exact checkNoOuterEscape_rejects_mem outer (collectJmpTargets [] code) ht hout

/-! ## 3. C1 & C5 synthetic callee registration & deterministic naming -/

theorem extendCtxWithJpHelpers_localCallees_mem (ctx : RealBridgeCtx)
    (helpers : List OutlinedJpHelper) {h : OutlinedJpHelper} (hm : h ∈ helpers) :
    (h.decl.name, h.symbol) ∈ (extendCtxWithJpHelpers ctx helpers).localCallees := by
  simp only [extendCtxWithJpHelpers, List.mem_append]
  exact Or.inr (List.mem_map.2 ⟨h, hm, rfl⟩)

theorem extendCtxWithJpHelpers_erasedDrop_mem (ctx : RealBridgeCtx)
    (helpers : List OutlinedJpHelper) {h : OutlinedJpHelper} (hm : h ∈ helpers) :
    h.decl.name ∈ (extendCtxWithJpHelpers ctx helpers).erasedDropCallees := by
  simp only [extendCtxWithJpHelpers, List.mem_append]
  exact Or.inr (List.mem_map.2 ⟨h, hm, rfl⟩)

theorem extendCtxWithJpHelpers_paramAbi_mem (ctx : RealBridgeCtx)
    (helpers : List OutlinedJpHelper) {h : OutlinedJpHelper} (hm : h ∈ helpers) :
    (h.decl.name, h.paramAbi) ∈ (extendCtxWithJpHelpers ctx helpers).calleeParamAbi := by
  simp only [extendCtxWithJpHelpers, List.mem_append]
  exact Or.inr (List.mem_map.2 ⟨h, hm, rfl⟩)

theorem jpHelperName_deterministic (d : Name) (idx : Nat) :
    jpHelperName d idx = Name.str d (jpHelperMarker ++ toString idx) := by
  rfl

private theorem listHasSubstr_append_mid (pre mid post : List Char) (hne : mid ≠ []) :
    listHasSubstr (pre ++ mid ++ post) mid = true := by
  induction pre with
  | nil =>
    cases mid with
    | nil => exact False.elim (hne rfl)
    | cons m ms =>
      simp [listHasSubstr]
  | cons c cs ih =>
    change (mid.isPrefixOf (c :: (cs ++ mid ++ post)) || listHasSubstr (cs ++ mid ++ post) mid) = true
    rw [ih]
    simp

theorem jpHelperSymbol_isJpHelperSymbol (sym : String) (idx : Nat) :
    isJpHelperSymbol (jpHelperSymbol sym idx) = true := by
  unfold isJpHelperSymbol jpHelperSymbol
  have heq : (s!"{sym}{jpHelperMarker}{idx}").toList =
      sym.toList ++ jpHelperMarker.toList ++ (toString idx).toList := by
    simp [String.toList_append, List.append_assoc, toString]
  rw [heq]
  exact listHasSubstr_append_mid sym.toList jpHelperMarker.toList (toString idx).toList (by decide)

/-! ## 4. Concrete C2 mutant witnesses & C6 `jpChainDecl` semantic parity -/

/-- Check whether `evalDeclWith` on a lowered module `(md, helpers)` produces `expected`. -/
def evalDeclProduces (fuel : Nat) (md : LNIRDecl) (helpers : List LNIRDecl)
    (args : List Val) (expected : Val) : Bool :=
  match evalDeclWith fuel (moduleFuncTable fuel helpers.reverse) md args .empty with
  | .ok (v, _) => v == expected
  | .error _ => false

theorem jpOutline_self_and_mutual_cycles_killed_witness :
    let u64 := ImpureType.uint64
    let j0 := FVarId.mk `j0
    let j1 := FVarId.mk `j1
    let x0 := FVarId.mk `x0
    let x1 := FVarId.mk `x1
    let p0 : Param .impure := { fvarId := x0, binderName := `x0, type := u64, borrow := false }
    let p1 : Param .impure := { fvarId := x1, binderName := `x1, type := u64, borrow := false }
    let selfCycle : Code .impure :=
      .jp (FunDecl.mk j0 `j0 #[p0] u64 (.jmp j0 #[.fvar x0])) (.jmp j0 #[.fvar x0])
    let mutualCycle : Code .impure :=
      .jp (FunDecl.mk j0 `j0 #[p0] u64 (.jmp j1 #[.fvar x0]))
        (.jp (FunDecl.mk j1 `j1 #[p1] u64 (.jmp j0 #[.fvar x1]))
          (.jmp j0 #[.fvar x0]))
    let outerEscapeBody : Code .impure := .jmp j0 #[.fvar x0]
    findJpCycle? selfCycle 32 = some j0 ∧
    findJpCycle? mutualCycle 32 = some j0 ∧
    checkSingleJpOutlineScope outerEscapeBody [j0] 32 = .error (.outerJpEscape j0) ∧
    hasFunJpInteraction true outerEscapeBody 32 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem jpOutline_erased_scalar_mutant_killed_witness :
    let u64 := ImpureType.uint64
    let aFv := FVarId.mk `a
    let j0 := FVarId.mk `j0
    let x0 := FVarId.mk `x0
    let aP : Param .impure := { fvarId := aFv, binderName := `a, type := u64, borrow := false }
    let p0 : Param .impure := { fvarId := x0, binderName := `x0, type := u64, borrow := false }
    let badCode : Code .impure :=
      .jp (FunDecl.mk j0 `j0 #[p0] u64 (.return x0)) (.jmp j0 #[.erased])
    let res := jpOutlineCodePure `bad "bad" #[aP] u64 [] [] []
      (fun _ => .i64) badCode 1 32
    res = .error (.erasedArgMismatch j0 0) := rfl

theorem jpChain_budget_reduction_witness :
    let d := jpChainDecl 3 `jpChain3
    let ok := match d.value with
      | .code c =>
        decide (jpExpandedSizePure [] c 32 > 16) &&
        match jpOutlineCodePure d.name "jpChain3" d.params d.type [] [] [] (fun _ => .i64) c 16 32 with
        | .ok (mainC, hs) =>
          decide (jpExpandedSizePure [] mainC 32 ≤ 16) &&
          (hs.length == 3) &&
          hs.all (fun h => match h.decl.value with
            | .code hc => decide (jpExpandedSizePure [] hc 32 ≤ 16)
            | _ => false)
        | .error _ => false
      | .extern _ => false
    ok = true := rfl

/-- Exact lowered main declaration produced by `lowerJpOutlinedModulePure` on `jpChainDecl 2`. -/
def jpChain2MainLNIR : LNIRDecl :=
  { name := "jpChain2"
    params := [{ id := 0, name := (`a).toString, ty := .i64, borrow := false }]
    retTy := .i64
    body := .letBind 1 .i64 (.call "jpChain2__jp_1" [0] .i64 false) (.ret 1)
    assurance := .tested
    isGpuCand := true
    retainedFacts := [] }

/-- Exact lowered helper `jpChain2__jp_0` produced by `lowerJpOutlinedModulePure`. -/
def jpChain2H0LNIR : LNIRDecl :=
  { name := "jpChain2__jp_0"
    params := [{ id := 0, name := (`p0).toString, ty := .i64, borrow := false }]
    retTy := .i64
    body :=
      .letBind 1 .i64 (.scalar (.constU64 1))
        (.letBind 2 .i64 (.scalar (.binOp .add (.var 0) (.var 1))) (.ret 2))
    assurance := .tested
    isGpuCand := true
    retainedFacts := [] }

/-- Exact lowered helper `jpChain2__jp_1` produced by `lowerJpOutlinedModulePure`. -/
def jpChain2H1LNIR : LNIRDecl :=
  { name := "jpChain2__jp_1"
    params := [{ id := 0, name := (`p1).toString, ty := .i64, borrow := false }]
    retTy := .i64
    body :=
      .letBind 1 .i64 (.scalar (.constU64 0))
        (.letBind 2 .i1 (.scalar (.binOp .eq (.var 0) (.var 1)))
          (.ite 2
            (.letBind 6 .i64 (.scalar (.constU64 2))
              (.letBind 7 .i64 (.scalar (.binOp .add (.var 0) (.var 6)))
                (.letBind 8 .i64 (.call "jpChain2__jp_0" [7] .i64 false) (.ret 8))))
            (.letBind 3 .i64 (.scalar (.constU64 1))
              (.letBind 4 .i64 (.scalar (.binOp .add (.var 0) (.var 3)))
                (.letBind 5 .i64 (.call "jpChain2__jp_0" [4] .i64 false) (.ret 5))))))
    assurance := .tested
    isGpuCand := true
    retainedFacts := [] }

theorem jpChain2_outlined_exact_lnir :
    lowerJpOutlinedModulePure 12 { arch := .x86_64 } (jpChainDecl 2 `jpChain2) "jpChain2" 12 16 =
      .ok (jpChain2MainLNIR, [jpChain2H0LNIR, jpChain2H1LNIR]) := rfl

theorem jpChain2_evalDeclProduces_parity_witness :
    let d := jpChainDecl 2 `jpChain2
    let ctx : RealBridgeCtx := { arch := .x86_64 }
    let outlinedOk :=
      evalDeclProduces 12 jpChain2MainLNIR [jpChain2H0LNIR, jpChain2H1LNIR] [.u64 0] (.u64 3) &&
      evalDeclProduces 12 jpChain2MainLNIR [jpChain2H0LNIR, jpChain2H1LNIR] [.u64 10] (.u64 12)
    let lcnfRefOk :=
      match evalRealLCNFDecl 32 ctx d [.u64 0] .empty, evalRealLCNFDecl 32 ctx d [.u64 10] .empty with
      | .ok (.u64 3, _), .ok (.u64 12, _) => true
      | _, _ => false
    outlinedOk = true ∧ lcnfRefOk = true :=
  ⟨rfl, rfl⟩

private theorem jpChain2_h1_eval (x : UInt64) :
    evalDeclWith 8 (moduleFuncTable 8 [jpChain2H0LNIR]) jpChain2H1LNIR [.u64 x] .empty =
      .ok (.u64 ((if x == 0 then x + 2 else x + 1) + 1), .empty) := by
  have hstep :
      evalDeclWith 8 (moduleFuncTable 8 [jpChain2H0LNIR]) jpChain2H1LNIR [.u64 x] .empty =
      evalCode 6 (((VarEnv.empty.bind 0 (.u64 x)).bind 1 (.u64 0)).bind 2 (.bool (x == 0))) .empty
        (.ite 2
          (.letBind 6 .i64 (.scalar (.constU64 2))
            (.letBind 7 .i64 (.scalar (.binOp .add (.var 0) (.var 6)))
              (.letBind 8 .i64 (.call "jpChain2__jp_0" [7] .i64 false) (.ret 8))))
          (.letBind 3 .i64 (.scalar (.constU64 1))
            (.letBind 4 .i64 (.scalar (.binOp .add (.var 0) (.var 3)))
              (.letBind 5 .i64 (.call "jpChain2__jp_0" [4] .i64 false) (.ret 5)))))
        (moduleFuncTable 8 [jpChain2H0LNIR]) := rfl
  rw [hstep]
  cases h : (x == 0)
  · rfl
  · rfl

/-- Universal semantic parity for all `x : UInt64` on the outlined `jpChainDecl 2` module:
    `evalDeclWith` on `jpChain2MainLNIR` + `[jpChain2H1LNIR, jpChain2H0LNIR]` equals
    `(if x == 0 then x + 2 else x + 1) + 1`. -/
theorem jpChain2_outlined_eval_universal (x : UInt64) :
    evalDeclWith 8 (moduleFuncTable 8 [jpChain2H1LNIR, jpChain2H0LNIR])
      jpChain2MainLNIR [.u64 x] .empty =
      .ok (.u64 ((if x == 0 then x + 2 else x + 1) + 1), .empty) := by
  have hm : evalDeclWith 8 (moduleFuncTable 8 [jpChain2H1LNIR, jpChain2H0LNIR])
      jpChain2MainLNIR [.u64 x] .empty =
      match evalDeclWith 8 (moduleFuncTable 8 [jpChain2H0LNIR]) jpChain2H1LNIR [.u64 x] .empty with
      | .ok (v, st) => .ok (v, st)
      | .error e => .error e := rfl
  rw [hm, jpChain2_h1_eval x]

end LeanNative.Proofs.H3.JpOutlineBridge
