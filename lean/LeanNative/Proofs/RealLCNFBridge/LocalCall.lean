import LeanNative.Proofs.RealLCNFBridge.StepCases

/-!
# W2-L2 + H3.2 Batch 2B (Slice 38): first-order local call (`LocalCall.lean`)

`lowerImpureStepPure` lowers `let x := fn args` for a `ctx.localCallees` entry `fn ↦ sym` to
`.call sym argVars' ty false`, binding every erased argument to a fresh `.unit` variable holding `0`,
escape-boxing any `rawImm` variable at a `ptr`-ABI parameter (`escapeBoxCallArgsPure`), and emitting
`lean_native_dec_box [b]` right after the call for any borrowed (`@&`) heap-width escape box (C4;
lowered by `LLVM.lean` to `call void @lean_native_dec_obj(ptr %b, i64 1)`).
`lowerLocalCall_sound` proves unconditional end-to-end simulation for EVERY local callee, including
callees with borrowed `ptr`-ABI parameters (no `NoBorrowedActiveCallee` or non-heap side-condition).
-/

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

/-- Soundness of `lowerCallArgsWithErasedPure` on `args`: the argument variables evaluate to the
    source arguments once the zero bindings for erased arguments have run. -/
def CallArgsSound (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) : Prop :=
  ∀ (st st1 : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (vids : List VarId)
    (zs : List (VarId × LNIRType)) (vs : List Val),
    BridgeStateInv st lenv venv →
    lowerCallArgsWithErasedPure ctx st args = .ok (vids, zs, st1) →
    evalJpArgs lenv.vals args = .ok vs →
    ∃ venvZ, BridgeStateInv st1 lenv venvZ ∧ (∀ u, u < st.nextVarId → venvZ u = venv u) ∧
      (∀ u ∈ vids, u < st1.nextVarId) ∧
      evalVarList venvZ vids = .ok vs ∧
      ∀ body, evalCode fuel venv hst (wrapZeroScalarSlotsPure zs body) tf = evalCode fuel venvZ hst body tf

theorem callArgsSound_nil (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable) :
    CallArgsSound ctx fuel hst tf [] := by
  intro st st1 lenv venv vids zs vs hinv hl he
  injection hl with hp; injection he with hv
  cases hp; cases hv
  exact ⟨venv, hinv, fun _ _ => rfl, (fun _ hm => nomatch hm), rfl, fun _ => rfl⟩

/-- An erased argument: a fresh `.unit` variable bound to `0`, the value `evalJpArg` gives it. -/
theorem callArgsSound_erased (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable)
    (rest : List (Lean.Compiler.LCNF.Arg .impure)) (ih : CallArgsSound ctx fuel hst tf rest) :
    CallArgsSound ctx fuel hst tf (.erased :: rest) := by
  intro st st1 lenv venv vids zs vs hinv hl he
  dsimp only [lowerCallArgsWithErasedPure, Bind.bind, Except.bind, Pure.pure, Except.pure] at hl
  let st1' := if ctx.allowStage1DHeap then (st.freshVar .unit).2.setRawImm (st.freshVar .unit).1 .i8 else (st.freshVar .unit).2
  cases hr : lowerCallArgsWithErasedPure ctx st1' rest with
  | error _ => rw [hr] at hl; exact nomatch hl
  | ok pr =>
    rw [hr] at hl; injection hl with hp; cases hp
    dsimp only [evalJpArgs, evalJpArg] at he
    cases hrest : evalJpArgs lenv.vals rest with
    | error _ => rw [hrest] at he; exact nomatch he
    | ok vsr =>
      rw [hrest] at he; injection he with hv; subst hv
      rcases freshVar_spec st .unit with ⟨hfv1, hfvNext, -⟩
      have hst1'Next : st1'.nextVarId = (st.freshVar .unit).2.nextVarId := by
        dsimp only [st1']; split <;> rfl
      have hinv1' : BridgeStateInv st1' lenv (venv.bind (st.freshVar .unit).1 (.u64 0)) := by
        have hbase := bridgeInv_freshVar st lenv venv .unit (.u64 0) hinv
        dsimp only [st1']; split
        · exact bridgeInv_setRawImm _ _ _ _ _ hbase
        · exact hbase
      rcases ih st1' pr.2.2 lenv _ pr.1 pr.2.1 vsr hinv1' hr hrest
        with ⟨venvZ, hinvZ, hagree, hltR, hvl, hwrap⟩
      have hmR := lowerCallArgsWithErasedPure_mono ctx rest st1' pr.2.2 pr.1 pr.2.1 hr
      have hzLt : (st.freshVar .unit).1 < st1'.nextVarId := by
        rw [hst1'Next, hfv1, hfvNext]; exact Nat.lt_succ_self _
      refine ⟨venvZ, hinvZ, fun u hu => ?_, fun u hu => ?_, ?_, fun body => ?_⟩
      · rw [hagree u (by rw [hst1'Next, hfvNext]; exact Nat.lt_succ_of_lt hu), hfv1]
        exact venv_bind_fresh venv _ u hu _
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact Nat.lt_of_lt_of_le hzLt hmR.1
        · exact hltR u hu
      · dsimp only [evalVarList]; rw [hagree _ hzLt, VarEnv.bind_self, hvl]
      · dsimp only [wrapZeroScalarSlotsPure, evalCode, evalExpr, evalScalarExpr]; exact hwrap body

/-- A variable argument: `lowerRealArg` returns its SSA variable and leaves the state unchanged. -/
theorem callArgsSound_fvar (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable)
    (x : Lean.FVarId) (rest : List (Lean.Compiler.LCNF.Arg .impure)) (ih : CallArgsSound ctx fuel hst tf rest) :
    CallArgsSound ctx fuel hst tf (.fvar x :: rest) := by
  intro st st1 lenv venv vids zs vs hinv hl he
  dsimp only [lowerCallArgsWithErasedPure, Bind.bind, Except.bind, Pure.pure, Except.pure] at hl
  cases ha : lowerRealArg ctx st (.fvar x) true with
  | error _ => rw [ha] at hl; exact nomatch hl
  | ok pa =>
    rw [ha] at hl; dsimp only at hl
    rcases lowerRealArg_sound ctx st lenv venv (.fvar x) true pa.1 pa.2 hinv ha with
      ⟨x0, val, hx0, hlu, hevA, hvV, _, hstEq⟩
    cases hx0
    rw [hstEq] at hl
    cases hr : lowerCallArgsWithErasedPure ctx st rest with
    | error _ => rw [hr] at hl; exact nomatch hl
    | ok pr =>
      rw [hr] at hl; injection hl with hp; cases hp
      have hj : evalJpArg lenv.vals (.fvar x) = .ok val := hevA
      dsimp only [evalJpArgs] at he; rw [hj] at he
      cases hrest : evalJpArgs lenv.vals rest with
      | error _ => rw [hrest] at he; exact nomatch he
      | ok vsr =>
        rw [hrest] at he; injection he with hv; subst hv
        rcases ih st pr.2.2 lenv venv pr.1 pr.2.1 vsr hinv hr hrest
          with ⟨venvZ, hinvZ, hagree, hltR, hvl, hwrap⟩
        have hmR := lowerCallArgsWithErasedPure_mono ctx rest st pr.2.2 pr.1 pr.2.1 hr
        have hpaLt : pa.1 < st.nextVarId := hinv.fvar_lt x pa.1 hlu
        refine ⟨venvZ, hinvZ, hagree, fun u hu => ?_, ?_, hwrap⟩
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact Nat.lt_of_lt_of_le hpaLt hmR.1
          · exact hltR u hu
        · dsimp only [evalVarList]; rw [hagree _ hpaLt, hvV, hvl]

theorem callArgsSound (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable) :
    ∀ args, CallArgsSound ctx fuel hst tf args
  | [] => callArgsSound_nil ctx fuel hst tf
  | .fvar x :: rest => callArgsSound_fvar ctx fuel hst tf x rest (callArgsSound ctx fuel hst tf rest)
  | .erased :: rest => callArgsSound_erased ctx fuel hst tf rest (callArgsSound ctx fuel hst tf rest)
  | .type _ h :: _ => nomatch h

/-- Source side of a local call: the callee ran on the evaluated arguments, and the continuation runs
    with the result bound at the `let` type. -/
theorem evalLocalCall_inv (fuel : Nat) (ctx : RealBridgeCtx) (lenv : LEnv) (hst hst' : HeapState) (v : Val)
    (fvarId : Lean.FVarId) (binderName : Lean.Name) (declTy : Lean.Expr) (fn : Lean.Name)
    (args : Array (Lean.Compiler.LCNF.Arg .impure)) (himp : Lean.Compiler.LCNF.Purity.impure = .impure)
    (k : Lean.Compiler.LCNF.Code .impure) (sym : String) (hloc : ctx.findLocalCallee? fn = some sym)
    (h_eval : evalStep (fuel + 1) ctx lenv hst
      (.inl (.let ⟨fvarId, binderName, declTy, .fap fn args himp⟩ k)) = .ok (v, hst')) :
    ∃ f vs r hst1, lenv.funcs fn = some f ∧ evalJpArgs lenv.vals (localCallArgs ctx fn args.toList) = .ok vs ∧
      f vs hst = .ok (r, hst1) ∧
      evalStep fuel ctx (lenv.bind fvarId r none (some (lowerGroundImpureTypeWith ctx declTy))) hst1
        (.inl k) = .ok (v, hst') := by
  dsimp only [evalStep, evalLetValue] at h_eval
  rw [hloc] at h_eval; simp only [Option.isSome, ↓reduceIte] at h_eval
  cases hf : lenv.funcs fn with
  | none => rw [hf] at h_eval; exact nomatch h_eval
  | some f =>
    rw [hf] at h_eval
    cases hsc : localCallRetOk ctx (lowerGroundImpureTypeWith ctx declTy) <;>
      simp only [hsc, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h_eval
    · exact nomatch h_eval
    cases hj : evalJpArgs lenv.vals (localCallArgs ctx fn args.toList) with
    | error _ => rw [hj] at h_eval; exact nomatch h_eval
    | ok vs =>
      rw [hj] at h_eval; dsimp only at h_eval
      cases hc : f vs hst with
      | error _ => rw [hc] at h_eval; exact nomatch h_eval
      | ok p =>
        rw [hc] at h_eval; dsimp only [Except.map] at h_eval
        simp only [Bool.and_self, ite_true, ite_self] at h_eval
        exact ⟨f, vs, p.1, p.2, rfl, rfl, hc, h_eval⟩

/-- The `.fap` arm of `lowerImpureStepPure` for `let x : declTy := fn args` with `fn ↦ sym` in `ctx.localCallees`. -/
def lowerLocalCallStep (fuel : Nat) (ctx : RealBridgeCtx) (st : RealBridgeState) (fvarId : Lean.FVarId)
    (declTy : Lean.Expr) (fn : Lean.Name) (args : Array (Lean.Compiler.LCNF.Arg .impure)) (k : Lean.Compiler.LCNF.Code .impure)
    (sym : String) : Except String (LNIRCode × RealBridgeState) := do
  let rawDeclTy := lowerGroundImpureTypeWith ctx declTy
  let (argVars, zeroBinds, st1) ← lowerCallArgsWithErasedPure ctx st (localCallArgs ctx fn args.toList)
  let abi ← resolveCalleeParamAbiPure ctx st1 fn argVars
  let (argVars', boxBinds, borrowDecs, st1b) ← escapeBoxCallArgsPure ctx st1 argVars abi
  let (dst, st2) := st1b.allocFreshFVar fvarId rawDeclTy
  let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
  return (wrapZeroScalarSlotsPure zeroBinds (wrapEscapeBoxPure boxBinds
    (.letBind dst rawDeclTy (.call sym argVars' rawDeclTy false)
      (wrapBorrowedBoxDecsPure borrowDecs kCode))), st3)

/-- Unconditional soundness of a `let` bound to a local call (including C4 borrowed `ptr`-ABI
    heap-width escape release via `lean_native_dec_box`): the lowered `.call` runs the LNIR
    callee, releases any borrowed temporary boxes without modifying `HeapState`, and runs the
    continuation under an equivalent `BridgeStateInv`. -/
theorem lowerLocalCall_sound {tf : FuncTable} (fuel : Nat) (ctx : RealBridgeCtx) (ih : StepSimIH fuel ctx tf)
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (fvarId : Lean.FVarId) (binderName : Lean.Name) (declTy : Lean.Expr) (fn : Lean.Name)
    (args : Array (Lean.Compiler.LCNF.Arg .impure)) (himp : Lean.Compiler.LCNF.Purity.impure = .impure)
    (k : Lean.Compiler.LCNF.Code .impure) (code : LNIRCode) (sym : String) (hinv : BridgeStateInv st lenv venv)
    (hloc : ctx.findLocalCallee? fn = some sym)
    (h_lower : lowerLocalCallStep fuel ctx st fvarId declTy fn args k sym = .ok (code, st'))
    (h_eval : evalStep (fuel + 1) ctx lenv hst
      (.inl (.let ⟨fvarId, binderName, declTy, .fap fn args himp⟩ k)) = .ok (v, hst'))
    (hrel : FuncsRel ctx lenv.funcs tf) :
    evalCode (fuel + 1) venv hst code tf = .ok (v, hst') := by
  rcases evalLocalCall_inv fuel ctx lenv hst hst' v fvarId binderName declTy fn args himp k sym hloc h_eval
    with ⟨f, vs, r, hst1, hf, hj, hc, hk⟩
  rcases hrel fn sym f hloc hf with ⟨hb, g, hg, hfg⟩
  dsimp only [lowerLocalCallStep, Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
  cases ha : lowerCallArgsWithErasedPure ctx st (localCallArgs ctx fn args.toList) with
  | error _ => rw [ha] at h_lower; exact nomatch h_lower
  | ok pa =>
    rw [ha] at h_lower; rcases pa with ⟨vids, zs, st1⟩; dsimp only at h_lower
    rcases callArgsSound ctx (fuel + 1) hst tf (localCallArgs ctx fn args.toList) st st1 lenv venv vids zs vs hinv ha hj with
      ⟨venvZ, hinvZ, -, hltZ, hvlZ, hwrapZ⟩
    cases habi : resolveCalleeParamAbiPure ctx st1 fn vids with
    | error _ => rw [habi] at h_lower; exact nomatch h_lower
    | ok abi =>
      rw [habi] at h_lower; dsimp only at h_lower
      cases heb : escapeBoxCallArgsPure ctx st1 vids abi with
      | error _ => rw [heb] at h_lower; exact nomatch h_lower
      | ok peb =>
        rw [heb] at h_lower; rcases peb with ⟨vids', boxBinds, borrowDecs, st1b⟩; dsimp only at h_lower
        rcases escapeBoxCallArgsPure_rel ctx fuel hst tf vids abi
            st1 st1b lenv venvZ vids' boxBinds borrowDecs vs hinvZ hltZ hvlZ heb with
          ⟨venv1b, hinv1b, hfm1b, -, -, hvl1b, hdecs1b, hdisj1b, hwrapBox⟩
        cases hkl : lowerImpureStepPure fuel ctx (st1b.allocFreshFVar fvarId (lowerGroundImpureTypeWith ctx declTy)).2
            (.inl k) with
        | error _ => rw [hkl] at h_lower; exact nomatch h_lower
        | ok pk =>
          rw [hkl] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
          have hinv2 := bridgeInv_bind_fresh st1b lenv venv1b fvarId (lowerGroundImpureTypeWith ctx declTy) r hinv1b
          have hdstId : (st1b.allocFreshFVar fvarId (lowerGroundImpureTypeWith ctx declTy)).1 = st1b.nextVarId := rfl
          let venv2 := venv1b.bind (st1b.allocFreshFVar fvarId (lowerGroundImpureTypeWith ctx declTy)).1 r
          let st2 := (st1b.allocFreshFVar fvarId (lowerGroundImpureTypeWith ctx declTy)).2
          let lenv2 := lenv.bind fvarId r none (some (lowerGroundImpureTypeWith ctx declTy))
          have hinv2Dec : BridgeStateInv st2 lenv2 (bindDecTmps venv2 borrowDecs) := by
            refine ⟨hinv2.fvar_lt, fun x vid hx => ?_, hinv2.fvar_ty, hinv2.fvar_ctor, hinv2.fvar_inj,
              hinv2.jp_sync, hinv2.fvar_excl⟩
            rw [bindDecTmps_other venv2 borrowDecs vid]
            · exact hinv2.fvar_val x vid hx
            · intro d hd
              rcases hdecs1b d hd with ⟨hbGe, hbLtT, htLt, _⟩
              by_cases hxf : x = fvarId
              · subst hxf
                have hvidEq : vid = st1b.nextVarId := by
                  have hlu : st2.lookupFVar? x = some st1b.nextVarId := by
                    simp [st2, RealBridgeState.allocFreshFVar, RealBridgeState.lookupFVar?]
                  rw [hlu] at hx; injection hx with h; exact h.symm
                exact Nat.ne_of_lt (by rw [hvidEq]; exact htLt)
              · have hx1b : st1b.lookupFVar? x = some vid := by
                  have hne : (fvarId == x) = false := by
                    cases hq : (fvarId == x) with
                    | false => rfl
                    | true => exact False.elim (hxf (beq_iff_eq.mp hq).symm)
                  have hlu : st2.lookupFVar? x = st1b.lookupFVar? x := by
                    dsimp only [st2, RealBridgeState.allocFreshFVar, RealBridgeState.lookupFVar?]
                    simp only [List.find?, hne]
                    have hfilt : ∀ (l : List (Lean.FVarId × VarId)),
                        (l.filter (fun (f, _) => f != fvarId)).find? (fun (f, _) => f == x) =
                        l.find? (fun (f, _) => f == x) := by
                      intro l; induction l with
                      | nil => rfl
                      | cons hd tl ihtl =>
                        rcases hd with ⟨f0, v0⟩; dsimp only [List.filter]
                        cases hf0 : (f0 != fvarId)
                        · have heq : f0 = fvarId := by revert hf0; simp [bne]
                          subst heq
                          dsimp only [List.find?]
                          rw [hne]; exact ihtl
                        · dsimp only [List.find?]
                          cases (f0 == x) with
                          | false => exact ihtl
                          | true => rfl
                    rw [hfilt]
                  rw [← hlu]; exact hx
                have hx1 : st1.lookupFVar? x = some vid := by
                  unfold RealBridgeState.lookupFVar? at hx1b ⊢; rw [hfm1b] at hx1b; exact hx1b
                have hvidLt1 : vid < st1.nextVarId := hinvZ.fvar_lt x vid hx1
                exact Nat.ne_of_gt (Nat.lt_trans (Nat.lt_of_lt_of_le hvidLt1 hbGe) hbLtT)
          have hkEval := evalCode_fuel_mono_step fuel pk.1 _ hst1 v hst'
            (ih st2 pk.2 lenv2 (bindDecTmps venv2 borrowDecs) hst1 hst' v (.inl k) pk.1 hinv2Dec hkl hk hrel)
          rw [hwrapZ, hwrapBox]
          dsimp only [evalCode]
          rw [evalExpr_call_table hb hg hvl1b, hfg vs hst (r, hst1) hc]; dsimp only
          rw [wrapBorrowedBoxDecs_sound fuel hst1 borrowDecs venv2 pk.1]
          · exact hkEval
          · intro d hd
            rcases hdecs1b d hd with ⟨_, hbLtT, htLt, hbv⟩
            have hbLt1b : d.2 < st1b.nextVarId := Nat.lt_trans hbLtT htLt
            dsimp only [venv2]; rw [hdstId, venv_bind_fresh venv1b st1b.nextVarId d.2 hbLt1b r]
            exact hbv
          · exact hdisj1b

/-- H3.2 Batch 2B (Slice 38, C4 + C9): compatibility alias for `lowerLocalCall_sound`,
    covering borrowed (`@&`) `ptr`-ABI heap-width `.box` escape release unconditionally. -/
theorem lowerLocalCall_sound_borrowed_box_dec {tf : FuncTable} (fuel : Nat) (ctx : RealBridgeCtx)
    (ih : StepSimIH fuel ctx tf) (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
    (hst hst' : HeapState) (v : Val) (fvarId : Lean.FVarId) (binderName : Lean.Name)
    (declTy : Lean.Expr) (fn : Lean.Name) (args : Array (Lean.Compiler.LCNF.Arg .impure))
    (himp : Lean.Compiler.LCNF.Purity.impure = .impure) (k : Lean.Compiler.LCNF.Code .impure)
    (code : LNIRCode) (sym : String) (hinv : BridgeStateInv st lenv venv)
    (hloc : ctx.findLocalCallee? fn = some sym)
    (h_lower : lowerLocalCallStep fuel ctx st fvarId declTy fn args k sym = .ok (code, st'))
    (h_eval : evalStep (fuel + 1) ctx lenv hst
      (.inl (.let ⟨fvarId, binderName, declTy, .fap fn args himp⟩ k)) = .ok (v, hst'))
    (hrel : FuncsRel ctx lenv.funcs tf) :
    evalCode (fuel + 1) venv hst code tf = .ok (v, hst') :=
  lowerLocalCall_sound fuel ctx ih st st' lenv venv hst hst' v fvarId binderName declTy fn args
    himp k code sym hinv hloc h_lower h_eval hrel

end LeanNative.Proofs
