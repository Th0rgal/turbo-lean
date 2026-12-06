import LeanNative.Proofs.RealLCNFBridge.LocalCall

/-!
# H3.2-C1a: closure application and partial application steps (`ClosureStep.lean`)

With `ctx.allowClosures`, `lowerImpureStepPure` lowers `let x := f args` (`f` a closure variable) to
`lean_apply_n(f, args)` and `let x := pap fn args` to `lean_alloc_closure` followed by one
`lean_closure_set` per argument, through the shims `ctx.localCallees` records under the synthetic
callees `closureApplyCallee n`, `closureAllocCallee` and `closureSetCallee`. Erased arguments are
`lean_box(0)`: a fresh `0` passed through `lean_native_box_u64`, the value `evalJpArg` gives them.
The steps are sound whenever `FuncsRel` relates the source shims to the LNIR ones.
-/

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

/-- Soundness of `lowerClosureArgsPure` on `args`: the argument variables evaluate to the source
    arguments once the `.boxScalar` bindings of erased and `rawImm` arguments have run. -/
def ClosureArgsSound (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) : Prop :=
  ∀ (st st1 : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (vids : List VarId)
    (bs : List (Option VarId × VarId × VarId × LNIRType)) (vs : List Val),
    BridgeStateInv st lenv venv →
    lowerClosureArgsPure ctx st args = .ok (vids, bs, st1) →
    evalJpArgs lenv.vals args = .ok vs →
    ∃ venvZ, BridgeStateInv st1 lenv venvZ ∧ (∀ u, u < st.nextVarId → venvZ u = venv u) ∧
      evalVarList venvZ vids = .ok vs ∧ (∀ u ∈ vids, u < st1.nextVarId) ∧
      ∀ body, evalCode (fuel + 1) venv hst (wrapBoxedErasedPure bs body) tf = evalCode (fuel + 1) venvZ hst body tf

theorem closureArgsSound_nil (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable) :
    ClosureArgsSound ctx fuel hst tf [] := by
  intro st st1 lenv venv vids bs vs hinv hl he
  injection hl with hp; injection he with hv
  rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩; subst hv
  exact ⟨venv, hinv, fun _ _ => rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun _ => rfl⟩

/-- An erased argument: `z := 0; b := .boxScalar z .i8`, so `b` holds `0`, as `evalJpArg` gives. -/
theorem closureArgsSound_erased (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable)
    (rest : List (Lean.Compiler.LCNF.Arg .impure)) (ih : ClosureArgsSound ctx fuel hst tf rest) :
    ClosureArgsSound ctx fuel hst tf (.erased :: rest) := by
  intro st st1 lenv venv vids bs vs hinv hl he
  dsimp only [lowerClosureArgsPure, Bind.bind, Except.bind, Pure.pure, Except.pure] at hl
  let stA := (st.freshVar .i64).2
  let stB := (stA.freshVar .objPtr).2
  cases hr : lowerClosureArgsPure ctx stB rest with
  | error _ => rw [hr] at hl; exact nomatch hl
  | ok pr =>
    rw [hr] at hl; injection hl with hp; cases hp
    dsimp only [evalJpArgs, evalJpArg] at he
    cases hrest : evalJpArgs lenv.vals rest with
    | error _ => rw [hrest] at he; exact nomatch he
    | ok vsr =>
      rw [hrest] at he; injection he with hv; subst hv
      rcases freshVar_spec st .i64 with ⟨hz1, hzNext, -⟩
      rcases freshVar_spec stA .objPtr with ⟨hb1, hbNext, -⟩
      have hinvA := bridgeInv_freshVar st lenv venv .i64 (.u64 0) hinv
      have hinvB := bridgeInv_freshVar stA lenv _ .objPtr (.u64 0) hinvA
      rcases ih stB pr.2.2 lenv _ pr.1 pr.2.1 vsr hinvB hr hrest with ⟨venvZ, hinvZ, hagree, hvl, hlt, hwrap⟩
      have hmB := lowerClosureArgsPure_mono ctx rest stB pr.2.2 pr.1 pr.2.1 hr
      have hbLt : (stA.freshVar .objPtr).1 < stB.nextVarId := by
        show (stA.freshVar .objPtr).1 < (stA.freshVar .objPtr).2.nextVarId
        rw [hb1, hbNext]; exact Nat.lt_succ_self _
      have hAB : stA.nextVarId = st.nextVarId + 1 := hzNext
      refine ⟨venvZ, hinvZ, fun u hu => ?_, ?_, ?_, fun body => ?_⟩
      · have hu1 : u < stA.nextVarId := by rw [hAB]; exact Nat.lt_succ_of_lt hu
        have hu2 : u < stB.nextVarId := by
          show u < (stA.freshVar .objPtr).2.nextVarId
          rw [hbNext]; exact Nat.lt_succ_of_lt hu1
        rw [hagree u hu2, hb1, venv_bind_fresh _ _ u hu1, hz1, venv_bind_fresh _ _ u hu]
      · dsimp only [evalVarList]; rw [hagree _ hbLt, VarEnv.bind_self, hvl]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Nat.lt_of_lt_of_le hbLt hmB.1
        · exact hlt u hu
      · dsimp only [wrapBoxedErasedPure, wrapEscapeBoxPure, evalCode, evalExpr, evalScalarExpr]
        rw [VarEnv.bind_self]
        exact hwrap body

/-- A variable argument: `lowerRealArg` followed by `escapeBoxOnePure`. -/
theorem closureArgsSound_fvar (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable)
    (x : Lean.FVarId) (rest : List (Lean.Compiler.LCNF.Arg .impure))
    (ih : ClosureArgsSound ctx fuel hst tf rest) :
    ClosureArgsSound ctx fuel hst tf (.fvar x :: rest) := by
  intro st st1 lenv venv vids bs vs hinv hl he
  dsimp only [lowerClosureArgsPure, Bind.bind, Except.bind, Pure.pure, Except.pure] at hl
  cases ha : lowerRealArg ctx st (.fvar x) true with
  | error _ => rw [ha] at hl; exact nomatch hl
  | ok pa =>
    rw [ha] at hl; dsimp only at hl
    rcases lowerRealArg_sound ctx st lenv venv (.fvar x) true pa.1 pa.2 hinv ha with
      ⟨x0, val, hx0, hlu, hevA, hvV, _, hstEq⟩
    cases hx0
    rw [hstEq] at hl
    cases heb : escapeBoxOnePure ctx st pa.1 with
    | error _ => rw [heb] at hl; exact nomatch hl
    | ok peb =>
      rw [heb] at hl; rcases peb with ⟨v', b?, stM⟩; dsimp only at hl
      cases hr : lowerClosureArgsPure ctx stM rest with
      | error _ => rw [hr] at hl; exact nomatch hl
      | ok pr =>
        rw [hr] at hl; injection hl with hp; cases hp
        have hj : evalJpArg lenv.vals (.fvar x) = .ok val := hevA
        dsimp only [evalJpArgs] at he; rw [hj] at he
        cases hrest : evalJpArgs lenv.vals rest with
        | error _ => rw [hrest] at he; exact nomatch he
        | ok vsr =>
          rw [hrest] at he; injection he with hv; subst hv
          have hm1 := escapeBoxOnePure_mono ctx st stM pa.1 v' b? heb
          have hm2 := lowerClosureArgsPure_mono ctx rest stM pr.2.2 pr.1 pr.2.1 hr
          rcases escapeBoxOnePure_rel ctx st stM lenv venv fuel hst tf pa.1 v' b? val hinv
              (hinv.fvar_lt x pa.1 hlu) hvV heb with
            ⟨venvM, hinvM, hagreeM, hv'Lt, hv'Val, _, hwrap1⟩
          rcases ih stM pr.2.2 lenv venvM pr.1 pr.2.1 vsr hinvM hr hrest with
            ⟨venvZ, hinvZ, hagree, hvl, hlt, hwrap⟩
          refine ⟨venvZ, hinvZ,
            fun u hu => (hagree u (Nat.lt_of_lt_of_le hu hm1.1)).trans (hagreeM u hu),
            ?_, ?_, fun body => ?_⟩
          · dsimp only [evalVarList]; rw [hagree v' hv'Lt, hv'Val, hvl]
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact Nat.lt_of_lt_of_le hv'Lt hm2.1
            · exact hlt u hu
          · cases b? with
            | none => exact (hwrap1 (wrapBoxedErasedPure pr.2.1 body)).trans (hwrap body)
            | some bTriple =>
              rcases bTriple with ⟨b, src, bty⟩
              dsimp only [wrapBoxedErasedPure]
              exact (hwrap1 (wrapBoxedErasedPure pr.2.1 body)).trans (hwrap body)

theorem closureArgsSound (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable) :
    ∀ args, ClosureArgsSound ctx fuel hst tf args
  | [] => closureArgsSound_nil ctx fuel hst tf
  | .fvar x :: rest => closureArgsSound_fvar ctx fuel hst tf x rest (closureArgsSound ctx fuel hst tf rest)
  | .erased :: rest => closureArgsSound_erased ctx fuel hst tf rest (closureArgsSound ctx fuel hst tf rest)
  | .type _ h :: _ => nomatch h

theorem lowerClosureApplyPure_inv (ctx : RealBridgeCtx) (st st2 : RealBridgeState) (f : Lean.FVarId)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (x : Lean.FVarId) (ty : LNIRType)
    (wrap : LNIRCode → LNIRCode)
    (h : lowerClosureApplyPure ctx st f args x ty = .ok (wrap, st2)) :
    ∃ fv argVars binds st1 wrapChain, args.isEmpty = false ∧
      isHeapPtrType ty = true ∧ st.lookupBoundFVar f = .ok fv ∧ isHeapPtrType (st.getVarType fv) = true ∧
      lowerClosureArgsPure ctx st args = .ok (argVars, binds, st1) ∧
      lowerClosureApplyChunksPure ctx st1 fv x ty (chunkArgs16 argVars) = .ok (wrapChain, st2) ∧
      wrap = fun kCode => wrapBoxedErasedPure binds (wrapChain kCode) := by
  unfold lowerClosureApplyPure at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe,
    throw] at h
  cases hemp : args.isEmpty <;> simp only [hemp, ↓reduceIte, Bool.false_eq_true] at h
  · cases hty : isHeapPtrType ty <;> simp only [hty, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true] at h
    · exact nomatch h
    cases hb : st.lookupBoundFVar f with
    | error _ => rw [hb] at h; exact nomatch h
    | ok fv =>
      rw [hb] at h; dsimp only at h
      cases hfty : isHeapPtrType (st.getVarType fv) <;> simp only [hfty, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true] at h
      · exact nomatch h
      cases ha : lowerClosureArgsPure ctx st args with
      | error _ => rw [ha] at h; exact nomatch h
      | ok pa =>
        rw [ha] at h; dsimp only at h
        cases hc : lowerClosureApplyChunksPure ctx pa.2.2 fv x ty (chunkArgs16 pa.1) with
        | error _ => rw [hc] at h; exact nomatch h
        | ok pc =>
          rw [hc] at h; dsimp only at h
          injection h with hp
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          exact ⟨fv, pa.1, pa.2.1, pa.2.2, pc.1, rfl, rfl, rfl, hfty, rfl, hc, rfl⟩
  · exact nomatch h

theorem lowerPapPure_inv (ctx : RealBridgeCtx) (st st7 : RealBridgeState) (fn : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (x : Lean.FVarId) (ty : LNIRType)
    (wrap : LNIRCode → LNIRCode)
    (h : lowerPapPure ctx st fn args x ty = .ok (wrap, st7)) :
    ∃ funId arity allocSym setSym argVars binds st1, ctx.findPapTarget? fn = some (funId, arity) ∧
      ctx.findLocalCallee? closureAllocCallee = some allocSym ∧
      ctx.findLocalCallee? closureSetCallee = some setSym ∧ isHeapPtrType ty = true ∧
      lowerClosureArgsPure ctx st args = .ok (argVars, binds, st1) ∧
      let st2 := (st1.freshVar .i64).2
      let st3 := (st2.freshVar .i64).2
      let st4 := (st3.freshVar .i64).2
      let st5 := (st4.freshVar .objPtr).2
      let sets := papSetSlotsPure st5 0 argVars
      st7 = (sets.2.allocFreshFVar x ty).2 ∧
      wrap = fun kCode => wrapBoxedErasedPure binds
        (.letBind (st1.freshVar .i64).1 .i64 (.scalar (.constU64 funId.toUInt64))
          (.letBind (st2.freshVar .i64).1 .i64 (.scalar (.constU64 arity.toUInt64))
            (.letBind (st3.freshVar .i64).1 .i64 (.scalar (.constU64 args.length.toUInt64))
              (.letBind (st4.freshVar .objPtr).1 .objPtr
                (.call allocSym [(st1.freshVar .i64).1, (st2.freshVar .i64).1, (st3.freshVar .i64).1] .objPtr false)
                (wrapPapSetsPure (st4.freshVar .objPtr).1 setSym sets.1
                  (.letBind (sets.2.allocFreshFVar x ty).1 ty (.scalar (.var (st4.freshVar .objPtr).1)) kCode)))))) := by
  unfold lowerPapPure at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe,
    throw] at h
  cases hp : ctx.findPapTarget? fn with
  | none => rw [hp] at h; exact nomatch h
  | some pt =>
    rcases pt with ⟨funId, arity⟩
    rw [hp] at h; dsimp only at h
    cases hsa : ctx.findLocalCallee? closureAllocCallee with
    | none => rw [hsa] at h; exact nomatch h
    | some allocSym =>
      rw [hsa] at h; dsimp only at h
      cases hss : ctx.findLocalCallee? closureSetCallee with
      | none => rw [hss] at h; exact nomatch h
      | some setSym =>
        rw [hss] at h; dsimp only at h
        cases hty : isHeapPtrType ty <;> simp only [hty, Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true] at h
        · exact nomatch h
        split at h
        · exact nomatch h
        cases ha : lowerClosureArgsPure ctx st args with
        | error _ => rw [ha] at h; exact nomatch h
        | ok pa =>
          rw [ha] at h
          dsimp only at h
          injection h with hq
          rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
          exact ⟨funId, arity, allocSym, setSym, pa.1, pa.2.1, pa.2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Source side of a closure application (supports staged `chunkArgs16` for `> 16` arguments). -/
theorem evalClosureApply_inv (fuel : Nat) (ctx : RealBridgeCtx) (lenv : LEnv) (hst hst' : HeapState) (v : Val)
    (fvarId : Lean.FVarId) (binderName : Lean.Name) (declTy : Lean.Expr) (f : Lean.FVarId)
    (args : Array (Lean.Compiler.LCNF.Arg .impure)) (k : Lean.Compiler.LCNF.Code .impure)
    (hne : args.isEmpty = false)
    (h_eval : evalStep (fuel + 1) ctx lenv hst
      (.inl (.let ⟨fvarId, binderName, declTy, .fvar f args⟩ k)) = .ok (v, hst')) :
    ∃ fval vsa r hst1, evalJpArgs lenv.vals (.fvar f :: args.toList) = .ok (fval :: vsa) ∧
      evalClosureApplyChunks ctx lenv.funcs fval (chunkArgs16 vsa) hst = .ok (r, hst1) ∧
      evalStep fuel ctx (lenv.bind fvarId r none (some
        (if isUnboxedScalarOrTuple (lowerGroundImpureTypeWith ctx declTy) then lowerGroundImpureTypeWith ctx declTy
         else if isUnboxedScalarOrTuple ((lenv.tys f).getD .objPtr) then (lenv.tys f).getD .objPtr
         else lowerGroundImpureTypeWith ctx declTy))) hst1 (.inl k) = .ok (v, hst') := by
  dsimp only [evalStep, evalLetValue] at h_eval
  simp only [hne, Bool.not_false, ↓reduceIte] at h_eval
  cases hcl : ctx.allowClosures <;> simp only [hcl, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] at h_eval
  · exact nomatch h_eval
  cases hj : evalJpArgs lenv.vals (.fvar f :: args.toList) with
  | error _ => rw [hj] at h_eval; exact nomatch h_eval
  | ok vs =>
    rw [hj] at h_eval
    cases vs with
    | nil => exact nomatch h_eval
    | cons fval vsa =>
      dsimp only at h_eval
      cases hc : evalClosureApplyChunks ctx lenv.funcs fval (chunkArgs16 vsa) hst with
      | error _ => rw [hc] at h_eval; exact nomatch h_eval
      | ok p =>
        rw [hc] at h_eval; dsimp only [Except.map] at h_eval
        exact ⟨fval, vsa, p.1, p.2, rfl, hc, h_eval⟩

private theorem evalVarList_len {venv : VarEnv} :
    ∀ {vs : List VarId} {vals : List Val}, evalVarList venv vs = .ok vals → vs.length = vals.length
  | [], _, h => by injection h with he; subst he; rfl
  | _ :: rest, vals, h => by
    dsimp only [evalVarList] at h
    cases hv : venv _ with
    | none => rw [hv] at h; exact nomatch h
    | some _ =>
      rw [hv] at h
      cases hr : evalVarList venv rest with
      | error _ => rw [hr] at h; exact nomatch h
      | ok rv =>
        rw [hr] at h; injection h with he; subst he
        exact congrArg Nat.succ (evalVarList_len hr)

private theorem evalVarList_take {venv : VarEnv} :
    ∀ (n : Nat) {vs : List VarId} {vals : List Val},
      evalVarList venv vs = .ok vals → evalVarList venv (vs.take n) = .ok (vals.take n)
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => by injection h with he; subst he; rfl
  | n + 1, v :: rest, vals, h => by
    dsimp only [evalVarList] at h
    cases hv : venv v with
    | none => rw [hv] at h; exact nomatch h
    | some val =>
      rw [hv] at h
      cases hr : evalVarList venv rest with
      | error _ => rw [hr] at h; exact nomatch h
      | ok rv =>
        rw [hr] at h; injection h with he; subst he
        dsimp only [List.take, evalVarList]
        rw [hv, evalVarList_take n hr]

private theorem evalVarList_drop {venv : VarEnv} :
    ∀ (n : Nat) {vs : List VarId} {vals : List Val},
      evalVarList venv vs = .ok vals → evalVarList venv (vs.drop n) = .ok (vals.drop n)
  | 0, _, _, h => h
  | _ + 1, [], _, h => by injection h with he; subst he; rfl
  | n + 1, v :: rest, vals, h => by
    dsimp only [evalVarList] at h
    cases hv : venv v with
    | none => rw [hv] at h; exact nomatch h
    | some val =>
      rw [hv] at h
      cases hr : evalVarList venv rest with
      | error _ => rw [hr] at h; exact nomatch h
      | ok rv =>
        rw [hr] at h; injection h with he; subst he
        exact evalVarList_drop n hr

private theorem evalVarList_agree {venv venv' : VarEnv} {n : Nat}
    (hagree : ∀ u, u < n → venv' u = venv u) :
    ∀ {vs : List VarId} {vals : List Val},
      (∀ u ∈ vs, u < n) → evalVarList venv vs = .ok vals → evalVarList venv' vs = .ok vals
  | [], _, _, h => h
  | v :: rest, vals, hlt, h => by
    dsimp only [evalVarList] at h ⊢
    rw [hagree v (hlt v List.mem_cons_self)]
    cases hv : venv v with
    | none => rw [hv] at h; exact nomatch h
    | some val =>
      rw [hv] at h
      cases hr : evalVarList venv rest with
      | error _ => rw [hr] at h; exact nomatch h
      | ok rv =>
        rw [hr] at h
        rw [evalVarList_agree hagree (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hr]
        exact h

private def ChunksRel (venv : VarEnv) (bound : Nat) : List (List VarId) → List (List Val) → Prop
  | [], [] => True
  | cv :: cs, vv :: vs =>
    (evalVarList venv cv = .ok vv ∧ cv.length = vv.length ∧ ∀ u ∈ cv, u < bound) ∧
    ChunksRel venv bound cs vs
  | _, _ => False

private theorem chunksRel_agree {venv venv' : VarEnv} {b b' : Nat}
    (hagree : ∀ u, u < b → venv' u = venv u) (hle : b ≤ b') :
    ∀ {cs vs}, ChunksRel venv b cs vs → ChunksRel venv' b' cs vs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨hcv, hclen, hclt⟩, hrest⟩ =>
    ⟨⟨evalVarList_agree hagree hclt hcv, hclen, fun u hu => Nat.lt_of_lt_of_le (hclt u hu) hle⟩,
     chunksRel_agree hagree hle hrest⟩

private theorem evalVarList_chunkArgs16 {venv : VarEnv} {bound : Nat} :
    ∀ (vs : List VarId) (vals : List Val),
      evalVarList venv vs = .ok vals →
      (∀ u ∈ vs, u < bound) →
      ChunksRel venv bound (chunkArgs16 vs) (chunkArgs16 vals)
  | [], vals, h, _ => by
    injection h with he; subst he; simp [chunkArgs16, ChunksRel]
  | v :: rest, vals, h, hlt => by
    have hlen : (v :: rest).length = vals.length := evalVarList_len h
    cases vals with
    | nil => simp at hlen
    | cons a restV =>
      rw [chunkArgs16.eq_def, chunkArgs16.eq_def]
      dsimp only
      by_cases hle : (v :: rest).length ≤ 16
      · have hleV : (a :: restV).length ≤ 16 := hlen ▸ hle
        simp only [hle, hleV, ↓reduceDIte, ChunksRel]
        exact ⟨⟨h, hlen, hlt⟩, trivial⟩
      · have hleV : ¬ (a :: restV).length ≤ 16 := hlen ▸ hle
        simp only [hle, hleV, ↓reduceDIte, ChunksRel]
        have hdropLt : ((v :: rest).drop 16).length < (v :: rest).length := by
          simp only [List.length_drop]; omega
        have htake := evalVarList_take 16 h
        have hdrop := evalVarList_drop 16 h
        refine ⟨⟨htake, evalVarList_len htake, fun u hu => hlt u (List.mem_of_mem_take hu)⟩, ?_⟩
        exact evalVarList_chunkArgs16 ((v :: rest).drop 16) ((a :: restV).drop 16) hdrop
          (fun u hu => hlt u (List.mem_of_mem_drop hu))
termination_by vs => vs.length

private theorem lowerClosureApplyChunks_sound {tf : FuncTable} (fuel : Nat) (ctx : RealBridgeCtx)
    (fvarId : Lean.FVarId) (ty : LNIRType) :
    ∀ (chunks : List (List VarId)) (vchunks : List (List Val))
      (st st2 : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst1 : HeapState)
      (curFn : VarId) (curVal r : Val) (wrap : LNIRCode → LNIRCode),
      BridgeStateInv st lenv venv →
      FuncsRel ctx lenv.funcs tf →
      venv curFn = some curVal →
      ChunksRel venv st.nextVarId chunks vchunks →
      lowerClosureApplyChunksPure ctx st curFn fvarId ty chunks = .ok (wrap, st2) →
      evalClosureApplyChunks ctx lenv.funcs curVal vchunks hst = .ok (r, hst1) →
      ∃ venv2, BridgeStateInv st2 (lenv.bind fvarId r none (some ty)) venv2 ∧
        ∀ body, evalCode (fuel + 1) venv hst (wrap body) tf = evalCode (fuel + 1) venv2 hst1 body tf
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, _ => by
    simp [lowerClosureApplyChunksPure, MonadExcept.throw, MonadExceptOf.throw, throwThe, throw] at hl
  | [lastChunk], vchunks, st, st2, lenv, venv, hst, hst1, curFn, curVal, r, wrap,
      hinv, hrel, hcur, hfor, hl, he => by
    cases vchunks with
    | nil => cases hfor
    | cons lastVals vtl =>
      cases vtl with
      | cons _ _ => exact False.elim hfor.2
      | nil =>
        rcases hfor.1 with ⟨hvl, hlenEq, _⟩
        unfold lowerClosureApplyChunksPure at hl
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw,
          throwThe, throw] at hl
        cases hs : ctx.findLocalCallee? (closureApplyCallee lastChunk.length) with
        | none => rw [hs] at hl; exact nomatch hl
        | some sym =>
          rw [hs] at hl; dsimp only at hl
          injection hl with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          unfold evalClosureApplyChunks at he
          rw [← hlenEq, hs] at he
          cases hg : lenv.funcs (closureApplyCallee lastChunk.length) with
          | none => rw [hg] at he; exact nomatch he
          | some g0 =>
            rw [hg] at he
            rcases hrel _ sym g0 hs hg with ⟨hbn, g, hgt, hfg⟩
            have hvlF : evalVarList venv (curFn :: lastChunk) = .ok (curVal :: lastVals) := by
              dsimp only [evalVarList]; rw [hcur, hvl]
            refine ⟨venv.bind (st.allocFreshFVar fvarId ty).1 r,
              bridgeInv_bind_fresh st lenv venv fvarId ty r hinv, fun body => ?_⟩
            dsimp only [evalCode]
            rw [evalExpr_call_table hbn hgt hvlF, hfg _ hst (r, hst1) he]
  | chunk :: c2 :: rest, vchunks, st, st2, lenv, venv, hst, hst1, curFn, curVal, r, wrap,
      hinv, hrel, hcur, hfor, hl, he => by
    cases vchunks with
    | nil => cases hfor
    | cons vchunk vtl =>
      cases vtl with
      | nil => exact False.elim hfor.2
      | cons v2 vrest =>
        rcases hfor with ⟨⟨hvl, hlenEq, _⟩, hforTl⟩
        unfold lowerClosureApplyChunksPure at hl
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw,
          throwThe, throw] at hl
        cases hs : ctx.findLocalCallee? (closureApplyCallee chunk.length) with
        | none => rw [hs] at hl; exact nomatch hl
        | some sym =>
          rw [hs] at hl; dsimp only at hl
          let mid := (st.freshVar .objPtr).1
          let st1 := (st.freshVar .objPtr).2
          cases hrestL : lowerClosureApplyChunksPure ctx st1 mid fvarId ty (c2 :: rest) with
          | error _ => rw [hrestL] at hl; exact nomatch hl
          | ok pr =>
            rw [hrestL] at hl; dsimp only at hl
            injection hl with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            unfold evalClosureApplyChunks at he
            rw [← hlenEq, hs] at he
            cases hg : lenv.funcs (closureApplyCallee chunk.length) with
            | none => rw [hg] at he; exact nomatch he
            | some g0 =>
              rw [hg] at he; dsimp only at he
              cases hstep : g0 (curVal :: vchunk) hst with
              | error _ => rw [hstep] at he; exact nomatch he
              | ok pm =>
                rw [hstep] at he
                rcases hrel _ sym g0 hs hg with ⟨hbn, g, hgt, hfg⟩
                rcases freshVar_spec st .objPtr with ⟨hmidEq, hnextEq, -⟩
                have hinv1 := bridgeInv_freshVar st lenv venv .objPtr pm.1 hinv
                have hagree1 : ∀ u, u < st.nextVarId → (venv.bind mid pm.1) u = venv u := by
                  intro u hu
                  change (venv.bind (st.freshVar .objPtr).1 pm.1) u = venv u
                  rw [hmidEq]
                  exact venv_bind_fresh _ _ u hu _
                have hle1 : st.nextVarId ≤ st1.nextVarId := by
                  change st.nextVarId ≤ (st.freshVar .objPtr).2.nextVarId
                  rw [hnextEq]; exact Nat.le_succ _
                have hforRest : ChunksRel (venv.bind mid pm.1) st1.nextVarId (c2 :: rest) (v2 :: vrest) :=
                  chunksRel_agree hagree1 hle1 hforTl
                rcases lowerClosureApplyChunks_sound fuel ctx fvarId ty (c2 :: rest) (v2 :: vrest)
                    st1 pr.2 lenv (venv.bind mid pm.1) pm.2 hst1 mid pm.1 r pr.1
                    hinv1 hrel (VarEnv.bind_self _ _ _) hforRest hrestL he with ⟨venv2, hinv2, hwrapRest⟩
                have hvlF : evalVarList venv (curFn :: chunk) = .ok (curVal :: vchunk) := by
                  dsimp only [evalVarList]; rw [hcur, hvl]
                refine ⟨venv2, hinv2, fun body => ?_⟩
                dsimp only [evalCode]
                rw [evalExpr_call_table hbn hgt hvlF, hfg _ hst pm hstep]
                exact hwrapRest body

/-- The `.fvar` closure-application arm of `lowerImpureStepPure`. -/
def lowerClosureApplyStep (fuel : Nat) (ctx : RealBridgeCtx) (st : RealBridgeState) (fvarId : Lean.FVarId)
    (declTy : Lean.Expr) (f : Lean.FVarId) (args : Array (Lean.Compiler.LCNF.Arg .impure))
    (k : Lean.Compiler.LCNF.Code .impure) : Except String (LNIRCode × RealBridgeState) := do
  let (wrap, st2) ← lowerClosureApplyPure ctx st f args.toList fvarId (lowerGroundImpureTypeWith ctx declTy)
  let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
  return (wrap kCode, st3)

/-- A `let` bound to a closure application: `lean_apply_n` (or staged `chunkArgs16` `lean_apply_16`
    chaining for `> 16` arguments) runs the LNIR shims, refining the source semantics. -/
theorem lowerClosureApply_sound {tf : FuncTable} (fuel : Nat) (ctx : RealBridgeCtx) (ih : StepSimIH fuel ctx tf)
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (fvarId : Lean.FVarId) (binderName : Lean.Name) (declTy : Lean.Expr) (f : Lean.FVarId)
    (args : Array (Lean.Compiler.LCNF.Arg .impure)) (k : Lean.Compiler.LCNF.Code .impure) (code : LNIRCode)
    (hinv : BridgeStateInv st lenv venv) (hne : args.isEmpty = false)
    (h_lower : lowerClosureApplyStep fuel ctx st fvarId declTy f args k = .ok (code, st'))
    (h_eval : evalStep (fuel + 1) ctx lenv hst
      (.inl (.let ⟨fvarId, binderName, declTy, .fvar f args⟩ k)) = .ok (v, hst'))
    (hrel : FuncsRel ctx lenv.funcs tf) :
    evalCode (fuel + 1) venv hst code tf = .ok (v, hst') := by
  let ty := lowerGroundImpureTypeWith ctx declTy
  rcases evalClosureApply_inv fuel ctx lenv hst hst' v fvarId binderName declTy f args k hne h_eval
    with ⟨fval, vsa, r, hst1, hj, hc, hk⟩
  dsimp only [lowerClosureApplyStep, Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
  cases hw : lowerClosureApplyPure ctx st f args.toList fvarId ty with
  | error _ => rw [hw] at h_lower; exact nomatch h_lower
  | ok pw =>
    rw [hw] at h_lower; dsimp only at h_lower
    rcases lowerClosureApplyPure_inv ctx st pw.2 f args.toList fvarId ty pw.1 hw with
      ⟨fv, argVars, binds, st1, wrapChain, _, hty, hb, hfty, ha, hchunks, hwrap⟩
    rcases lookupBoundFVar_inv st lenv venv f fv hinv hb with ⟨_, hfvLt, ⟨fval0, hfL, hfV⟩, hftyL, _⟩
    dsimp only [evalJpArgs, evalJpArg] at hj
    rw [hfL] at hj
    cases hja : evalJpArgs lenv.vals args.toList with
    | error _ => rw [hja] at hj; exact nomatch hj
    | ok vsa0 =>
      rw [hja] at hj; injection hj with hvs; rcases List.cons.inj hvs with ⟨rfl, rfl⟩
      rcases closureArgsSound ctx fuel hst tf args.toList st st1 lenv venv argVars binds vsa0 hinv ha hja with
        ⟨venvZ, hinvZ, hagree, hvl, hltArgs, hwrapE⟩
      have hstored : (if isUnboxedScalarOrTuple ty then ty
          else if isUnboxedScalarOrTuple ((lenv.tys f).getD .objPtr) then (lenv.tys f).getD .objPtr else ty) = ty := by
        have h1 : isUnboxedScalarOrTuple ty = false := by
          cases hu : isUnboxedScalarOrTuple ty
          · rfl
          · rw [unboxed_not_heap ty hu] at hty; exact nomatch hty
        have h2 : isUnboxedScalarOrTuple ((lenv.tys f).getD .objPtr) = false := by
          rw [hftyL]; dsimp only [Option.getD]
          cases hu : isUnboxedScalarOrTuple (st.getVarType fv)
          · rfl
          · rw [unboxed_not_heap _ hu] at hfty; exact nomatch hfty
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [hstored] at hk
      cases hkl : lowerImpureStepPure fuel ctx pw.2 (.inl k) with
      | error _ => rw [hkl] at h_lower; exact nomatch h_lower
      | ok pk =>
        rw [hkl] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
        have hfvZ : venvZ fv = some fval0 := by rw [hagree fv hfvLt, hfV]
        have hforChunks := evalVarList_chunkArgs16 argVars vsa0 hvl hltArgs
        rcases lowerClosureApplyChunks_sound fuel ctx fvarId ty (chunkArgs16 argVars) (chunkArgs16 vsa0)
            st1 pw.2 lenv venvZ hst hst1 fv fval0 r wrapChain hinvZ hrel hfvZ hforChunks hchunks hc with
          ⟨venv2, hinv2, hwrapChunks⟩
        have hkEval := evalCode_fuel_mono_step fuel pk.1 venv2 hst1 v hst'
          (ih _ pk.2 _ venv2 hst1 hst' v (.inl k) pk.1 hinv2 hkl hk hrel)
        rw [hwrap]; dsimp only
        rw [hwrapE, hwrapChunks]
        exact hkEval

/-- Source side of a partial application. -/
theorem evalPap_inv (fuel : Nat) (ctx : RealBridgeCtx) (lenv : LEnv) (hst hst' : HeapState) (v : Val)
    (fvarId : Lean.FVarId) (binderName : Lean.Name) (declTy : Lean.Expr) (fn : Lean.Name)
    (args : Array (Lean.Compiler.LCNF.Arg .impure)) (himp : Lean.Compiler.LCNF.Purity.impure = .impure)
    (k : Lean.Compiler.LCNF.Code .impure)
    (h_eval : evalStep (fuel + 1) ctx lenv hst
      (.inl (.let ⟨fvarId, binderName, declTy, .pap fn args himp⟩ k)) = .ok (v, hst')) :
    ∃ funId arity allocSym setSym fa fs vs cl hst1 hst2, ctx.findPapTarget? fn = some (funId, arity) ∧
      ctx.findLocalCallee? closureAllocCallee = some allocSym ∧ lenv.funcs closureAllocCallee = some fa ∧
      ctx.findLocalCallee? closureSetCallee = some setSym ∧ lenv.funcs closureSetCallee = some fs ∧
      evalJpArgs lenv.vals args.toList = .ok vs ∧
      fa [.u64 funId.toUInt64, .u64 arity.toUInt64, .u64 args.toList.length.toUInt64] hst = .ok (cl, hst1) ∧
      papSetAll fs cl 0 vs hst1 = .ok hst2 ∧
      evalStep fuel ctx (lenv.bind fvarId cl none (some (lowerGroundImpureTypeWith ctx declTy))) hst2 (.inl k)
        = .ok (v, hst') := by
  dsimp only [evalStep, evalLetValue] at h_eval
  cases hcl : ctx.allowClosures <;> simp only [hcl, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] at h_eval
  · exact nomatch h_eval
  cases hp : ctx.findPapTarget? fn with
  | none => rw [hp] at h_eval; exact nomatch h_eval
  | some pt =>
    rcases pt with ⟨funId, arity⟩
    rw [hp] at h_eval
    cases hsa : ctx.findLocalCallee? closureAllocCallee with
    | none => rw [hsa] at h_eval; exact nomatch h_eval
    | some allocSym =>
      rw [hsa] at h_eval
      cases hfa : lenv.funcs closureAllocCallee with
      | none => rw [hfa] at h_eval; exact nomatch h_eval
      | some fa =>
        rw [hfa] at h_eval
        cases hss : ctx.findLocalCallee? closureSetCallee with
        | none => rw [hss] at h_eval; exact nomatch h_eval
        | some setSym =>
          rw [hss] at h_eval
          cases hfs : lenv.funcs closureSetCallee with
          | none => rw [hfs] at h_eval; exact nomatch h_eval
          | some fs =>
            rw [hfs] at h_eval; dsimp only at h_eval
            cases hj : evalJpArgs lenv.vals args.toList with
            | error _ => rw [hj] at h_eval; exact nomatch h_eval
            | ok vs =>
              rw [hj] at h_eval; dsimp only at h_eval
              cases hc : fa [.u64 funId.toUInt64, .u64 arity.toUInt64, .u64 args.toList.length.toUInt64] hst with
              | error _ => rw [hc] at h_eval; exact nomatch h_eval
              | ok p =>
                rw [hc] at h_eval; dsimp only at h_eval
                cases hset : papSetAll fs p.1 0 vs p.2 with
                | error _ => rw [hset] at h_eval; exact nomatch h_eval
                | ok hst2 =>
                  rw [hset] at h_eval; dsimp only [Except.map] at h_eval
                  exact ⟨funId, arity, allocSym, setSym, fa, fs, vs, p.1, p.2, hst2, rfl, rfl, rfl, rfl, rfl,
                    rfl, hc, hset, h_eval⟩

/-- The `lean_closure_set` sequence runs as `papSetAll`, under an environment holding the closure and
    the argument values, when the fresh index/result variables avoid both. -/
theorem wrapPapSetsPure_eval (fuel : Nat) (tf : FuncTable) (setSym : String) (fs g : FnSem)
    (hbn : setSym ∉ builtinCallNames) (hgt : tf setSym = some g) (hfg : FnRefines fs g)
    (cl : VarId) (clv : Val) (body : LNIRCode) :
    ∀ (st : RealBridgeState) (i : Nat) (argVars : List VarId) (vs : List Val) (venv : VarEnv)
      (hst hst2 : HeapState),
      cl < st.nextVarId → (∀ u ∈ argVars, u < st.nextVarId) →
      venv cl = some clv → evalVarList venv argVars = .ok vs →
      papSetAll fs clv i vs hst = .ok hst2 →
      ∃ venv', (∀ u, u < st.nextVarId → venv' u = venv u) ∧
        evalCode fuel venv hst (wrapPapSetsPure cl setSym (papSetSlotsPure st i argVars).1 body) tf =
          evalCode fuel venv' hst2 body tf
  | st, _, [], vs, venv, hst, hst2, _, _, _, hvl, hset => by
    dsimp only [evalVarList] at hvl; injection hvl with hv; subst hv
    dsimp only [papSetAll] at hset; injection hset with hh; subst hh
    exact ⟨venv, fun _ _ => rfl, rfl⟩
  | st, i, a :: rest, vs, venv, hst, hst2, hcl, hlt, hclv, hvl, hset => by
    dsimp only [evalVarList] at hvl
    cases ha : venv a with
    | none => rw [ha] at hvl; exact nomatch hvl
    | some va =>
      rw [ha] at hvl
      cases hr : evalVarList venv rest with
      | error _ => rw [hr] at hvl; exact nomatch hvl
      | ok vsr =>
        rw [hr] at hvl; injection hvl with hv; subst hv
        dsimp only [papSetAll] at hset
        cases hs1 : fs [clv, .u64 i.toUInt64, va] hst with
        | error _ => rw [hs1] at hset; exact nomatch hset
        | ok p =>
          rw [hs1] at hset; dsimp only at hset
          let st1 := (st.freshVar .i64).2
          let st2 := (st1.freshVar .unit).2
          rcases freshVar_spec st .i64 with ⟨hti, htiN, -⟩
          rcases freshVar_spec st1 .unit with ⟨htu, htuN, -⟩
          have h12 : st.nextVarId < st2.nextVarId := by
            show st.nextVarId < (st1.freshVar .unit).2.nextVarId
            rw [htuN]; show st.nextVarId < (st.freshVar .i64).2.nextVarId + 1
            rw [htiN]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
          have hne1 : ∀ u, u < st.nextVarId → (u == (st.freshVar .i64).1) = false := fun u hu => by
            rw [hti]; exact nat_beq_false (Nat.ne_of_lt hu)
          have hne2 : ∀ u, u < st.nextVarId → (u == (st1.freshVar .unit).1) = false := fun u hu => by
            rw [htu]; show (u == (st.freshVar .i64).2.nextVarId) = false
            rw [htiN]; exact nat_beq_false (Nat.ne_of_lt (Nat.lt_succ_of_lt hu))
          let venv2 := (venv.bind (st.freshVar .i64).1 (.u64 i.toUInt64)).bind (st1.freshVar .unit).1 p.1
          have hag2 : ∀ u, u < st.nextVarId → venv2 u = venv u := fun u hu => by
            dsimp only [venv2]
            rw [VarEnv.bind_ne _ _ _ _ (hne2 u hu), VarEnv.bind_ne _ _ _ _ (hne1 u hu)]
          have hvl2 : evalVarList venv2 rest = .ok vsr := by
            have : ∀ l : List VarId, (∀ u ∈ l, u < st.nextVarId) →
                evalVarList venv2 l = evalVarList venv l := by
              intro l hl
              induction l with
              | nil => rfl
              | cons b bs ihb =>
                dsimp only [evalVarList]
                rw [hag2 b (hl b (List.mem_cons_self ..)),
                  ihb (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
            rw [this rest (fun u hu => hlt u (List.mem_cons_of_mem _ hu)), hr]
          rcases wrapPapSetsPure_eval fuel tf setSym fs g hbn hgt hfg cl clv body st2 (i + 1) rest vsr venv2
              p.2 hst2 (Nat.lt_trans hcl h12)
              (fun u hu => Nat.lt_trans (hlt u (List.mem_cons_of_mem _ hu)) h12)
              (by rw [hag2 cl hcl, hclv]) hvl2 hset with ⟨venv', hag', heq⟩
          refine ⟨venv', fun u hu => (hag' u (Nat.lt_trans hu h12)).trans (hag2 u hu), ?_⟩
          have hvl3 : evalVarList (venv.bind (st.freshVar .i64).1 (.u64 i.toUInt64))
              [cl, (st.freshVar .i64).1, a] = .ok [clv, .u64 i.toUInt64, va] := by
            dsimp only [evalVarList]
            rw [VarEnv.bind_ne _ _ _ _ (hne1 cl hcl), hclv, VarEnv.bind_self,
              VarEnv.bind_ne _ _ _ _ (hne1 a (hlt a (List.mem_cons_self ..))), ha]
          have hc0 : evalExpr venv hst (.scalar (.constU64 i.toUInt64)) tf = .ok (.u64 i.toUInt64, hst) := rfl
          dsimp only [papSetSlotsPure, wrapPapSetsPure]
          rw [evalCode.eq_def]
          dsimp only
          rw [hc0]
          dsimp only
          rw [evalCode.eq_def]; dsimp only
          rw [evalExpr_call_table hbn hgt hvl3, hfg _ hst p hs1]
          exact heq

theorem bridgeInv_freshVar_same (st : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (ty : LNIRType)
    (hinv : BridgeStateInv st lenv venv) : BridgeStateInv (st.freshVar ty).2 lenv venv := by
  rcases freshVar_spec st ty with ⟨_, hn, ht, _, hc, _⟩
  exact bridgeInv_ext st _ lenv venv hinv (by rw [hn]; exact Nat.le_succ _)
    (fun u hu => by rw [ht u, nat_beq_false (Nat.ne_of_lt hu)]; rfl) rfl (fun u _ => hc u) rfl

theorem bridgeInv_papSetSlots :
    ∀ (st : RealBridgeState) (i : Nat) (vs : List VarId) (lenv : LEnv) (venv : VarEnv),
      BridgeStateInv st lenv venv → BridgeStateInv (papSetSlotsPure st i vs).2 lenv venv
  | _, _, [], _, _, h => h
  | st, i, _ :: rest, lenv, venv, h => by
    unfold papSetSlotsPure
    exact bridgeInv_papSetSlots _ (i + 1) rest lenv venv
      (bridgeInv_freshVar_same _ lenv venv .unit (bridgeInv_freshVar_same st lenv venv .i64 h))

/-- The `.pap` arm of `lowerImpureStepPure`. -/
def lowerPapStep (fuel : Nat) (ctx : RealBridgeCtx) (st : RealBridgeState) (fvarId : Lean.FVarId)
    (declTy : Lean.Expr) (fn : Lean.Name) (args : Array (Lean.Compiler.LCNF.Arg .impure))
    (k : Lean.Compiler.LCNF.Code .impure) : Except String (LNIRCode × RealBridgeState) := do
  let (wrap, st2) ← lowerPapPure ctx st fn args.toList fvarId (lowerGroundImpureTypeWith ctx declTy)
  let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
  return (wrap kCode, st3)

/-- A `let` bound to a partial application: `lean_alloc_closure` and the `lean_closure_set` sequence
    run the LNIR shims, which refine the source ones. -/
theorem lowerPap_sound {tf : FuncTable} (fuel : Nat) (ctx : RealBridgeCtx) (ih : StepSimIH fuel ctx tf)
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (fvarId : Lean.FVarId) (binderName : Lean.Name) (declTy : Lean.Expr) (fn : Lean.Name)
    (args : Array (Lean.Compiler.LCNF.Arg .impure)) (himp : Lean.Compiler.LCNF.Purity.impure = .impure)
    (k : Lean.Compiler.LCNF.Code .impure) (code : LNIRCode)
    (hinv : BridgeStateInv st lenv venv)
    (h_lower : lowerPapStep fuel ctx st fvarId declTy fn args k = .ok (code, st'))
    (h_eval : evalStep (fuel + 1) ctx lenv hst
      (.inl (.let ⟨fvarId, binderName, declTy, .pap fn args himp⟩ k)) = .ok (v, hst'))
    (hrel : FuncsRel ctx lenv.funcs tf) :
    evalCode (fuel + 1) venv hst code tf = .ok (v, hst') := by
  let ty := lowerGroundImpureTypeWith ctx declTy
  rcases evalPap_inv fuel ctx lenv hst hst' v fvarId binderName declTy fn args himp k h_eval with
    ⟨funId, arity, allocSym0, setSym0, fa, fs, vs, cl, hst1, hst2, hpt0, hsa0, hfa, hss0, hfs, hj, hc, hset, hk⟩
  dsimp only [lowerPapStep, Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
  cases hw : lowerPapPure ctx st fn args.toList fvarId ty with
  | error _ => rw [hw] at h_lower; exact nomatch h_lower
  | ok pw =>
    rw [hw] at h_lower; dsimp only at h_lower
    rcases lowerPapPure_inv ctx st pw.2 fn args.toList fvarId ty pw.1 hw with
      ⟨funId', arity', allocSym, setSym, argVars, binds, st1, hpt, hsa, hss, _, ha, hst7, hwrap⟩
    rw [hpt] at hpt0; injection hpt0 with hpq; rcases Prod.mk.inj hpq with ⟨hq3, hq4⟩
    subst funId'; subst arity'
    have hwrap' := hwrap
    rw [hsa] at hsa0; injection hsa0 with hq1; subst hq1
    rw [hss] at hss0; injection hss0 with hq2; subst hq2
    rcases hrel _ allocSym fa hsa hfa with ⟨hbnA, ga, hgaT, hfgA⟩
    rcases hrel _ setSym fs hss hfs with ⟨hbnS, gs, hgsT, hfgS⟩
    rcases closureArgsSound ctx fuel hst tf args.toList st st1 lenv venv argVars binds vs hinv ha hj with
      ⟨venvZ, hinvZ, -, hvl, hlt, hwrapE⟩
    let st2 := (st1.freshVar .i64).2
    let st3 := (st2.freshVar .i64).2
    let st4 := (st3.freshVar .i64).2
    let st5 := (st4.freshVar .objPtr).2
    let tFun := (st1.freshVar .i64).1
    let tAr := (st2.freshVar .i64).1
    let tNF := (st3.freshVar .i64).1
    let tCl := (st4.freshVar .objPtr).1
    let venv2 := venvZ.bind tFun (.u64 funId.toUInt64)
    let venv3 := venv2.bind tAr (.u64 arity.toUInt64)
    let venv4 := venv3.bind tNF (.u64 args.toList.length.toUInt64)
    let venv5 := venv4.bind tCl cl
    have hinv2 : BridgeStateInv st2 lenv venv2 := bridgeInv_freshVar st1 lenv venvZ .i64 _ hinvZ
    have hinv3 : BridgeStateInv st3 lenv venv3 := bridgeInv_freshVar st2 lenv venv2 .i64 _ hinv2
    have hinv4 : BridgeStateInv st4 lenv venv4 := bridgeInv_freshVar st3 lenv venv3 .i64 _ hinv3
    have hinv5 : BridgeStateInv st5 lenv venv5 := bridgeInv_freshVar st4 lenv venv4 .objPtr _ hinv4
    rcases freshVar_spec st1 .i64 with ⟨h1v, h1n, -⟩
    rcases freshVar_spec st2 .i64 with ⟨h2v, h2n, -⟩
    rcases freshVar_spec st3 .i64 with ⟨h3v, h3n, -⟩
    rcases freshVar_spec st4 .objPtr with ⟨h4v, h4n, -⟩
    have hn2 : st2.nextVarId = st1.nextVarId + 1 := h1n
    have hn3 : st3.nextVarId = st1.nextVarId + 2 := by show (st2.freshVar .i64).2.nextVarId = _; rw [h2n, hn2]
    have hn4 : st4.nextVarId = st1.nextVarId + 3 := by show (st3.freshVar .i64).2.nextVarId = _; rw [h3n, hn3]
    have hn5 : st5.nextVarId = st1.nextVarId + 4 := by show (st4.freshVar .objPtr).2.nextVarId = _; rw [h4n, hn4]
    have hvA : evalVarList venv4 [tFun, tAr, tNF] =
        .ok [.u64 funId.toUInt64, .u64 arity.toUInt64, .u64 args.toList.length.toUInt64] := by
      have e1 : tFun = st1.nextVarId := h1v
      have e2 : tAr = st1.nextVarId + 1 := by show (st2.freshVar .i64).1 = _; rw [h2v, hn2]
      have e3 : tNF = st1.nextVarId + 2 := by show (st3.freshVar .i64).1 = _; rw [h3v, hn3]
      dsimp only [evalVarList, venv4, venv3, venv2]
      rw [e1, e2, e3]
      simp [VarEnv.bind]
    have hcA' := hfgA _ hst (cl, hst1) hc
    have htClLt : tCl < st5.nextVarId := by
      show (st4.freshVar .objPtr).1 < _; rw [h4v, hn5, hn4]; exact Nat.lt_succ_self _
    have hlt5 : ∀ u ∈ argVars, u < st5.nextVarId := fun u hu => by
      rw [hn5]; exact Nat.lt_of_lt_of_le (hlt u hu) (Nat.le_add_right _ _)
    have hag5 : ∀ u, u < st1.nextVarId → venv5 u = venvZ u := fun u hu => by
      have e1 : tFun = st1.nextVarId := h1v
      have e2 : tAr = st1.nextVarId + 1 := by show (st2.freshVar .i64).1 = _; rw [h2v, hn2]
      have e3 : tNF = st1.nextVarId + 2 := by show (st3.freshVar .i64).1 = _; rw [h3v, hn3]
      have e4 : tCl = st1.nextVarId + 3 := by show (st4.freshVar .objPtr).1 = _; rw [h4v, hn4]
      dsimp only [venv5, venv4, venv3, venv2]
      rw [e1, e2, e3, e4]
      have n0 : u ≠ st1.nextVarId := Nat.ne_of_lt hu
      have n1 : u ≠ st1.nextVarId + 1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _))
      have n2 : u ≠ st1.nextVarId + 2 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _))
      have n3 : u ≠ st1.nextVarId + 3 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _))
      rw [VarEnv.bind_ne _ _ _ _ (nat_beq_false n3), VarEnv.bind_ne _ _ _ _ (nat_beq_false n2),
        VarEnv.bind_ne _ _ _ _ (nat_beq_false n1), VarEnv.bind_ne _ _ _ _ (nat_beq_false n0)]
    have hvl5 : evalVarList venv5 argVars = .ok vs := by
      have : ∀ l : List VarId, (∀ u ∈ l, u < st1.nextVarId) → evalVarList venv5 l = evalVarList venvZ l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons b bs ihb =>
          dsimp only [evalVarList]
          rw [hag5 b (hl b (List.mem_cons_self ..)), ihb (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
      rw [this argVars hlt, hvl]
    cases hkl : lowerImpureStepPure fuel ctx pw.2 (.inl k) with
    | error _ => rw [hkl] at h_lower; exact nomatch h_lower
    | ok pk =>
    rw [hkl] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
    let st6 := (papSetSlotsPure st5 0 argVars).2
    rcases wrapPapSetsPure_eval (fuel + 1) tf setSym fs gs hbnS hgsT hfgS tCl cl
        (.letBind (st6.allocFreshFVar fvarId ty).1 ty (.scalar (.var tCl)) pk.1)
        st5 0 argVars vs venv5 hst1 hst2 htClLt hlt5 (VarEnv.bind_self _ _ _) hvl5 hset
      with ⟨venv6, hag6, hsets⟩
    have hinv6 : BridgeStateInv st6 lenv venv6 :=
      bridgeInv_papSetSlots st5 0 argVars lenv venv6
        (bridgeInv_venv_agree st5 lenv venv5 venv6 hinv5 hag6)
    have hcl6 : venv6 tCl = some cl := by rw [hag6 tCl htClLt]; exact VarEnv.bind_self _ _ _
    have hinv7 := bridgeInv_bind_fresh st6 lenv venv6 fvarId ty cl hinv6
    rw [← hst7] at hinv7
    have hkEval := evalCode_fuel_mono_step fuel pk.1 _ hst2 v hst'
      (ih _ pk.2 _ _ hst2 hst' v (.inl k) pk.1 hinv7 hkl hk hrel)
    rw [hwrap]; dsimp only
    rw [hwrapE]
    have hc0 : ∀ (e : VarEnv) (n : UInt64), evalExpr e hst1 (.scalar (.constU64 n)) tf = .ok (.u64 n, hst1) :=
      fun _ _ => rfl
    have hc0' : ∀ (e : VarEnv) (n : UInt64), evalExpr e hst (.scalar (.constU64 n)) tf = .ok (.u64 n, hst) :=
      fun _ _ => rfl
    rw [evalCode.eq_def]
    dsimp only
    rw [hc0']
    dsimp only
    rw [evalCode.eq_def]
    dsimp only
    rw [hc0']
    dsimp only
    rw [evalCode.eq_def]
    dsimp only
    rw [hc0']
    dsimp only
    rw [evalCode.eq_def]; dsimp only
    rw [evalExpr_call_table hbnA hgaT hvA, hcA']; dsimp only
    rw [hsets]
    rw [evalCode.eq_def]; dsimp only
    have hv6 : evalExpr venv6 hst2 (.scalar (.var tCl)) tf = .ok (cl, hst2) := by
      show (match evalScalarExpr venv6 (.var tCl) with | .ok v => Except.ok (v, hst2) | .error e => .error e) = _
      simp only [evalScalarExpr, hcl6]
    rw [hv6]
    exact hkEval

end LeanNative.Proofs
