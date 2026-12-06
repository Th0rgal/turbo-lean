import LeanNative.Proofs.RealLCNFBridge.CallTable

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

private theorem getActiveCtor_clear (st : RealBridgeState) (vid w : VarId) :
    RealBridgeState.getActiveCtor? { activeCtor := st.activeCtor.filter (fun (v, _) => v != vid) } w =
      if w == vid then none else st.getActiveCtor? w := by
  by_cases h : w = vid
  · subst h
    unfold RealBridgeState.getActiveCtor?
    have hnone : ∀ (l : List (VarId × Lean.Name)) (q : VarId),
        (l.filter (fun (v, _) => v != q)).find? (fun (v, _) => v == q) = none := by
      intro l q; induction l with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨v, c⟩; dsimp only [List.filter]
        cases hvu : (v != q)
        · exact ih
        · dsimp only [List.find?]
          have hvu' : (v == q) = false := by revert hvu; simp [bne]
          rw [hvu']; exact ih
    simp only [beq_self_eq_true, ↓reduceIte]; rw [hnone]; rfl
  · simp only [nat_beq_false h, Bool.false_eq_true, ↓reduceIte]
    exact getActiveCtor_filter_ne st.activeCtor vid w h

private theorem bridgeInv_applyJpOne (st_m : RealBridgeState) (lenv_m : LEnv) (venv_m : VarEnv)
    (fvarId : Lean.FVarId) (freshVid : VarId) (pTy : LNIRType) (v : Val)
    (rawImm' : List (VarId × LNIRType))
    (hinv_m : BridgeStateInv st_m lenv_m venv_m)
    (hfreshLt : freshVid < st_m.nextVarId)
    (hfreshGt : ∀ y vid, st_m.lookupFVar? y = some vid → vid < freshVid) :
    BridgeStateInv
      { (st_m.setVarType freshVid pTy) with
        fvarMap := (fvarId, freshVid) :: st_m.fvarMap.filter (fun (f, _) => f != fvarId)
        activeCtor := st_m.activeCtor.filter (fun (w, _) => w != freshVid)
        excluded := st_m.excluded.filter (fun (w, _) => w != freshVid)
        rawImm := rawImm' }
      (lenv_m.bind fvarId v none (some pTy))
      (venv_m.bind freshVid v) := by
  let st_next : RealBridgeState :=
    { (st_m.setVarType freshVid pTy) with
      fvarMap := (fvarId, freshVid) :: st_m.fvarMap.filter (fun (f, _) => f != fvarId)
      activeCtor := st_m.activeCtor.filter (fun (w, _) => w != freshVid)
      excluded := st_m.excluded.filter (fun (w, _) => w != freshVid)
      rawImm := rawImm' }
  have hluEq : ∀ y, st_next.lookupFVar? y = if y == fvarId then some freshVid else st_m.lookupFVar? y :=
    fun y => lookupFVar_cons st_m.fvarMap fvarId y freshVid
  have htyEq : ∀ w, st_next.getVarType w = if w == freshVid then pTy else st_m.getVarType w :=
    fun w => getVarType_setVarType st_m freshVid w pTy
  have hctorEq : ∀ w, st_next.getActiveCtor? w = if w == freshVid then none else st_m.getActiveCtor? w :=
    fun w => getActiveCtor_clear st_m freshVid w
  have hexclEq : ∀ w, st_next.getExcluded w = if w == freshVid then [] else st_m.getExcluded w := by
    intro w
    by_cases h : w = freshVid
    · subst h; simp only [beq_self_eq_true, ↓reduceIte]
      exact getExcluded_filter_self st_m.excluded w
    · simp only [nat_beq_false h, Bool.false_eq_true, ↓reduceIte]
      exact getExcluded_filter_ne st_m.excluded freshVid w h
  refine ⟨fun y vid hy => ?_, fun y vid hy => ?_, fun y vid hy => ?_, fun y vid hy => ?_,
    fun y1 y2 vid hy1 hy2 => ?_, fun j ps body hj => hinv_m.jp_sync j ps body hj, fun y vid hy => ?_⟩
  · rw [hluEq] at hy
    cases hyx : (y == fvarId) <;> rw [hyx] at hy
    · simp only [Bool.false_eq_true, ↓reduceIte] at hy; exact hinv_m.fvar_lt y vid hy
    · simp only [↓reduceIte] at hy; injection hy with hvid
      rw [← hvid]; exact hfreshLt
  · rw [hluEq] at hy
    cases hyx : (y == fvarId) <;> rw [hyx] at hy
    · simp only [Bool.false_eq_true, ↓reduceIte] at hy
      have hlt : vid < freshVid := hfreshGt y vid hy
      rcases hinv_m.fvar_val y vid hy with ⟨hL, hV⟩
      dsimp only [LEnv.bind]; rw [hyx, venv_bind_fresh venv_m freshVid vid hlt v]
      exact ⟨hL, hV⟩
    · simp only [↓reduceIte] at hy; injection hy with hvid; rw [← hvid]
      dsimp only [LEnv.bind]; rw [hyx, VarEnv.bind_self]
      exact ⟨rfl, rfl⟩
  · rw [hluEq] at hy
    cases hyx : (y == fvarId) <;> rw [hyx] at hy
    · simp only [Bool.false_eq_true, ↓reduceIte] at hy
      have hlt : vid < freshVid := hfreshGt y vid hy
      dsimp only [LEnv.bind]; rw [hyx, htyEq, nat_beq_false (Nat.ne_of_lt hlt)]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hinv_m.fvar_ty y vid hy
    · simp only [↓reduceIte] at hy; injection hy with hvid; rw [← hvid]
      dsimp only [LEnv.bind]; rw [hyx, htyEq, beq_self_eq_true]; rfl
  · rw [hluEq] at hy
    cases hyx : (y == fvarId) <;> rw [hyx] at hy
    · simp only [Bool.false_eq_true, ↓reduceIte] at hy
      have hlt : vid < freshVid := hfreshGt y vid hy
      dsimp only [LEnv.bind]; rw [hyx, hctorEq, nat_beq_false (Nat.ne_of_lt hlt)]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hinv_m.fvar_ctor y vid hy
    · simp only [↓reduceIte] at hy; injection hy with hvid; rw [← hvid]
      dsimp only [LEnv.bind]; rw [hyx, hctorEq, beq_self_eq_true]; rfl
  · rw [hluEq] at hy1 hy2
    cases hy1x : (y1 == fvarId) <;> rw [hy1x] at hy1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hy1
      cases hy2x : (y2 == fvarId) <;> rw [hy2x] at hy2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hy2
        exact hinv_m.fvar_inj y1 y2 vid hy1 hy2
      · simp only [↓reduceIte] at hy2; injection hy2 with hvid; rw [← hvid] at hy1
        exact False.elim (Nat.lt_irrefl _ (hfreshGt y1 freshVid hy1))
    · simp only [↓reduceIte] at hy1; injection hy1 with hvid; rw [← hvid] at hy2
      cases hy2x : (y2 == fvarId) <;> rw [hy2x] at hy2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hy2
        exact False.elim (Nat.lt_irrefl _ (hfreshGt y2 freshVid hy2))
      · exact (beq_iff_eq.mp hy1x).trans (beq_iff_eq.mp hy2x).symm
  · rw [hluEq] at hy
    cases hyx : (y == fvarId) <;> rw [hyx] at hy
    · simp only [Bool.false_eq_true, ↓reduceIte] at hy
      have hlt : vid < freshVid := hfreshGt y vid hy
      dsimp only [LEnv.bind]; rw [hyx, hexclEq, nat_beq_false (Nat.ne_of_lt hlt)]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hinv_m.fvar_excl y vid hy
    · simp only [↓reduceIte] at hy; injection hy with hvid; rw [← hvid]
      dsimp only [LEnv.bind]; rw [hyx, hexclEq, beq_self_eq_true]; rfl

theorem bindJpCallArgsPure_rel (ctx : RealBridgeCtx) (tf : FuncTable) (venv0 : VarEnv) (base : VarId)
    (ps : List (Lean.Compiler.LCNF.Param .impure)) (as_ : List (Lean.Compiler.LCNF.Arg .impure))
    (st0 st1 : RealBridgeState) (lenv : LEnv)
    (binds : List (Lean.FVarId × VarId × LNIRType × Option VarId))
    (hbase : base ≤ st0.nextVarId)
    (hfvarBase : ∀ y vid, st0.lookupFVar? y = some vid → vid < base)
    (hinv : BridgeStateInv st0 lenv venv0)
    (h : bindJpCallArgsPure ctx st0 ps as_ = .ok (binds, st1)) :
    ∃ vs, evalJpArgs lenv.vals as_ = .ok vs ∧
      st1.fvarMap = st0.fvarMap ∧ st1.activeCtor = st0.activeCtor ∧ st1.jpDecls = st0.jpDecls ∧
      st1.excluded = st0.excluded ∧
      st0.nextVarId ≤ st1.nextVarId ∧
      (∀ u, u < st0.nextVarId → st1.getVarType u = st0.getVarType u) ∧
      (∀ (st_m : RealBridgeState) (lenv_m : LEnv) (venv_m : VarEnv) (cur : VarId)
         (fuel : Nat) (hst : HeapState) (body : LNIRCode),
        BridgeStateInv st_m lenv_m venv_m →
        base ≤ cur → cur ≤ st0.nextVarId → st_m.nextVarId = st1.nextVarId →
        (∀ x vid, st_m.lookupFVar? x = some vid → vid < cur) →
        (∀ u, u < base → venv_m u = venv0 u) →
        ∃ lenv' venv',
          bindJpParams ctx lenv.tys lenv_m ps as_ vs = .ok lenv' ∧
          BridgeStateInv (applyJpParamMapPure st_m binds) lenv' venv' ∧
          evalCode fuel venv_m hst (wrapJpCallBindsPure binds body) tf = evalCode fuel venv' hst body tf) := by
  induction ps generalizing as_ st0 st1 binds with
  | nil =>
    cases as_ with
    | cons _ _ => exact nomatch h
    | nil =>
      injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      refine ⟨[], rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, ?_⟩
      intro st_m lenv_m venv_m _ _ _ _ hinv_m _ _ _ _ _
      exact ⟨lenv_m, venv_m, rfl, hinv_m, rfl⟩
  | cons p ps ih =>
    cases as_ with
    | nil => exact nomatch h
    | cons a as_ =>
      let rawPTy := lowerGroundImpureTypeWith ctx p.type
      have hArgOpt : ∃ (pTy : LNIRType) (argVid? : Option VarId) (v : Val)
          (rest : List (Lean.FVarId × VarId × LNIRType × Option VarId)),
          bindJpCallArgsPure ctx (st0.freshVar pTy).2 ps as_ = .ok (rest, st1) ∧
          binds = (p.fvarId, (st0.freshVar pTy).1, pTy, argVid?) :: rest ∧
          evalJpArg lenv.vals a = .ok v ∧
          pTy = jpParamType ctx lenv.tys p a ∧
          (∀ venv_m : VarEnv, (∀ u, u < base → venv_m u = venv0 u) →
            match argVid? with
            | some argVid => venv_m argVid = some v
            | none => v = .u64 0) := by
        cases a with
        | erased =>
          dsimp only [bindJpCallArgsPure, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          let pTy := if !ctx.allowStage1DHeap && isHeapPtrType rawPTy then .i64 else rawPTy
          cases hr : bindJpCallArgsPure ctx (st0.freshVar pTy).2 ps as_ with
          | error _ => rw [hr] at h; exact nomatch h
          | ok pr =>
            rw [hr] at h; injection h with hp
            rcases Prod.mk.inj hp with ⟨hb, hs⟩; subst hs
            exact ⟨pTy, none, .u64 0, pr.1, hr, hb.symm, rfl, rfl, fun _ _ => rfl⟩
        | type _ _ =>
          dsimp only [bindJpCallArgsPure, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          let pTy := if !ctx.allowStage1DHeap && isHeapPtrType rawPTy then .i64 else rawPTy
          cases hr : bindJpCallArgsPure ctx (st0.freshVar pTy).2 ps as_ with
          | error _ => rw [hr] at h; exact nomatch h
          | ok pr =>
            rw [hr] at h; injection h with hp
            rcases Prod.mk.inj hp with ⟨hb, hs⟩; subst hs
            exact ⟨pTy, none, .u64 0, pr.1, hr, hb.symm, rfl, rfl, fun _ _ => rfl⟩
        | fvar x =>
          dsimp only [bindJpCallArgsPure, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map] at h
          cases ha : lowerRealArg ctx st0 (.fvar x) true with
          | error _ => rw [ha] at h; exact nomatch h
          | ok pa =>
            rw [ha] at h; rcases pa with ⟨argVid, stA⟩
            rcases lowerRealArg_sound ctx st0 lenv venv0 (.fvar x) true argVid stA hinv ha with
              ⟨x', v, hxEq, hluX, hevalA, hvArg, htyX, hstA⟩
            injection hxEq with hx'; subst hx'
            subst stA; dsimp only at h
            let pTy :=
              if isUnboxedScalarOrTuple (st0.getVarType argVid) && isHeapPtrType rawPTy then
                st0.getVarType argVid
              else rawPTy
            cases hr : bindJpCallArgsPure ctx (st0.freshVar pTy).2 ps as_ with
            | error _ => rw [hr] at h; exact nomatch h
            | ok pr =>
              rw [hr] at h; injection h with hp
              rcases Prod.mk.inj hp with ⟨hb, hs⟩; subst hs
              refine ⟨pTy, some argVid, v, pr.1, hr, hb.symm, ?_, ?_, fun venv_m hvenvBase => ?_⟩
              · dsimp only [evalArg] at hevalA; dsimp only [evalJpArg]; exact hevalA
              · dsimp only [jpParamType, pTy, rawPTy]; rw [htyX]
              · exact (hvenvBase argVid (hfvarBase x argVid hluX)).trans hvArg
      rcases hArgOpt with ⟨pTy, argVid?, v, rest, hr, rfl, hevalA, hpTyEq, hvOpt⟩
      rcases freshVar_spec st0 pTy with ⟨hfv1, hfvNext, hfvTy, hfvLu, hfvCtor, _⟩
      let st2 := (st0.freshVar pTy).2
      have hbase2 : base ≤ st2.nextVarId := Nat.le_trans hbase (by rw [hfvNext]; exact Nat.le_succ _)
      have hfvarBase2 : ∀ y vid, st2.lookupFVar? y = some vid → vid < base := by
        intro y vid hy; rw [hfvLu] at hy; exact hfvarBase y vid hy
      have hinv2 : BridgeStateInv st2 lenv venv0 :=
        bridgeInv_ext st0 st2 lenv venv0 hinv (by rw [hfvNext]; exact Nat.le_succ _)
          (fun u hu => by rw [hfvTy u, nat_beq_false (Nat.ne_of_lt hu)]; rfl) rfl (fun u _ => hfvCtor u) rfl
      rcases ih as_ st2 st1 rest hbase2 hfvarBase2 hinv2 hr with
        ⟨vs, hevalRest, hfm, hac, hjp, hex, hnextR, htyR, hstepRest⟩
      refine ⟨v :: vs, by simp [evalJpArgs, hevalA, hevalRest], hfm, hac, hjp, hex,
        Nat.le_trans (by rw [hfvNext]; exact Nat.le_succ _) hnextR,
        fun u hu => by
          rw [htyR u (by rw [hfvNext]; exact Nat.lt_succ_of_lt hu), hfvTy u, nat_beq_false (Nat.ne_of_lt hu)]
          rfl,
        ?_⟩
      intro st_m lenv_m venv_m cur fuel hst body hinv_m hcurGe hcurLe hstmNext hstmLt hvenvBase
      let freshVid := (st0.freshVar pTy).1
      have hfreshEq : freshVid = st0.nextVarId := hfv1
      have hfreshLtStm : freshVid < st_m.nextVarId := by
        rw [hfreshEq, hstmNext]
        exact Nat.lt_of_lt_of_le (by rw [hfvNext]; exact Nat.lt_succ_self _) hnextR
      have hfreshGtStm : ∀ y vid, st_m.lookupFVar? y = some vid → vid < freshVid := by
        intro y vid hy; rw [hfreshEq]; exact Nat.lt_of_lt_of_le (hstmLt y vid hy) hcurLe
      let rawImm' := match argVid?.bind st_m.getRawImm? with
        | some bty => (freshVid, bty) :: st_m.rawImm.filter (fun (w, _) => w != freshVid)
        | none => st_m.rawImm.filter (fun (w, _) => w != freshVid)
      let st_m1 : RealBridgeState :=
        { (st_m.setVarType freshVid pTy) with
          fvarMap := (p.fvarId, freshVid) :: st_m.fvarMap.filter (fun (f, _) => f != p.fvarId)
          activeCtor := st_m.activeCtor.filter (fun (w, _) => w != freshVid)
          excluded := st_m.excluded.filter (fun (w, _) => w != freshVid)
          rawImm := rawImm' }
      let lenv_m1 := lenv_m.bind p.fvarId v none (some pTy)
      let venv_m1 := venv_m.bind freshVid v
      have hinv_m1 : BridgeStateInv st_m1 lenv_m1 venv_m1 :=
        bridgeInv_applyJpOne st_m lenv_m venv_m p.fvarId freshVid pTy v rawImm' hinv_m hfreshLtStm hfreshGtStm
      have hstm1Lt : ∀ y vid, st_m1.lookupFVar? y = some vid → vid < st2.nextVarId := by
        intro y vid hy
        have hlu1 := lookupFVar_cons st_m.fvarMap p.fvarId y freshVid
        change st_m1.lookupFVar? y = _ at hlu1; rw [hlu1] at hy
        cases hyp : (y == p.fvarId) <;> rw [hyp] at hy
        · simp only [Bool.false_eq_true, ↓reduceIte] at hy
          rw [hfvNext]; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (hstmLt y vid hy) hcurLe)
        · simp only [↓reduceIte] at hy; injection hy with hvEq; rw [← hvEq, hfreshEq, hfvNext]
          exact Nat.lt_succ_self _
      have hvenv1Base : ∀ u, u < base → venv_m1 u = venv0 u := by
        intro u hu
        have huLtFresh : u < freshVid := by rw [hfreshEq]; exact Nat.lt_of_lt_of_le hu hbase
        exact (venv_bind_fresh venv_m freshVid u huLtFresh v).trans (hvenvBase u hu)
      rcases hstepRest st_m1 lenv_m1 venv_m1 st2.nextVarId fuel hst body
          hinv_m1 hbase2 (Nat.le_refl _) hstmNext hstm1Lt hvenv1Base with
        ⟨lenv', venv', hbindRest, hinvFinal, hevalWrap⟩
      have hbindHead : bindJpParams ctx lenv.tys lenv_m (p :: ps) (a :: as_) (v :: vs) = .ok lenv' := by
        dsimp only [bindJpParams]
        rw [← hpTyEq]
        exact hbindRest
      refine ⟨lenv', venv', hbindHead, hinvFinal, ?_⟩
      have hvM := hvOpt venv_m hvenvBase
      cases argVid? with
      | none =>
        subst hvM
        dsimp only [wrapJpCallBindsPure, evalCode, evalExpr, evalScalarExpr]
        exact hevalWrap
      | some argVid =>
        dsimp only [wrapJpCallBindsPure, evalCode, evalExpr, evalScalarExpr]
        rw [hvM]; exact hevalWrap

theorem bridgeInv_venv_agree (st : RealBridgeState) (lenv : LEnv) (venv venv' : VarEnv)
    (hinv : BridgeStateInv st lenv venv) (hagree : ∀ u, u < st.nextVarId → venv' u = venv u) :
    BridgeStateInv st lenv venv' := by
  refine ⟨hinv.fvar_lt, fun x vid hx => ?_, hinv.fvar_ty, hinv.fvar_ctor, hinv.fvar_inj, hinv.jp_sync, hinv.fvar_excl⟩
  rw [hagree vid (hinv.fvar_lt x vid hx)]; exact hinv.fvar_val x vid hx

theorem bridgeInv_freshVar (st : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
    (ty : LNIRType) (val : Val) (hinv : BridgeStateInv st lenv venv) :
    BridgeStateInv (st.freshVar ty).2 lenv (venv.bind (st.freshVar ty).1 val) := by
  rcases freshVar_spec st ty with ⟨hfv1, hfvNext, hfvTy, _, hfvCtor, _⟩
  rw [hfv1]
  exact bridgeInv_ext st (st.freshVar ty).2 lenv (venv.bind st.nextVarId val)
    (bridgeInv_venv_agree st lenv venv (venv.bind st.nextVarId val) hinv
      (fun u hu => venv_bind_fresh venv st.nextVarId u hu val))
    (by rw [hfvNext]; exact Nat.le_succ _)
    (fun u hu => by rw [hfvTy u, nat_beq_false (Nat.ne_of_lt hu)]; rfl) rfl (fun u _ => hfvCtor u) rfl

/-- H3.2 Batch 2B (Slice 38, C9): bind the fresh `.unit` result variables of
    `wrapBorrowedBoxDecsPure` in `VarEnv`. -/
def bindDecTmps (venv : VarEnv) : List (VarId × VarId) → VarEnv
  | [] => venv
  | (tmp, _) :: rest => bindDecTmps (venv.bind tmp .unit) rest

theorem bindDecTmps_other (venv : VarEnv) :
    ∀ (decs : List (VarId × VarId)) (u : VarId),
      (∀ d ∈ decs, d.1 ≠ u) → bindDecTmps venv decs u = venv u
  | [], _, _ => rfl
  | (tmp, b) :: rest, u, hall => by
    dsimp only [bindDecTmps]
    rw [bindDecTmps_other (venv.bind tmp .unit) rest u (fun d hd => hall d (.tail _ hd))]
    have hne : u ≠ tmp := (hall (tmp, b) (.head _)).symm
    simp only [VarEnv.bind, beq_iff_eq, hne, ↓reduceIte]

/-- H3.2 Batch 2B (Slice 38, C9): `wrapBorrowedBoxDecsPure` evaluates every `lean_native_dec_box`
    without modifying `HeapState`, binding only the fresh `.unit` temporaries. -/
theorem wrapBorrowedBoxDecs_sound {tf : FuncTable} (fuel : Nat) (hst : HeapState) :
    ∀ (decs : List (VarId × VarId)) (venv : VarEnv) (body : LNIRCode),
      (∀ d ∈ decs, (venv d.2).isSome = true) →
      (∀ d ∈ decs, ∀ d' ∈ decs, d.1 ≠ d'.2) →
      evalCode (fuel + 1) venv hst (wrapBorrowedBoxDecsPure decs body) tf =
        evalCode (fuel + 1) (bindDecTmps venv decs) hst body tf
  | [], _, _, _, _ => rfl
  | (tmp, b) :: rest, venv, body, hbound, hdisj => by
    have hbSome := hbound (tmp, b) (.head _)
    cases hbv : venv b with
    | none => rw [hbv] at hbSome; exact nomatch hbSome
    | some val =>
      dsimp only [wrapBorrowedBoxDecsPure, bindDecTmps, evalCode]
      have hev : evalExpr venv hst (.call "lean_native_dec_box" [b] .unit false) tf = .ok (.unit, hst) := by
        simp [evalExpr, evalVarList, hbv]
      rw [hev]
      exact wrapBorrowedBoxDecs_sound fuel hst rest (venv.bind tmp .unit) body
        (fun d hd => by
          have hne : d.2 ≠ tmp := (hdisj (tmp, b) (.head _) d (.tail _ hd)).symm
          simp only [VarEnv.bind, beq_iff_eq, hne, ↓reduceIte]
          exact hbound d (.tail _ hd))
        (fun d hd d' hd' => hdisj d (.tail _ hd) d' (.tail _ hd'))

/-- H3.2 Batch 2B (Slice 38, C9): single-variable escape-boxing preserves `BridgeStateInv`,
    existing bindings `< st.nextVarId`, and evaluates `v'` to the exact value of `v` after
    `wrapEscapeBoxPure` runs. -/
theorem escapeBoxOnePure_rel (ctx : RealBridgeCtx) (st st1 : RealBridgeState) (lenv : LEnv)
    (venv : VarEnv) (fuel : Nat) (hst : HeapState) (tf : FuncTable)
    (v v' : VarId) (b? : Option (VarId × VarId × LNIRType)) (val : Val)
    (hinv : BridgeStateInv st lenv venv) (hvLt : v < st.nextVarId) (hvVal : venv v = some val)
    (h : escapeBoxOnePure ctx st v = .ok (v', b?, st1)) :
    ∃ venv1,
      BridgeStateInv st1 lenv venv1 ∧
      (∀ u, u < st.nextVarId → venv1 u = venv u) ∧
      v' < st1.nextVarId ∧
      venv1 v' = some val ∧
      (∀ b src bty, b? = some (b, src, bty) → b = v' ∧ src = v ∧ st.getRawImm? v = some bty) ∧
      ∀ body,
        evalCode (fuel + 1) venv hst
          (wrapEscapeBoxPure (match b? with | some b => [b] | none => []) body) tf =
        evalCode (fuel + 1) venv1 hst body tf := by
  unfold escapeBoxOnePure at h
  cases hri : st.getRawImm? v with
  | none =>
    rw [hri] at h; injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    exact ⟨venv, hinv, fun _ _ => rfl, hvLt, hvVal, (fun _ _ _ hc => nomatch hc), fun _ => rfl⟩
  | some bty =>
    rw [hri] at h; dsimp only at h
    cases hcls : boxScalarClassOk ctx.arch bty <;> simp only [hcls, ↓reduceIte, Bool.false_eq_true] at h
    · exact nomatch h
    · injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      rcases freshVar_spec st .objPtr with ⟨hb1, hbNext, -⟩
      refine ⟨venv.bind (st.freshVar .objPtr).1 val,
        bridgeInv_freshVar st lenv venv .objPtr val hinv,
        fun u hu => by rw [hb1]; exact venv_bind_fresh venv _ u hu val,
        by rw [hb1, hbNext]; exact Nat.lt_succ_self _,
        VarEnv.bind_self _ _ _,
        fun b src bty' hc => by
          injection hc with h1; rcases Prod.mk.inj h1 with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩,
        fun body => ?_⟩
      dsimp only [wrapEscapeBoxPure, evalCode, evalExpr]
      rw [hvVal]

/-- H3.2 Batch 2B (Slice 38, C9): `wrapEscapeBox_sound` for `escapeBoxListPure` — escape-boxing
    a list of pointer-ABI variables preserves `BridgeStateInv`, agrees on all variables `< st.nextVarId`,
    evaluates `vs'` to the exact same `Val` list as `vs`, and `wrapEscapeBoxPure` evaluates cleanly. -/
theorem wrapEscapeBox_sound (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable) :
    ∀ (vs : List VarId) (st st1 : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
      (vs' : List VarId) (bs : List (VarId × VarId × LNIRType)) (vals : List Val),
      BridgeStateInv st lenv venv →
      (∀ u ∈ vs, u < st.nextVarId) →
      evalVarList venv vs = .ok vals →
      escapeBoxListPure ctx st vs = .ok (vs', bs, st1) →
      ∃ venv1,
        BridgeStateInv st1 lenv venv1 ∧
        (∀ u, u < st.nextVarId → venv1 u = venv u) ∧
        (∀ u ∈ vs', u < st1.nextVarId) ∧
        evalVarList venv1 vs' = .ok vals ∧
        ∀ body, evalCode (fuel + 1) venv hst (wrapEscapeBoxPure bs body) tf = evalCode (fuel + 1) venv1 hst body tf
  | [], st, st1, _, venv, _, _, vals, hinv, _, hvl, h => by
    injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
    injection hvl with hveq; subst hveq
    exact ⟨venv, hinv, fun _ _ => rfl, (fun _ hm => nomatch hm), rfl, fun _ => rfl⟩
  | v :: rest, st, st1, lenv, venv, _, _, vals, hinv, hlt, hvl, h => by
    unfold escapeBoxListPure at h; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    dsimp only [evalVarList] at hvl
    cases hv : venv v with
    | none => rw [hv] at hvl; exact nomatch hvl
    | some val0 =>
      rw [hv] at hvl
      cases hvr : evalVarList venv rest with
      | error _ => rw [hvr] at hvl; exact nomatch hvl
      | ok valRest =>
        rw [hvr] at hvl; injection hvl with hveq; subst hveq
        cases h1 : escapeBoxOnePure ctx st v with
        | error _ => rw [h1] at h; exact nomatch h
        | ok p1 =>
          rw [h1] at h; rcases p1 with ⟨v', b?, stM⟩; dsimp only at h
          cases h2 : escapeBoxListPure ctx stM rest with
          | error _ => rw [h2] at h; exact nomatch h
          | ok p2 =>
            rw [h2] at h; rcases p2 with ⟨vsR, bsR, st2⟩; dsimp only at h
            injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
            have hm1 := escapeBoxOnePure_mono ctx st stM v v' b? h1
            have hm2 := escapeBoxListPure_mono ctx rest stM st2 vsR bsR h2
            rcases escapeBoxOnePure_rel ctx st stM lenv venv fuel hst tf v v' b? val0 hinv
              (hlt v (.head _)) hv h1 with ⟨venvM, hinvM, hagreeM, hv'Lt, hv'Val, _, hwrap1⟩
            have hltRestM : ∀ u ∈ rest, u < stM.nextVarId :=
              fun u hu => Nat.lt_of_lt_of_le (hlt u (.tail _ hu)) hm1.1
            have hvrM : evalVarList venvM rest = .ok valRest := by
              have hagreeEq : ∀ (ls : List VarId), (∀ u ∈ ls, u < st.nextVarId) →
                  evalVarList venvM ls = evalVarList venv ls := by
                intro ls; induction ls with
                | nil => intro _; rfl
                | cons a l ih =>
                  intro hl; dsimp only [evalVarList]
                  rw [hagreeM a (hl a (.head _))]
                  cases venv a with
                  | none => rfl
                  | some _ => rw [ih (fun u hu => hl u (.tail _ hu))]
              rw [hagreeEq rest (fun u hu => hlt u (.tail _ hu))]; exact hvr
            rcases wrapEscapeBox_sound ctx fuel hst tf rest stM st2 lenv venvM vsR bsR valRest
                hinvM hltRestM hvrM h2 with ⟨venv2, hinv2, hagree2, hlt2, hvl2, hwrap2⟩
            refine ⟨venv2, hinv2,
              fun u hu => (hagree2 u (Nat.lt_of_lt_of_le hu hm1.1)).trans (hagreeM u hu),
              fun u hu => ?_,
              ?_,
              fun body => ?_⟩
            · rcases List.mem_cons.mp hu with rfl | hu
              · exact Nat.lt_of_lt_of_le hv'Lt hm2.1
              · exact hlt2 u hu
            · dsimp only [evalVarList]; rw [hagree2 v' hv'Lt, hv'Val, hvl2]
            · cases b? with
              | none => exact (hwrap1 (wrapEscapeBoxPure bsR body)).trans (hwrap2 body)
              | some b => exact (hwrap1 (wrapEscapeBoxPure bsR body)).trans (hwrap2 body)

/-- H3.2 Batch 2B (Slice 38, C9): general `escapeBoxCallArgsPure` soundness — tracks every
    borrowed heap-width escape box release `(tmp, b) ∈ decs` with `st.nextVarId ≤ b < tmp < st1.nextVarId`,
    disjoint `tmp`s from all `b'`s, `venv1 b` bound, and `st1.fvarMap = st.fvarMap`. -/
theorem escapeBoxCallArgsPure_rel (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable) :
    ∀ (vs : List VarId) (abi : List (Bool × Bool)) (st st1 : RealBridgeState) (lenv : LEnv)
      (venv : VarEnv) (vs' : List VarId) (bs : List (VarId × VarId × LNIRType))
      (decs : List (VarId × VarId)) (vals : List Val),
      BridgeStateInv st lenv venv →
      (∀ u ∈ vs, u < st.nextVarId) →
      evalVarList venv vs = .ok vals →
      escapeBoxCallArgsPure ctx st vs abi = .ok (vs', bs, decs, st1) →
      ∃ venv1,
        BridgeStateInv st1 lenv venv1 ∧
        st1.fvarMap = st.fvarMap ∧
        (∀ u, u < st.nextVarId → venv1 u = venv u) ∧
        (∀ u ∈ vs', u < st1.nextVarId) ∧
        evalVarList venv1 vs' = .ok vals ∧
        (∀ d ∈ decs, st.nextVarId ≤ d.2 ∧ d.2 < d.1 ∧ d.1 < st1.nextVarId ∧ (venv1 d.2).isSome = true) ∧
        (∀ d ∈ decs, ∀ d' ∈ decs, d.1 ≠ d'.2) ∧
        ∀ body, evalCode (fuel + 1) venv hst (wrapEscapeBoxPure bs body) tf = evalCode (fuel + 1) venv1 hst body tf
  | [], [], st, st1, _, venv, _, _, _, vals, hinv, _, hvl, h => by
    injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
    rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
    injection hvl with hveq; subst hveq
    exact ⟨venv, hinv, rfl, fun _ _ => rfl, (fun _ hm => nomatch hm), rfl,
      (fun _ hm => nomatch hm), (fun _ hm => nomatch hm), fun _ => rfl⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | v :: rest, (isPtr, isBor) :: abiRest, st, st1, lenv, venv, _, _, _, vals, hinv, hlt, hvl, h => by
    unfold escapeBoxCallArgsPure at h; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    dsimp only [evalVarList] at hvl
    cases hv : venv v with
    | none => rw [hv] at hvl; exact nomatch hvl
    | some val0 =>
      rw [hv] at hvl
      cases hvr : evalVarList venv rest with
      | error _ => rw [hvr] at hvl; exact nomatch hvl
      | ok valRest =>
        rw [hvr] at hvl; injection hvl with hveq; subst hveq
        cases isPtr with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hr : escapeBoxCallArgsPure ctx st rest abiRest with
          | error _ => rw [hr] at h; exact nomatch h
          | ok pr =>
            rw [hr] at h; rcases pr with ⟨vsR, bsR, decsR, st2⟩; dsimp only at h
            injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
            rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
            have hmR := escapeBoxCallArgsPure_mono ctx rest abiRest st st2 vsR bsR decsR hr
            rcases escapeBoxCallArgsPure_rel ctx fuel hst tf rest abiRest st st2 lenv venv
                vsR bsR decsR valRest hinv (fun u hu => hlt u (.tail _ hu)) hvr hr with
              ⟨venv2, hinv2, hfm2, hagree2, hlt2, hvl2, hdecs2, hdisj2, hwrap2⟩
            refine ⟨venv2, hinv2, hfm2, hagree2, fun u hu => ?_, ?_, hdecs2, hdisj2, hwrap2⟩
            · rcases List.mem_cons.mp hu with rfl | hu
              · exact Nat.lt_of_lt_of_le (hlt u (.head _)) hmR.1
              · exact hlt2 u hu
            · dsimp only [evalVarList]; rw [hagree2 v (hlt v (.head _)), hv, hvl2]
        | true =>
          simp only [↓reduceIte] at h
          cases h1 : escapeBoxOnePure ctx st v with
          | error _ => rw [h1] at h; exact nomatch h
          | ok p1 =>
            rw [h1] at h; rcases p1 with ⟨v', b?, stM⟩; dsimp only at h
            have hfmM : stM.fvarMap = st.fvarMap := by
              unfold escapeBoxOnePure at h1
              cases hri : st.getRawImm? v with
              | none =>
                rw [hri] at h1; injection h1 with hp1; rcases Prod.mk.inj hp1 with ⟨_, hp12⟩
                rcases Prod.mk.inj hp12 with ⟨_, hstEq⟩; rw [← hstEq]
              | some bty =>
                rw [hri] at h1; dsimp only at h1
                cases hcls : boxScalarClassOk ctx.arch bty <;> simp only [hcls, ↓reduceIte, Bool.false_eq_true] at h1
                · exact nomatch h1
                · injection h1 with hp1; rcases Prod.mk.inj hp1 with ⟨_, hp12⟩
                  rcases Prod.mk.inj hp12 with ⟨_, hstEq⟩; rw [← hstEq]; rfl
            have hbGe : ∀ b0 src0 bty0, b? = some (b0, src0, bty0) → st.nextVarId ≤ b0 := by
              intro b0 src0 bty0 hbEq
              unfold escapeBoxOnePure at h1
              cases hri : st.getRawImm? v with
              | none =>
                rw [hri] at h1; injection h1 with hp1; rcases Prod.mk.inj hp1 with ⟨_, hp12⟩
                rcases Prod.mk.inj hp12 with ⟨hbN, _⟩; rw [hbEq] at hbN; exact nomatch hbN
              | some bty =>
                rw [hri] at h1; dsimp only at h1
                cases hcls : boxScalarClassOk ctx.arch bty <;> simp only [hcls, ↓reduceIte, Bool.false_eq_true] at h1
                · exact nomatch h1
                · injection h1 with hp1; rcases Prod.mk.inj hp1 with ⟨_, hp12⟩
                  rcases Prod.mk.inj hp12 with ⟨hbS, _⟩; rw [hbEq] at hbS
                  injection hbS with hbT; rcases Prod.mk.inj hbT with ⟨rfl, _⟩
                  exact Nat.le_refl _
            cases hr : escapeBoxCallArgsPure ctx (allocBorrowedBoxDec isBor stM b?).2 rest abiRest with
            | error _ => rw [hr] at h; exact nomatch h
            | ok pr =>
              rw [hr] at h; rcases pr with ⟨vsR, bsR, decsR, st2⟩; dsimp only at h
              injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩; rcases Prod.mk.inj hp2 with ⟨rfl, hp3⟩
              rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
              have hm1 := escapeBoxOnePure_mono ctx st stM v v' b? h1
              have hmd : StMono stM (allocBorrowedBoxDec isBor stM b?).2 ∧
                  (allocBorrowedBoxDec isBor stM b?).2.fvarMap = stM.fvarMap ∧
                  (∀ tmp b, (allocBorrowedBoxDec isBor stM b?).1 = some (tmp, b) →
                    st.nextVarId ≤ b ∧ b < tmp ∧ tmp = stM.nextVarId ∧
                    (allocBorrowedBoxDec isBor stM b?).2.nextVarId = stM.nextVarId + 1 ∧ b = v') := by
                unfold allocBorrowedBoxDec
                cases hb? : b? with
                | none =>
                  exact ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, rfl, fun _ _ h0 => nomatch h0⟩
                | some t =>
                  rcases t with ⟨b0, src0, bty0⟩
                  cases hcond : (isBor && isHeapBoxScalarTy bty0) with
                  | false =>
                    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, trivial, fun _ _ h0 => by cases h0⟩
                  | true =>
                    simp only [hcond, ↓reduceIte]
                    rcases freshVar_spec stM .unit with ⟨h1v, hN, hT, _, _, _⟩
                    rcases escapeBoxOnePure_rel ctx st stM lenv venv fuel hst tf v v' (some (b0, src0, bty0)) val0 hinv
                        (hlt v (.head _)) hv (hb? ▸ h1) with ⟨_, _, _, hv'Lt, _, hbSpec, _⟩
                    rcases hbSpec b0 src0 bty0 rfl with ⟨rfl, _, _⟩
                    refine ⟨⟨by rw [hN]; exact Nat.le_succ _,
                      fun u hu => by rw [hT u, nat_beq_false (Nat.ne_of_lt hu)]; rfl⟩, rfl, ?_⟩
                    intro tmp b h0; injection h0 with hp0; rcases Prod.mk.inj hp0 with ⟨rfl, rfl⟩
                    exact ⟨hbGe b0 src0 bty0 hb?, by rw [h1v]; exact hv'Lt, h1v, hN, rfl⟩
              have hm2 := escapeBoxCallArgsPure_mono ctx rest abiRest (allocBorrowedBoxDec isBor stM b?).2 st2 vsR bsR decsR hr
              rcases escapeBoxOnePure_rel ctx st stM lenv venv fuel hst tf v v' b? val0 hinv
                  (hlt v (.head _)) hv h1 with ⟨venvM, hinvM, hagreeM, hv'Lt, hv'Val, _, hwrap1⟩
              have hinvD : BridgeStateInv (allocBorrowedBoxDec isBor stM b?).2 lenv venvM := by
                unfold allocBorrowedBoxDec
                cases hb? : b? with
                | none => exact hinvM
                | some t =>
                  rcases t with ⟨b0, src0, bty0⟩
                  cases hcond : (isBor && isHeapBoxScalarTy bty0) with
                  | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hinvM
                  | true =>
                    simp only [hcond, ↓reduceIte]
                    rcases freshVar_spec stM .unit with ⟨_, hN, hT, _, hCt, _⟩
                    exact bridgeInv_ext stM (stM.freshVar .unit).2 lenv venvM hinvM
                      (by rw [hN]; exact Nat.le_succ _)
                      (fun u hu => by rw [hT u, nat_beq_false (Nat.ne_of_lt hu)]; rfl) rfl (fun u _ => hCt u) rfl
              have hltRestD : ∀ u ∈ rest, u < (allocBorrowedBoxDec isBor stM b?).2.nextVarId :=
                fun u hu => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hlt u (.tail _ hu)) hm1.1) hmd.1.1
              have hvrM : evalVarList venvM rest = .ok valRest := by
                have hagreeEq : ∀ (ls : List VarId), (∀ u ∈ ls, u < st.nextVarId) →
                    evalVarList venvM ls = evalVarList venv ls := by
                  intro ls; induction ls with
                  | nil => intro _; rfl
                  | cons a l ih =>
                    intro hl; dsimp only [evalVarList]
                    rw [hagreeM a (hl a (.head _))]
                    cases venv a with
                    | none => rfl
                    | some _ => rw [ih (fun u hu => hl u (.tail _ hu))]
                rw [hagreeEq rest (fun u hu => hlt u (.tail _ hu))]; exact hvr
              rcases escapeBoxCallArgsPure_rel ctx fuel hst tf rest abiRest (allocBorrowedBoxDec isBor stM b?).2 st2 lenv venvM
                  vsR bsR decsR valRest hinvD hltRestD hvrM hr with
                ⟨venv2, hinv2, hfm2, hagree2, hlt2, hvl2, hdecs2, hdisj2, hwrap2⟩
              have hliftRest : ∀ d, d ∈ decsR →
                  st.nextVarId ≤ d.2 ∧ d.2 < d.1 ∧ d.1 < st2.nextVarId ∧ (venv2 d.2).isSome = true := by
                intro d hd
                rcases hdecs2 d hd with ⟨hbGeD, hbLtT, htLt2, hbv⟩
                exact ⟨Nat.le_trans (Nat.le_trans hm1.1 hmd.1.1) hbGeD, hbLtT, htLt2, hbv⟩
              have hv'LtD : v' < (allocBorrowedBoxDec isBor stM b?).2.nextVarId := Nat.lt_of_lt_of_le hv'Lt hmd.1.1
              refine ⟨venv2, hinv2, (hfm2.trans hmd.2.1).trans hfmM,
                fun u hu => (hagree2 u (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hu hm1.1) hmd.1.1)).trans (hagreeM u hu),
                fun u hu => ?_, ?_, ?_, ?_, fun body => ?_⟩
              · rcases List.mem_cons.mp hu with rfl | hu
                · exact Nat.lt_of_lt_of_le hv'LtD hm2.1
                · exact hlt2 u hu
              · dsimp only [evalVarList]; rw [hagree2 v' hv'LtD, hv'Val, hvl2]
              · intro d hd
                cases hdp : (allocBorrowedBoxDec isBor stM b?).1 with
                | none =>
                  have hd' : d ∈ decsR := by simpa [hdp] using hd
                  exact hliftRest d hd'
                | some dp =>
                  rcases dp with ⟨tmp0, b0⟩
                  have hd' : d = (tmp0, b0) ∨ d ∈ decsR := by
                    simpa [hdp] using hd
                  rcases hd' with rfl | hdR
                  · rcases hmd.2.2 tmp0 b0 hdp with ⟨hbGe0, hbLtT0, htmpEq, hdNext, rfl⟩
                    refine ⟨hbGe0, hbLtT0, ?_, ?_⟩
                    · exact Nat.lt_of_lt_of_le (by rw [htmpEq, hdNext]; exact Nat.lt_succ_self _) hm2.1
                    · rw [hagree2 b0 hv'LtD, hv'Val]; rfl
                  · exact hliftRest d hdR
              · intro d hd d' hd'
                cases hdp : (allocBorrowedBoxDec isBor stM b?).1 with
                | none =>
                  exact hdisj2 d (by simpa [hdp] using hd) d' (by simpa [hdp] using hd')
                | some dp =>
                  rcases dp with ⟨tmp0, b0⟩
                  rcases hmd.2.2 tmp0 b0 hdp with ⟨_, hbLtT0, htmpEq, hdNext, _⟩
                  have hdM : d = (tmp0, b0) ∨ d ∈ decsR := by simpa [hdp] using hd
                  have hd'M : d' = (tmp0, b0) ∨ d' ∈ decsR := by simpa [hdp] using hd'
                  rcases hdM with rfl | hdR <;> rcases hd'M with rfl | hd'R
                  · exact Nat.ne_of_gt hbLtT0
                  · have hge := (hdecs2 d' hd'R).1
                    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by rw [htmpEq, hdNext]; exact Nat.lt_succ_self _) hge)
                  · have hge := (hdecs2 d hdR).1
                    have hlt := (hdecs2 d hdR).2.1
                    have hbLtD : b0 < (allocBorrowedBoxDec isBor stM b?).2.nextVarId :=
                      Nat.lt_trans hbLtT0 (by rw [htmpEq, hdNext]; exact Nat.lt_succ_self _)
                    exact Nat.ne_of_gt (Nat.lt_trans (Nat.lt_of_lt_of_le hbLtD hge) hlt)
                  · exact hdisj2 d hdR d' hd'R
              · cases b? with
                | none => exact (hwrap1 (wrapEscapeBoxPure bsR body)).trans (hwrap2 body)
                | some b => exact (hwrap1 (wrapEscapeBoxPure bsR body)).trans (hwrap2 body)

theorem varEnv_bind_comm (venv : VarEnv) (a b : VarId) (va vb : Val) (hne : a ≠ b) :
    (venv.bind a va).bind b vb = (venv.bind b vb).bind a va := by
  funext u
  dsimp only [VarEnv.bind]
  cases hub : (u == b)
  · cases hua : (u == a) <;> rfl
  · have hb : u = b := beq_iff_eq.mp hub; subst hb
    rw [nat_beq_false hne.symm]; rfl

theorem lenv_bind_withCtor (lenv : LEnv) (x : Lean.FVarId) (val : Val)
    (c : Lean.Name) (ty : LNIRType) :
    (lenv.bind x val none (some ty)).withCtor x c = lenv.bind x val (some c) (some ty) := by
  cases lenv; dsimp only [LEnv.bind, LEnv.withCtor]
  congr 1; funext y
  cases y == x <;> rfl

theorem lowerRefOpPure_sound {tf : FuncTable} (fuel : Nat) (isInc : Bool) (vid : VarId) (vt : LNIRType)
    (n : Nat) (kCode code' : LNIRCode) (lenv : LEnv) (venv : VarEnv) (hst hst1 hst' : HeapState)
    (x : Lean.FVarId) (val v : Val)
    (hty : lenv.tys x = some vt) (hvalL : lenv.vals x = some val) (hvalV : venv vid = some val)
    (hrop : lowerRefOpPure isInc vid vt n kCode = .ok code')
    (hrc : applyRc isInc lenv hst x n = .ok hst1)
    (hk : evalCode fuel venv hst1 kCode tf = .ok (v, hst')) :
    evalCode fuel venv hst code' tf = .ok (v, hst') := by
  unfold lowerRefOpPure at hrop; unfold applyRc at hrc
  have hisHeap : lenv.isHeapVar x = isHeapPtrType vt := by dsimp only [LEnv.isHeapVar]; rw [hty]
  cases hunb : isUnboxedScalarOrTuple vt
  · rw [hunb] at hrop
    cases hhp : isHeapPtrType vt
    · rw [hhp] at hrop; exact nomatch hrop
    · rw [hhp] at hrop hisHeap
      rw [hisHeap] at hrc; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hvalL] at hrc
      cases isInc
      · injection hrop with hc; subst code'
        change (match hst.evalDecRef venv vid n with
          | .ok st' => evalCode fuel venv st' kCode tf
          | .error err => .error err) = .ok (v, hst')
        unfold HeapState.evalDecRef; rw [hvalV]
        cases val with
        | objPtr objId => simp only [Bool.false_eq_true, ↓reduceIte] at hrc ⊢; rw [hrc]; exact hk
        | sarrayId bufId => simp only [Bool.false_eq_true, ↓reduceIte] at hrc ⊢; rw [hrc]; exact hk
        | _ =>
          dsimp only at hrc ⊢; injection hrc with hs
          subst hst1; exact hk
      · injection hrop with hc; subst code'
        change (match hst.evalIncRef venv vid n with
          | .ok st' => evalCode fuel venv st' kCode tf
          | .error err => .error err) = .ok (v, hst')
        unfold HeapState.evalIncRef; rw [hvalV]
        cases val with
        | objPtr objId => simp only [↓reduceIte] at hrc ⊢; rw [hrc]; exact hk
        | sarrayId bufId => simp only [↓reduceIte] at hrc ⊢; rw [hrc]; exact hk
        | _ =>
          dsimp only at hrc ⊢; injection hrc with hs
          subst hst1; exact hk
  · rw [hunb] at hrop; injection hrop with hc; subst code'
    rw [hisHeap, unboxed_not_heap vt hunb] at hrc
    injection hrc with hs; subst hst1; exact hk

private theorem evalCode_ite_asBool {tf : FuncTable} (fuel : Nat) (venv : VarEnv) (hst : HeapState)
    (condVar : VarId) (cond : Val) (b : Bool) (thenB elseB : LNIRCode)
    (hcond : venv condVar = some cond) (hb : asBool cond = .ok b) :
    evalCode fuel venv hst (.ite condVar thenB elseB) tf =
      if b then evalCode fuel venv hst thenB tf else evalCode fuel venv hst elseB tf := by
  dsimp only [evalCode]; rw [hcond]
  cases cond with
  | bool b0 =>
    injection hb with heq; subst b0
    cases b <;> rfl
  | u64 n => injection hb with heq; subst b; rfl
  | u256 w => injection hb with heq; subst b; rfl
  | _ => exact nomatch hb

theorem bridgeInv_empty : BridgeStateInv {} LEnv.empty VarEnv.empty where
  fvar_lt _ _ h := nomatch h
  fvar_val _ _ h := nomatch h
  fvar_ty _ _ h := nomatch h
  fvar_ctor _ _ h := nomatch h
  fvar_inj _ _ _ h _ := nomatch h
  jp_sync _ _ _ h := nomatch h
  fvar_excl _ _ h := nomatch h

theorem internRealParams_sound (ctx : RealBridgeCtx) (ps : List (Lean.Compiler.LCNF.Param .impure)) :
    ∀ (args : List Val) (st : RealBridgeState) (lenv lenv' : LEnv) (venv : VarEnv),
      BridgeStateInv st lenv venv →
      bindParams ctx true lenv ps args = .ok lenv' →
      BridgeStateInv (internRealParams ctx st ps).2 lenv'
        (((internRealParams ctx st ps).1.zip args).foldl (fun acc (p, val) => acc.bind p.id val) venv) := by
  induction ps with
  | nil =>
    intro args st lenv lenv' venv hinv hbind
    cases args with
    | nil => injection hbind with he; subst lenv'; exact hinv
    | cons _ _ => exact nomatch hbind
  | cons p ps ih =>
    intro args st lenv lenv' venv hinv hbind
    cases args with
    | nil => exact nomatch hbind
    | cons a as_ =>
      dsimp only [internRealParams, RealBridgeState.internFVar, ↓reduceIte, List.zip, List.zipWith, List.foldl]
      dsimp only [bindParams, ↓reduceIte] at hbind
      exact ih as_ (st.allocFreshFVar p.fvarId (ctx.lowerParamType p)).2
        (lenv.bind p.fvarId a none (some (ctx.lowerParamType p))) lenv'
        (venv.bind st.nextVarId a)
        (bridgeInv_bind_fresh st lenv venv p.fvarId (ctx.lowerParamType p) a hinv) hbind

theorem discr_env_inv (st : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
    (discr? : Option Lean.FVarId) (cname : Lean.Name) :
    BridgeStateInv st lenv venv →
    (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) →
    let stIn := match discr?.bind st.lookupFVar? with
      | some dv => st.setActiveCtor dv cname | none => st
    let envIn := match discr? with
      | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx cname else lenv
      | none => lenv
    BridgeStateInv stIn envIn venv ∧ stIn.nextVarId = st.nextVarId ∧
      (∀ u, stIn.getVarType u = st.getVarType u) := by
  intro hinv hdiscr
  cases discr? with
  | none => exact ⟨hinv, rfl, fun _ => rfl⟩
  | some dx =>
    have hsome := hdiscr dx rfl
    cases hlu : st.lookupFVar? dx with
    | none => rw [hlu] at hsome; cases hsome
    | some dv =>
      rcases hinv.fvar_val dx dv hlu with ⟨hveq, hvSome⟩
      have his : (lenv.vals dx).isSome = true := by rw [hveq]; exact hvSome
      dsimp only [Option.bind]; rw [hlu, his]; dsimp only [↓reduceIte]
      exact ⟨bridgeInv_setActiveCtor st lenv venv dv cname dx hinv hlu, rfl, fun _ => rfl⟩

/-- H3.2-C12-SHARED: recording a failed `.ctorAlt` test on both sides keeps the invariant. -/
theorem bridgeInv_addExcluded (st : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
    (vid : VarId) (cn : Lean.Name) (x : Lean.FVarId)
    (hinv : BridgeStateInv st lenv venv) (hx : st.lookupFVar? x = some vid) :
    BridgeStateInv (st.addExcluded vid cn) (lenv.addExcl x cn) venv := by
  refine ⟨hinv.fvar_lt, hinv.fvar_val, hinv.fvar_ty, hinv.fvar_ctor, hinv.fvar_inj, hinv.jp_sync,
    fun y v hy => ?_⟩
  have hy' : st.lookupFVar? y = some v := hy
  rw [getExcluded_addExcluded]
  dsimp only [LEnv.addExcl]
  cases hyx : (y == x)
  · have hne : v ≠ vid := by
      intro hvEq; rw [hvEq] at hy'
      have : y = x := hinv.fvar_inj y x vid hy' hx
      rw [← this, beq_self_eq_true] at hyx; cases hyx
    simp only [Bool.false_eq_true, ↓reduceIte, nat_beq_false hne]
    exact hinv.fvar_excl y v hy'
  · rw [beq_iff_eq.mp hyx] at hy'; rw [hx] at hy'
    injection hy' with hvidEq; rw [← hvidEq]
    simp only [↓reduceIte, beq_self_eq_true]
    rw [hinv.fvar_excl x vid hx]

/-- H3.2-C12-SHARED: the "no" states of a `.ctorAlt` test agree. -/
theorem ctorAltNo_env_inv (st stR : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
    (discr? : Option Lean.FVarId) (cname : Lean.Name)
    (hinv : BridgeStateInv st lenv venv) (hinvR : BridgeStateInv stR lenv venv)
    (hfm : stR.fvarMap = st.fvarMap)
    (hdiscr : ∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) :
    BridgeStateInv
      (match discr?.bind st.lookupFVar? with
       | some dv => stR.addExcluded dv cname | none => stR)
      (lenv.ctorAltNo discr? cname) venv := by
  cases discr? with
  | none => exact hinvR
  | some dx =>
    have hsome := hdiscr dx rfl
    cases hlu : st.lookupFVar? dx with
    | none => rw [hlu] at hsome; cases hsome
    | some dv =>
      rcases hinv.fvar_val dx dv hlu with ⟨hveq, hvSome⟩
      have his : (lenv.vals dx).isSome = true := by rw [hveq]; exact hvSome
      have hluR : stR.lookupFVar? dx = some dv := by
        simp only [RealBridgeState.lookupFVar?, hfm]; exact hlu
      have hm : ((some dx).bind st.lookupFVar?) = some dv := by simp only [Option.bind, hlu]
      rw [hm]
      show BridgeStateInv (stR.addExcluded dv cname)
        (if (lenv.vals dx).isSome = true then lenv.addExcl dx cname else lenv) venv
      simp only [his, ↓reduceIte]; exact bridgeInv_addExcluded stR lenv venv dv cname dx hinvR hluR

/-- H3.2-C12-SHARED: the `.default` states agree: both sides pick the same shared-layout constructor. -/
theorem default_env_inv (ctx : RealBridgeCtx) (st : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
    (discr? : Option Lean.FVarId)
    (hinv : BridgeStateInv st lenv venv)
    (hdiscr : ∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) :
    BridgeStateInv (st.defaultState ctx discr?) (lenv.defaultEnv ctx discr?) venv := by
  cases discr? with
  | none => exact hinv
  | some dx =>
    have hsome := hdiscr dx rfl
    cases hlu : st.lookupFVar? dx with
    | none => rw [hlu] at hsome; cases hsome
    | some dv =>
      rcases hinv.fvar_val dx dv hlu with ⟨hveq, hvSome⟩
      have his : (lenv.vals dx).isSome = true := by rw [hveq]; exact hvSome
      have hres : lenv.resolveCtor? ctx dx = st.resolveHeapCtor? ctx dv dx := by
        unfold LEnv.resolveCtor? RealBridgeState.resolveHeapCtor?
        rw [hinv.fvar_ctor dx dv hlu]
      have hex : lenv.excl dx = st.getExcluded dv := hinv.fvar_excl dx dv hlu
      show BridgeStateInv
        (match st.lookupFVar? dx with
         | some dv =>
           match ctx.sharedDefaultCtor? (st.resolveHeapCtor? ctx dv dx) (st.getExcluded dv) with
           | some r => st.setActiveCtor dv r
           | none => st
         | none => st)
        (if (lenv.vals dx).isSome = true then
           match ctx.sharedDefaultCtor? (lenv.resolveCtor? ctx dx) (lenv.excl dx) with
           | some r => lenv.withCtor dx r
           | none => lenv
         else lenv) venv
      rw [hlu, hres, hex]; simp only [his, ↓reduceIte]
      cases ctx.sharedDefaultCtor? (st.resolveHeapCtor? ctx dv dx) (st.getExcluded dv) with
      | none => exact hinv
      | some r => exact bridgeInv_setActiveCtor st lenv venv dv r dx hinv hlu

theorem funcsRel_ctorAltNo {ctx : RealBridgeCtx} {lenv : LEnv} {tf : FuncTable}
    (discr? : Option Lean.FVarId) (cname : Lean.Name) (hrel : FuncsRel ctx lenv.funcs tf) :
    FuncsRel ctx (lenv.ctorAltNo discr? cname).funcs tf := by
  cases discr? with
  | none => exact hrel
  | some dx => dsimp only [LEnv.ctorAltNo]; split <;> exact hrel

theorem funcsRel_defaultEnv {ctx : RealBridgeCtx} {lenv : LEnv} {tf : FuncTable}
    (discr? : Option Lean.FVarId) (hrel : FuncsRel ctx lenv.funcs tf) :
    FuncsRel ctx (lenv.defaultEnv ctx discr?).funcs tf := by
  cases discr? with
  | none => exact hrel
  | some dx =>
    dsimp only [LEnv.defaultEnv]
    split
    · split <;> exact hrel
    · exact hrel

theorem tag_branch_sound {tf : FuncTable} (fuel : Nat) (ctx : RealBridgeCtx) (lenv envIn : LEnv)
    (venv : VarEnv) (hst hst' : HeapState) (v cond : Val)
    (condVar : VarId) (condTy : LNIRType) (cidx : Nat) (isBool : Bool) (idx : Nat)
    (discr? : Option Lean.FVarId) (rest : List (Lean.Compiler.LCNF.Alt .impure))
    (altCode : Lean.Compiler.LCNF.Code .impure)
    (yesCode noCode code : LNIRCode) (st2 st' : RealBridgeState)
    (hi1 : lnirTypeEq condTy .i1 = true → isBool = true)
    (hcondV : venv condVar = some cond)
    (hyes : ∀ venvY, (∀ u, u < st2.nextVarId → venvY u = venv u) →
      evalStep fuel ctx envIn hst (.inl altCode) = .ok (v, hst') →
      evalCode (fuel + 1) venvY hst yesCode tf = .ok (v, hst'))
    (hno : ∀ venvN, (∀ u, u < st2.nextVarId → venvN u = venv u) →
      evalStep fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest)) = .ok (v, hst') →
      evalCode (fuel + 1) venvN hst noCode tf = .ok (v, hst'))
    (hbr : (if isBool || lnirTypeEq condTy .i1 then
        (Except.ok ((lowerTagBranchPure condVar condTy cidx isBool 0 yesCode noCode).1, st2) :
          Except String (LNIRCode × RealBridgeState))
      else
        Except.ok ((lowerTagBranchPure condVar condTy cidx isBool (st2.freshVar .i1).1 yesCode noCode).1,
          (st2.freshVar .i1).2)) = Except.ok (code, st'))
     (hev : (if isBool then
         match asBool cond with
         | .ok b =>
           if cidx == 0 then
             if b then evalStep fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
             else evalStep fuel ctx envIn hst (.inl altCode)
           else if cidx == 1 then
             if b then evalStep fuel ctx envIn hst (.inl altCode)
             else evalStep fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
           else evalStep fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
         | .error e => .error e
       else
         match cond with
         | .u64 n =>
           if n == cidx.toUInt64 then evalStep fuel ctx envIn hst (.inl altCode)
           else evalStep fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
         | _ => .error (.typeError "evalBinOp: invalid operand types")) = .ok (v, hst')) :
     evalCode (fuel + 1) venv hst code tf = .ok (v, hst') := by
  cases isBool
  · have hnotI1 : lnirTypeEq condTy .i1 = false := by
      cases h : lnirTypeEq condTy .i1
      · rfl
      · exact nomatch hi1 h
    rw [hnotI1] at hbr
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, lowerTagBranchPure, hnotI1] at hbr hev
    injection hbr with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    cases cond with
    | u64 n =>
      change (match evalExpr venv hst (.scalar (.binOp .eq (.var condVar) (.constU64 cidx.toUInt64))) tf with
        | .ok (b, hst1) => evalCode (fuel + 1) (venv.bind (st2.freshVar .i1).1 b) hst1 (.ite (st2.freshVar .i1).1 yesCode noCode) tf
        | .error err => .error err) = .ok (v, hst')
      rw [(freshVar_spec st2 .i1).1]
      dsimp only [evalExpr, evalScalarExpr]; rw [hcondV]; dsimp only [evalBinOp, ↓reduceIte]
      let cmpVar := st2.nextVarId
      cases hn : (n == cidx.toUInt64) <;> simp only [hn, Bool.false_eq_true, ↓reduceIte] at hev ⊢
      · dsimp only [evalCode]; rw [VarEnv.bind_self]
        exact hno (venv.bind cmpVar (.bool false))
          (fun u hu => venv_bind_fresh venv cmpVar u hu (.bool false)) hev
      · dsimp only [evalCode]; rw [VarEnv.bind_self]
        exact hyes (venv.bind cmpVar (.bool true))
          (fun u hu => venv_bind_fresh venv cmpVar u hu (.bool true)) hev
    | _ => exact nomatch hev
  · simp only [Bool.true_or, ↓reduceIte, lowerTagBranchPure] at hbr hev
    injection hbr with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
    cases hab : asBool cond with
    | error _ => rw [hab] at hev; exact nomatch hev
    | ok b =>
      rw [hab] at hev
      cases hc0 : (cidx == 0)
      · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hev ⊢
        cases hc1 : (cidx == 1)
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hev ⊢
          exact hno venv (fun _ _ => rfl) hev
        · simp only [hc1, ↓reduceIte] at hev ⊢
          rw [evalCode_ite_asBool (fuel + 1) venv hst condVar cond b yesCode noCode hcondV hab]
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hev ⊢
          · exact hno venv (fun _ _ => rfl) hev
          · exact hyes venv (fun _ _ => rfl) hev
      · simp only [hc0, ↓reduceIte] at hev ⊢
        rw [evalCode_ite_asBool (fuel + 1) venv hst condVar cond b noCode yesCode hcondV hab]
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hev ⊢
        · exact hyes venv (fun _ _ => rfl) hev
        · exact hno venv (fun _ _ => rfl) hev


end LeanNative.Proofs
