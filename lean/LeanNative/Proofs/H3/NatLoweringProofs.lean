import LeanNative.Runtime.NatLowering
import LeanNative.Proofs.H3.NatSoundness

/-!
# H3.2-N1 `Nat` lowering soundness, arch independence, and mutant refutations

Proves:
1. Backward compatibility of `evalExprRt` / `evalCodeRt` with `LeanNative.Semantics.evalExpr` /
   `evalCode` at `RuntimeTable.empty` (H3.2-0 / H1 preservation).
2. Closed LCNF constant classification soundness: every admitted `Init` `Nat.*` name maps into
   `natRuntimeTable`, and out-of-scope operations (`Nat.pow`, `Nat.gcd`, `Nat.log2`, etc.) are
   rejected fail-closed.
3. Monotonicity of `ValRefinesNatSrc` / `EnvRefinesNatSrc` under `HeapExtends`, and `Val.wfField`
   preservation for constructor fields.
4. End-to-end forward simulation `lowerNatExpr_sound` and `lowerNatCode_sound` over
   `natRuntimeTableFull arch`, covering small literals, big literals, all 9 `lean_nat_*`
   operations, `ite` branching, and `Nat`-bearing constructors/projections.
5. Architecture-independence corollary (`lowerNatCode_arch_observational_eq`): LP64 and ILP32
   executions of any `Nat`-returning lowered program decode to the exact same mathematical `Nat`.
6. Positive non-vacuity witness (`natLowering_posWitness`) and two-sided kernel refutations of
   all four H3.2-N1 mutants (`mutantAddToSub_killed`, `mutantSubNonSaturating_killed`,
   `mutantDivZeroOne_killed`, `mutantSmallBoundOffByOne_killed`).

All `inductive` and specification declarations live in `LeanNative.Runtime.NatLowering` so
`audit-spec --policy strict-proofs` passes with 0 `forbidden_scope_decls`.
-/

namespace LeanNative.Proofs.H3.Nat

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime

/-! ## 1. `RuntimeTable.empty` backward compatibility with `Eval.lean` -/

theorem evalExprRt_empty (env : VarEnv) (st : HeapState) (e : LNIRExpr)
    (funcs : FuncTable := fun _ => none) :
    evalExprRt RuntimeTable.empty env st e funcs = evalExpr env st e funcs := by
  cases e with
  | call fnName args retTy isExtern =>
    cases isExtern with
    | false => rfl
    | true =>
      simp only [evalExprRt, evalExpr, RuntimeTable.empty]
      cases evalVarList env args <;> rfl
  | _ => rfl

private theorem evalSeqLoop_congr (count curIdx : Nat) (idxVar accVar : VarId)
    (accVal : Val) (env : VarEnv) (st : HeapState)
    (f g : VarEnv → HeapState → Except UBError (Val × HeapState))
    (hfg : ∀ e s, f e s = g e s) :
    evalSeqLoop count curIdx idxVar accVar accVal env st f =
      evalSeqLoop count curIdx idxVar accVar accVal env st g := by
  induction count generalizing curIdx accVal st with
  | zero => rfl
  | succ n ih =>
    simp only [evalSeqLoop, hfg]
    cases g ((env.bind idxVar (.u64 curIdx.toUInt64)).bind accVar accVal) st with
    | error err => rfl
    | ok p => exact ih (curIdx + 1) p.1 p.2

theorem evalCodeRt_empty (fuel : Nat) (env : VarEnv) (st : HeapState) (c : LNIRCode)
    (funcs : FuncTable := fun _ => none) :
    evalCodeRt RuntimeTable.empty fuel env st c funcs = evalCode fuel env st c funcs := by
  induction c generalizing env st with
  | letBind dst ty val k ih =>
    simp only [evalCodeRt, evalCode, evalExprRt_empty]
    cases evalExpr env st val funcs with
    | error err => rfl
    | ok p => exact ih (env.bind dst p.1) p.2
  | rawStore ptrVar idxVar valVar elemTy k ih =>
    simp only [evalCodeRt, evalCode]
    cases env ptrVar with
    | none => rfl
    | some vp =>
      cases env idxVar with
      | none => cases vp <;> rfl
      | some vi =>
        cases env valVar with
        | none => cases vp <;> cases vi <;> rfl
        | some vv =>
          cases vp <;> cases vi <;> cases vv
          all_goals try rfl
          all_goals
            dsimp only
            cases st.writeElemExclusive _ _ _ with
            | error _ => rfl
            | ok st' => exact ih env st'
  | incRef objVar count k ih =>
    simp only [evalCodeRt, evalCode]
    cases st.evalIncRef env objVar count with
    | error _ => rfl
    | ok st' => exact ih env st'
  | decRef objVar count k ih =>
    simp only [evalCodeRt, evalCode]
    cases st.evalDecRef env objVar count with
    | error _ => rfl
    | ok st' => exact ih env st'
  | ite condVar t e iht ihe =>
    simp only [evalCodeRt, evalCode]
    cases env condVar with
    | none => rfl
    | some v =>
      cases v with
      | bool b =>
        cases b with
        | false => exact ihe env st
        | true => exact iht env st
      | u64 n =>
        dsimp only
        split
        · exact iht env st
        · exact ihe env st
      | u256 w =>
        dsimp only
        split
        · exact iht env st
        · exact ihe env st
      | _ => rfl
  | seqFor idxVar loVar hiVar accVar accInit accTy stepBody k ihs ihk =>
    simp only [evalCodeRt, evalCode]
    cases env loVar with
    | none => rfl
    | some vlo =>
      cases env hiVar with
      | none => cases vlo <;> rfl
      | some vhi =>
        cases env accInit with
        | none => cases vlo <;> cases vhi <;> rfl
        | some initVal =>
          cases vlo <;> cases vhi <;> try rfl
          dsimp only
          rw [evalSeqLoop_congr _ _ _ _ _ _ _ _ _ (fun se ss => ihs se ss)]
          cases evalSeqLoop _ _ idxVar accVar initVal env st
              (fun stepEnv stepSt => evalCode fuel stepEnv stepSt stepBody funcs) with
          | error err => rfl
          | ok p => exact ihk (env.bind accVar p.1) p.2
  | parFor outVar lenVar inputs elemTy kernel k ih =>
    simp only [evalCodeRt, evalCode]
    cases evalParFor fuel env st lenVar inputs kernel elemTy with
    | error err => rfl
    | ok p => exact ih (env.bind outVar p.1) p.2
  | ret v => rfl
  | unreachable => rfl

/-! ## 2. Closed LCNF constant classification soundness -/

theorem isSupportedNatLCNFName_in_table {n : Lean.Name}
    (h : isSupportedNatLCNFName n = true) :
    ∃ r : NatRtSym, natRtSymOfLCNFName? n = some r ∧ inNatRuntimeTable r.sym = true := by
  unfold isSupportedNatLCNFName at h
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  exact ⟨r, hr, by simp [inNatRuntimeTable, natRtSym_ofSym?_sym]⟩

theorem natLCNF_core_supported :
    natRtSymOfLCNFName? ``Nat.succ = some .succ ∧
    natRtSymOfLCNFName? ``Nat.add = some .add ∧
    natRtSymOfLCNFName? ``Nat.sub = some .sub ∧
    natRtSymOfLCNFName? ``Nat.mul = some .mul ∧
    natRtSymOfLCNFName? ``Nat.div = some .div ∧
    natRtSymOfLCNFName? ``Nat.mod = some .mod ∧
    natRtSymOfLCNFName? ``Nat.decEq = some .decEq ∧
    natRtSymOfLCNFName? ``Nat.decLt = some .decLt ∧
    natRtSymOfLCNFName? ``Nat.decLe = some .decLe := by
  decide

/-- H3.2-N3: the five bitwise `Nat` operations map to their `lean_nat_*` entries. -/
theorem natLCNF_bitwise_supported :
    natRtSymOfLCNFName? ``Nat.shiftRight = some .shiftr ∧
    natRtSymOfLCNFName? ``Nat.shiftLeft = some .shiftl ∧
    natRtSymOfLCNFName? ``Nat.land = some .land ∧
    natRtSymOfLCNFName? ``Nat.lor = some .lor ∧
    natRtSymOfLCNFName? ``Nat.xor = some .lxor := by
  decide

/-- Out-of-scope `Nat.*` operations remain fail-closed `Unsupported`
    (`docs/H3_RUNTIME_OBJECTS.md` §3.1). -/
theorem unsupported_nat_ops_rejected :
    isSupportedNatLCNFName ``Nat.pow = false ∧
    isSupportedNatLCNFName ``Nat.gcd = false ∧
    isSupportedNatLCNFName ``Nat.log2 = false ∧
    isSupportedNatLCNFName ``Nat.testBit = false ∧
    isSupportedNatLCNFName ``Nat.repr = false := by
  decide

/-! ## 3. Refinement monotonicity, constructor field safety, and list lookup -/

mutual
  theorem valRefinesNatSrc_mono {arch : TargetArch} {st st' : HeapState}
      (hext : HeapExtends st st') :
      ∀ {sv : NatSrcVal} {v : Val}, ValRefinesNatSrc arch st sv v → ValRefinesNatSrc arch st' sv v
    | .nat n, v, h => valRepresentsNat_mono hext h
    | .bool b, v, h => h
    | .ctor tag [], v, h => h
    | .ctor tag (f :: fs), v, h => by
      obtain ⟨htag, objId, o, rfl, hlive, hotag, hsf, hfields⟩ := h
      exact ⟨htag, objId, o, rfl, hext.2.2 objId o hlive, hotag, hsf,
             valListRefinesNatSrc_mono hext hfields⟩

  theorem valListRefinesNatSrc_mono {arch : TargetArch} {st st' : HeapState}
      (hext : HeapExtends st st') :
      ∀ {svs : List NatSrcVal} {vs : List Val},
        ValListRefinesNatSrc arch st svs vs → ValListRefinesNatSrc arch st' svs vs
    | [], [], _ => trivial
    | _ :: _, _ :: _, ⟨h1, h2⟩ =>
      ⟨valRefinesNatSrc_mono hext h1, valListRefinesNatSrc_mono hext h2⟩
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
end

theorem envRefinesNatSrc_empty (arch : TargetArch) (st : HeapState) :
    EnvRefinesNatSrc arch st NatSrcEnv.empty VarEnv.empty := by
  intro x sv h; cases h

theorem envRefinesNatSrc_mono {arch : TargetArch} {st st' : HeapState}
    {senv : NatSrcEnv} {env : VarEnv}
    (hext : HeapExtends st st') (href : EnvRefinesNatSrc arch st senv env) :
    EnvRefinesNatSrc arch st' senv env := by
  intro x sv h
  obtain ⟨v, hv, hrv⟩ := href x sv h
  exact ⟨v, hv, valRefinesNatSrc_mono hext hrv⟩

theorem envRefinesNatSrc_bind {arch : TargetArch} {st : HeapState}
    {senv : NatSrcEnv} {env : VarEnv} {x : VarId} {sv : NatSrcVal} {v : Val}
    (href : EnvRefinesNatSrc arch st senv env) (hrv : ValRefinesNatSrc arch st sv v) :
    EnvRefinesNatSrc arch st (senv.bind x sv) (env.bind x v) := by
  intro y sy hy
  simp only [NatSrcEnv.bind, VarEnv.bind] at hy ⊢
  by_cases hyx : (y == x) = true
  · simp only [hyx, ↓reduceIte] at hy ⊢
    cases hy
    exact ⟨v, rfl, hrv⟩
  · simp only [hyx] at hy ⊢
    exact href y sy hy

theorem valRefinesNatSrc_wfField {arch : TargetArch} {st : HeapState}
    {sv : NatSrcVal} {v : Val} (h : ValRefinesNatSrc arch st sv v) :
    v.wfField = true := by
  cases sv with
  | nat n => exact valRepresentsNat_wfField h
  | bool b => subst h; rfl
  | ctor tag fields =>
    cases fields with
    | nil =>
      obtain ⟨_, rfl⟩ := h
      simp [Val.wfField, Val.owns]
    | cons f fs => obtain ⟨_, objId, _, rfl, _⟩ := h; rfl

theorem valListRefinesNatSrc_all_wfField {arch : TargetArch} {st : HeapState} :
    ∀ {svs : List NatSrcVal} {vs : List Val},
      ValListRefinesNatSrc arch st svs vs → vs.all Val.wfField = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h1, h2⟩ => by
    simp [valRefinesNatSrc_wfField h1, valListRefinesNatSrc_all_wfField h2]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem valListRefinesNatSrc_getElem? {arch : TargetArch} {st : HeapState} :
    ∀ {svs : List NatSrcVal} {vs : List Val} {idx : Nat} {sv : NatSrcVal},
      ValListRefinesNatSrc arch st svs vs →
      svs[idx]? = some sv →
      ∃ v, vs[idx]? = some v ∧ ValRefinesNatSrc arch st sv v
  | [], [], _, _, _, h => by simp at h
  | s :: svs, v :: vs, 0, sv, ⟨h1, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨v, rfl, h1⟩
  | _ :: svs, _ :: vs, idx + 1, sv, ⟨_, h2⟩, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact valListRefinesNatSrc_getElem? h2 h
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h

private theorem evalVarList_refines {arch : TargetArch} {st : HeapState}
    {senv : NatSrcEnv} {env : VarEnv} (href : EnvRefinesNatSrc arch st senv env) :
    ∀ {xs : List VarId} {svs : List NatSrcVal},
      evalNatSrcVarList senv xs = .ok svs →
      ∃ vs, evalVarList env xs = .ok vs ∧ ValListRefinesNatSrc arch st svs vs
  | [], svs, h => by
    cases h
    exact ⟨[], rfl, trivial⟩
  | x :: xs, svs, h => by
    simp only [evalNatSrcVarList] at h
    cases hx : senv x with
    | none => rw [hx] at h; cases h
    | some sv =>
      rw [hx] at h
      cases hxs : evalNatSrcVarList senv xs with
      | error err => rw [hxs] at h; cases h
      | ok rest =>
        rw [hxs] at h
        cases h
        obtain ⟨v, hv, hrv⟩ := href x sv hx
        obtain ⟨vs, hvs, hrvs⟩ := evalVarList_refines href hxs
        exact ⟨v :: vs, by simp [evalVarList, hv, hvs], ⟨hrv, hrvs⟩⟩

/-! ## 4. End-to-end lowering soundness (`lowerNatExpr_sound`, `lowerNatCode_sound`) -/

theorem lowerNatExpr_sound {arch : TargetArch} {senv : NatSrcEnv} {env : VarEnv}
    {st : HeapState} {e : NatExpr} {sv : NatSrcVal}
    (htags : e.tagsValid) (hb : HeapIdsBounded st)
    (href : EnvRefinesNatSrc arch st senv env)
    (heval : evalNatExpr senv e = .ok sv) :
    ∃ v st',
      evalExprRt (natRuntimeTableFull arch) env st (lowerNatExpr arch e) = .ok (v, st') ∧
      ValRefinesNatSrc arch st' sv v ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  cases e with
  | lit n =>
    cases heval
    by_cases hsmall : n ≤ maxSmallNat arch
    · refine ⟨.u64 (tagSmallWord n), st, ?_, ?_, heapExtends_refl st, hb⟩
      · simp [lowerNatExpr, hsmall, evalExprRt, evalExpr, evalScalarExpr]
      · unfold ValRefinesNatSrc ValRepresentsNat
        simp [hsmall]
    · have hbig : n > maxSmallNat arch := Nat.lt_of_not_le hsmall
      obtain ⟨entry, hentry, hsem⟩ := natRuntimeTableFull_bigNatLitSym hbig
      refine ⟨(encodeNat arch st n).1, (encodeNat arch st n).2, ?_,
              encodeNat_represents hb n, encodeNat_extends hb n, encodeNat_preserves_bounded hb n⟩
      simp [lowerNatExpr, hsmall, evalExprRt, evalVarList, hentry, hsem]
  | boolLit b =>
    cases heval
    exact ⟨.bool b, st, rfl, rfl, heapExtends_refl st, hb⟩
  | var x =>
    simp only [evalNatExpr] at heval
    cases hx : senv x with
    | none => rw [hx] at heval; cases heval
    | some sx =>
      rw [hx] at heval; cases heval
      obtain ⟨v, hv, hrv⟩ := href x sv hx
      exact ⟨v, st, by simp [lowerNatExpr, evalExprRt, evalExpr, evalScalarExpr, hv], hrv,
             heapExtends_refl st, hb⟩
  | unary op x =>
    simp only [evalNatExpr] at heval
    cases hx : senv x with
    | none => rw [hx] at heval; cases heval
    | some sx =>
      rw [hx] at heval
      cases sx with
      | nat a =>
        cases heval
        obtain ⟨va, hva, hra⟩ := href x (.nat a) hx
        cases op with
        | succ =>
          obtain ⟨v', st', hrun, hrep', hext', hb'⟩ := rtNatSucc_sound hb hra
          refine ⟨v', st', ?_, hrep', hext', hb'⟩
          simp [lowerNatExpr, NatUnary.toRtSym, evalExprRt, evalVarList, hva,
                natRuntimeTableFull_sym, NatRtSym.entry, NatRtSym.sem, hrun]
      | _ => cases heval
  | binOp op x y =>
    simp only [evalNatExpr] at heval
    cases hx : senv x with
    | none => rw [hx] at heval; cases heval
    | some sx =>
      rw [hx] at heval
      cases hy : senv y with
      | none => rw [hy] at heval; cases sx <;> cases heval
      | some sy =>
        rw [hy] at heval
        cases sx with
        | nat a =>
          cases sy with
          | nat b =>
            cases heval
            obtain ⟨va, hva, hra⟩ := href x (.nat a) hx
            obtain ⟨vb, hvb, hrb⟩ := href y (.nat b) hy
            cases op with
            | add =>
              obtain ⟨v', st', hrun, hrep', hext', hb'⟩ := rtNatAdd_sound hb hra hrb
              refine ⟨v', st', ?_, hrep', hext', hb'⟩
              simp [lowerNatExpr, NatOp.toRtSym, evalExprRt, evalVarList, hva, hvb,
                    natRuntimeTableFull_sym, NatRtSym.entry, NatRtSym.sem, hrun]
            | sub =>
              obtain ⟨v', st', hrun, hrep', hext', hb'⟩ := rtNatSub_sound hb hra hrb
              refine ⟨v', st', ?_, hrep', hext', hb'⟩
              simp [lowerNatExpr, NatOp.toRtSym, evalExprRt, evalVarList, hva, hvb,
                    natRuntimeTableFull_sym, NatRtSym.entry, NatRtSym.sem, hrun]
            | mul =>
              obtain ⟨v', st', hrun, hrep', hext', hb'⟩ := rtNatMul_sound hb hra hrb
              refine ⟨v', st', ?_, hrep', hext', hb'⟩
              simp [lowerNatExpr, NatOp.toRtSym, evalExprRt, evalVarList, hva, hvb,
                    natRuntimeTableFull_sym, NatRtSym.entry, NatRtSym.sem, hrun]
            | div =>
              obtain ⟨v', st', hrun, hrep', hext', hb'⟩ := rtNatDiv_sound hb hra hrb
              refine ⟨v', st', ?_, hrep', hext', hb'⟩
              simp [lowerNatExpr, NatOp.toRtSym, evalExprRt, evalVarList, hva, hvb,
                    natRuntimeTableFull_sym, NatRtSym.entry, NatRtSym.sem, hrun]
            | mod =>
              obtain ⟨v', st', hrun, hrep', hext', hb'⟩ := rtNatMod_sound hb hra hrb
              refine ⟨v', st', ?_, hrep', hext', hb'⟩
              simp [lowerNatExpr, NatOp.toRtSym, evalExprRt, evalVarList, hva, hvb,
                    natRuntimeTableFull_sym, NatRtSym.entry, NatRtSym.sem, hrun]
          | _ => cases heval
        | _ => cases heval
  | cmp op x y =>
    simp only [evalNatExpr] at heval
    cases hx : senv x with
    | none => rw [hx] at heval; cases heval
    | some sx =>
      rw [hx] at heval
      cases hy : senv y with
      | none => rw [hy] at heval; cases sx <;> cases heval
      | some sy =>
        rw [hy] at heval
        cases sx with
        | nat a =>
          cases sy with
          | nat b =>
            cases heval
            obtain ⟨va, hva, hra⟩ := href x (.nat a) hx
            obtain ⟨vb, hvb, hrb⟩ := href y (.nat b) hy
            cases op with
            | eq =>
              refine ⟨.bool (a == b), st, ?_, rfl, heapExtends_refl st, hb⟩
              simp [lowerNatExpr, NatCmp.toRtSym, evalExprRt, evalVarList, hva, hvb,
                    natRuntimeTableFull_sym, NatRtSym.entry, NatRtSym.sem, rtNatDecEq_sound hra hrb]
            | lt =>
              refine ⟨.bool (decide (a < b)), st, ?_, rfl, heapExtends_refl st, hb⟩
              simp [lowerNatExpr, NatCmp.toRtSym, evalExprRt, evalVarList, hva, hvb,
                    natRuntimeTableFull_sym, NatRtSym.entry, NatRtSym.sem, rtNatDecLt_sound hra hrb]
            | le =>
              refine ⟨.bool (decide (a ≤ b)), st, ?_, rfl, heapExtends_refl st, hb⟩
              simp [lowerNatExpr, NatCmp.toRtSym, evalExprRt, evalVarList, hva, hvb,
                    natRuntimeTableFull_sym, NatRtSym.entry, NatRtSym.sem, rtNatDecLe_sound hra hrb]
          | _ => cases heval
        | _ => cases heval
  | mkCtor tag fields =>
    simp only [evalNatExpr, Except.map] at heval
    cases hxs : evalNatSrcVarList senv fields with
    | error err => rw [hxs] at heval; cases heval
    | ok svs =>
      rw [hxs] at heval; cases heval
      obtain ⟨vs, hvs, hrvs⟩ := evalVarList_refines href hxs
      cases svs with
      | nil =>
        cases vs with
        | nil =>
          refine ⟨.tuple [.u64 tag.toUInt64], st, ?_, ⟨htags, rfl⟩, heapExtends_refl st, hb⟩
          simp [lowerNatExpr, evalExprRt, evalExpr, evalVarList, hvs]
        | cons _ _ => exact False.elim hrvs
      | cons sf sfs =>
        cases vs with
        | nil => exact False.elim hrvs
        | cons vf vfs =>
          have hwf : (vf :: vfs).all Val.wfField = true := valListRefinesNatSrc_all_wfField hrvs
          have hlive := allocHeapCtor_live hb tag (vf :: vfs) []
          have hext := allocHeapCtor_extends hb tag (vf :: vfs) []
          have hb' := allocHeapCtor_preserves_bounded hb tag (vf :: vfs) []
          refine ⟨.objPtr (st.allocHeapCtor tag (vf :: vfs) []).1,
                  (st.allocHeapCtor tag (vf :: vfs) []).2, ?_, ?_, hext, hb'⟩
          · simp [lowerNatExpr, evalExprRt, evalExpr, evalVarList, hvs, hwf]
          · refine ⟨htags, (st.allocHeapCtor tag (vf :: vfs) []).1,
                    { id := (st.allocHeapCtor tag (vf :: vfs) []).1
                      tag := tag
                      objFields := vf :: vfs
                      scalarFields := [] },
                    rfl, hlive.1, rfl, rfl, valListRefinesNatSrc_mono hext hrvs⟩
  | projCtor c idx =>
    simp only [evalNatExpr] at heval
    cases hc : senv c with
    | none => rw [hc] at heval; cases heval
    | some sc =>
      rw [hc] at heval
      cases sc with
      | ctor tag fields =>
        dsimp only at heval
        cases hget : fields[idx]? with
        | none => rw [hget] at heval; cases heval
        | some svField =>
          rw [hget] at heval; cases heval
          obtain ⟨vc, hvc, hrc⟩ := href c (.ctor tag fields) hc
          cases fields with
          | nil => simp at hget
          | cons f fs =>
            obtain ⟨_, objId, o, rfl, hlive, _, _, hfields⟩ := hrc
            obtain ⟨vf, hvf, hrvf⟩ := valListRefinesNatSrc_getElem? hfields hget
            refine ⟨vf, st, ?_, hrvf, heapExtends_refl st, hb⟩
            simp [lowerNatExpr, evalExprRt, evalExpr, evalCtorGet, hvc, hlive, Except.bind, hvf]
      | _ => cases heval

/-- Main H3.2-N1 soundness theorem: `lowerNatCode` refines pure mathematical `Nat` semantics
    over `natRuntimeTableFull arch` for every target architecture (`LP64` and `ILP32`). -/
theorem lowerNatCode_sound (arch : TargetArch) :
    NatLoweringSoundSpec arch (natRuntimeTableFull arch) lowerNatCode := by
  intro fuel senv env st c sv htags hb href heval
  induction c generalizing senv env st with
  | letBind dst rhs k ih =>
    simp only [NatCode.tagsValid] at htags
    simp only [evalNatCode] at heval
    cases hrhs : evalNatExpr senv rhs with
    | error err => rw [hrhs] at heval; cases heval
    | ok sv1 =>
      rw [hrhs] at heval
      obtain ⟨v1, st1, he1, hr1, hext1, hb1⟩ :=
        lowerNatExpr_sound htags.1 hb href hrhs
      have href1 : EnvRefinesNatSrc arch st1 (senv.bind dst sv1) (env.bind dst v1) :=
        envRefinesNatSrc_bind (envRefinesNatSrc_mono hext1 href) hr1
      obtain ⟨v2, st2, he2, hr2, hext2, hb2⟩ :=
        ih (senv.bind dst sv1) (env.bind dst v1) st1 htags.2 hb1 href1 heval
      refine ⟨v2, st2, ?_, hr2, heapExtends_trans hext1 hext2, hb2⟩
      simp [lowerNatCode, evalCodeRt, he1, he2]
  | ite cond t e iht ihe =>
    simp only [NatCode.tagsValid] at htags
    simp only [evalNatCode] at heval
    cases hc : senv cond with
    | none => rw [hc] at heval; cases heval
    | some sc =>
      rw [hc] at heval
      cases sc with
      | bool b =>
        obtain ⟨vc, hvc, hrc⟩ := href cond (.bool b) hc
        have hvc_eq : vc = .bool b := hrc
        subst hvc_eq
        cases b with
        | true =>
          obtain ⟨v', st', he', hr', hext', hb'⟩ := iht senv env st htags.1 hb href heval
          exact ⟨v', st', by simp [lowerNatCode, evalCodeRt, hvc, he'], hr', hext', hb'⟩
        | false =>
          obtain ⟨v', st', he', hr', hext', hb'⟩ := ihe senv env st htags.2 hb href heval
          exact ⟨v', st', by simp [lowerNatCode, evalCodeRt, hvc, he'], hr', hext', hb'⟩
      | _ => cases heval
  | ret x =>
    simp only [evalNatCode] at heval
    cases hx : senv x with
    | none => rw [hx] at heval; cases heval
    | some sx =>
      rw [hx] at heval; cases heval
      obtain ⟨v, hv, hrv⟩ := href x sv hx
      exact ⟨v, st, by simp [lowerNatCode, evalCodeRt, hv], hrv, heapExtends_refl st, hb⟩

/-- Architecture independence corollary: running a closed `Nat`-returning lowered program on
    LP64 (`arch1`) and ILP32 (`arch2`) decodes to the exact same mathematical `Nat`, proving
    the small/big representation split is unobservable. -/
theorem lowerNatCode_arch_observational_eq (arch1 arch2 : TargetArch) (fuel : Nat)
    (c : NatCode) (n : Nat) (htags : c.tagsValid)
    (heval : evalNatCode NatSrcEnv.empty c = .ok (.nat n)) :
    ∃ v1 st1 v2 st2,
      evalCodeRt (natRuntimeTableFull arch1) fuel VarEnv.empty HeapState.empty (lowerNatCode arch1 c) = .ok (v1, st1) ∧
      evalCodeRt (natRuntimeTableFull arch2) fuel VarEnv.empty HeapState.empty (lowerNatCode arch2 c) = .ok (v2, st2) ∧
      decodeNat arch1 st1 v1 = .ok n ∧
      decodeNat arch2 st2 v2 = .ok n := by
  obtain ⟨v1, st1, he1, hr1, _, _⟩ :=
    lowerNatCode_sound arch1 fuel NatSrcEnv.empty VarEnv.empty HeapState.empty c (.nat n)
      htags heapIdsBounded_empty (envRefinesNatSrc_empty arch1 HeapState.empty) heval
  obtain ⟨v2, st2, he2, hr2, _, _⟩ :=
    lowerNatCode_sound arch2 fuel NatSrcEnv.empty VarEnv.empty HeapState.empty c (.nat n)
      htags heapIdsBounded_empty (envRefinesNatSrc_empty arch2 HeapState.empty) heval
  exact ⟨v1, st1, v2, st2, he1, he2, decodeNat_of_represents hr1, decodeNat_of_represents hr2⟩

/-! ## 5. Non-vacuity positive witness & two-sided mutant refutations (`*_killed`) -/

/-- Witness program: `(2^63 - 1) + 1 = 2^63` (exercises small→big promotion across the LP64 boundary). -/
def witnessPromoteCode : NatCode :=
  .letBind 0 (.lit (maxSmallNat .x86_64))
    (.letBind 1 (.lit 1)
      (.letBind 2 (.binOp .add 0 1)
        (.ret 2)))

/-- Positive non-vacuity witness: `lowerNatCode_sound` is inhabited on a real small→big transition. -/
theorem natLowering_posWitness :
    ∃ v st',
      evalNatCode NatSrcEnv.empty witnessPromoteCode = .ok (.nat (2 ^ 63)) ∧
      evalCodeRt (natRuntimeTableFull .x86_64) 8 VarEnv.empty HeapState.empty
        (lowerNatCode .x86_64 witnessPromoteCode) = .ok (v, st') ∧
      decodeNat .x86_64 st' v = .ok (2 ^ 63) := by
  have heval : evalNatCode NatSrcEnv.empty witnessPromoteCode = .ok (.nat (2 ^ 63)) := rfl
  obtain ⟨v, st', he, hr, _, _⟩ :=
    lowerNatCode_sound .x86_64 8 NatSrcEnv.empty VarEnv.empty HeapState.empty witnessPromoteCode
      (.nat (2 ^ 63)) ⟨trivial, trivial, trivial, trivial⟩ heapIdsBounded_empty
      (envRefinesNatSrc_empty .x86_64 HeapState.empty) heval
  exact ⟨v, st', heval, he, decodeNat_of_represents hr⟩

/-- Witness program for Mutant 1 (`add → sub`): `5 + 3 = 8`. -/
def witnessAddCode : NatCode :=
  .letBind 0 (.lit 5) (.letBind 1 (.lit 3) (.letBind 2 (.binOp .add 0 1) (.ret 2)))

/-- Mutant 1 (`add → sub`) is kernel-refuted: produces `2` where source produces `8`. -/
theorem mutantAddToSub_killed :
    ¬ NatLoweringSoundSpec .x86_64 (mutantTableAddToSub .x86_64) lowerNatCode := by
  intro hsound
  have heval : evalNatCode NatSrcEnv.empty witnessAddCode = .ok (.nat 8) := rfl
  obtain ⟨v, st', hrun, href, _, _⟩ :=
    hsound 8 NatSrcEnv.empty VarEnv.empty HeapState.empty witnessAddCode (.nat 8)
      ⟨trivial, trivial, trivial, trivial⟩ heapIdsBounded_empty
      (envRefinesNatSrc_empty .x86_64 HeapState.empty) heval
  have hmut :
      evalCodeRt (mutantTableAddToSub .x86_64) 8 VarEnv.empty HeapState.empty
        (lowerNatCode .x86_64 witnessAddCode) = .ok (.u64 (tagSmallWord 2), HeapState.empty) := rfl
  rw [hmut] at hrun
  cases hrun
  have hdec := decodeNat_of_represents href
  have hdec2 : decodeNat .x86_64 HeapState.empty (.u64 (tagSmallWord 2)) = .ok 2 := rfl
  rw [hdec2] at hdec
  cases hdec

/-- Witness program for Mutant 2 (non-saturating `sub`): `3 - 5 = 0`. -/
def witnessSubUnderflowCode : NatCode :=
  .letBind 0 (.lit 3) (.letBind 1 (.lit 5) (.letBind 2 (.binOp .sub 0 1) (.ret 2)))

/-- Mutant 2 (non-saturating `sub`) is kernel-refuted: produces `2` where source produces `0`. -/
theorem mutantSubNonSaturating_killed :
    ¬ NatLoweringSoundSpec .x86_64 (mutantTableSubNonSaturating .x86_64) lowerNatCode := by
  intro hsound
  have heval : evalNatCode NatSrcEnv.empty witnessSubUnderflowCode = .ok (.nat 0) := rfl
  obtain ⟨v, st', hrun, href, _, _⟩ :=
    hsound 8 NatSrcEnv.empty VarEnv.empty HeapState.empty witnessSubUnderflowCode (.nat 0)
      ⟨trivial, trivial, trivial, trivial⟩ heapIdsBounded_empty
      (envRefinesNatSrc_empty .x86_64 HeapState.empty) heval
  have hmut :
      evalCodeRt (mutantTableSubNonSaturating .x86_64) 8 VarEnv.empty HeapState.empty
        (lowerNatCode .x86_64 witnessSubUnderflowCode) = .ok (.u64 (tagSmallWord 2), HeapState.empty) := rfl
  rw [hmut] at hrun
  cases hrun
  have hdec := decodeNat_of_represents href
  have hdec2 : decodeNat .x86_64 HeapState.empty (.u64 (tagSmallWord 2)) = .ok 2 := rfl
  rw [hdec2] at hdec
  cases hdec

/-- Witness program for Mutant 3 (`div0 = 1`): `7 / 0 = 0`. -/
def witnessDivZeroCode : NatCode :=
  .letBind 0 (.lit 7) (.letBind 1 (.lit 0) (.letBind 2 (.binOp .div 0 1) (.ret 2)))

/-- Mutant 3 (`div0 = 1`) is kernel-refuted: produces `1` where source produces `0`. -/
theorem mutantDivZeroOne_killed :
    ¬ NatLoweringSoundSpec .x86_64 (mutantTableDivZeroOne .x86_64) lowerNatCode := by
  intro hsound
  have heval : evalNatCode NatSrcEnv.empty witnessDivZeroCode = .ok (.nat 0) := rfl
  obtain ⟨v, st', hrun, href, _, _⟩ :=
    hsound 8 NatSrcEnv.empty VarEnv.empty HeapState.empty witnessDivZeroCode (.nat 0)
      ⟨trivial, trivial, trivial, trivial⟩ heapIdsBounded_empty
      (envRefinesNatSrc_empty .x86_64 HeapState.empty) heval
  have hmut :
      evalCodeRt (mutantTableDivZeroOne .x86_64) 8 VarEnv.empty HeapState.empty
        (lowerNatCode .x86_64 witnessDivZeroCode) = .ok (.u64 (tagSmallWord 1), HeapState.empty) := rfl
  rw [hmut] at hrun
  cases hrun
  have hdec := decodeNat_of_represents href
  have hdec1 : decodeNat .x86_64 HeapState.empty (.u64 (tagSmallWord 1)) = .ok 1 := rfl
  rw [hdec1] at hdec
  cases hdec

/-- Witness program for Mutant 4 (threshold off-by-1): literal `2^63 = maxSmallNat .x86_64 + 1`. -/
def witnessBoundaryLitCode : NatCode :=
  .letBind 0 (.lit (maxSmallNat .x86_64 + 1)) (.ret 0)

/-- Mutant 4 (off-by-1 small-`Nat` threshold) is kernel-refuted: tags `2^63` as scalar word `1`
    (which decodes to `0`), breaking representation refinement at the LP64 boundary. -/
theorem mutantSmallBoundOffByOne_killed :
    ¬ NatLoweringSoundSpec .x86_64 (natRuntimeTableFull .x86_64) mutantLowerNatCodeOffByOne := by
  intro hsound
  have heval : evalNatCode NatSrcEnv.empty witnessBoundaryLitCode = .ok (.nat (maxSmallNat .x86_64 + 1)) := rfl
  obtain ⟨v, st', hrun, href, _, _⟩ :=
    hsound 8 NatSrcEnv.empty VarEnv.empty HeapState.empty witnessBoundaryLitCode
      (.nat (maxSmallNat .x86_64 + 1)) ⟨trivial, trivial⟩ heapIdsBounded_empty
      (envRefinesNatSrc_empty .x86_64 HeapState.empty) heval
  have hmut :
      evalCodeRt (natRuntimeTableFull .x86_64) 8 VarEnv.empty HeapState.empty
        (mutantLowerNatCodeOffByOne .x86_64 witnessBoundaryLitCode) =
      .ok (.u64 (tagSmallWord (maxSmallNat .x86_64 + 1)), HeapState.empty) := rfl
  rw [hmut] at hrun
  cases hrun
  have hdec := decodeNat_of_represents href
  have hdec0 : decodeNat .x86_64 HeapState.empty (.u64 (tagSmallWord (maxSmallNat .x86_64 + 1))) = .ok 0 := rfl
  rw [hdec0] at hdec
  cases hdec

end LeanNative.Proofs.H3.Nat
