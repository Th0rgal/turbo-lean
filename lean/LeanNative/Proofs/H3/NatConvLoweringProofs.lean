import LeanNative.Runtime.NatConvLowering
import LeanNative.Proofs.H3.NatConvSoundness

/-!
# H3.2-N2 conversion lowering proofs (`docs/H3_RUNTIME_OBJECTS.md` §3.1)

Forward simulation: the pure `evalNatConvCode` result refines the `evalCodeRt` result of the
lowered code on `natConvRuntimeTableFull`. The §3.1 witness `UInt64.ofNat (2^64 + 5)` (which
`Nat.toUInt64` unfolds to in LCNF) evaluates to `5`, and the saturating `of_nat` mutant fails
`NatConvLoweringSoundSpec` on it.

No `sorry`, no `native_decide`.
-/

namespace LeanNative.Proofs.H3.NatConv

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.Nat

/-! ## The LCNF classification is total and hits the table -/

theorem natConv_lcnf_supported (c : NatConv) :
    natConvSymOfLCNFName? c.lcnfName = some c.toSym ∧
    inNatConvRuntimeTable c.toSym.sym = true := by
  cases c <;> decide

theorem natConvLCNF_covers :
    NatConv.all.all (fun c => isSupportedNatConvLCNFName c.lcnfName) = true := by
  decide

theorem natConvLCNFTable_nodup : (natConvLCNFTable.map Prod.fst).Nodup := by
  decide

theorem natConvLCNFTable_in_runtime :
    natConvLCNFTable.all (fun p => inNatConvRuntimeTable p.2.sym) = true := by
  decide

theorem natConvLCNF_canonical_and_variants :
    natConvSymOfLCNFName? ``UInt64.ofNat = some .uint64OfNat ∧
    natConvSymOfLCNFName? ``UInt64.ofNatLT = some .uint64OfNat ∧
    natConvSymOfLCNFName? ``UInt64.toNat = some .uint64ToNat ∧
    natConvSymOfLCNFName? ``USize.ofNat = some .usizeOfNat ∧
    natConvSymOfLCNFName? ``USize.ofNatLT = some .usizeOfNat ∧
    natConvSymOfLCNFName? ``USize.ofNat32 = some .usizeOfNat ∧
    natConvSymOfLCNFName? ``USize.toNat = some .usizeToNat := by
  decide

theorem natConvLCNF_rejects_out_of_scope :
    isSupportedNatConvLCNFName ``Nat.toUInt64 = false ∧
    isSupportedNatConvLCNFName ``Nat.pow = false ∧
    isSupportedNatConvLCNFName ``UInt32.ofNat = false := by
  decide

/-! ## Refinement is monotone in the heap -/

theorem valRefinesNatConvSrc_mono {arch : TargetArch} {st st' : HeapState}
    (hext : HeapExtends st st') {sv : NatConvSrcVal arch} {v : Val}
    (hr : ValRefinesNatConvSrc arch st sv v) : ValRefinesNatConvSrc arch st' sv v := by
  cases sv with
  | nat n => exact valRepresentsNat_mono hext hr
  | uint _ => exact hr
  | usize _ => exact hr

theorem envRefinesNatConvSrc_mono {arch : TargetArch} {st st' : HeapState}
    (hext : HeapExtends st st') {senv : NatConvSrcEnv arch} {env : VarEnv}
    (href : EnvRefinesNatConvSrc arch st senv env) :
    EnvRefinesNatConvSrc arch st' senv env := by
  intro x sv hx
  obtain ⟨v, hv, hr⟩ := href x sv hx
  exact ⟨v, hv, valRefinesNatConvSrc_mono hext hr⟩

theorem envRefinesNatConvSrc_bind {arch : TargetArch} {st : HeapState}
    {senv : NatConvSrcEnv arch} {env : VarEnv}
    (href : EnvRefinesNatConvSrc arch st senv env) {x : VarId} {sv : NatConvSrcVal arch} {v : Val}
    (hr : ValRefinesNatConvSrc arch st sv v) :
    EnvRefinesNatConvSrc arch st (senv.bind x sv) (env.bind x v) := by
  intro y sy hy
  simp only [NatConvSrcEnv.bind, VarEnv.bind] at hy ⊢
  by_cases hxy : (y == x) = true
  · simp only [hxy, ↓reduceIte, Option.some.injEq] at hy ⊢
    exact ⟨v, rfl, hy.symm ▸ hr⟩
  · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hy ⊢
    exact href y sy hy

theorem envRefinesNatConvSrc_empty (arch : TargetArch) (st : HeapState) :
    EnvRefinesNatConvSrc arch st (NatConvSrcEnv.empty arch) VarEnv.empty := by
  intro x sv hx
  simp [NatConvSrcEnv.empty] at hx

theorem evalVarList_singleton {env : VarEnv} {x : VarId} {v : Val} (hv : env x = some v) :
    evalVarList env [x] = .ok [v] := by
  simp [evalVarList, hv]

/-! ## Expression lowering -/

theorem lowerNatConvExpr_sound {arch : TargetArch} {st : HeapState} {senv : NatConvSrcEnv arch}
    {env : VarEnv} (hb : HeapIdsBounded st) (href : EnvRefinesNatConvSrc arch st senv env)
    {rhs : NatConvExpr} {sv : NatConvSrcVal arch}
    (heval : evalNatConvExpr senv rhs = .ok sv) :
    ∃ v st',
      evalExprRt (natConvRuntimeTableFull arch) env st (lowerNatConvExpr arch rhs) = .ok (v, st') ∧
      ValRefinesNatConvSrc arch st' sv v ∧
      HeapExtends st st' ∧
      HeapIdsBounded st' := by
  cases rhs with
  | natLit n =>
    simp only [evalNatConvExpr, Except.ok.injEq] at heval
    subst heval
    by_cases hsmall : n ≤ maxSmallNat arch
    · refine ⟨.u64 (tagSmallWord n), st, ?_, ?_, heapExtends_refl st, hb⟩
      · simp [lowerNatConvExpr, hsmall, evalExprRt, evalExpr, evalScalarExpr]
      · simp [ValRefinesNatConvSrc, ValRepresentsNat, hsmall]
    · have hbig : n > maxSmallNat arch := Nat.lt_of_not_le hsmall
      obtain ⟨entry, hentry, hsem⟩ := natConvRuntimeTableFull_bigNatLitSym hbig
      refine ⟨(encodeNat arch st n).1, (encodeNat arch st n).2, ?_,
              encodeNat_represents hb n, encodeNat_extends hb n,
              encodeNat_preserves_bounded hb n⟩
      simp [lowerNatConvExpr, hsmall, evalExprRt, evalVarList, hentry, hsem]
  | uintLit w =>
    simp only [evalNatConvExpr, Except.ok.injEq] at heval
    subst heval
    exact ⟨.u64 w, st, by simp [lowerNatConvExpr, evalExprRt, evalExpr, evalScalarExpr],
            rfl, heapExtends_refl st, hb⟩
  | var x =>
    simp only [evalNatConvExpr] at heval
    cases hx : senv x with
    | none => simp [hx] at heval
    | some sy =>
      simp only [hx, Except.ok.injEq] at heval
      subst heval
      obtain ⟨v, hv, hr⟩ := href x sy hx
      exact ⟨v, st, by simp [lowerNatConvExpr, evalExprRt, evalExpr, evalScalarExpr, hv], hr,
              heapExtends_refl st, hb⟩
  | conv op x =>
    simp only [evalNatConvExpr] at heval
    cases hx : senv x with
    | none => simp [hx] at heval
    | some sy =>
      simp only [hx] at heval
      obtain ⟨vx, hvx, hrx⟩ := href x sy hx
      cases op with
      | toUInt64 =>
        cases sy with
        | nat n =>
          simp only [evalNatConv, Except.ok.injEq] at heval
          subst heval
          have hrun := rtUInt64OfNat_sound hrx
          refine ⟨.u64 n.toUInt64, st, ?_, rfl, heapExtends_refl st, hb⟩
          rw [lowerNatConvExpr, NatConv.toSym, evalExprRt, evalVarList_singleton hvx]
          rw [natConvRuntimeTableFull_conv, NatConvSym.entry]
          exact hrun
        | uint _ | usize _ => simp [evalNatConv] at heval
      | ofUInt64 =>
        cases sy with
        | uint w =>
          simp only [evalNatConv, Except.ok.injEq] at heval
          subst heval
          have hvx' : vx = .u64 w := hrx
          obtain ⟨v', st', hrun, hrep, hext, hb'⟩ := rtUInt64ToNat_sound hb w
          refine ⟨v', st', ?_, hrep, hext, hb'⟩
          rw [lowerNatConvExpr, NatConv.toSym, evalExprRt, evalVarList_singleton hvx, hvx']
          rw [natConvRuntimeTableFull_conv, NatConvSym.entry]
          exact hrun
        | nat _ | usize _ => simp [evalNatConv] at heval
      | toUSize =>
        cases sy with
        | nat n =>
          simp only [evalNatConv, Except.ok.injEq] at heval
          subst heval
          have hrun := rtUSizeOfNat_sound hrx
          refine ⟨.u64 (wordToNat (wordOfNat arch n)).toUInt64, st, ?_, rfl,
                  heapExtends_refl st, hb⟩
          rw [lowerNatConvExpr, NatConv.toSym, evalExprRt, evalVarList_singleton hvx]
          rw [natConvRuntimeTableFull_conv, NatConvSym.entry]
          exact hrun
        | uint _ | usize _ => simp [evalNatConv] at heval
      | ofUSize =>
        cases sy with
        | usize w =>
          simp only [evalNatConv, Except.ok.injEq] at heval
          subst heval
          have hvx' : vx = .u64 (wordToNat w).toUInt64 := hrx
          obtain ⟨v', st', hrun, hrep, hext, hb'⟩ := rtUSizeToNat_sound hb w
          refine ⟨v', st', ?_, hrep, hext, hb'⟩
          rw [lowerNatConvExpr, NatConv.toSym, evalExprRt, evalVarList_singleton hvx, hvx']
          rw [natConvRuntimeTableFull_conv, NatConvSym.entry]
          exact hrun
        | nat _ | uint _ => simp [evalNatConv] at heval

/-! ## Code lowering -/

theorem lowerNatConvCode_sound (arch : TargetArch) :
    NatConvLoweringSoundSpec arch (natConvRuntimeTableFull arch) lowerNatConvCode := by
  intro fuel senv env st c sv hb href heval
  induction c generalizing senv env st sv with
  | ret x =>
    simp only [evalNatConvCode] at heval
    cases hx : senv x with
    | none => simp [hx] at heval
    | some sy =>
      simp only [hx, Except.ok.injEq] at heval
      subst heval
      obtain ⟨v, hv, hr⟩ := href x sy hx
      exact ⟨v, st, by simp [lowerNatConvCode, evalCodeRt, hv], hr, heapExtends_refl st, hb⟩
  | letBind dst rhs k ih =>
    simp only [evalNatConvCode] at heval
    cases hrhs : evalNatConvExpr senv rhs with
    | error _ => simp [hrhs] at heval
    | ok sv1 =>
      rw [hrhs] at heval
      obtain ⟨v1, st1, he1, hr1, hext1, hb1⟩ := lowerNatConvExpr_sound hb href hrhs
      have href1 :=
        envRefinesNatConvSrc_bind (x := dst) (envRefinesNatConvSrc_mono hext1 href) hr1
      obtain ⟨v, st', he2, hr, hext2, hb'⟩ :=
        ih (senv.bind dst sv1) (env.bind dst v1) st1 sv hb1 href1 heval
      refine ⟨v, st', ?_, hr, heapExtends_trans hext1 hext2, hb'⟩
      simp [lowerNatConvCode, evalCodeRt, he1, he2]

/-! ## The §3.1 witness and the mutant -/

/-- `let w := Nat.toUInt64 (2^64 + 5); return w`, whose pure result is `5`. -/
def witnessWrapCode : NatConvCode :=
  .letBind 0 (.natLit (2 ^ 64 + 5)) (.letBind 1 (.conv .toUInt64 0) (.ret 1))

theorem witnessWrap_src (arch : TargetArch) :
    evalNatConvCode (NatConvSrcEnv.empty arch) witnessWrapCode = .ok (.uint 5) := by
  have h5 : (2 ^ 64 + 5).toUInt64 = 5 := by decide
  simp [witnessWrapCode, evalNatConvCode, evalNatConvExpr, evalNatConv, NatConvSrcEnv.bind, h5]

/-- `2^64 + 5` exceeds `maxSmallNat arch` on every supported word width (LP64 and ILP32). -/
private theorem witnessWrap_big (arch : TargetArch) : 2 ^ 64 + 5 > maxSmallNat arch := by
  cases h : arch.isILP32 <;> simp [maxSmallNat, sizeMax, sizeMod, wordBits, h]

/-- The saturating `of_nat` mutant fails `NatConvLoweringSoundSpec` on the §3.1 witness
    `UInt64.ofNat (2^64 + 5)`: the source evaluates to `5` whereas the mutant clamps to
    `2^64 - 1`. -/
theorem mutantOfNatSaturating_killed (arch : TargetArch) :
    ¬ NatConvLoweringSoundSpec arch (mutantTableOfNatSaturating arch) lowerNatConvCode := by
  intro hsound
  obtain ⟨v, st', hrun, href, _, _⟩ :=
    hsound 8 (NatConvSrcEnv.empty arch) VarEnv.empty HeapState.empty witnessWrapCode (.uint 5)
      heapIdsBounded_empty (envRefinesNatConvSrc_empty arch HeapState.empty) (witnessWrap_src arch)
  have hbig : 2 ^ 64 + 5 > maxSmallNat arch := witnessWrap_big arch
  have hnotSmall : ¬ (2 ^ 64 + 5 ≤ maxSmallNat arch) := Nat.not_le_of_gt hbig
  obtain ⟨eLit, heLit, hsemLit⟩ := natConvRuntimeTableFull_bigNatLitSym hbig
  have hneU64 : (bigNatLitSym (2 ^ 64 + 5) == NatConvSym.uint64OfNat.sym) = false :=
    beq_eq_false_iff_ne.mpr (Ne.symm (natConv_not_bigNatLitSym .uint64OfNat (2 ^ 64 + 5)))
  have hneUSize : (bigNatLitSym (2 ^ 64 + 5) == NatConvSym.usizeOfNat.sym) = false :=
    beq_eq_false_iff_ne.mpr (Ne.symm (natConv_not_bigNatLitSym .usizeOfNat (2 ^ 64 + 5)))
  have hmutLit : mutantTableOfNatSaturating arch (bigNatLitSym (2 ^ 64 + 5)) = some eLit := by
    simp [mutantTableOfNatSaturating, hneU64, hneUSize, heLit]
  let enc := encodeNat arch HeapState.empty (2 ^ 64 + 5)
  have hrep : ValRepresentsNat arch enc.2 enc.1 (2 ^ 64 + 5) :=
    encodeNat_represents (arch := arch) heapIdsBounded_empty (2 ^ 64 + 5)
  have hdec : decodeNat arch enc.2 enc.1 = .ok (2 ^ 64 + 5) := decodeNat_of_represents hrep
  have hstep1 :
      evalExprRt (mutantTableOfNatSaturating arch) VarEnv.empty HeapState.empty
        (lowerNatConvExpr arch (.natLit (2 ^ 64 + 5))) = .ok (enc.1, enc.2) := by
    simp only [lowerNatConvExpr, hnotSmall, ↓reduceIte, evalExprRt, evalVarList, hmutLit, hsemLit]
    rfl
  have hstep2 :
      evalExprRt (mutantTableOfNatSaturating arch) (VarEnv.empty.bind 0 enc.1) enc.2
        (lowerNatConvExpr arch (.conv .toUInt64 0)) =
      .ok (.u64 (min (2 ^ 64 + 5) (2 ^ 64 - 1)).toUInt64, enc.2) := by
    simp only [lowerNatConvExpr, NatConv.toSym, evalExprRt, evalVarList, VarEnv.bind, beq_self_eq_true,
      ↓reduceIte, mutantTableOfNatSaturating, rtUInt64OfNatSaturating, hdec, Except.map]
  have hmutRun :
      evalCodeRt (mutantTableOfNatSaturating arch) 8 VarEnv.empty HeapState.empty
        (lowerNatConvCode arch witnessWrapCode) =
      .ok (.u64 (min (2 ^ 64 + 5) (2 ^ 64 - 1)).toUInt64, enc.2) := by
    simp only [witnessWrapCode, lowerNatConvCode, evalCodeRt, hstep1, hstep2, VarEnv.bind,
      beq_self_eq_true, ↓reduceIte]
  rw [hmutRun, Except.ok.injEq, Prod.mk.injEq] at hrun
  have hv : v = .u64 5 := href
  rw [hv] at hrun
  have hEq : (min (2 ^ 64 + 5) (2 ^ 64 - 1)).toUInt64 = (5 : UInt64) := Val.u64.inj hrun.1
  exact (by decide : (min (2 ^ 64 + 5) (2 ^ 64 - 1)).toUInt64 ≠ (5 : UInt64)) hEq

end LeanNative.Proofs.H3.NatConv
