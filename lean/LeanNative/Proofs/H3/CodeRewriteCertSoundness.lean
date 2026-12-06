import LeanNative.Transform.CodeRewriteCert

/-!
# H3.5-P1a (Phase 3 Slice 1): Mechanized Soundness of `CodeRewriteCert`

Proves exact forward-simulation soundness (`CodeRefines`) against `Semantics/Eval.lean` and
`Semantics/Value.lean` for all three certified `LNIRCode` rules (`incMerge`, `immElide`,
`ctorProjFwd`), path-congruence (`applyAtPath_sound`), certificate replay (`replayCodeCert_sound`),
and fail-closed certified pass execution (`codeRewriteCertPassWith_sound`,
`runCodeRewriteCertCatalog_sound`), plus concrete non-vacuous witnesses and all 5 killed mutants
(M1–M5).
-/

namespace LeanNative.Proofs.H3.CodeRewriteCertSoundness

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Transform.CodeRewriteCert

/-! ## Private helper lemmas for `List`, `HeapState`, and `evalSeqLoop` -/

private theorem find?_filter_eq_of_pred {α : Type} (p q : α → Bool) (xs : List α)
    (himp : ∀ a, p a = true → q a = true) :
    (xs.filter q).find? p = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hq : q x with
    | true =>
      simp only [List.filter, hq, List.find?]
      cases hp : p x with
      | true => rfl
      | false => exact ih
    | false =>
      have hp : p x = false := by
        cases hpx : p x with
        | false => rfl
        | true =>
          have := himp x hpx
          rw [hq] at this
          contradiction
      simp only [List.filter, hq, List.find?, hp]
      exact ih

private theorem find?_filter_none_of_disjoint {α : Type} (p q : α → Bool) (xs : List α)
    (hdisj : ∀ a, p a = true → q a = false) :
    (xs.filter q).find? p = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hq : q x with
    | false =>
      simp only [List.filter, hq]
      exact ih
    | true =>
      have hp : p x = false := by
        cases hpx : p x with
        | false => rfl
        | true =>
          have := hdisj x hpx
          rw [hq] at this
          contradiction
      simp only [List.filter, hq, List.find?, hp]
      exact ih

private theorem filter_idem {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).filter p = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x with
    | true => simp [List.filter, hp, ih]
    | false => simp [List.filter, hp, ih]

private theorem setBufferExclusive_idem (bs : List ArrayBuffer) (bufId : Nat) (excl : Bool) :
    HeapState.setBufferExclusive (HeapState.setBufferExclusive bs bufId excl) bufId excl =
      HeapState.setBufferExclusive bs bufId excl := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold HeapState.setBufferExclusive at ih ⊢
    cases hb : (b.id == bufId) with
    | true => simp only [List.map, hb, ↓reduceIte, ih]
    | false => simp only [List.map, hb, Bool.false_eq_true, ↓reduceIte, ih]

private theorem findBuffer_setBufferExclusive_eq (bs : List ArrayBuffer) (bufId : Nat)
    (excl : Bool) (buf : ArrayBuffer)
    (hfind : bs.find? (fun b => b.id == bufId) = some buf) :
    (HeapState.setBufferExclusive bs bufId excl).find? (fun b => b.id == bufId) =
      some { buf with exclusive := excl } := by
  unfold HeapState.setBufferExclusive
  induction bs with
  | nil => simp [List.find?] at hfind
  | cons b bs ih =>
    simp only [List.find?] at hfind
    cases hb : (b.id == bufId) with
    | true =>
      rw [hb] at hfind
      injection hfind with hEq
      subst hEq
      simp [List.map, hb]
    | false =>
      rw [hb] at hfind
      simp only [List.map, hb, Bool.false_eq_true, ↓reduceIte, List.find?]
      exact ih hfind

private theorem getBufRefCount_pos (st : HeapState) (buf : ArrayBuffer) :
    0 < st.getBufRefCount buf := by
  unfold HeapState.getBufRefCount
  cases buf.exclusive with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.refCounts.find? (fun (isObj, id, _) => !isObj && id == buf.id) with
    | none => simp
    | some entry =>
      rcases entry with ⟨_, _, rc⟩
      exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_max_left 2 rc)

private theorem findBuffer_id_eq (bs : List ArrayBuffer) (bufId : Nat) (buf : ArrayBuffer)
    (hfind : bs.find? (fun b => b.id == bufId) = some buf) :
    buf.id = bufId := by
  induction bs with
  | nil => simp [List.find?] at hfind
  | cons b bs ih =>
    simp only [List.find?] at hfind
    cases hb : (b.id == bufId) with
    | true =>
      rw [hb] at hfind
      injection hfind with hEq
      subst hEq
      exact beq_iff_eq.mp hb
    | false =>
      rw [hb] at hfind
      exact ih hfind

private theorem evalSeqLoop_congr (count curIdx : Nat) (idxVar accVar : VarId)
    (accVal : Val) (env : VarEnv) (st : HeapState)
    (f1 f2 : VarEnv → HeapState → Except UBError (Val × HeapState))
    (hf : ∀ e s v s', f1 e s = .ok (v, s') → f2 e s = .ok (v, s'))
    (v : Val) (st' : HeapState)
    (hsrc : evalSeqLoop count curIdx idxVar accVar accVal env st f1 = .ok (v, st')) :
    evalSeqLoop count curIdx idxVar accVar accVal env st f2 = .ok (v, st') := by
  induction count generalizing curIdx accVal st with
  | zero =>
    simpa [evalSeqLoop] using hsrc
  | succ n ih =>
    simp only [evalSeqLoop] at hsrc ⊢
    cases hs : f1 ((env.bind idxVar (.u64 curIdx.toUInt64)).bind accVar accVal) st with
    | error err =>
      rw [hs] at hsrc
      contradiction
    | ok pair =>
      rcases pair with ⟨nextAcc, st1⟩
      rw [hs] at hsrc
      have hs2 := hf _ _ _ _ hs
      rw [hs2]
      exact ih (curIdx + 1) nextAcc st1 hsrc

private theorem seqFor_congr {idxVar loVar hiVar accVar accInit : VarId} {accTy : LNIRType}
    {b1 b2 k1 k2 : LNIRCode} (hb : CodeRefines b1 b2) (hk : CodeRefines k1 k2) :
    CodeRefines (.seqFor idxVar loVar hiVar accVar accInit accTy b1 k1)
                (.seqFor idxVar loVar hiVar accVar accInit accTy b2 k2) := by
  intro fuel env st v st' hsrc
  rw [evalCode] at hsrc ⊢
  cases hlo : env loVar with
  | none =>
    simp only [hlo] at hsrc
    contradiction
  | some vlo =>
    cases hhi : env hiVar with
    | none =>
      simp only [hlo, hhi] at hsrc
      contradiction
    | some vhi =>
      cases hini : env accInit with
      | none =>
        simp only [hlo, hhi, hini] at hsrc
        contradiction
      | some vini =>
        simp only [hlo, hhi, hini] at hsrc ⊢
        cases vlo with
        | u64 lo =>
          cases vhi with
          | u64 hi =>
            simp only at hsrc ⊢
            cases hloop : evalSeqLoop (hi.toNat - lo.toNat) lo.toNat idxVar accVar vini env st
                (fun stepEnv stepSt => evalCode fuel stepEnv stepSt b1) with
            | error err =>
              simp only [hloop] at hsrc
              contradiction
            | ok pair =>
              rcases pair with ⟨finalAcc, st1⟩
              simp only [hloop] at hsrc
              have hloop2 := evalSeqLoop_congr (hi.toNat - lo.toNat) lo.toNat idxVar accVar vini env st
                (fun stepEnv stepSt => evalCode fuel stepEnv stepSt b1)
                (fun stepEnv stepSt => evalCode fuel stepEnv stepSt b2)
                (fun e s val s' h => hb fuel e s val s' h) finalAcc st1 hloop
              simp only [hloop2]
              exact hk fuel (env.bind accVar finalAcc) st1 v st' hsrc
          | _ => contradiction
        | _ => contradiction

/-! ## Rule 0: `incMerge_sound` -/

private theorem incRefObj_merge (st : HeapState) (objId c1 c2 : Nat) :
    (match st.incRefObj objId c1 with
     | .ok st1 => st1.incRefObj objId c2
     | .error err => .error err) = st.incRefObj objId (c1 + c2) := by
  unfold HeapState.incRefObj
  by_cases hrc : st.getObjRefCount objId == 0
  · simp [hrc]
  · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
    cases c1 with
    | zero =>
      simp [hrc]
    | succ k1 =>
      cases c2 with
      | zero =>
        have hpos : (st.getObjRefCount objId + (k1 + 1) == 0) = false := by
          simp
        simp [HeapState.getObjRefCount]
      | succ k2 =>
        have hk1_nz : (k1 + 1 == 0) = false := by simp
        have hk2_nz : (k2 + 1 == 0) = false := by simp
        have hsum_nz : (k1 + 1 + (k2 + 1) == 0) = false := by simp
        simp only [hk1_nz, hsum_nz, Bool.false_eq_true, ↓reduceIte]
        have hget1 :
            ({ st with refCounts := (true, objId, st.getObjRefCount objId + (k1 + 1)) ::
                st.refCounts.filter (fun (isObj, id, _) => !isObj || id != objId) }.getObjRefCount objId) =
            st.getObjRefCount objId + (k1 + 1) := by
          unfold HeapState.getObjRefCount
          simp [List.find?]
        have hpos : (st.getObjRefCount objId + (k1 + 1) == 0) = false := by simp
        have hflt :
            (((true, objId, st.getObjRefCount objId + (k1 + 1)) ::
                st.refCounts.filter (fun (isObj, id, _) => !isObj || id != objId)).filter
              (fun (isObj, id, _) => !isObj || id != objId)) =
            st.refCounts.filter (fun (isObj, id, _) => !isObj || id != objId) := by
          simp only [List.filter, Bool.not_true, Bool.false_or, bne_self_eq_false]
          exact filter_idem _ _
        simp only [hget1, hpos, hk2_nz, Bool.false_eq_true, ↓reduceIte,
          hflt, Nat.add_assoc]

private theorem incRefBuf_merge (st : HeapState) (bufId c1 c2 : Nat) :
    (match st.incRefBuf bufId c1 with
     | .ok st1 => st1.incRefBuf bufId c2
     | .error err => .error err) = st.incRefBuf bufId (c1 + c2) := by
  unfold HeapState.incRefBuf
  cases hfind : st.findBuffer bufId with
  | none =>
    simp
  | some buf =>
    have hbid : buf.id = bufId := findBuffer_id_eq st.buffers bufId buf hfind
    have hrc_pos : 0 < st.getBufRefCount buf := getBufRefCount_pos st buf
    cases c1 with
    | zero =>
      simp [hfind]
    | succ k1 =>
      cases c2 with
      | zero =>
        have hfind1 :
            ({ st with
                buffers := HeapState.setBufferExclusive st.buffers bufId false
                refCounts :=
                  if st.getBufRefCount buf + (k1 + 1) ≤ 2 then
                    st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId)
                  else
                    (false, bufId, st.getBufRefCount buf + (k1 + 1)) ::
                      st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId) }.findBuffer bufId) =
            some { buf with exclusive := false } := by
          unfold HeapState.findBuffer
          exact findBuffer_setBufferExclusive_eq st.buffers bufId false buf hfind
        simp [hfind1]
      | succ k2 =>
        have hge3 : ¬ (st.getBufRefCount buf + (k1 + 1 + (k2 + 1)) ≤ 2) := by omega
        have hfind1 :
            (HeapState.setBufferExclusive st.buffers bufId false).find? (fun b => b.id == bufId) =
              some { buf with exclusive := false } :=
          findBuffer_setBufferExclusive_eq st.buffers bufId false buf hfind
        have hflt_refs :
            (st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId)).filter
              (fun (isObj, id, _) => isObj || id != bufId) =
            st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId) :=
          filter_idem _ _
        have hfind_none :
            (st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId)).find?
              (fun (isObj, id, _) => !isObj && id == bufId) = none := by
          apply find?_filter_none_of_disjoint
          intro a ha
          rcases a with ⟨isObj, id, rc⟩
          cases isObj with
          | true => simp at ha
          | false =>
            simp only [Bool.not_false, Bool.true_and] at ha
            simp [bne, ha]
        have hbuf_idem := setBufferExclusive_idem st.buffers bufId false
        have hk1_nz : (k1 + 1 == 0) = false := by simp
        have hk2_nz : (k2 + 1 == 0) = false := by simp
        have hsum_nz : (k1 + 1 + (k2 + 1) == 0) = false := by simp
        by_cases hle : st.getBufRefCount buf + (k1 + 1) ≤ 2
        · have hrc1_eq2 : st.getBufRefCount buf + (k1 + 1) = 2 := by omega
          have hge3' : ¬ (2 + (k2 + 1) ≤ 2) := by omega
          have hadd2 : 2 + (k2 + 1) = st.getBufRefCount buf + (k1 + 1 + (k2 + 1)) := by omega
          have hget1 :
              ({ st with
                  buffers := HeapState.setBufferExclusive st.buffers bufId false
                  refCounts := st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId) }.getBufRefCount
                { buf with exclusive := false }) = 2 := by
            unfold HeapState.getBufRefCount
            simp only [Bool.false_eq_true, ↓reduceIte, hbid, hfind_none]
          simp only [hk1_nz, hsum_nz, Bool.false_eq_true, ↓reduceIte, hle, hge3]
          simp only [HeapState.findBuffer, hfind1, hk2_nz,
            Bool.false_eq_true, ↓reduceIte, hget1, hflt_refs, hbuf_idem, hadd2, hge3]
        · have hrc1_ge3 : 2 ≤ st.getBufRefCount buf + (k1 + 1) := by omega
          have hge3'' : ¬ (st.getBufRefCount buf + (k1 + (1 + (k2 + 1))) ≤ 2) := by omega
          have hget1_gen : ∀ rc : Nat, 2 ≤ rc →
              ({ st with
                  buffers := HeapState.setBufferExclusive st.buffers bufId false
                  refCounts := (false, bufId, rc) ::
                    st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId) }.getBufRefCount
                { buf with exclusive := false }) = rc := by
            intro rc hrc2
            unfold HeapState.getBufRefCount
            simp only [Bool.false_eq_true, ↓reduceIte, hbid, List.find?, Bool.not_false,
              Bool.true_and, beq_self_eq_true]
            exact Nat.max_eq_right hrc2
          have hget1 := hget1_gen (st.getBufRefCount buf + (k1 + 1)) hrc1_ge3
          have hflt2 :
              (((false, bufId, st.getBufRefCount buf + (k1 + 1)) ::
                  st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId)).filter
                (fun (isObj, id, _) => isObj || id != bufId)) =
              st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId) := by
            simp only [List.filter, Bool.false_or, bne_self_eq_false]
            exact hflt_refs
          simp only [hk1_nz, hsum_nz, Bool.false_eq_true, ↓reduceIte, hle, hge3]
          simp only [HeapState.findBuffer, hfind1, hk2_nz,
            Bool.false_eq_true, ↓reduceIte, hget1, hflt2, hbuf_idem, Nat.add_assoc, hge3'']

private theorem evalIncRef_merge (st : HeapState) (env : VarEnv) (v : VarId) (c1 c2 : Nat) :
    (match st.evalIncRef env v c1 with
     | .ok st1 => st1.evalIncRef env v c2
     | .error err => .error err) = st.evalIncRef env v (c1 + c2) := by
  unfold HeapState.evalIncRef
  cases h : env v with
  | none => rfl
  | some val =>
    cases val with
    | sarrayId bufId => exact incRefBuf_merge st bufId c1 c2
    | objPtr objId => exact incRefObj_merge st objId c1 c2
    | _ => rfl

/-- Rule 0 soundness (`incMerge`): merging adjacent `incRef` instructions on the same variable
    refines `evalCode` with exact `HeapState` equality. -/
theorem incMerge_sound (c c' : LNIRCode) (h : applyIncMerge c = some c') :
    CodeRefines c c' := by
  cases c with
  | incRef v c1 k =>
    cases k with
    | incRef w c2 k2 =>
      simp only [applyIncMerge] at h
      split at h
      · rename_i hvw
        have hEq : v = w := beq_iff_eq.mp hvw
        subst hEq
        injection h with hc'
        subst hc'
        intro fuel env st val st' hsrc
        simp only [evalCode] at hsrc ⊢
        have hm := evalIncRef_merge st env v c1 c2
        cases h1 : st.evalIncRef env v c1 with
        | error err =>
          simp only [h1] at hsrc
          contradiction
        | ok st1 =>
          simp only [h1] at hsrc hm
          cases h2 : st1.evalIncRef env v c2 with
          | error err =>
            simp only [h2] at hsrc
            contradiction
          | ok st2 =>
            simp only [h2] at hsrc hm
            rw [← hm]
            exact hsrc
      · contradiction
    | _ => simp [applyIncMerge] at h
  | _ => simp [applyIncMerge] at h

/-! ## Rule 1: `immElide_sound` -/

/-- A runtime `Val` that is never a heap-allocated object pointer or `sarray` buffer. -/
private def isImmediateVal : Val → Bool
  | .objPtr _ | .sarrayId _ => false
  | _ => true

private theorem evalIncRef_of_imm (st : HeapState) (env : VarEnv) (v : VarId) (c : Nat)
    (val : Val) (hv : env v = some val) (himm : isImmediateVal val = true) :
    st.evalIncRef env v c = .ok st := by
  unfold HeapState.evalIncRef
  rw [hv]
  cases val with
  | objPtr _ => simp [isImmediateVal] at himm
  | sarrayId _ => simp [isImmediateVal] at himm
  | _ => rfl

private theorem evalDecRef_of_imm (st : HeapState) (env : VarEnv) (v : VarId) (c : Nat)
    (val : Val) (hv : env v = some val) (himm : isImmediateVal val = true) :
    st.evalDecRef env v c = .ok st := by
  unfold HeapState.evalDecRef
  rw [hv]
  cases val with
  | objPtr _ => simp [isImmediateVal] at himm
  | sarrayId _ => simp [isImmediateVal] at himm
  | _ => rfl

private theorem evalUnaryOp_isImm (op : UnaryOp) (v res : Val)
    (h : evalUnaryOp op v = .ok res) : isImmediateVal res = true := by
  cases op with
  | not =>
    cases v with
    | bool _ | u64 _ | u256 _ =>
      simp only [evalUnaryOp] at h
      injection h with heq
      subst heq
      rfl
    | _ => dsimp only [evalUnaryOp] at h; contradiction
  | neg =>
    cases v with
    | u64 _ | u256 _ =>
      simp only [evalUnaryOp] at h
      injection h with heq
      subst heq
      rfl
    | _ => dsimp only [evalUnaryOp] at h; contradiction
  | clz256 =>
    cases v with
    | u64 _ | u256 _ =>
      simp only [evalUnaryOp] at h
      injection h with heq
      subst heq
      rfl
    | _ => dsimp only [evalUnaryOp] at h; contradiction

private theorem evalBinOp_eq_isImm (v1 v2 res : Val) (h : evalBinOp .eq v1 v2 = .ok res) :
    isImmediateVal res = true := by
  cases v1 <;> cases v2
  all_goals cases h
  all_goals rfl

private theorem evalBinOp_lt_isImm (v1 v2 res : Val) (h : evalBinOp .lt v1 v2 = .ok res) :
    isImmediateVal res = true := by
  cases v1 <;> cases v2
  all_goals cases h
  all_goals rfl

private theorem evalBinOp_le_isImm (v1 v2 res : Val) (h : evalBinOp .le v1 v2 = .ok res) :
    isImmediateVal res = true := by
  cases v1 <;> cases v2
  all_goals cases h
  all_goals rfl

private theorem evalScalarExpr_isPureImm (env : VarEnv) (se : ScalarExpr) (val : Val)
    (hp : isPureImmScalarExpr se = true) (he : evalScalarExpr env se = .ok val) :
    isImmediateVal val = true := by
  cases se with
  | constU64 _ =>
    simp [evalScalarExpr] at he
    subst he
    rfl
  | constBool _ =>
    simp [evalScalarExpr] at he
    subst he
    rfl
  | unaryOp op arg =>
    simp only [evalScalarExpr] at he
    cases ha : evalScalarExpr env arg with
    | error _ => simp only [ha] at he; contradiction
    | ok w =>
      simp only [ha] at he
      exact evalUnaryOp_isImm op w val he
  | binOp op lhs rhs =>
    simp only [evalScalarExpr] at he
    cases hl : evalScalarExpr env lhs with
    | error _ => simp only [hl] at he; contradiction
    | ok w1 =>
      cases hr : evalScalarExpr env rhs with
      | error _ => simp only [hl, hr] at he; contradiction
      | ok w2 =>
        simp only [hl, hr] at he
        cases op with
        | eq => exact evalBinOp_eq_isImm w1 w2 val he
        | lt => exact evalBinOp_lt_isImm w1 w2 val he
        | le => exact evalBinOp_le_isImm w1 w2 val he
        | _ => simp [isPureImmScalarExpr] at hp
  | _ => simp [isPureImmScalarExpr] at hp

private theorem evalExpr_isStaticImmBinding (env : VarEnv) (st : HeapState)
    (ty : LNIRType) (rhs : LNIRExpr) (val : Val) (st' : HeapState)
    (hs : isStaticImmBinding ty rhs = true)
    (he : evalExpr env st rhs = .ok (val, st')) :
    isImmediateVal val = true := by
  cases rhs with
  | allocCtor tag objs scalars =>
    cases objs with
    | cons _ _ => simp [isStaticImmBinding] at hs
    | nil =>
      cases scalars with
      | cons _ _ => simp [isStaticImmBinding] at hs
      | nil =>
        simp [evalExpr, evalVarList] at he
        rcases he with ⟨rfl, _⟩
        rfl
  | scalar se =>
    simp only [isStaticImmBinding, Bool.and_eq_true] at hs
    simp only [evalExpr] at he
    cases hse : evalScalarExpr env se with
    | error _ => simp only [hse] at he; contradiction
    | ok w =>
      simp only [hse] at he
      injection he with hpair
      injection hpair with hv _
      subst hv
      exact evalScalarExpr_isPureImm env se w hs.2 hse
  | isExclusive ov =>
    simp only [evalExpr] at he
    cases hov : env ov with
    | none => simp only [hov] at he; contradiction
    | some ovVal =>
      simp only [hov] at he
      cases ovVal with
      | sarrayId bid =>
        cases hb : st.findBuffer bid with
        | none => simp only [hb] at he; contradiction
        | some buf =>
          simp only [hb] at he
          injection he with hp
          injection hp with hv _
          subst hv
          rfl
      | objPtr oid =>
        by_cases hrc : (st.getObjRefCount oid == 0) = true
        · simp [hrc] at he
        · simp [hrc] at he
          rcases he with ⟨rfl, _⟩
          rfl
      | _ =>
        injection he with hp
        injection hp with hv _
        subst hv
        rfl
  | _ => simp [isStaticImmBinding] at hs

private theorem varEnv_bind_ne (env : VarEnv) (dst v : VarId) (w : Val)
    (hne : (dst == v) = false) :
    (env.bind dst w) v = env v := by
  unfold VarEnv.bind
  have hne' : (v == dst) = false := by
    cases hv : (v == dst) with
    | false => rfl
    | true =>
      have heq : v = dst := beq_iff_eq.mp hv
      subst heq
      simp at hne
  simp [hne']

private theorem elideImmRcIn_sound (v : VarId) (val : Val) (himm : isImmediateVal val = true)
    (body : LNIRCode) :
    ∀ fuel env st res st',
      env v = some val →
      evalCode fuel env st body = .ok (res, st') →
      evalCode fuel env st (elideImmRcIn v body).1 = .ok (res, st') := by
  induction body with
  | incRef w cnt k ih =>
    intro fuel env st res st' hv hsrc
    simp only [elideImmRcIn]
    cases hwv : (w == v) with
    | true =>
      have heq : w = v := beq_iff_eq.mp hwv
      subst heq
      simp only [evalCode, evalIncRef_of_imm st env w cnt val hv himm] at hsrc
      exact ih fuel env st res st' hv hsrc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalCode] at hsrc ⊢
      cases hinc : st.evalIncRef env w cnt with
      | error _ => simp only [hinc] at hsrc; contradiction
      | ok st1 =>
        simp only [hinc] at hsrc
        exact ih fuel env st1 res st' hv hsrc
  | decRef w cnt k ih =>
    intro fuel env st res st' hv hsrc
    simp only [elideImmRcIn]
    cases hwv : (w == v) with
    | true =>
      have heq : w = v := beq_iff_eq.mp hwv
      subst heq
      simp only [evalCode, evalDecRef_of_imm st env w cnt val hv himm] at hsrc
      exact ih fuel env st res st' hv hsrc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalCode] at hsrc ⊢
      cases hdec : st.evalDecRef env w cnt with
      | error _ => simp only [hdec] at hsrc; contradiction
      | ok st1 =>
        simp only [hdec] at hsrc
        exact ih fuel env st1 res st' hv hsrc
  | letBind dst ty rhs k ih =>
    intro fuel env st res st' hv hsrc
    simp only [elideImmRcIn]
    cases hdv : (dst == v) with
    | true =>
      simpa [hdv] using hsrc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalCode] at hsrc ⊢
      cases he : evalExpr env st rhs with
      | error _ => simp only [he] at hsrc; contradiction
      | ok pair =>
        rcases pair with ⟨w, st1⟩
        simp only [he] at hsrc
        have hv' : (env.bind dst w) v = some val := by
          rw [varEnv_bind_ne env dst v w hdv]
          exact hv
        exact ih fuel (env.bind dst w) st1 res st' hv' hsrc
  | rawStore p i x ety k ih =>
    intro fuel env st res st' hv hsrc
    simp only [elideImmRcIn, evalCode] at hsrc ⊢
    cases hp : env p with
    | none => simp only [hp] at hsrc; contradiction
    | some pval =>
      cases hi : env i with
      | none => simp only [hp, hi] at hsrc; contradiction
      | some ival =>
        cases hx : env x with
        | none => simp only [hp, hi, hx] at hsrc; contradiction
        | some xval =>
          simp only [hp, hi, hx] at hsrc ⊢
          cases pval with
          | rawPtrId bid | sarrayId bid =>
            cases ival with
            | u64 idx =>
              cases xval with
              | u64 xv =>
                simp only at hsrc ⊢
                cases hw : st.writeElemExclusive bid idx.toNat (maskElemVal ety xv) with
                | error _ => simp only [hw] at hsrc; contradiction
                | ok st1 =>
                  simp only [hw] at hsrc
                  exact ih fuel env st1 res st' hv hsrc
              | _ => contradiction
            | _ => contradiction
          | _ => contradiction
  | ite cond t e iht ihe =>
    intro fuel env st res st' hv hsrc
    simp only [elideImmRcIn, evalCode] at hsrc ⊢
    cases hc : env cond with
    | none => rw [hc] at hsrc; contradiction
    | some cval =>
      rw [hc] at hsrc
      cases cval with
      | bool b =>
        cases b with
        | true => exact iht fuel env st res st' hv hsrc
        | false => exact ihe fuel env st res st' hv hsrc
      | u64 n =>
        simp only at hsrc ⊢
        by_cases hn : (n != 0) = true
        · rw [ite_eq_left hn] at hsrc ⊢
          exact iht fuel env st res st' hv hsrc
        · rw [ite_eq_right hn] at hsrc ⊢
          exact ihe fuel env st res st' hv hsrc
      | u256 w =>
        simp only at hsrc ⊢
        by_cases hw : (w != UInt256.zero) = true
        · rw [ite_eq_left hw] at hsrc ⊢
          exact iht fuel env st res st' hv hsrc
        · rw [ite_eq_right hw] at hsrc ⊢
          exact ihe fuel env st res st' hv hsrc
      | _ => contradiction
  | seqFor idx lo hi acc ini ty body k ihb ihk =>
    intro fuel env st res st' hv hsrc
    simp only [elideImmRcIn, evalCode] at hsrc ⊢
    cases hlo : env lo with
    | none => simp only [hlo] at hsrc; contradiction
    | some vlo =>
      cases hhi : env hi with
      | none => simp only [hlo, hhi] at hsrc; contradiction
      | some vhi =>
        cases hini : env ini with
        | none => simp only [hlo, hhi, hini] at hsrc; contradiction
        | some vini =>
          simp only [hlo, hhi, hini] at hsrc ⊢
          cases vlo with
          | u64 loVal =>
            cases vhi with
            | u64 hiVal =>
              simp only at hsrc ⊢
              have hstep : ∀ curIdx accV s vOut sOut,
                  evalCode fuel ((env.bind idx (.u64 curIdx)).bind acc accV) s body = .ok (vOut, sOut) →
                  evalCode fuel ((env.bind idx (.u64 curIdx)).bind acc accV) s
                    (if (idx == v || acc == v) = true then (body, false) else elideImmRcIn v body).1 = .ok (vOut, sOut) := by
                intro curIdx accV s vOut sOut hstep0
                cases hia : (idx == v || acc == v) with
                | true => simpa using hstep0
                | false =>
                  simp only [Bool.or_eq_false_iff] at hia
                  have hv1 : ((env.bind idx (.u64 curIdx)).bind acc accV) v = some val := by
                    rw [varEnv_bind_ne _ acc v accV hia.2]
                    rw [varEnv_bind_ne _ idx v (.u64 curIdx) hia.1]
                    exact hv
                  exact ihb fuel _ s vOut sOut hv1 hstep0
              cases hloop : evalSeqLoop (hiVal.toNat - loVal.toNat) loVal.toNat idx acc vini env st
                  (fun stepEnv stepSt => evalCode fuel stepEnv stepSt body) with
              | error _ => simp only [hloop] at hsrc; contradiction
              | ok pair =>
                rcases pair with ⟨finalAcc, st1⟩
                simp only [hloop] at hsrc
                have hloop2 : evalSeqLoop (hiVal.toNat - loVal.toNat) loVal.toNat idx acc vini env st
                    (fun stepEnv stepSt => evalCode fuel stepEnv stepSt
                      (if (idx == v || acc == v) = true then (body, false) else elideImmRcIn v body).1) =
                    .ok (finalAcc, st1) := by
                  have hgen : ∀ n ci aV s0 rV s1,
                      evalSeqLoop n ci idx acc aV env s0 (fun se ss => evalCode fuel se ss body) = .ok (rV, s1) →
                      evalSeqLoop n ci idx acc aV env s0
                        (fun se ss => evalCode fuel se ss
                          (if (idx == v || acc == v) = true then (body, false) else elideImmRcIn v body).1) = .ok (rV, s1) := by
                    intro n
                    induction n with
                    | zero =>
                      intro ci aV s0 rV s1 h0
                      simpa [evalSeqLoop] using h0
                    | succ m ihm =>
                      intro ci aV s0 rV s1 h0
                      simp only [evalSeqLoop] at h0 ⊢
                      cases hst0 : evalCode fuel ((env.bind idx (.u64 ci.toUInt64)).bind acc aV) s0 body with
                      | error _ => simp only [hst0] at h0; contradiction
                      | ok p =>
                        rcases p with ⟨nAcc, sMid⟩
                        simp only [hst0] at h0
                        rw [hstep ci.toUInt64 aV s0 nAcc sMid hst0]
                        exact ihm (ci + 1) nAcc sMid rV s1 h0
                  exact hgen _ _ _ _ _ _ hloop
                simp only [hloop2]
                cases hav : (acc == v) with
                | true => simpa using hsrc
                | false =>
                  have hv' : (env.bind acc finalAcc) v = some val := by
                    rw [varEnv_bind_ne env acc v finalAcc hav]
                    exact hv
                  exact ihk fuel (env.bind acc finalAcc) st1 res st' hv' hsrc
            | _ => contradiction
          | _ => contradiction
  | parFor out len ins ety kern k ih =>
    intro fuel env st res st' hv hsrc
    simp only [elideImmRcIn]
    cases hov : (out == v) with
    | true => simpa [hov] using hsrc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalCode] at hsrc ⊢
      cases hp : evalParFor fuel env st len ins kern ety with
      | error _ => rw [hp] at hsrc; contradiction
      | ok pair =>
        rcases pair with ⟨outVal, st1⟩
        rw [hp] at hsrc
        have hv' : (env.bind out outVal) v = some val := by
          rw [varEnv_bind_ne env out v outVal hov]
          exact hv
        exact ih fuel (env.bind out outVal) st1 res st' hv' hsrc
  | ret x =>
    intro fuel env st res st' _ hsrc
    exact hsrc
  | unreachable =>
    intro fuel env st res st' _ hsrc
    exact hsrc

/-- Rule 1 soundness (`immElide`): eliding unshadowed `incRef`/`decRef` on a statically bound
    immediate variable (`allocCtor tag [] []` or narrow immediate scalar) refines `evalCode`. -/
theorem immElide_sound (c c' : LNIRCode) (h : applyImmElide c = some c') :
    CodeRefines c c' := by
  cases c with
  | letBind v ty rhs body =>
    simp only [applyImmElide] at h
    split at h
    · rename_i hs
      split at h
      · injection h with hc'
        subst hc'
        intro fuel env st res st' hsrc
        simp only [evalCode] at hsrc ⊢
        cases he : evalExpr env st rhs with
        | error _ => rw [he] at hsrc; contradiction
        | ok pair =>
          rcases pair with ⟨val, st1⟩
          rw [he] at hsrc
          have himm := evalExpr_isStaticImmBinding env st ty rhs val st1 hs he
          have hv : (env.bind v val) v = some val := by
            simp [VarEnv.bind]
          exact elideImmRcIn_sound v val himm body fuel (env.bind v val) st1 res st' hv hsrc
      · contradiction
    · contradiction
  | _ => simp [applyImmElide] at h

/-! ## Rule 2: `ctorProjFwd_sound` -/

/-- Invariant capturing that heap object `objId` (allocated at `allocCtor`) still has its exact
    initial `objFields` and `scalarFields` whenever it remains present in `st.heapObjs`. -/
private structure HeapObjUnchanged (st : HeapState) (objId : Nat)
    (objVals scalarVals : List Val) : Prop where
  leNextId : objId ≤ st.nextId
  fieldsEq : ∀ o, st.findHeapObj objId = some o →
    o.objFields = objVals ∧ o.scalarFields = scalarVals

private theorem heapObjUnchanged_allocHeapCtor (st : HeapState) (tag : Nat)
    (objVals scalarVals : List Val) :
    let (objId, st1) := st.allocHeapCtor tag objVals scalarVals
    HeapObjUnchanged st1 objId objVals scalarVals := by
  unfold HeapState.allocHeapCtor
  refine ⟨Nat.le_refl _, ?_⟩
  intro o ho
  unfold HeapState.findHeapObj at ho
  simp only [List.find?, beq_self_eq_true] at ho
  injection ho with hEq
  subst hEq
  exact ⟨rfl, rfl⟩

private theorem heapObjUnchanged_filter_ne_id (st st' : HeapState) (objId dropId : Nat)
    (objVals scalarVals : List Val)
    (hinv : HeapObjUnchanged st objId objVals scalarVals)
    (hnid : st.nextId ≤ st'.nextId)
    (hobjs : st'.heapObjs = st.heapObjs.filter (fun o => o.id != dropId)) :
    HeapObjUnchanged st' objId objVals scalarVals := by
  refine ⟨Nat.le_trans hinv.leNextId hnid, ?_⟩
  intro o ho
  unfold HeapState.findHeapObj at ho
  rw [hobjs] at ho
  by_cases hEq : objId = dropId
  · subst hEq
    have hnone : (st.heapObjs.filter (fun x => x.id != objId)).find? (fun x => x.id == objId) = none := by
      apply find?_filter_none_of_disjoint
      intro x hx
      simp [bne, hx]
    rw [hnone] at ho
    contradiction
  · have hsame :
        (st.heapObjs.filter (fun x => x.id != dropId)).find? (fun x => x.id == objId) =
          st.heapObjs.find? (fun x => x.id == objId) := by
      apply find?_filter_eq_of_pred
      intro x hx
      have hxo : x.id = objId := beq_iff_eq.mp hx
      simp [hxo, hEq]
    rw [hsame] at ho
    exact hinv.fieldsEq o ho

private theorem heapObjUnchanged_allocFresh (st : HeapState) (objId tag : Nat)
    (objVals scalarVals newObjs newScalars : List Val)
    (hinv : HeapObjUnchanged st objId objVals scalarVals) :
    HeapObjUnchanged (st.allocHeapCtor tag newObjs newScalars).2 objId objVals scalarVals := by
  have hle : objId ≤ st.nextId := hinv.leNextId
  unfold HeapState.allocHeapCtor
  have hne : (st.nextId + 1 == objId) = false := by
    have : st.nextId + 1 ≠ objId := by omega
    simp [this]
  refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_⟩
  intro o ho
  unfold HeapState.findHeapObj at ho
  simp only [List.find?, hne] at ho
  have hsub := heapObjUnchanged_filter_ne_id st
    { st with nextId := st.nextId + 1, heapObjs := st.heapObjs.filter (fun x => x.id != st.nextId + 1) }
    objId (st.nextId + 1) objVals scalarVals hinv (Nat.le_succ _) rfl
  exact hsub.fieldsEq o ho

private theorem heapObjUnchanged_setObjRc (st : HeapState) (objId targetId rc : Nat)
    (objVals scalarVals : List Val)
    (hinv : HeapObjUnchanged st objId objVals scalarVals) :
    HeapObjUnchanged (st.setObjRc targetId rc) objId objVals scalarVals := by
  unfold HeapState.setObjRc
  split
  · exact heapObjUnchanged_filter_ne_id st _ objId targetId objVals scalarVals hinv (Nat.le_refl _) rfl
  · exact ⟨hinv.leNextId, hinv.fieldsEq⟩

private theorem heapObjUnchanged_decRefBuf (st st' : HeapState) (objId bufId cnt : Nat)
    (objVals scalarVals : List Val)
    (hinv : HeapObjUnchanged st objId objVals scalarVals)
    (h : st.decRefBuf bufId cnt = .ok st') :
    HeapObjUnchanged st' objId objVals scalarVals := by
  unfold HeapState.decRefBuf at h
  cases hfb : st.findBuffer bufId with
  | none => simp only [hfb] at h; contradiction
  | some buf =>
    simp only [hfb] at h
    split at h
    · injection h with hs; subst hs; exact ⟨hinv.leNextId, hinv.fieldsEq⟩
    · split at h
      · contradiction
      · split at h
        · injection h with hs; subst hs; exact ⟨hinv.leNextId, hinv.fieldsEq⟩
        · split at h
          · injection h with hs; subst hs; exact ⟨hinv.leNextId, hinv.fieldsEq⟩
          · split at h
            · injection h with hs; subst hs; exact ⟨hinv.leNextId, hinv.fieldsEq⟩
            · injection h with hs; subst hs; exact ⟨hinv.leNextId, hinv.fieldsEq⟩

private theorem heapObjUnchanged_decRefValsFuel_strong (fuel : Nat) :
    ∀ k ≤ fuel, ∀ st st' vs objId objVals scalarVals,
      HeapObjUnchanged st objId objVals scalarVals →
      HeapState.decRefValsFuel k st vs = .ok st' →
      HeapObjUnchanged st' objId objVals scalarVals := by
  induction fuel with
  | zero =>
    intro k hk st st' vs objId objVals scalarVals hinv h
    have hk0 : k = 0 := by omega
    subst hk0
    cases vs with
    | nil =>
      simp [HeapState.decRefValsFuel] at h
      subst h
      exact hinv
    | cons _ _ => simp [HeapState.decRefValsFuel] at h
  | succ n ih =>
    intro k hk st st' vs objId objVals scalarVals hinv h
    cases k with
    | zero =>
      cases vs with
      | nil =>
        simp [HeapState.decRefValsFuel] at h
        subst h
        exact hinv
      | cons _ _ => simp [HeapState.decRefValsFuel] at h
    | succ f =>
      cases vs with
      | nil =>
        simp [HeapState.decRefValsFuel] at h
        subst h
        exact hinv
      | cons v rest =>
        unfold HeapState.decRefValsFuel at h
        dsimp only at h
        cases v with
        | objPtr o =>
          dsimp only at h
          by_cases hrc0 : (st.getObjRefCount o == 0) = true
          · simp [hrc0] at h
          · simp only [hrc0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hrc1 : (st.getObjRefCount o == 1) = true
            · simp only [hrc1, ↓reduceIte] at h
              cases f with
              | zero => simp at h
              | succ f2 =>
                exact ih f2 (by omega) (st.setObjRc o 0) st' _ objId objVals scalarVals
                  (heapObjUnchanged_setObjRc st objId o 0 objVals scalarVals hinv) h
            · simp only [hrc1, Bool.false_eq_true, ↓reduceIte] at h
              exact ih f (by omega) (st.setObjRc o (st.getObjRefCount o - 1)) st' rest objId objVals scalarVals
                (heapObjUnchanged_setObjRc st objId o _ objVals scalarVals hinv) h
        | sarrayId b =>
          cases hd : st.decRefBuf b 1 with
          | error _ => simp [hd, Except.bind] at h
          | ok st1 =>
            simp only [hd, Except.bind] at h
            exact ih f (by omega) st1 st' rest objId objVals scalarVals
              (heapObjUnchanged_decRefBuf st st1 objId b 1 objVals scalarVals hinv hd) h
        | tuple ts =>
          dsimp only at h
          by_cases ho : (Val.tuple ts).owns = true
          · simp [ho] at h
          · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
            exact ih f (by omega) st st' rest objId objVals scalarVals hinv h
        | _ => exact ih f (by omega) st st' rest objId objVals scalarVals hinv h

private theorem heapObjUnchanged_evalIncRef (st st' : HeapState) (env : VarEnv)
    (w : VarId) (cnt objId : Nat) (objVals scalarVals : List Val)
    (hinv : HeapObjUnchanged st objId objVals scalarVals)
    (h : st.evalIncRef env w cnt = .ok st') :
    HeapObjUnchanged st' objId objVals scalarVals := by
  unfold HeapState.evalIncRef at h
  cases hw : env w with
  | none => simp only [hw] at h; contradiction
  | some val =>
    simp only [hw] at h
    cases val with
    | sarrayId bid =>
      unfold HeapState.incRefBuf at h
      cases hfb : st.findBuffer bid with
      | none => simp only [hfb] at h; contradiction
      | some buf =>
        simp only [hfb] at h
        split at h
        · injection h with hs; subst hs; exact ⟨hinv.leNextId, hinv.fieldsEq⟩
        · injection h with hs; subst hs; exact ⟨hinv.leNextId, hinv.fieldsEq⟩
    | objPtr oid =>
      unfold HeapState.incRefObj at h
      dsimp only at h
      by_cases hrc0 : (st.getObjRefCount oid == 0) = true
      · simp [hrc0] at h
      · simp only [hrc0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hc0 : (cnt == 0) = true
        · simp only [hc0, ↓reduceIte] at h
          injection h with hs
          subst hs
          exact hinv
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h
          injection h with hs
          subst hs
          exact ⟨hinv.leNextId, hinv.fieldsEq⟩
    | _ =>
      injection h with hs
      subst hs
      exact hinv

private theorem heapObjUnchanged_evalDecRef (st st' : HeapState) (env : VarEnv)
    (w : VarId) (cnt objId : Nat) (objVals scalarVals : List Val)
    (hinv : HeapObjUnchanged st objId objVals scalarVals)
    (h : st.evalDecRef env w cnt = .ok st') :
    HeapObjUnchanged st' objId objVals scalarVals := by
  unfold HeapState.evalDecRef at h
  cases hw : env w with
  | none => simp only [hw] at h; contradiction
  | some val =>
    simp only [hw] at h
    cases val with
    | sarrayId bid =>
      exact heapObjUnchanged_decRefBuf st st' objId bid cnt objVals scalarVals hinv h
    | objPtr oid =>
      unfold HeapState.decRefObj HeapState.decRefObjFuel at h
      dsimp only at h
      by_cases hbad : (st.getObjRefCount oid == 0 || cnt > st.getObjRefCount oid) = true
      · simp [hbad] at h
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hc0 : (cnt == 0) = true
        · simp only [hc0, ↓reduceIte] at h
          injection h with hs
          subst hs
          exact hinv
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlt : cnt < st.getObjRefCount oid
          · simp only [hlt, ↓reduceIte] at h
            injection h with hs
            subst hs
            exact heapObjUnchanged_setObjRc st objId oid _ objVals scalarVals hinv
          · simp only [hlt, ↓reduceIte] at h
            exact heapObjUnchanged_decRefValsFuel_strong st.releaseFuelBound st.releaseFuelBound
              (Nat.le_refl _) (st.setObjRc oid 1) st' [.objPtr oid] objId objVals scalarVals
              (heapObjUnchanged_setObjRc st objId oid 1 objVals scalarVals hinv) h
    | _ =>
      injection h with hs
      subst hs
      exact hinv

private theorem heapObjUnchanged_ensureExclusive (st st' : HeapState) (bid objId : Nat)
    (objVals scalarVals : List Val)
    (hinv : HeapObjUnchanged st objId objVals scalarVals)
    (h : st.ensureExclusive bid = .ok st') :
    HeapObjUnchanged st' objId objVals scalarVals := by
  unfold HeapState.ensureExclusive at h
  cases hfb : st.findBuffer bid with
  | none => simp only [hfb] at h; contradiction
  | some _ =>
    simp only [hfb] at h
    injection h with hs
    subst hs
    exact ⟨hinv.leNextId, hinv.fieldsEq⟩

private theorem heapObjUnchanged_writeElemExclusive (st st' : HeapState) (bid idx : Nat)
    (val : UInt64) (objId : Nat) (objVals scalarVals : List Val)
    (hinv : HeapObjUnchanged st objId objVals scalarVals)
    (h : st.writeElemExclusive bid idx val = .ok st') :
    HeapObjUnchanged st' objId objVals scalarVals := by
  unfold HeapState.writeElemExclusive at h
  cases hfb : st.findBuffer bid with
  | none => simp only [hfb] at h; contradiction
  | some buf =>
    simp only [hfb] at h
    split at h
    · contradiction
    · split at h
      · injection h with hs
        subst hs
        exact ⟨hinv.leNextId, hinv.fieldsEq⟩
      · contradiction

private theorem heapObjUnchanged_evalCtorGet (env : VarEnv) (st st' : HeapState)
    (cv : VarId) (idx : Nat) (isObj : Bool) (v : Val) (objId : Nat)
    (objVals scalarVals : List Val)
    (hinv : HeapObjUnchanged st objId objVals scalarVals)
    (h : evalCtorGet env st cv idx isObj = .ok (v, st')) :
    HeapObjUnchanged st' objId objVals scalarVals := by
  unfold evalCtorGet at h
  cases hcv : env cv with
  | none => simp only [hcv] at h; contradiction
  | some cval =>
    simp only [hcv] at h
    cases cval with
    | objPtr oid =>
      cases hlo : st.liveHeapObj oid with
      | error _ => simp [hlo, Except.bind] at h
      | ok o =>
        simp only [hlo, Except.bind] at h
        split at h
        · injection h with hp
          injection hp with _ hs
          subst hs
          exact hinv
        · contradiction
    | tuple ts =>
      cases ts with
      | nil => contradiction
      | cons _ rest =>
        simp only at h
        split at h
        · injection h with hp
          injection hp with _ hs
          subst hs
          exact hinv
        · contradiction
    | _ => contradiction

private theorem heapObjUnchanged_evalReadOnlyExpr (env : VarEnv) (st st' : HeapState)
    (e : LNIRExpr) (v : Val) (objId : Nat) (objVals scalarVals : List Val)
    (hro : isReadOnlyForCtorFwd e = true)
    (hinv : HeapObjUnchanged st objId objVals scalarVals)
    (h : evalExpr env st e = .ok (v, st')) :
    HeapObjUnchanged st' objId objVals scalarVals := by
  cases e with
  | scalar se =>
    simp only [evalExpr] at h
    cases hs : evalScalarExpr env se with
    | error _ => rw [hs] at h; contradiction
    | ok w =>
      rw [hs] at h
      injection h with hp
      injection hp with _ hst
      subst hst
      exact hinv
  | constU256 _ =>
    injection h with hp
    injection hp with _ hst
    subst hst
    exact hinv
  | mulDivDown a b d | mulDivUp a b d =>
    simp only [evalExpr] at h
    cases ha : env a with
    | none => rw [ha] at h; contradiction
    | some va =>
      cases hb : env b with
      | none => rw [ha, hb] at h; contradiction
      | some vb =>
        cases hd : env d with
        | none => rw [ha, hb, hd] at h; contradiction
        | some vd =>
          rw [ha, hb, hd] at h
          cases ha2 : va.toU256? with
          | none => simp [ha2] at h
          | some a2 =>
            cases hb2 : vb.toU256? with
            | none => simp [ha2, hb2] at h
            | some b2 =>
              cases hd2 : vd.toU256? with
              | none => simp [ha2, hb2, hd2] at h
              | some d2 =>
                simp only [ha2, hb2, hd2] at h
                split at h
                · contradiction
                · split at h
                  · injection h with hp
                    injection hp with _ hst
                    subst hst
                    exact hinv
                  · contradiction
  | storageLoad m s =>
    simp only [evalExpr] at h
    cases hm : env m with
    | none => simp only [hm] at h; contradiction
    | some vm =>
      cases hs : env s with
      | none => simp only [hm, hs] at h; contradiction
      | some vs =>
        simp only [hm, hs] at h
        cases vm with
        | storageMapId mid =>
          cases hvs : vs.toU256? with
          | none => simp [hvs] at h
          | some sl =>
            simp only [hvs] at h
            injection h with hp
            injection hp with _ hst
            subst hst
            exact hinv
        | _ => contradiction
  | storageStore m s x =>
    simp only [evalExpr] at h
    cases hm : env m with
    | none => simp only [hm] at h; contradiction
    | some vm =>
      cases hs : env s with
      | none => simp only [hm, hs] at h; contradiction
      | some vs =>
        cases hx : env x with
        | none => simp only [hm, hs, hx] at h; contradiction
        | some vx =>
          simp only [hm, hs, hx] at h
          cases vm with
          | storageMapId mid =>
            cases hvs : vs.toU256? with
            | none => simp [hvs] at h
            | some sl =>
              cases hvx : vx.toU256? with
              | none => simp [hvs, hvx] at h
              | some xv =>
                simp only [hvs, hvx] at h
                injection h with hp; injection hp with _ hst; subst hst
                unfold HeapState.storageStore
                cases st.storageMaps.find? (fun m => m.id == mid) with
                | some _ => exact ⟨hinv.leNextId, hinv.fieldsEq⟩
                | none => exact ⟨hinv.leNextId, hinv.fieldsEq⟩
          | _ => contradiction
  | mkTuple fs =>
    simp only [evalExpr] at h
    cases hf : evalVarList env fs with
    | error _ => simp only [hf] at h; contradiction
    | ok _ =>
      simp only [hf] at h
      injection h with hp
      injection hp with _ hst
      subst hst
      exact hinv
  | projTuple tv idx =>
    simp only [evalExpr] at h
    cases ht : env tv with
    | none => simp only [ht] at h; contradiction
    | some vt =>
      simp only [ht] at h
      cases vt with
      | tuple vs =>
        cases hg : vs[idx]? with
        | none => simp only [hg] at h; contradiction
        | some _ =>
          simp only [hg] at h
          injection h with hp
          injection hp with _ hst
          subst hst
          exact hinv
      | _ => contradiction
  | allocCtor tag ofs sfs =>
    simp only [evalExpr] at h
    cases ho : evalVarList env ofs with
    | error _ => simp only [ho] at h; contradiction
    | ok ovs =>
      cases hs : evalVarList env sfs with
      | error _ => simp only [ho, hs] at h; contradiction
      | ok svs =>
        simp only [ho, hs] at h
        split at h
        · injection h with hp
          injection hp with _ hst
          subst hst
          exact hinv
        · split at h
          · contradiction
          · injection h with hp; injection hp with _ hst; subst hst
            exact heapObjUnchanged_allocFresh st objId tag objVals scalarVals ovs svs hinv
  | ctorGetObj cv idx =>
    exact heapObjUnchanged_evalCtorGet env st st' cv idx true v objId objVals scalarVals hinv h
  | ctorGetScalar cv idx _ =>
    exact heapObjUnchanged_evalCtorGet env st st' cv idx false v objId objVals scalarVals hinv h
  | isExclusive ov =>
    simp only [evalExpr] at h
    cases hov : env ov with
    | none => simp only [hov] at h; contradiction
    | some vov =>
      simp only [hov] at h
      cases vov with
      | sarrayId bid =>
        cases hfb : st.findBuffer bid with
        | none => simp only [hfb] at h; contradiction
        | some _ =>
          simp only [hfb] at h
          injection h with hp
          injection hp with _ hst
          subst hst
          exact hinv
      | objPtr oid =>
        by_cases hrc : (st.getObjRefCount oid == 0) = true
        · simp [hrc] at h
        · simp [hrc] at h
          rcases h with ⟨_, rfl⟩
          exact hinv
      | _ =>
        injection h with hp
        injection hp with _ hst
        subst hst
        exact hinv
  | sarrayLen av =>
    simp only [evalExpr] at h
    cases hav : env av with
    | none => simp only [hav] at h; contradiction
    | some vav =>
      simp only [hav] at h
      cases vav with
      | sarrayId bid =>
        cases hfb : st.findBuffer bid with
        | none => simp only [hfb] at h; contradiction
        | some _ =>
          simp only [hfb] at h
          injection h with hp
          injection hp with _ hst
          subst hst
          exact hinv
      | _ => contradiction
  | sarrayDataPtr av _ =>
    simp only [evalExpr] at h
    cases hav : env av with
    | none => simp only [hav] at h; contradiction
    | some vav =>
      simp only [hav] at h
      cases vav with
      | sarrayId bid =>
        cases hfb : st.findBuffer bid with
        | none => simp only [hfb] at h; contradiction
        | some buf =>
          simp only [hfb] at h
          cases hex : buf.exclusive with
          | false => simp [hex] at h
          | true => simp [hex] at h; rcases h with ⟨_, rfl⟩; exact hinv
      | rawPtrId _ =>
        injection h with hp
        injection hp with _ hst
        subst hst
        exact hinv
      | _ => contradiction
  | sarrayEnsureExclusive av _ =>
    simp only [evalExpr] at h
    cases hav : env av with
    | none => simp only [hav] at h; contradiction
    | some vav =>
      simp only [hav] at h
      cases vav with
      | sarrayId bid =>
        cases hee : st.ensureExclusive bid with
        | error _ => simp only [hee] at h; contradiction
        | ok st1 =>
          simp only [hee] at h
          injection h with hp; injection hp with _ hst; subst hst
          exact heapObjUnchanged_ensureExclusive st st1 bid objId objVals scalarVals hinv hee
      | _ => contradiction
  | sarrayGet av iv _ =>
    simp only [evalExpr] at h
    cases hav : env av with
    | none => simp only [hav] at h; contradiction
    | some vav =>
      cases hiv : env iv with
      | none => simp only [hav, hiv] at h; contradiction
      | some viv =>
        simp only [hav, hiv] at h
        cases vav with
        | sarrayId bid =>
          cases viv with
          | u64 idx =>
            cases hr : st.readElem bid idx.toNat with
            | error _ => simp only [hr] at h; contradiction
            | ok _ =>
              simp only [hr] at h
              injection h with hp
              injection hp with _ hst
              subst hst
              exact hinv
          | _ => contradiction
        | _ => contradiction
  | rawLoad av iv _ =>
    simp only [evalExpr] at h
    cases hav : env av with
    | none => simp only [hav] at h; contradiction
    | some vav =>
      cases hiv : env iv with
      | none => simp only [hav, hiv] at h; contradiction
      | some viv =>
        simp only [hav, hiv] at h
        cases vav with
        | sarrayId bid | rawPtrId bid =>
          cases viv with
          | u64 idx =>
            cases hr : st.readElem bid idx.toNat with
            | error _ => simp only [hr] at h; contradiction
            | ok _ =>
              simp only [hr] at h
              injection h with hp
              injection hp with _ hst
              subst hst
              exact hinv
          | _ => contradiction
        | _ => contradiction
  | sarraySet av iv vv ety =>
    simp only [evalExpr] at h
    cases hav : env av with
    | none => simp only [hav] at h; contradiction
    | some vav =>
      cases hiv : env iv with
      | none => simp only [hav, hiv] at h; contradiction
      | some viv =>
        cases hvv : env vv with
        | none => simp only [hav, hiv, hvv] at h; contradiction
        | some vvv =>
          simp only [hav, hiv, hvv] at h
          cases vav with
          | sarrayId bid =>
            cases viv with
            | u64 idx =>
              cases vvv with
              | u64 xv =>
                cases hee : st.ensureExclusive bid with
                | error _ => simp only [hee] at h; contradiction
                | ok st1 =>
                  simp only [hee] at h
                  cases hwe : st1.writeElemExclusive bid idx.toNat (maskElemVal ety xv) with
                  | error _ => simp only [hwe] at h; contradiction
                  | ok st2 =>
                    simp only [hwe] at h
                    injection h with hp; injection hp with _ hst; subst hst
                    have h1 := heapObjUnchanged_ensureExclusive st st1 bid objId objVals scalarVals hinv hee
                    exact heapObjUnchanged_writeElemExclusive st1 st2 bid idx.toNat _ objId objVals scalarVals h1 hwe
              | _ => contradiction
            | _ => contradiction
          | _ => contradiction
  | boxScalar x _ | unboxScalar x _ =>
    simp only [evalExpr] at h
    cases hx : env x with
    | none => simp only [hx] at h; contradiction
    | some _ =>
      simp only [hx] at h
      injection h with hp
      injection hp with _ hst
      subst hst
      exact hinv
  | call fnName args _ isExt =>
    simp only [isReadOnlyForCtorFwd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hro
    have hnotext : isExt = false := by
      cases isExt with
      | false => rfl
      | true => simp at hro
    subst hnotext
    cases ha : evalVarList env args with
    | error _ => simp [evalExpr, ha] at h
    | ok vals =>
      rcases hro.2 with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
      · -- lean_native_box_u64
        simp only [evalExpr, ha] at h
        cases vals with
        | cons _ rest =>
          cases rest with
          | nil =>
            injection h with hp
            injection hp with _ hst
            subst hst
            exact hinv
          | cons _ _ => simp at h
        | nil => simp at h
      · -- lean_native_unbox_u64
        simp only [evalExpr, ha] at h
        cases vals with
        | cons _ rest =>
          cases rest with
          | nil =>
            injection h with hp
            injection hp with _ hst
            subst hst
            exact hinv
          | cons _ _ => simp at h
        | nil => simp at h
      · -- lean_native_ensure_exclusive
        simp only [evalExpr, ha] at h
        cases vals with
        | cons x rest =>
          cases rest with
          | nil =>
            cases x with
            | sarrayId bid =>
              cases hee : st.ensureExclusive bid with
              | error _ => simp [hee] at h
              | ok st1 =>
                simp only [hee] at h
                injection h with hp; injection hp with _ hst; subst hst
                exact heapObjUnchanged_ensureExclusive st st1 bid objId objVals scalarVals hinv hee
            | _ =>
              injection h with hp
              injection hp with _ hst
              subst hst
              exact hinv
          | cons _ _ => simp at h
        | nil => simp at h
      · -- lean_native_sarray_len
        simp only [evalExpr, ha] at h
        cases vals with
        | cons x rest =>
          cases rest with
          | nil =>
            cases x with
            | sarrayId bid =>
              cases hfb : st.findBuffer bid with
              | none => simp [hfb] at h
              | some _ =>
                simp only [hfb] at h
                injection h with hp
                injection hp with _ hst
                subst hst
                exact hinv
            | _ => simp at h
          | cons _ _ => simp at h
        | nil => simp at h
      · -- lean_mark_mt
        simp [evalExpr, ha] at h
        cases vals with
        | cons x rest =>
          cases rest with
          | nil =>
            cases x with
            | sarrayId bid =>
              cases hfb : st.findBuffer bid with
              | none => simp [hfb] at h
              | some _ => simp [hfb] at h; rcases h with ⟨_, rfl⟩; exact hinv
            | objPtr oid =>
              by_cases hrc : st.getObjRefCount oid = 0
              · simp [hrc] at h
              · simp [hrc] at h; rcases h with ⟨_, rfl⟩; exact hinv
            | _ => simp at h; rcases h with ⟨_, rfl⟩; exact hinv
          | cons _ _ => simp at h
        | nil => simp at h
      · -- lean_native_ctor_tag
        simp [evalExpr, ha] at h
        cases vals with
        | cons x rest =>
          cases rest with
          | nil =>
            cases x with
            | objPtr oid =>
              cases hlo : st.liveHeapObj oid with
              | error _ => simp [hlo, Except.map] at h
              | ok o => simp [hlo, Except.map] at h; rcases h with ⟨_, rfl⟩; exact hinv
            | u64 _ | bool _ => simp at h; rcases h with ⟨_, rfl⟩; exact hinv
            | tuple ts =>
              cases ts with
              | cons hd _ =>
                cases hd with
                | u64 _ => simp at h; rcases h with ⟨_, rfl⟩; exact hinv
                | _ => simp at h
              | nil => simp at h
            | _ => simp at h
          | cons _ _ => simp at h
        | nil => simp at h
      · -- lean_native_dec_box
        simp [evalExpr, ha] at h
        cases vals with
        | nil => simp at h
        | cons _ rest =>
          cases rest with
          | nil =>
            simp at h
            rcases h with ⟨_, rfl⟩
            exact hinv
          | cons _ _ => simp at h

private theorem evalVarList_getElem? (env : VarEnv) (xs : List VarId) (vs : List Val)
    (he : evalVarList env xs = .ok vs) (idx : Nat) (x : VarId)
    (hget : xs[idx]? = some x) :
    ∃ v, vs[idx]? = some v ∧ env x = some v := by
  induction xs generalizing vs idx with
  | nil => simp at hget
  | cons a rest ih =>
    simp only [evalVarList] at he
    cases ha : env a with
    | none => rw [ha] at he; contradiction
    | some va =>
      cases hrest : evalVarList env rest with
      | error _ => rw [ha, hrest] at he; contradiction
      | ok vrest =>
        rw [ha, hrest] at he
        injection he with hvs
        subst hvs
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero] at hget ⊢
          injection hget with hax
          subst hax
          exact ⟨va, rfl, ha⟩
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at hget ⊢
          exact ih vrest hrest idx' hget

private theorem fwdCtorProjIn_sound (c : VarId) (objId : Nat)
    (objs scalars : List VarId) (objVals scalarVals : List Val) (env0 : VarEnv)
    (hobjs : evalVarList env0 objs = .ok objVals)
    (hscalars : evalVarList env0 scalars = .ok scalarVals)
    (body : LNIRCode) :
    ∀ fuel env st shadowed res stFinal,
      env c = some (.objPtr objId) →
      HeapObjUnchanged st objId objVals scalarVals →
      (∀ x, shadowed.contains x = false → env x = env0 x) →
      evalCode fuel env st body = .ok (res, stFinal) →
      evalCode fuel env st (fwdCtorProjIn c objs scalars shadowed body).1 = .ok (res, stFinal) := by
  induction body with
  | letBind dst ty rhs k ih =>
    intro fuel env st shadowed res stFinal hc hinv hsh hsrc
    simp only [evalCode] at hsrc
    cases he : evalExpr env st rhs with
    | error _ => rw [he] at hsrc; contradiction
    | ok pair =>
      rcases pair with ⟨w, st1⟩
      rw [he] at hsrc
      -- First prove the rewritten RHS evaluates to the exact same `(w, st1)`
      have hrhs' :
          evalExpr env st (fwdCtorProjRhs c objs scalars shadowed rhs).1 = .ok (w, st1) := by
        unfold fwdCtorProjRhs
        cases rhs with
        | ctorGetObj cv idx =>
          by_cases hcv : (cv == c) = true
          · simp only [hcv, ↓reduceIte]
            cases hget : objs[idx]? with
            | none => simpa [hget] using he
            | some fv =>
              cases hsf : shadowed.contains fv with
              | true =>
                simp only [hsf, ↓reduceIte]
                exact he
              | false =>
                have hce : cv = c := beq_iff_eq.mp hcv
                subst hce
                obtain ⟨v0, hv0, henv0⟩ := evalVarList_getElem? env0 objs objVals hobjs idx fv hget
                simp only [evalExpr, evalCtorGet, hc] at he
                cases hlo : st.liveHeapObj objId with
                | error _ => simp [hlo, Except.bind] at he
                | ok o =>
                  simp only [hlo, Except.bind] at he
                  unfold HeapState.liveHeapObj at hlo
                  split at hlo
                  · contradiction
                  · cases hfo : st.findHeapObj objId with
                    | none => simp only [hfo] at hlo; contradiction
                    | some o' =>
                      simp only [hfo] at hlo
                      injection hlo with hoo
                      subst hoo
                      have hfields := (hinv.fieldsEq o' hfo).1
                      simp only [↓reduceIte, hfields, hv0] at he
                      injection he with hpair
                      injection hpair with hvw hst1
                      subst hvw
                      subst hst1
                      simp only [hsf, Bool.false_eq_true, ↓reduceIte, evalExpr, evalScalarExpr,
                        hsh fv hsf, henv0]
          · simp only [hcv, Bool.false_eq_true, ↓reduceIte]
            exact he
        | ctorGetScalar cv idx sty =>
          by_cases hcv : (cv == c) = true
          · simp only [hcv, ↓reduceIte]
            cases hget : scalars[idx]? with
            | none => simpa [hget] using he
            | some fv =>
              cases hsf : shadowed.contains fv with
              | true =>
                simp only [hsf, ↓reduceIte]
                exact he
              | false =>
                have hce : cv = c := beq_iff_eq.mp hcv
                subst hce
                obtain ⟨v0, hv0, henv0⟩ := evalVarList_getElem? env0 scalars scalarVals hscalars idx fv hget
                simp only [evalExpr, evalCtorGet, hc] at he
                cases hlo : st.liveHeapObj objId with
                | error _ => simp [hlo, Except.bind] at he
                | ok o =>
                  simp only [hlo, Except.bind] at he
                  unfold HeapState.liveHeapObj at hlo
                  split at hlo
                  · contradiction
                  · cases hfo : st.findHeapObj objId with
                    | none => simp only [hfo] at hlo; contradiction
                    | some o' =>
                      simp only [hfo] at hlo
                      injection hlo with hoo
                      subst hoo
                      have hfields := (hinv.fieldsEq o' hfo).2
                      simp only [Bool.false_eq_true, ↓reduceIte, hfields, hv0] at he
                      injection he with hpair
                      injection hpair with hvw hst1
                      subst hvw
                      subst hst1
                      simp only [hsf, Bool.false_eq_true, ↓reduceIte, evalExpr, evalScalarExpr,
                        hsh fv hsf, henv0]
          · simp only [hcv, Bool.false_eq_true, ↓reduceIte]
            exact he
        | _ => exact he
      -- Now split on whether `fwdCtorProjIn` recurses into `k`
      simp only [fwdCtorProjIn]
      by_cases hstop : (dst == c || !isReadOnlyForCtorFwd rhs) = true
      · simp only [hstop, ↓reduceIte, evalCode, hrhs']
        exact hsrc
      · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hstop
        have hdc : (dst == c) = false := by
          cases h : (dst == c) with
          | false => rfl
          | true => exact absurd h hstop.1
        have hro : isReadOnlyForCtorFwd rhs = true := by
          cases h : isReadOnlyForCtorFwd rhs with
          | true => rfl
          | false => exact absurd h hstop.2
        have hstop_f : (dst == c || !isReadOnlyForCtorFwd rhs) = false := by
          simp [hdc, hro]
        simp only [hstop_f, Bool.false_eq_true, ↓reduceIte, evalCode, hrhs']
        have hc' : (env.bind dst w) c = some (.objPtr objId) := by
          rw [varEnv_bind_ne env dst c w hdc]
          exact hc
        have hinv1 := heapObjUnchanged_evalReadOnlyExpr env st st1 rhs w objId objVals scalarVals hro hinv he
        have hsh' : ∀ x, (dst :: shadowed).contains x = false → (env.bind dst w) x = env0 x := by
          intro x hx
          simp only [List.contains_cons, Bool.or_eq_false_iff] at hx
          have hdx : (dst == x) = false := by
            cases h : (dst == x) with
            | false => rfl
            | true =>
              have hEq := beq_iff_eq.mp h
              subst hEq
              simp at hx
          rw [varEnv_bind_ne env dst x w hdx]
          exact hsh x hx.2
        exact ih fuel (env.bind dst w) st1 (dst :: shadowed) res stFinal hc' hinv1 hsh' hsrc
  | incRef w cnt k ih =>
    intro fuel env st shadowed res stFinal hc hinv hsh hsrc
    simp only [fwdCtorProjIn, evalCode] at hsrc ⊢
    cases hinc : st.evalIncRef env w cnt with
    | error _ => simp only [hinc] at hsrc; contradiction
    | ok st1 =>
      simp only [hinc] at hsrc
      have hinv1 := heapObjUnchanged_evalIncRef st st1 env w cnt objId objVals scalarVals hinv hinc
      exact ih fuel env st1 shadowed res stFinal hc hinv1 hsh hsrc
  | decRef w cnt k ih =>
    intro fuel env st shadowed res stFinal hc hinv hsh hsrc
    simp only [fwdCtorProjIn]
    cases hwc : (w == c) with
    | true => simpa [hwc] using hsrc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalCode] at hsrc ⊢
      cases hdec : st.evalDecRef env w cnt with
      | error _ => simp only [hdec] at hsrc; contradiction
      | ok st1 =>
        simp only [hdec] at hsrc
        have hinv1 := heapObjUnchanged_evalDecRef st st1 env w cnt objId objVals scalarVals hinv hdec
        exact ih fuel env st1 shadowed res stFinal hc hinv1 hsh hsrc
  | rawStore p i x ety k ih =>
    intro fuel env st shadowed res stFinal hc hinv hsh hsrc
    simp only [fwdCtorProjIn, evalCode] at hsrc ⊢
    cases hp : env p with
    | none => simp only [hp] at hsrc; contradiction
    | some pval =>
      cases hi : env i with
      | none => simp only [hp, hi] at hsrc; contradiction
      | some ival =>
        cases hx : env x with
        | none => simp only [hp, hi, hx] at hsrc; contradiction
        | some xval =>
          simp only [hp, hi, hx] at hsrc ⊢
          cases pval with
          | rawPtrId bid | sarrayId bid =>
            cases ival with
            | u64 idx =>
              cases xval with
              | u64 xv =>
                simp only at hsrc ⊢
                cases hw : st.writeElemExclusive bid idx.toNat (maskElemVal ety xv) with
                | error _ => simp only [hw] at hsrc; contradiction
                | ok st1 =>
                  simp only [hw] at hsrc
                  have hinv1 := heapObjUnchanged_writeElemExclusive st st1 bid idx.toNat _ objId objVals scalarVals hinv hw
                  exact ih fuel env st1 shadowed res stFinal hc hinv1 hsh hsrc
              | _ => contradiction
            | _ => contradiction
          | _ => contradiction
  | ite cond t e iht ihe =>
    intro fuel env st shadowed res stFinal hc hinv hsh hsrc
    simp only [fwdCtorProjIn, evalCode] at hsrc ⊢
    cases hco : env cond with
    | none => rw [hco] at hsrc; contradiction
    | some cval =>
      rw [hco] at hsrc
      cases cval with
      | bool b =>
        cases b with
        | true => exact iht fuel env st shadowed res stFinal hc hinv hsh hsrc
        | false => exact ihe fuel env st shadowed res stFinal hc hinv hsh hsrc
      | u64 n =>
        simp only at hsrc ⊢
        by_cases hn : (n != 0) = true
        · rw [ite_eq_left hn] at hsrc ⊢
          exact iht fuel env st shadowed res stFinal hc hinv hsh hsrc
        · rw [ite_eq_right hn] at hsrc ⊢
          exact ihe fuel env st shadowed res stFinal hc hinv hsh hsrc
      | u256 w =>
        simp only at hsrc ⊢
        by_cases hw : (w != UInt256.zero) = true
        · rw [ite_eq_left hw] at hsrc ⊢
          exact iht fuel env st shadowed res stFinal hc hinv hsh hsrc
        · rw [ite_eq_right hw] at hsrc ⊢
          exact ihe fuel env st shadowed res stFinal hc hinv hsh hsrc
      | _ => contradiction
  | seqFor _ _ _ _ _ _ _ _ =>
    intro fuel env st shadowed res stFinal _ _ _ hsrc
    exact hsrc
  | parFor _ _ _ _ _ _ =>
    intro fuel env st shadowed res stFinal _ _ _ hsrc
    exact hsrc
  | ret _ =>
    intro fuel env st shadowed res stFinal _ _ _ hsrc
    exact hsrc
  | unreachable =>
    intro fuel env st shadowed res stFinal _ _ _ hsrc
    exact hsrc

/-- Rule 2 soundness (`ctorProjFwd`): forwarding unshadowed `ctorGetObj`/`ctorGetScalar` reads of
    a freshly allocated constructor before any mutation or rebind refines `evalCode`. -/
theorem ctorProjFwd_sound (c c' : LNIRCode) (h : applyCtorProjFwd c = some c') :
    CodeRefines c c' := by
  cases c with
  | letBind cv ty rhs body =>
    cases rhs with
    | allocCtor tag objs scalars =>
      simp only [applyCtorProjFwd] at h
      split at h
      · contradiction
      · rename_i hne
        split at h
        · injection h with hc'
          subst hc'
          intro fuel env st res stFinal hsrc
          simp only [evalCode] at hsrc ⊢
          cases ho : evalVarList env objs with
          | error _ => simp [evalExpr, ho] at hsrc
          | ok objVals =>
            cases hs : evalVarList env scalars with
            | error _ => simp [evalExpr, ho, hs] at hsrc
            | ok scalarVals =>
              have hne_vals : (objVals.isEmpty && scalarVals.isEmpty) = false := by
                cases objs with
                | nil =>
                  cases scalars with
                  | nil => simp at hne
                  | cons s ss =>
                    simp only [evalVarList] at hs
                    cases hes : env s with
                    | none => simp only [hes] at hs; contradiction
                    | some _ =>
                      cases hss : evalVarList env ss with
                      | error _ => simp only [hes, hss] at hs; contradiction
                      | ok _ =>
                        simp only [hes, hss] at hs
                        injection hs with hsEq
                        subst hsEq
                        simp
                | cons o os =>
                  simp only [evalVarList] at ho
                  cases heo : env o with
                  | none => simp only [heo] at ho; contradiction
                  | some _ =>
                    cases hos : evalVarList env os with
                    | error _ => simp only [heo, hos] at ho; contradiction
                    | ok _ =>
                      simp only [heo, hos] at ho
                      injection ho with hoEq
                      subst hoEq
                      simp
              simp only [evalExpr, ho, hs, hne_vals, Bool.false_eq_true, ↓reduceIte] at hsrc ⊢
              by_cases hwf : objVals.all Val.wfField = true
              · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsrc ⊢
                have hinv := heapObjUnchanged_allocHeapCtor st tag objVals scalarVals
                have hc : (env.bind cv (.objPtr (st.allocHeapCtor tag objVals scalarVals).1)) cv =
                    some (.objPtr (st.allocHeapCtor tag objVals scalarVals).1) := by
                  simp [VarEnv.bind]
                have hsh : ∀ x, ([cv] : List VarId).contains x = false →
                    (env.bind cv (.objPtr (st.allocHeapCtor tag objVals scalarVals).1)) x = env x := by
                  intro x hx
                  simp only [List.contains_cons, List.contains_nil, Bool.or_false] at hx
                  have hcx : (cv == x) = false := by
                    cases h1 : (cv == x) with
                    | false => rfl
                    | true =>
                      have hEq := beq_iff_eq.mp h1
                      subst hEq
                      simp at hx
                  exact varEnv_bind_ne env cv x _ hcx
                exact fwdCtorProjIn_sound cv (st.allocHeapCtor tag objVals scalarVals).1
                  objs scalars objVals scalarVals env ho hs body
                  fuel (env.bind cv (.objPtr (st.allocHeapCtor tag objVals scalarVals).1))
                  (st.allocHeapCtor tag objVals scalarVals).2 [cv] res stFinal hc hinv hsh hsrc
              · simp [hwf] at hsrc
        · contradiction
    | _ => simp [applyCtorProjFwd] at h
  | _ => simp [applyCtorProjFwd] at h

/-! ## Verified Rule Catalog, Path Congruence & Certificate Replay Soundness -/

/-- Verified Rule 0 (`incMerge`). -/
def verifiedIncMergeRule : VerifiedCodeRule :=
  { rule := .incMerge, name := "rc_inc_merge", apply := applyIncMerge, sound := incMerge_sound }

/-- Verified Rule 1 (`immElide`). -/
def verifiedImmElideRule : VerifiedCodeRule :=
  { rule := .immElide, name := "rc_imm_elide", apply := applyImmElide, sound := immElide_sound }

/-- Verified Rule 2 (`ctorProjFwd`). -/
def verifiedCtorProjFwdRule : VerifiedCodeRule :=
  { rule := .ctorProjFwd, name := "ctor_proj_fwd", apply := applyCtorProjFwd, sound := ctorProjFwd_sound }

/-- Canonical verified rule table matching `defaultCodeRuleCatalog` (`[0: incMerge, 1: immElide, 2: ctorProjFwd]`). -/
def verifiedCodeRules : List VerifiedCodeRule :=
  [verifiedIncMergeRule, verifiedImmElideRule, verifiedCtorProjFwdRule]

/-- Path-congruence soundness: applying any sound single-site rewriter at any `CodePath`
    produces a `CodeRefines` refinement of the enclosing `LNIRCode`. -/
theorem applyAtPath_sound (path : CodePath) (f : LNIRCode → Option LNIRCode)
    (hf : ∀ x y, f x = some y → CodeRefines x y)
    (c c' : LNIRCode) (h : applyAtPath path f c = some c') :
    CodeRefines c c' := by
  induction path generalizing c c' with
  | nil =>
    exact hf c c' h
  | cons dir rest ih =>
    cases dir with
    | zero =>
      cases c with
      | letBind d ty rhs k =>
        simp only [applyAtPath, Option.map_eq_some_iff] at h
        rcases h with ⟨k', hk', rfl⟩
        exact CodeRefines.letBind_congr (ExprRefines.refl rhs) (ih k k' hk')
      | rawStore p i v ety k =>
        simp only [applyAtPath, Option.map_eq_some_iff] at h
        rcases h with ⟨k', hk', rfl⟩
        exact CodeRefines.rawStore_congr (ih k k' hk')
      | incRef v cnt k =>
        simp only [applyAtPath, Option.map_eq_some_iff] at h
        rcases h with ⟨k', hk', rfl⟩
        exact CodeRefines.incRef_congr (ih k k' hk')
      | decRef v cnt k =>
        simp only [applyAtPath, Option.map_eq_some_iff] at h
        rcases h with ⟨k', hk', rfl⟩
        exact CodeRefines.decRef_congr (ih k k' hk')
      | ite cond t e =>
        simp only [applyAtPath, Option.map_eq_some_iff] at h
        rcases h with ⟨t', ht', rfl⟩
        exact CodeRefines.ite_congr (ih t t' ht') (CodeRefines.refl e)
      | seqFor idx lo hi acc ini ty body k =>
        simp only [applyAtPath, Option.map_eq_some_iff] at h
        rcases h with ⟨b', hb', rfl⟩
        exact seqFor_congr (ih body b' hb') (CodeRefines.refl k)
      | parFor out len ins ety kern k =>
        simp only [applyAtPath, Option.map_eq_some_iff] at h
        rcases h with ⟨k', hk', rfl⟩
        exact CodeRefines.parFor_congr (ih k k' hk')
      | ret _ | unreachable =>
        simp [applyAtPath] at h
    | succ d =>
      cases d with
      | zero =>
        cases c with
        | ite cond t e =>
          unfold applyAtPath at h
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨e', he', rfl⟩
          exact CodeRefines.ite_congr (CodeRefines.refl t) (ih e e' he')
        | seqFor idx lo hi acc ini ty body k =>
          unfold applyAtPath at h
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨k', hk', rfl⟩
          exact seqFor_congr (CodeRefines.refl body) (ih k k' hk')
        | _ => simp [applyAtPath] at h
      | succ _ =>
        simp [applyAtPath] at h

/-- End-to-end certificate replay soundness: any `CodeRewriteCert` accepted by `replayCodeCert`
    produces an `LNIRCode` that refines the source under `evalCode`. -/
theorem replayCodeCert_sound (rules : List VerifiedCodeRule) (cert : CodeRewriteCert)
    (c c' : LNIRCode) (h : replayCodeCert rules cert c = some c') :
    CodeRefines c c' := by
  induction cert generalizing c with
  | nil =>
    simp only [replayCodeCert] at h
    injection h with hEq
    subst hEq
    exact CodeRefines.refl c
  | cons step rest ih =>
    rcases step with ⟨path, ruleId⟩
    simp only [replayCodeCert] at h
    cases hr : rules[ruleId]? with
    | none => simp only [hr] at h; contradiction
    | some r =>
      simp only [hr] at h
      cases ha : applyAtPath path r.apply c with
      | none => simp only [ha] at h; contradiction
      | some cMid =>
        simp only [ha] at h
        exact CodeRefines.trans (applyAtPath_sound path r.apply r.sound c cMid ha) (ih cMid h)

/-- Executable catalog replay matches `replayCodeCert verifiedCodeRules` bit-for-bit. -/
theorem replayCodeCert_eq_catalog (cert : CodeRewriteCert) (c : LNIRCode) :
    replayCodeCert verifiedCodeRules cert c = replayCodeCertCatalog defaultCodeRuleCatalog cert c := by
  induction cert generalizing c with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨path, ruleId⟩
    simp only [replayCodeCert, replayCodeCertCatalog, verifiedCodeRules, defaultCodeRuleCatalog]
    cases ruleId with
    | zero =>
      simp only [List.getElem?_cons_zero, verifiedIncMergeRule, applyCodeRule]
      cases applyAtPath path applyIncMerge c with
      | none => rfl
      | some c' => exact ih c'
    | succ r1 =>
      cases r1 with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, verifiedImmElideRule, applyCodeRule]
        cases applyAtPath path applyImmElide c with
        | none => rfl
        | some c' => exact ih c'
      | succ r2 =>
        cases r2 with
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, verifiedCtorProjFwdRule, applyCodeRule]
          cases applyAtPath path applyCtorProjFwd c with
          | none => rfl
          | some c' => exact ih c'
        | succ _ =>
          simp

/-- Soundness of `checkCodeProposal`: any untrusted proposal accepted by `checkCodeProposal`
    replays to a verified `LNIRCode` (`BEq`-equal to `proposed`) that refines `src`. -/
theorem checkCodeProposal_sound (rules : List VerifiedCodeRule) (src proposed : LNIRCode)
    (cert : CodeRewriteCert) (h : checkCodeProposal rules src proposed cert = true) :
    ∃ replayed, replayCodeCert rules cert src = some replayed ∧
      (replayed == proposed) = true ∧ CodeRefines src replayed := by
  unfold checkCodeProposal at h
  cases hr : replayCodeCert rules cert src with
  | none => simp only [hr] at h; contradiction
  | some replayed =>
    simp only [hr] at h
    exact ⟨replayed, rfl, h, replayCodeCert_sound rules cert src replayed hr⟩

/-- Soundness of `codeRewriteCertPassWith` for ANY proposer (including an adversarial/lying one). -/
theorem codeRewriteCertPassWith_sound (rules : List VerifiedCodeRule)
    (proposer : LNIRCode → LNIRCode × CodeRewriteCert) (src : LNIRCode) :
    CodeRefines src (codeRewriteCertPassWith rules proposer src).1 := by
  unfold codeRewriteCertPassWith
  dsimp only
  cases hr : replayCodeCert rules (proposer src).2 src with
  | none => exact CodeRefines.refl src
  | some replayed =>
    dsimp only
    by_cases heq : (replayed == (proposer src).1) = true
    · simp only [heq, ↓reduceIte]
      exact replayCodeCert_sound rules (proposer src).2 src replayed hr
    · simp only [heq]
      exact CodeRefines.refl src

/-- Soundness of the executable catalog runner `runCodeRewriteCertCatalog`. -/
theorem runCodeRewriteCertCatalog_sound (src : LNIRCode) :
    CodeRefines src (runCodeRewriteCertCatalog src).1 := by
  unfold runCodeRewriteCertCatalog
  dsimp only
  cases hr : replayCodeCertCatalog defaultCodeRuleCatalog (proposeCodeRewrite src).2 src with
  | none => exact CodeRefines.refl src
  | some replayed =>
    dsimp only
    by_cases heq : (replayed == (proposeCodeRewrite src).1) = true
    · simp only [heq, ↓reduceIte]
      rw [← replayCodeCert_eq_catalog] at hr
      exact replayCodeCert_sound verifiedCodeRules (proposeCodeRewrite src).2 src replayed hr
    · simp only [heq]
      exact CodeRefines.refl src

/-! ## Non-Vacuous Concrete Witnesses & Killed Mutant Theorems (M1–M5) -/

/-- Non-vacuous witness: `incMerge` fires on `incRef 0 1 (incRef 0 2 (ret 0))` and replays cleanly. -/
theorem incMerge_nonvacuous_witness :
    let src : LNIRCode := .incRef 0 1 (.incRef 0 2 (.ret 0))
    let tgt : LNIRCode := .incRef 0 3 (.ret 0)
    replayCodeCertCatalog defaultCodeRuleCatalog [([], 0)] src = some tgt := by
  rfl

/-- Non-vacuous witness: `immElide` fires on fieldless `allocCtor 0 [] []` and narrow `.i1` scalar
    bindings, eliding `incRef` and `decRef`. -/
theorem immElide_nonvacuous_witness :
    let srcNull : LNIRCode :=
      .letBind 1 .objPtr (.allocCtor 0 [] []) (.incRef 1 1 (.decRef 1 1 (.ret 1)))
    let tgtNull : LNIRCode :=
      .letBind 1 .objPtr (.allocCtor 0 [] []) (.ret 1)
    let srcBool : LNIRCode :=
      .letBind 2 .i1 (.scalar (.constBool true)) (.incRef 2 1 (.ret 2))
    let tgtBool : LNIRCode :=
      .letBind 2 .i1 (.scalar (.constBool true)) (.ret 2)
    replayCodeCertCatalog defaultCodeRuleCatalog [([], 1)] srcNull = some tgtNull ∧
    replayCodeCertCatalog defaultCodeRuleCatalog [([], 1)] srcBool = some tgtBool := by
  exact ⟨rfl, rfl⟩

/-- Non-vacuous witness: `ctorProjFwd` forwards `ctorGetObj` and `ctorGetScalar` from a freshly
    allocated constructor. -/
theorem ctorProjFwd_nonvacuous_witness :
    let src : LNIRCode :=
      .letBind 2 .objPtr (.allocCtor 0 [0] [1])
        (.letBind 3 .objPtr (.ctorGetObj 2 0)
          (.letBind 4 .i64 (.ctorGetScalar 2 0 .i64)
            (.ret 3)))
    let tgt : LNIRCode :=
      .letBind 2 .objPtr (.allocCtor 0 [0] [1])
        (.letBind 3 .objPtr (.scalar (.var 0))
          (.letBind 4 .i64 (.scalar (.var 1))
            (.ret 3)))
    replayCodeCertCatalog defaultCodeRuleCatalog [([], 2)] src = some tgt := by
  rfl

/-- M1 (killed): out-of-range rule index and mismatched `CodePath` both return `none`. -/
theorem m1_oob_rule_and_bad_path_rejected :
    let src : LNIRCode := .incRef 0 1 (.incRef 0 2 (.ret 0))
    replayCodeCertCatalog defaultCodeRuleCatalog [([], 99)] src = none ∧
    replayCodeCertCatalog defaultCodeRuleCatalog [([1], 0)] src = none := by
  exact ⟨rfl, rfl⟩

/-- M2 (killed): `incMerge` rejects different variables (`v ≠ w`) and wrong merged counts fail
    `checkCodeProposal`. -/
theorem m2_incMerge_diff_var_rejected :
    let diffVar : LNIRCode := .incRef 0 1 (.incRef 1 2 (.ret 0))
    let sameVar : LNIRCode := .incRef 0 1 (.incRef 0 2 (.ret 0))
    let wrongSum : LNIRCode := .incRef 0 4 (.ret 0)
    applyIncMerge diffVar = none ∧
    checkCodeProposal verifiedCodeRules sameVar wrongSum [([], 0)] = false := by
  exact ⟨rfl, rfl⟩

/-- M3 (killed): `ctorProjFwd` rejects out-of-bounds indices and stops before an intervening
    `lean_native_ctor_set` mutation or rebinding of `c`. -/
theorem m3_ctorProjFwd_oob_and_oset_rejected :
    let oob : LNIRCode :=
      .letBind 2 .objPtr (.allocCtor 0 [0] [])
        (.letBind 3 .objPtr (.ctorGetObj 2 1) (.ret 3))
    let withOset : LNIRCode :=
      .letBind 2 .objPtr (.allocCtor 0 [0] [])
        (.letBind 5 .unit (.call "lean_native_ctor_set" [2, 1, 0] .unit false)
          (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))
    let withRebind : LNIRCode :=
      .letBind 2 .objPtr (.allocCtor 0 [0] [])
        (.letBind 2 .objPtr (.allocCtor 1 [1] [])
          (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))
    applyCtorProjFwd oob = none ∧
    applyCtorProjFwd withOset = none ∧
    applyCtorProjFwd withRebind = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- M4 (killed): `immElide` rejects `boxScalar _ .i64`, `objPtr` parameters (not statically bound
    as immediate), and `.call` results. -/
theorem m4_immElide_boxScalar_u64_and_call_rejected :
    let boxU64 : LNIRCode :=
      .letBind 1 .objPtr (.boxScalar 0 .i64) (.incRef 1 1 (.ret 1))
    let objParam : LNIRCode :=
      .incRef 0 1 (.ret 0)
    let callRes : LNIRCode :=
      .letBind 1 .i8 (.call "lean_native_ctor_tag" [0] .i8 false) (.incRef 1 1 (.ret 1))
    applyImmElide boxU64 = none ∧
    applyImmElide objParam = none ∧
    applyImmElide callRes = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- M5 (killed): a lying proposer that returns a tampered target program with a valid cert is
    rejected fail-closed by `codeRewriteCertPassWith` (falling back unchanged to `src`). -/
theorem m5_tampered_target_proposal_rejected :
    let src : LNIRCode := .incRef 0 1 (.incRef 0 2 (.ret 0))
    let tampered : LNIRCode := .ret 0
    let lyingProposer : LNIRCode → LNIRCode × CodeRewriteCert := fun _ => (tampered, [([], 0)])
    codeRewriteCertPassWith verifiedCodeRules lyingProposer src = (src, none) := by
  rfl

end LeanNative.Proofs.H3.CodeRewriteCertSoundness
