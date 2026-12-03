import LeanNative.Proofs.RealLCNFBridgeProofs
import LeanNative.Proofs.H3.NatLoweringProofs
import LeanNative.Proofs.H3.IOSoundness

/-!
# H3.2-S1: string literals in the real LCNF bridge

`lowerImpureStepPure` lowers `let x := "s"` in-IR: one `.i64` constant per byte of
`strLitBytes s` (the UTF-8 bytes and the NUL), their `.mkTuple`, and `.allocCtor 249 [] [tup]`,
a fresh `rc = 1` string object. The source evaluator `evalLetValue` allocates the same object.
The step case is `lowerLetStrLit_sound` (`Proofs/RealLCNFBridge/CtorScalarCall.lean`), so
`lowerRealLCNFDecl_sound` and `lowerRealLCNFDecl_sound_rt` cover string literals unchanged.

This file adds:

1. `strLit_alloc_eq_strLitSem`: the bridge allocation is exactly the runtime literal semantics
   `strLitSem` of `LeanNative.Runtime.String` (K4), and `ioRuntimeTableFull` resolves
   `ioStrLitSym s` to it (`strLit_ioRuntimeTableFull`).
2. `evalCodeRt_of_evalCode`: a successful `evalCode` run is a successful `evalCodeRt rt` run for
   every runtime table `rt` (the table is consulted only on extern calls, which `evalCode` refuses).
3. `lowerRealLCNFDecl_sound_str`: the declaration theorem under any runtime table, in particular
   `withStrings o ioRuntimeTableFull` for every oracle `o` (`StrOracle.hashStr` is universally
   quantified). `lowerRealLCNFDecl_sound` is its `RuntimeTable.empty` instance
   (`lowerRealLCNFDecl_sound_str_empty`).
-/

namespace LeanNative.Proofs.H3.StrLit

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime

/-! ## 1. Agreement with the runtime literal semantics -/

theorem strLitVal_eq_encodeStr (s : String) : strLitVal s = encodeStr s := rfl

theorem strLit_alloc_eq_strLitSem (s : String) (st : HeapState) :
    (let r := st.allocHeapCtor strLitTag [] [strLitVal s]; ((Val.objPtr r.1), r.2)) = strLitSem s st := rfl

theorem strLit_ioRuntimeTableFull (s : String) (st : HeapState) :
    ∃ entry, ioRuntimeTableFull (ioStrLitSym s) = some entry ∧
      entry.sem [] st = .ok (let r := st.allocHeapCtor strLitTag [] [strLitVal s]; (Val.objPtr r.1, r.2)) := by
  rcases IO.ioRuntimeTableFull_strLitSym s with ⟨entry, he, hsem⟩
  exact ⟨entry, he, by rw [hsem]; rfl⟩

/-! ## 2. Lifting `evalCode` to `evalCodeRt` -/

theorem evalExprRt_of_evalExpr (rt : RuntimeTable) {env : VarEnv} {st : HeapState} {e : LNIRExpr}
    {funcs : FuncTable} {r : Val × HeapState} (h : evalExpr env st e funcs = .ok r) :
    evalExprRt rt env st e funcs = .ok r := by
  cases e with
  | call fnName args retTy isExtern =>
    cases isExtern with
    | false => exact h
    | true =>
      exfalso; revert h; dsimp only [evalExpr]
      cases evalVarList env args <;> simp
  | _ => exact h

private theorem evalSeqLoop_lift (count curIdx : Nat) (idxVar accVar : VarId)
    (accVal : Val) (env : VarEnv) (st : HeapState)
    (f g : VarEnv → HeapState → Except UBError (Val × HeapState))
    (hfg : ∀ e s r, f e s = .ok r → g e s = .ok r) (r : Val × HeapState) :
    evalSeqLoop count curIdx idxVar accVar accVal env st f = .ok r →
      evalSeqLoop count curIdx idxVar accVar accVal env st g = .ok r := by
  induction count generalizing curIdx accVal st with
  | zero => exact id
  | succ n ih =>
    simp only [evalSeqLoop]
    cases hf : f ((env.bind idxVar (.u64 curIdx.toUInt64)).bind accVar accVal) st with
    | error err => simp
    | ok p =>
      rw [hfg _ _ _ hf]; exact ih (curIdx + 1) p.1 p.2

theorem evalCodeRt_of_evalCode (rt : RuntimeTable) (fuel : Nat) (funcs : FuncTable) :
    ∀ (c : LNIRCode) (env : VarEnv) (st : HeapState) (r : Val × HeapState),
      evalCode fuel env st c funcs = .ok r → evalCodeRt rt fuel env st c funcs = .ok r := by
  intro c
  induction c with
  | letBind dst ty val k ih =>
    intro env st r h
    simp only [evalCodeRt, evalCode] at h ⊢
    cases he : evalExpr env st val funcs with
    | error err => rw [he] at h; (simp at h)
    | ok p => rw [he] at h; rw [evalExprRt_of_evalExpr rt he]; exact ih _ _ _ h
  | rawStore ptrVar idxVar valVar elemTy k ih =>
    intro env st r h
    simp only [evalCodeRt, evalCode] at h ⊢
    generalize env ptrVar = a at h ⊢
    generalize env idxVar = b at h ⊢
    generalize env valVar = c at h ⊢
    split at h
    · dsimp only
      split at h
      · rename_i st' hw; rw [hw]; exact ih _ _ _ h
      · exact nomatch h
    · dsimp only
      split at h
      · rename_i st' hw; rw [hw]; exact ih _ _ _ h
      · exact nomatch h
    all_goals exact nomatch h
  | incRef objVar count k ih =>
    intro env st r h
    simp only [evalCodeRt, evalCode] at h ⊢
    cases he : st.evalIncRef env objVar count with
    | error _ => rw [he] at h; (simp at h)
    | ok st' => rw [he] at h; exact ih _ _ _ h
  | decRef objVar count k ih =>
    intro env st r h
    simp only [evalCodeRt, evalCode] at h ⊢
    cases he : st.evalDecRef env objVar count with
    | error _ => rw [he] at h; (simp at h)
    | ok st' => rw [he] at h; exact ih _ _ _ h
  | ite condVar t e iht ihe =>
    intro env st r h
    simp only [evalCodeRt, evalCode] at h ⊢
    cases hc : env condVar with
    | none => rw [hc] at h; (simp at h)
    | some v =>
      rw [hc] at h
      cases v with
      | bool b => cases b with
        | false => exact ihe _ _ _ h
        | true => exact iht _ _ _ h
      | u64 n =>
        dsimp only at h ⊢
        split at h
        · rename_i hn; simp only [hn, ↓reduceIte]; exact iht _ _ _ h
        · rename_i hn; simp only [hn, ↓reduceIte, Bool.false_eq_true]; exact ihe _ _ _ h
      | u256 w =>
        dsimp only at h ⊢
        split at h
        · rename_i hn; simp only [hn, ↓reduceIte]; exact iht _ _ _ h
        · rename_i hn; simp only [hn, ↓reduceIte, Bool.false_eq_true]; exact ihe _ _ _ h
      | _ => (simp at h)
  | seqFor idxVar loVar hiVar accVar accInit accTy stepBody k ihs ihk =>
    intro env st r h
    simp only [evalCodeRt, evalCode] at h ⊢
    generalize env loVar = a at h ⊢
    generalize env hiVar = b at h ⊢
    generalize env accInit = c at h ⊢
    split at h
    · rename_i lo hi initVal
      dsimp only at h ⊢
      cases hl : evalSeqLoop (hi.toNat - lo.toNat) lo.toNat idxVar accVar initVal env st
          (fun stepEnv stepSt => evalCode fuel stepEnv stepSt stepBody funcs) with
      | error _ => rw [hl] at h; exact nomatch h
      | ok p =>
        rw [hl] at h; dsimp only at h
        rw [evalSeqLoop_lift _ _ _ _ _ _ _ _ _ (fun e s r hr => ihs e s r hr) p hl]
        exact ihk _ _ _ h
    all_goals exact nomatch h
  | parFor outVar lenVar inputs elemTy kernel k ih =>
    intro env st r h
    simp only [evalCodeRt, evalCode] at h ⊢
    cases hp : evalParFor fuel env st lenVar inputs kernel elemTy with
    | error _ => rw [hp] at h; (simp at h)
    | ok p => rw [hp] at h; exact ih _ _ _ h
  | ret v => intro env st r h; exact h
  | unreachable => intro env st r h; exact h

/-! ## 3. Declaration theorem under a runtime table -/

/-- H3.2-S1 declaration theorem: once a declaration lowers (string literals included), each
    successful source run is reproduced by the lowered body under every runtime table `rt` and
    every LNIR call table `tf` refining the source table `sf`. -/
theorem lowerRealLCNFDecl_sound_str (fuel : Nat) (ctx : RealBridgeCtx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d) :
    ∀ (rt : RuntimeTable) (sf : Lean.Name → Option FnSem) (tf : FuncTable), FuncsRel ctx sf tf →
      ∀ (args : List Val) (hst hst' : HeapState) (v : Val),
        evalRealLCNFDecl fuel ctx decl args hst sf = .ok (v, hst') →
        evalCodeRt rt fuel ((d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
          hst d.body tf = .ok (v, hst') :=
  fun rt sf tf hrel args hst hst' v h_eval =>
    evalCodeRt_of_evalCode rt fuel tf d.body _ hst (v, hst')
      (lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled sf tf hrel h_lower h_eval)

/-- The string-oracle instance: every `StrOracle` (its `hashStr` arbitrary) over the full IO table. -/
theorem lowerRealLCNFDecl_sound_str_oracle (fuel : Nat) (ctx : RealBridgeCtx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d) (o : StrOracle)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst = .ok (v, hst')) :
    evalCodeRt (withStrings o ioRuntimeTableFull) fuel
      ((d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty) hst d.body =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_str fuel ctx decl d mangled h_lower _ _ _ (funcsRel_empty ctx _) args hst hst' v h_eval

/-- `lowerRealLCNFDecl_sound` is the `RuntimeTable.empty` instance of `lowerRealLCNFDecl_sound_str`. -/
theorem lowerRealLCNFDecl_sound_str_empty (fuel : Nat) (ctx : RealBridgeCtx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst = .ok (v, hst')) :
    evalCode fuel ((d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty) hst d.body =
      .ok (v, hst') := by
  rw [← Nat.evalCodeRt_empty]
  exact lowerRealLCNFDecl_sound_str fuel ctx decl d mangled h_lower _ _ _ (funcsRel_empty ctx _) args hst hst' v h_eval

end LeanNative.Proofs.H3.StrLit
