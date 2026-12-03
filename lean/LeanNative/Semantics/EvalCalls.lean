import LeanNative.Semantics.Eval

/-!
# L2 (roadmap H1 rung L2 "Calls"): function environment for `LNIRCode` evaluation

`evalCodeF` extends `evalCode` with a function environment `FuncEnv` whose entries carry
their own fuel. This module is separate from `Semantics/Eval.lean`, which most of the
library imports, so that file stays unchanged. `evalCodeF` is a separate evaluator, not a
redefinition of `evalCode`: its signature and equations are untouched, and with the empty
environment every clause is `evalCode`'s with its default (empty) call table. The L3
counterpart is `Semantics/EvalRec.lean`.
-/

namespace LeanNative.Semantics

open LeanNative.IR

/-- Function environment: the lowered declarations a `.call` may resolve against, in
    dependency order (callees strictly later than callers), each paired with ITS OWN
    fuel — the fuel its declaration was lowered and is evaluated with. The driver builds
    a separate context and fuel per declaration, so environment entries carry their own
    (the source side's `DeclEnv` also carries the per-declaration
    `RealBridgeCtx`). -/
abbrev FuncEnv := List (LNIRDecl × Nat)

namespace FuncEnv

/-- First entry whose declaration is named `fn`, paired with the STRICT SUFFIX of the
    environment after it. The callee body evaluates under that suffix, so the
    environment is stratified: INSIDE an environment-run callee, a self or backward call
    misses when the entry names are pairwise distinct and keeps the old `evalExpr`
    behavior. A body evaluated under the FULL `Φ` whose own declaration is an
    entry of `Φ` (the top-level shape) resolves its self-call ONCE against that entry;
    the unrolled occurrence then misses — depth-1 unrolling. The stated contract is
    dependency order (callees strictly later than callers), where no call goes back to an
    earlier entry. In a cyclic `Φ` the depth a top-level body reaches depends on its
    position, since it sees every entry: with `Φ = [a, b]` calling each other, a top-level
    `a` body resolves one call (to `b`) and misses on the next, while a top-level `b` body
    resolves two (to `a`, then to `b`) before it misses. -/
def lookup? : FuncEnv → String → Option ((LNIRDecl × Nat) × FuncEnv)
  | [], _ => none
  | p :: Φ, fn => if p.1.name == fn then some (p, Φ) else lookup? Φ fn

theorem lookup?_length : ∀ (Φ : FuncEnv) (fn : String) (p : LNIRDecl × Nat) (Φ' : FuncEnv),
    lookup? Φ fn = some (p, Φ') → Φ'.length < Φ.length := by
  intro Φ
  induction Φ with
  | nil => intro fn p Φ' h; exact nomatch h
  | cons p0 Φ ih =>
    intro fn p Φ' h
    unfold lookup? at h
    split at h
    · injection h with h
      cases h
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih fn p Φ' h)

/-- The user-call view of a let-bound expression: callee entry (declaration and its own
    fuel), strict suffix, and argument variables, when the expression is a non-extern
    `.call` whose symbol is bound in `Φ` and is not a runtime intrinsic. `none` for every
    other expression — including extern calls, lookup misses and the `builtinCallNames`
    intrinsics, which keep `evalCode`'s `evalExpr` behavior: `evalExpr` interprets an
    intrinsic before it consults any call table, so an entry named after one is never
    entered. The intrinsic test follows the lookup, so the empty environment resolves
    nothing by `rfl`. -/
def callTarget? (Φ : FuncEnv) : LNIRExpr → Option ((LNIRDecl × Nat) × FuncEnv × List VarId)
  | .call fn args _ false =>
    (lookup? Φ fn).bind fun (p, Φ') =>
      if builtinCallNames.contains fn then none else some (p, Φ', args)
  | _ => none

theorem callTarget?_length {Φ : FuncEnv} {e : LNIRExpr} {p : LNIRDecl × Nat}
    {Φ' : FuncEnv} {args : List VarId} (h : callTarget? Φ e = some (p, Φ', args)) :
    Φ'.length < Φ.length := by
  unfold callTarget? at h
  split at h
  · match hl : lookup? Φ ‹String› with
    | none => rw [hl] at h; exact nomatch h
    | some (p0, Φ0) =>
      rw [hl] at h
      simp only [Option.bind_some] at h
      split at h
      · exact nomatch h
      · injection h with h
        cases h
        exact lookup?_length Φ _ _ _ hl
  · exact nomatch h

end FuncEnv

/-- `true` iff the expression is a `.call` (extern or not). -/
def _root_.LeanNative.IR.LNIRExpr.isCall : LNIRExpr → Bool
  | .call .. => true
  | _ => false

/-- `true` iff the code contains no `.call` expression at all (extern and intrinsic calls
    included). Such code never consults the function environment, so `evalCodeF` runs it
    as `evalCode` does, whatever the environment. This module does not prove that: the
    guards in `Tests/EvalCallsTests.lean` check it on instances, and the general statement,
    `evalCodeF_callFree`, is proved in a follow-up change. -/
def callFreeCode : LNIRCode → Bool
  | .letBind _ _ val k => !val.isCall && callFreeCode k
  | .rawStore _ _ _ _ k => callFreeCode k
  | .incRef _ _ k => callFreeCode k
  | .decRef _ _ k => callFreeCode k
  | .ite _ t e => callFreeCode t && callFreeCode e
  | .seqFor _ _ _ _ _ _ stepBody k => callFreeCode stepBody && callFreeCode k
  | .parFor _ _ _ _ _ k => callFreeCode k
  | .ret _ => true
  | .unreachable => true

set_option linter.unusedVariables false in
/-- L2 environment-aware `LNIRCode` evaluation. Mirrors `evalCode` clause for clause
    (same instruction semantics, same `evalExpr`, same loop helpers, recursive
    occurrences at the same `Φ` and ambient `fuel`) with ONE new rule: a let-bound
    non-extern `.call` whose symbol is bound in `Φ` runs the callee body under the strict
    suffix after its entry, at the ENTRY's OWN fuel (the fuel its declaration was lowered
    with — the driver builds per-declaration fuels), with the declaration-entry binding
    convention of `lowerRealLCNFDecl_sound`'s conclusion, and errors on an argument-count
    mismatch (the source side's `bindParams` is strict). An extern call, a lookup miss
    and a call to a runtime intrinsic (`builtinCallNames`: `evalExpr` interprets those
    before any call table) delegate to `evalExpr` exactly as `evalCode` does; when the
    entry names are pairwise distinct, a self or backward call INSIDE an
    environment-run callee is such a miss (a top-level body whose own declaration is in
    `Φ` first resolves once — see `FuncEnv.lookup?`). -/
def evalCodeF : FuncEnv → Nat → VarEnv → HeapState → LNIRCode → Except UBError (Val × HeapState)
  | Φ, fuel, env, st, .letBind dst _ty val k =>
    match hc : FuncEnv.callTarget? Φ val with
    | some ((ld, fuelD), Φ', args) =>
      match evalVarList env args with
      | .ok vals =>
        if vals.length = ld.params.length then
          match evalCodeF Φ' fuelD
              ((ld.params.zip vals).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
              st ld.body with
          | .ok (v, st') => evalCodeF Φ fuel (env.bind dst v) st' k
          | .error err => .error err
        else .error (.typeError "call arity mismatch")
      | .error err => .error err
    | none =>
      match evalExpr env st val with
      | .ok (v, st') => evalCodeF Φ fuel (env.bind dst v) st' k
      | .error err => .error err
  | Φ, fuel, env, st, .rawStore ptrVar idxVar valVar elemTy k =>
    match env ptrVar, env idxVar, env valVar with
    | some (.rawPtrId bufId), some (.u64 idx), some (.u64 val) =>
      match st.writeElemExclusive bufId idx.toNat (maskElemVal elemTy val) with
      | .ok st' => evalCodeF Φ fuel env st' k
      | .error err => .error err
    | some (.sarrayId bufId), some (.u64 idx), some (.u64 val) =>
      match st.writeElemExclusive bufId idx.toNat (maskElemVal elemTy val) with
      | .ok st' => evalCodeF Φ fuel env st' k
      | .error err => .error err
    | none, _, _ => .error (.unboundVar ptrVar)
    | _, none, _ => .error (.unboundVar idxVar)
    | _, _, none => .error (.unboundVar valVar)
    | _, _, _ => .error (.typeError "rawStore requires rawPtrId/sarrayId and u64 index/value")
  | Φ, fuel, env, st, .incRef objVar count k =>
    match st.evalIncRef env objVar count with
    | .ok st' => evalCodeF Φ fuel env st' k
    | .error err => .error err
  | Φ, fuel, env, st, .decRef objVar count k =>
    match st.evalDecRef env objVar count with
    | .ok st' => evalCodeF Φ fuel env st' k
    | .error err => .error err
  | Φ, fuel, env, st, .ite condVar thenBranch elseBranch =>
    match env condVar with
    | some (.bool true) => evalCodeF Φ fuel env st thenBranch
    | some (.bool false) => evalCodeF Φ fuel env st elseBranch
    | some (.u64 n) =>
      if n != 0 then evalCodeF Φ fuel env st thenBranch
      else evalCodeF Φ fuel env st elseBranch
    | some (.u256 w) =>
      if w != UInt256.zero then evalCodeF Φ fuel env st thenBranch
      else evalCodeF Φ fuel env st elseBranch
    | some _ => .error (.typeError "ite condition must be bool, u64, or u64")
    | none => .error (.unboundVar condVar)
  | Φ, fuel, env, st, .seqFor idxVar loVar hiVar accVar accInit _accTy stepBody k =>
    match env loVar, env hiVar, env accInit with
    | some (.u64 lo), some (.u64 hi), some initVal =>
      let count := hi.toNat - lo.toNat
      match evalSeqLoop count lo.toNat idxVar accVar initVal env st
          (fun stepEnv stepSt => evalCodeF Φ fuel stepEnv stepSt stepBody) with
      | .ok (finalAcc, st') => evalCodeF Φ fuel (env.bind accVar finalAcc) st' k
      | .error err => .error err
    | none, _, _ => .error (.unboundVar loVar)
    | _, none, _ => .error (.unboundVar hiVar)
    | _, _, none => .error (.unboundVar accInit)
    | _, _, _ => .error (.typeError "seqFor bounds must be u64")
  | Φ, fuel, env, st, .parFor outVar lenVar inputs elemTy kernel k =>
    match evalParFor fuel env st lenVar inputs kernel elemTy with
    | .ok (outVal, st') => evalCodeF Φ fuel (env.bind outVar outVal) st' k
    | .error err => .error err
  | _, _, env, st, .ret v =>
    match env v with
    | some val => .ok (val, st)
    | none => .error (.unboundVar v)
  | _, _, _, _, .unreachable =>
    .error (.typeError "reached unreachable code")
termination_by Φ _ _ _ c => (Φ.length, sizeOf c)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (FuncEnv.callTarget?_length hc)
    | (apply Prod.Lex.right; simp +arith)

end LeanNative.Semantics
