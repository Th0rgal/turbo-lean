import LeanNative.Proofs.RealLCNFBridge.StepCases
import LeanNative.Proofs.RealLCNFBridge.CtorScalarCall
import LeanNative.Proofs.RealLCNFBridge.CallsF
import LeanNative.Semantics.EvalRec
import LeanNative.IR.RealLCNFRecSemantics

/-!
# L3 helpers: recursion-capable mirrors of the step-level L1 lemmas

Contract: `lean/LeanNative/Proofs/LowerRec.lean` ("Part II"). This is the R-side twin of
`RealLCNFBridge/CallsF.lean`. `evalCodeR` and `evalStepR` mirror `evalCode`/`evalStep` clause
for clause with one new rule each (a fuel-indexed call over the FULL environment), so each
lemma here mirrors its L2 original with the evaluators swapped. The call rule itself stays a
hypothesis parameter of the lemmas that consume it, exactly as in L2: the induction that
supplies it lives with the recursion headline. This part holds the mirrors that come before
the let-step dispatcher; `lowerLetStep_soundF` and `bindJpCallArgsPure_relF` are not
mirrored here.

What differs from CallsF:
* Two fuels. `lowerImpureStepPure`'s fuel bounds the depth of the code it lowers;
  `evalStepR`'s fuel bounds the depth of the run it evaluates, and a callee body is run at
  the caller's decremented fuel although it was lowered at its own entry fuel. The four
  lemmas that take the step-simulation hypothesis `ih` (`lowerStepInr_soundR`,
  `lowerSetTag_soundR`, `lowerLetNonScalarCtor_soundR`, `lowerScalarSlotCtor_soundR`)
  therefore take the lowering fuel `fuelL` and the evaluation fuel `fuel` as separate
  binders; `fuelL := fuel` is the F statement. The LNIR run is at the evaluation fuel, as in
  the headline. Every other lemma mentions one fuel only.
* `evalCodeR` is structural (a fuel match over `evalCodeRAux`) and `evalStepR` has plain
  matches, so there is no dependent-matcher workaround. The let head of `evalCodeR` is
  `evalExpr`'s whenever no `Φ`-bound callee is named (`evalCodeR_letBind_evalExpr`); the
  resolved-call arm is the unfold equation `evalCodeR_call_unfold` of `LowerRec.lean`.
* A resolved call runs its callee one fuel level down, so the monotone step lemma
  (`evalCodeR_fuel_mono_step`) is proved through the callee slot of `evalCodeRAux`, not per
  arm at a fixed fuel.
* Call resolution is FILTERED: the call arm of `evalCodeRAux` resolves through
  `lookupFuncRecCall?`, the intrinsic-filtered `lookupFuncRec?`, which refuses a
  `builtinCallNames` member under EVERY environment (`lookupFuncRecCall?_builtin`,
  `Semantics/EvalRec.lean`). The base (unfiltered) lookup appears in this file only inside
  miss hypotheses stated upstream of the filter, which `callHeadMiss_of_base` transports.
  The non-capture hypotheses `∀ ld ∈ Φ, reservedRuntimeName ld.name = false` (L2's
  `reservedRuntimeName` from `CallsF.lean`, shared with `LowerRec.lean`'s
  `reservedRuntimeCallee`) are load-bearing for those base-form statements only — the
  evaluator's own resolution never needs them.
* The step-simulation hypothesis `ih` takes NO `hfuncs` premise: `evalStepR` resolves a
  local callee only in its own environment and never consults `lenv.funcs`
  (`IR/RealLCNFRecSemantics.lean`), so the `∀ f, lenv.funcs f = none` binder that
  `CallsF.lean`'s `ih` threads through every use is absent from the four `ih`-taking
  lemmas here. A port between the twins adds or drops that argument first.
* The `.let` arm of `evalStepR` takes its call path on `ctx.findLocalCallee?`, so the
  source-side "this value is not a local call" hypothesis is a statement about the context
  (`evalStepR_let_evalLetValue`), not about the environment.

This file imports `CallsF` for the shared predicate and the F-side non-capture lemma only; it
does not import `LowerRec.lean`, so the proofs of the recursion headline can live in either
file. `evalCodeR_fuel_mono_step` therefore re-proves the content of `LowerRec.lean`'s
`evalCodeR_fuel_mono` under the F-to-R name of its CallsF twin.
-/

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.IR.RealLCNFCallSemantics
open LeanNative.IR.RealLCNFRecSemantics
open LeanNative.Semantics

/-- A base-lookup head-miss is a filtered head-miss: this substrate resolves the call arm
    of `evalCodeRAux` through `lookupFuncRecCall?` (the intrinsic-filtered
    `lookupFuncRec?`), and the filter only removes hits, so the miss hypotheses the
    supplier lemmas below state in the base form transport. -/
private theorem callHeadMiss_of_base {Φ : List LNIRDecl} {val : LNIRExpr}
    (hnc : ∀ fn args retTy, val = .call fn args retTy false → lookupFuncRec? Φ fn = none) :
    ∀ fn args retTy, val = .call fn args retTy false → lookupFuncRecCall? Φ fn = none :=
  fun fn args retTy hv => by
    unfold lookupFuncRecCall?
    rw [hnc fn args retTy hv]

/-- At one level of `evalCodeRAux`, a `.letBind` whose head names no `Φ`-bound callee is
    `evalExpr`'s: the arm's call branch is the only place the callee slot is read. -/
private theorem evalCodeRAux_letBind_evalExpr {Φ : List LNIRDecl} {val : LNIRExpr}
    (hnc : ∀ fn args retTy, val = .call fn args retTy false → lookupFuncRecCall? Φ fn = none)
    (budget : Nat)
    (callee? : Option (VarEnv → HeapState → LNIRCode → Except UBError (Val × HeapState)))
    (env : VarEnv) (st : HeapState) (dst : VarId) (ty : LNIRType) (k : LNIRCode) :
    evalCodeRAux Φ budget callee? env st (.letBind dst ty val k) =
      match evalExpr env st val with
      | .ok (v, st') => evalCodeRAux Φ budget callee? (env.bind dst v) st' k
      | .error err => .error err := by
  cases val <;> try rfl
  case call fn args retTy isExt =>
    cases isExt
    · dsimp only [evalCodeRAux]
      rw [hnc fn args retTy rfl]
      rfl
    · rfl

/-- Mirror of `evalCodeF_letBind_evalExpr`: when the let head names no `Φ`-bound callee, the
    arm is `evalCode`'s byte for byte (modulo the recursive occurrence), at every fuel. The
    hypothesis is stated on the head in the arm's own `lookupFuncRecCall?` form, so it holds
    by `cases` for every non-call value, and through `callHeadMiss_of_base` by
    `lookupFuncRec?_reserved_call` for an intrinsic and by `lookupFuncRec?_of_evalExpr_ok`
    for an abstract right-hand side that `evalExpr` succeeds on. -/
theorem evalCodeR_letBind_evalExpr {Φ : List LNIRDecl} {val : LNIRExpr}
    (hnc : ∀ fn args retTy, val = .call fn args retTy false → lookupFuncRecCall? Φ fn = none)
    (fuel : Nat) (env : VarEnv) (st : HeapState) (dst : VarId) (ty : LNIRType)
    (k : LNIRCode) :
    evalCodeR Φ fuel env st (.letBind dst ty val k) =
      match evalExpr env st val with
      | .ok (v, st') => evalCodeR Φ fuel (env.bind dst v) st' k
      | .error err => .error err := by
  cases fuel with
  | zero => exact evalCodeRAux_letBind_evalExpr hnc 0 none env st dst ty k
  | succ n =>
    exact evalCodeRAux_letBind_evalExpr hnc (n + 1) (some (evalCodeR Φ n)) env st dst ty k

/-- One level of `evalCodeRAux` simulates another at a budget at least as large, provided
    the second callee slot reproduces every successful run of the first: every arm but
    `.letBind` is `evalCode`'s and reads the budget only as `evalParFor`'s length bound. -/
private theorem evalCodeRAux_mono_sim (Φ : List LNIRDecl) (b1 b2 : Nat) (hb : b1 ≤ b2)
    (c1 c2 : Option (VarEnv → HeapState → LNIRCode → Except UBError (Val × HeapState)))
    (hc : ∀ f1, c1 = some f1 → ∃ f2, c2 = some f2 ∧
      ∀ env st code r, f1 env st code = .ok r → f2 env st code = .ok r) :
    ∀ (c : LNIRCode) (env : VarEnv) (st : HeapState) (r : Val × HeapState),
      evalCodeRAux Φ b1 c1 env st c = .ok r → evalCodeRAux Φ b2 c2 env st c = .ok r
  | .letBind dst ty val k, env, st, r, h => by
    by_cases hmiss : ∀ fn args retTy, val = .call fn args retTy false → lookupFuncRecCall? Φ fn = none
    · rw [evalCodeRAux_letBind_evalExpr hmiss] at h ⊢
      cases he : evalExpr env st val with
      | error _ => rw [he] at h; exact nomatch h
      | ok p =>
        rw [he] at h
        exact evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc k (env.bind dst p.1) p.2 r h
    · -- a resolved call: the callee slot is read, and the continuation runs at this level
      obtain ⟨fn, args, retTy, hv, ld, hlk⟩ : ∃ fn args retTy, val = .call fn args retTy false ∧
          ∃ ld, lookupFuncRecCall? Φ fn = some ld :=
        Classical.byContradiction fun hcon => hmiss fun fn args retTy hv => by
          cases hlk : lookupFuncRecCall? Φ fn with
          | none => rfl
          | some ld => exact absurd ⟨fn, args, retTy, hv, ld, hlk⟩ hcon
      subst hv
      dsimp only [evalCodeRAux] at h ⊢
      rw [hlk] at h ⊢
      dsimp only at h ⊢
      cases hc1 : c1 with
      | none => rw [hc1] at h; exact nomatch h
      | some f1 =>
        obtain ⟨f2, hc2, hf⟩ := hc f1 hc1
        -- the slots occur in the continuation too, so substitute them everywhere
        subst hc1 hc2
        dsimp only at h ⊢
        cases hvl : evalVarList env args with
        | error _ => rw [hvl] at h; exact nomatch h
        | ok vals =>
          rw [hvl] at h; dsimp only at h ⊢
          by_cases hl : vals.length = ld.params.length
          · simp only [hl, ↓reduceIte] at h ⊢
            cases hcal : f1
                ((ld.params.zip vals).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
                st ld.body with
            | error _ => rw [hcal] at h; exact nomatch h
            | ok pr =>
              rw [hcal] at h
              rw [hf _ _ _ pr hcal]
              exact evalCodeRAux_mono_sim Φ b1 b2 hb (some f1) (some f2) hc k
                (env.bind dst pr.1) pr.2 r h
          · simp only [hl, ↓reduceIte] at h; exact nomatch h
  | .rawStore pv iv vv elemTy k, env, st, r, h => by
    dsimp only [evalCodeRAux] at h ⊢
    cases hp : env pv <;> cases hi : env iv <;>
      cases hv : env vv <;> simp only [hp, hi, hv] at h <;> try contradiction
    rename_i vp vi vv0
    cases vp <;> cases vi <;>
      cases vv0 <;> simp only at h ⊢ <;> try contradiction
    all_goals (
      rename_i bufId idx val
      cases hw : st.writeElemExclusive bufId idx.toNat (maskElemVal elemTy val) <;>
        simp only [hw] at h ⊢
      · contradiction
      · rename_i st1; exact evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc k env st1 r h)
  | .incRef ov cnt k, env, st, r, h => by
    dsimp only [evalCodeRAux] at h ⊢
    cases he : st.evalIncRef env ov cnt with
    | error _ => rw [he] at h; exact nomatch h
    | ok st1 => rw [he] at h; exact evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc k env st1 r h
  | .decRef ov cnt k, env, st, r, h => by
    dsimp only [evalCodeRAux] at h ⊢
    cases he : st.evalDecRef env ov cnt with
    | error _ => rw [he] at h; exact nomatch h
    | ok st1 => rw [he] at h; exact evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc k env st1 r h
  | .ite cv t e, env, st, r, h => by
    dsimp only [evalCodeRAux] at h ⊢
    cases hcv : env cv <;> rw [hcv] at h
    · exact nomatch h
    · rename_i vc; cases vc with
      | bool b => cases b <;> exact evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc _ env st r h
      | u64 n => by_cases hn : n != 0 <;> simp only [hn, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
          exact evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc _ env st r h
      | u256 w => by_cases hw : w != UInt256.zero <;>
          simp only [hw, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
          exact evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc _ env st r h
      | _ => exact nomatch h
  | .seqFor idxVar loVar hiVar accVar accInit _ stepBody k, env, st, r, h => by
    dsimp only [evalCodeRAux] at h ⊢
    cases hlo : env loVar <;> cases hhi : env hiVar <;>
      cases hain : env accInit <;> simp only [hlo, hhi, hain] at h <;> try contradiction
    rename_i vlo vhi initVal
    cases vlo <;> cases vhi <;>
      simp only at h ⊢ <;> try contradiction
    rename_i lo hi
    have hloop : ∀ (count cur : Nat) (acc : Val) (env0 : VarEnv) (st0 : HeapState)
        (r0 : Val × HeapState),
        evalSeqLoop count cur idxVar accVar acc env0 st0
          (fun se ss => evalCodeRAux Φ b1 c1 se ss stepBody) = .ok r0 →
        evalSeqLoop count cur idxVar accVar acc env0 st0
          (fun se ss => evalCodeRAux Φ b2 c2 se ss stepBody) = .ok r0 := by
      intro count
      induction count with
      | zero => intro _ _ _ _ _ hr; exact hr
      | succ count ihc =>
        intro cur acc env0 st0 r0 hr
        dsimp only [evalSeqLoop] at hr ⊢
        cases hs : evalCodeRAux Φ b1 c1
            ((env0.bind idxVar (.u64 cur.toUInt64)).bind accVar acc) st0 stepBody with
        | error _ => rw [hs] at hr; exact nomatch hr
        | ok pr =>
          rw [hs] at hr
          rw [evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc stepBody _ st0 pr hs]
          exact ihc (cur + 1) pr.1 env0 pr.2 r0 hr
    cases hl : evalSeqLoop (hi.toNat - lo.toNat) lo.toNat idxVar accVar initVal env st
        (fun se ss => evalCodeRAux Φ b1 c1 se ss stepBody) with
    | error _ => rw [hl] at h; exact nomatch h
    | ok pr =>
      rw [hl] at h; rw [hloop _ _ _ _ _ pr hl]
      exact evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc k (env.bind accVar pr.1) pr.2 r h
  | .parFor outVar lenVar inputs elemTy kernel k, env, st, r, h => by
    dsimp only [evalCodeRAux] at h ⊢
    have hpf : ∀ r', evalParFor b1 env st lenVar inputs kernel elemTy = .ok r' →
        evalParFor b2 env st lenVar inputs kernel elemTy = .ok r' := by
      intro r' hp; unfold evalParFor at hp ⊢
      cases hl : env lenVar <;> rw [hl] at hp
      · exact nomatch hp
      · rename_i vl
        cases vl with
        | u64 n =>
          dsimp only at hp ⊢
          by_cases hgt : n.toNat > b1
          · simp only [hgt, ↓reduceIte] at hp; exact nomatch hp
          · have hgt' : ¬(n.toNat > b2) := by omega
            simp only [hgt, hgt', ↓reduceIte] at hp ⊢; exact hp
        | _ => exact nomatch hp
    cases hp : evalParFor b1 env st lenVar inputs kernel elemTy with
    | error _ => rw [hp] at h; exact nomatch h
    | ok pr =>
      rw [hp] at h; rw [hpf pr hp]
      exact evalCodeRAux_mono_sim Φ b1 b2 hb c1 c2 hc k (env.bind outVar pr.1) pr.2 r h
  | .ret _, _, _, _, h => by
    dsimp only [evalCodeRAux] at h ⊢; exact h
  | .unreachable, _, _, _, h => by
    dsimp only [evalCodeRAux] at h ⊢; exact h

/-- Mirror of `evalCodeF_fuel_mono_step`: one more unit of fuel reproduces every successful
    run. The LNIR fuel bounds call depth, so the step goes through the callee slot: a
    resolved call at level `f + 1` runs its callee at `evalCodeR Φ f`, which the induction
    hypothesis upgrades to `evalCodeR Φ (f + 1)`, the callee at level `f + 2`. -/
theorem evalCodeR_fuel_mono_step (Φ : List LNIRDecl) (f : Nat) :
    ∀ (c : LNIRCode) (venv : VarEnv) (hst : HeapState) (v : Val) (hst' : HeapState),
    evalCodeR Φ f venv hst c = .ok (v, hst') → evalCodeR Φ (f + 1) venv hst c = .ok (v, hst') := by
  induction f with
  | zero =>
    intro c venv hst v hst' h
    exact evalCodeRAux_mono_sim Φ 0 1 (Nat.zero_le 1) none (some (evalCodeR Φ 0))
      (fun _ h1 => nomatch h1) c venv hst (v, hst') h
  | succ n ih =>
    intro c venv hst v hst' h
    refine evalCodeRAux_mono_sim Φ (n + 1) (n + 1 + 1) (Nat.le_succ _) (some (evalCodeR Φ n))
      (some (evalCodeR Φ (n + 1))) ?_ c venv hst (v, hst') h
    intro f1 h1
    injection h1 with h1
    subst h1
    exact ⟨_, rfl, fun env st code r hr => by
      obtain ⟨a, b⟩ := r; exact ih code env st a b hr⟩

/-- A name bound by no entry misses `lookupFuncRec?`, the BASE lookup. The evaluator's own
    call resolution is the intrinsic-filtered `lookupFuncRecCall?` (the file header); the
    base form exists for miss hypotheses stated upstream of the filter, which
    `callHeadMiss_of_base` transports. -/
theorem lookupFuncRec?_eq_none {Φ : List LNIRDecl} {fn : String}
    (h : ∀ ld ∈ Φ, ld.name ≠ fn) : lookupFuncRec? Φ fn = none := by
  cases hlk : lookupFuncRec? Φ fn with
  | none => rfl
  | some ld =>
    obtain ⟨hm, hn⟩ := lookupFuncRec?_mem Φ fn ld hlk
    exact absurd hn (h ld hm)

/-- A reserved runtime intrinsic (a `builtinCallNames` member) misses the BASE lookup
    under an environment of unreserved names. The hypothesis is load-bearing for this
    base-form statement only — `lookupFuncRec?` itself carries no intrinsic filter. The
    filtered `lookupFuncRecCall?` the evaluator consults refuses a builtin under EVERY
    environment (`lookupFuncRecCall?_builtin`, `Semantics/EvalRec.lean`), which is what
    the audited extension chain in `LowerRec.lean` uses with no freshness hypothesis. -/
theorem lookupFuncRec?_reserved {fn : String} (hfn : reservedRuntimeName fn = true)
    {Φ : List LNIRDecl} (hres : ∀ ld ∈ Φ, reservedRuntimeName ld.name = false) :
    lookupFuncRec? Φ fn = none :=
  lookupFuncRec?_eq_none (fun ld hld heq => by
    have h1 := hres ld hld; rw [heq, hfn] at h1; exact nomatch h1)

/-- `lookupFuncRec?_reserved`, in the shape `evalCodeR_letBind_evalExpr` consumes for a let
    whose head is the non-extern call `fn args retTy`. -/
theorem lookupFuncRec?_reserved_call {fn : String} (hfn : reservedRuntimeName fn = true)
    {Φ : List LNIRDecl} (hres : ∀ ld ∈ Φ, reservedRuntimeName ld.name = false)
    (args : List VarId) (retTy : LNIRType) :
    ∀ fn' args' retTy', LNIRExpr.call fn args retTy false = .call fn' args' retTy' false →
      lookupFuncRec? Φ fn' = none := by
  intro fn' args' retTy' h
  cases h
  exact lookupFuncRec?_reserved hfn hres

/-- Every non-extern `.call` that `evalExpr` interprets successfully names a reserved runtime
    intrinsic (read off its name chain: extern calls and unknown names error). The F-side
    non-capture lemma, applied to a one-entry environment named `fn`, gives it: such an
    environment captures the call unless `fn` is reserved. -/
theorem evalExpr_call_ok_reservedName (env : VarEnv) (st : HeapState) (fn : String)
    (args : List VarId) (retTy : LNIRType) (r : Val × HeapState)
    (h : evalExpr env st (.call fn args retTy false) = .ok r) :
    reservedRuntimeName fn = true := by
  cases hres : reservedRuntimeName fn with
  | true => rfl
  | false =>
    have hnone := FuncEnv.callTarget?_of_evalExpr_ok
      (Φ := [({ name := fn, params := [], retTy := retTy, body := .unreachable }, 0)]) h
    -- The substrate's `callTarget?` carries the intrinsic filter; an unreserved name is
    -- no builtin (`reservedRuntimeName_of_builtin`), so the filter passes the hit through.
    have hnb : builtinCallNames.contains fn = false := by
      cases hcb : builtinCallNames.contains fn
      · rfl
      · rw [reservedRuntimeName_of_builtin hcb] at hres
        exact nomatch hres
    simp only [FuncEnv.callTarget?, FuncEnv.lookup?, BEq.rfl, ↓reduceIte, Option.map_some,
      Option.bind, hnb, Bool.false_eq_true, reduceCtorEq] at hnone

/-- Twin of `FuncEnv.callTarget?_of_evalExpr_ok`: under an environment of unreserved names
    the lookup misses on every call head an `evalExpr` success covers, so the `Φ`-first
    dispatch of `evalCodeR` never captures an expression the old evaluator succeeds on. This
    is the abstract-`rhs` fact the non-call let mirror consumes. -/
theorem lookupFuncRec?_of_evalExpr_ok {Φ : List LNIRDecl}
    (hres : ∀ ld ∈ Φ, reservedRuntimeName ld.name = false)
    {env : VarEnv} {st : HeapState} {e : LNIRExpr} {pr : Val × HeapState}
    (hok : evalExpr env st e = .ok pr) :
    ∀ fn args retTy, e = .call fn args retTy false → lookupFuncRec? Φ fn = none := by
  intro fn args retTy he
  subst he
  exact lookupFuncRec?_reserved (evalExpr_call_ok_reservedName env st fn args retTy pr hok) hres

/-- Mirror of `allocZeroScalarSlotsPure_relF`'s wrap conjunct carrier at a fixed `Φ`: the
    zero-slot wrapper peels through `evalCodeR` exactly as through `evalCode`, because
    every wrapped binding is a `.scalar` expression (no call head, so the let head is
    `evalExpr`'s whatever `Φ` holds). -/
theorem allocZeroScalarSlotsPure_relR (Φ : List LNIRDecl) :
    ∀ (slots : List (Option Nat × LNIRType)) (st : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
      (fuel : Nat) (hst : HeapState),
      BridgeStateInv st lenv venv →
      ∃ venvZ,
        BridgeStateInv (allocZeroScalarSlotsPure st slots).2 lenv venvZ ∧
        (∀ u, u < st.nextVarId → venvZ u = venv u) ∧
        evalVarList venvZ ((allocZeroScalarSlotsPure st slots).1.map Prod.fst) =
          .ok (slots.map fun _ => Val.u64 0) ∧
        ∀ body, evalCodeR Φ (fuel + 1) venv hst
            (wrapZeroScalarSlotsPure (allocZeroScalarSlotsPure st slots).1 body) =
          evalCodeR Φ (fuel + 1) venvZ hst body
  | [], st, _, venv, _, _, hinv =>
    ⟨venv, hinv, fun _ _ => rfl, rfl, fun _ => rfl⟩
  | (_, sTy) :: rest, st, lenv, venv, fuel, hst, hinv => by
    dsimp only [allocZeroScalarSlotsPure, wrapZeroScalarSlotsPure]
    rcases freshVar_spec st sTy with ⟨hfv1, hfvNext, _, _, _, _⟩
    let z := (st.freshVar sTy).1
    let st1 := (st.freshVar sTy).2
    let venv1 := venv.bind z (.u64 0)
    have hinv1 : BridgeStateInv st1 lenv venv1 :=
      bridgeInv_freshVar st lenv venv sTy (.u64 0) hinv
    rcases allocZeroScalarSlotsPure_relR Φ rest st1 lenv venv1 fuel hst hinv1 with
      ⟨venvZ, hinvZ, hagree1, hvlRest, hwrapRest⟩
    have hzLt1 : z < st1.nextVarId := by
      dsimp only [z, st1]; rw [hfv1, hfvNext]; exact Nat.lt_succ_self _
    have hzZ : venvZ z = some (.u64 0) :=
      (hagree1 z hzLt1).trans (VarEnv.bind_self venv z (.u64 0))
    refine ⟨venvZ, hinvZ, fun u hu => ?_, ?_, fun body => ?_⟩
    · have huLtZ : u < z := by dsimp only [z]; rw [hfv1]; exact hu
      have huLt1 : u < st1.nextVarId := Nat.lt_trans huLtZ hzLt1
      exact (hagree1 u huLt1).trans (venv_bind_fresh venv z u huLtZ (.u64 0))
    · dsimp only [List.map, evalVarList]
      rw [hzZ, hvlRest]
    · rw [evalCodeR_letBind_evalExpr (fun _ _ _ h => by cases h)]
      dsimp only [evalExpr, evalScalarExpr]
      exact hwrapRest body

/-- One level of `evalCodeRAux` on an `.ite` whose condition `asBool` reads as `b`. -/
private theorem evalCodeRAux_ite_asBool (Φ : List LNIRDecl) (budget : Nat)
    (callee? : Option (VarEnv → HeapState → LNIRCode → Except UBError (Val × HeapState)))
    (venv : VarEnv) (hst : HeapState) (condVar : VarId) (cond : Val) (b : Bool)
    (thenB elseB : LNIRCode)
    (hcond : venv condVar = some cond) (hb : asBool cond = .ok b) :
    evalCodeRAux Φ budget callee? venv hst (.ite condVar thenB elseB) =
      if b then evalCodeRAux Φ budget callee? venv hst thenB
      else evalCodeRAux Φ budget callee? venv hst elseB := by
  dsimp only [evalCodeRAux]
  rw [hcond]
  cases cond with
  | bool b0 =>
    injection hb with heq; subst b0
    cases b <;> rfl
  | u64 n => injection hb with heq; subst b; rfl
  | u256 w => injection hb with heq; subst b; rfl
  | _ => exact nomatch hb

/-- Mirror of `evalCodeF_ite_asBool` (itself a mirror of `evalCode_ite_asBool`, JpTag) at a
    fixed `Φ`, at every fuel. -/
private theorem evalCodeR_ite_asBool (Φ : List LNIRDecl) (fuel : Nat) (venv : VarEnv)
    (hst : HeapState) (condVar : VarId) (cond : Val) (b : Bool) (thenB elseB : LNIRCode)
    (hcond : venv condVar = some cond) (hb : asBool cond = .ok b) :
    evalCodeR Φ fuel venv hst (.ite condVar thenB elseB) =
      if b then evalCodeR Φ fuel venv hst thenB else evalCodeR Φ fuel venv hst elseB := by
  cases fuel with
  | zero => exact evalCodeRAux_ite_asBool Φ 0 none venv hst condVar cond b thenB elseB hcond hb
  | succ n =>
    exact evalCodeRAux_ite_asBool Φ (n + 1) (some (evalCodeR Φ n)) venv hst condVar cond b
      thenB elseB hcond hb

/-- Mirror of `tag_branch_soundF` (itself a mirror of `tag_branch_sound`, JpTag) with both
    environments threaded: the branch continuations now evaluate under `evalStepR Δ` on the
    source side and the lowered branch code under `evalCodeR Φ`; the lowering side is
    unchanged. -/
theorem tag_branch_soundR (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx))
    (Φ : List LNIRDecl)
    (fuel : Nat) (ctx : RealBridgeCtx) (lenv envIn : LEnv)
    (venv : VarEnv) (hst hst' : HeapState) (v cond : Val)
    (condVar : VarId) (condTy : LNIRType) (cidx : Nat) (isBool : Bool) (idx : Nat)
    (discr? : Option Lean.FVarId) (rest : List (Lean.Compiler.LCNF.Alt .impure))
    (altCode : Lean.Compiler.LCNF.Code .impure)
    (yesCode noCode code : LNIRCode) (st2 st' : RealBridgeState)
    (hi1 : lnirTypeEq condTy .i1 = true → isBool = true)
    (hcondV : venv condVar = some cond)
    (hyes : ∀ venvY, (∀ u, u < st2.nextVarId → venvY u = venv u) →
      evalStepR Δ fuel ctx envIn hst (.inl altCode) = .ok (v, hst') →
      evalCodeR Φ (fuel + 1) venvY hst yesCode = .ok (v, hst'))
    (hno : ∀ venvN, (∀ u, u < st2.nextVarId → venvN u = venv u) →
      evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest)) = .ok (v, hst') →
      evalCodeR Φ (fuel + 1) venvN hst noCode = .ok (v, hst'))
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
             if b then evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
             else evalStepR Δ fuel ctx envIn hst (.inl altCode)
           else if cidx == 1 then
             if b then evalStepR Δ fuel ctx envIn hst (.inl altCode)
             else evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
           else evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
         | .error e => .error e
       else
         match cond with
         | .u64 n =>
           if n == cidx.toUInt64 then evalStepR Δ fuel ctx envIn hst (.inl altCode)
           else evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, rest))
         | _ => .error (.typeError "evalBinOp: invalid operand types")) = .ok (v, hst')) :
     evalCodeR Φ (fuel + 1) venv hst code = .ok (v, hst') := by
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
      rw [evalCodeR_letBind_evalExpr (fun _ _ _ h => by cases h)]
      rw [(freshVar_spec st2 .i1).1]
      dsimp only [evalExpr, evalScalarExpr]; rw [hcondV]; dsimp only [evalBinOp, ↓reduceIte]
      let cmpVar := st2.nextVarId
      cases hn : (n == cidx.toUInt64) <;> simp only [hn, Bool.false_eq_true, ↓reduceIte] at hev ⊢
      · rw [evalCodeR_ite_asBool Φ (fuel + 1) _ hst cmpVar (.bool false) false yesCode noCode
          (VarEnv.bind_self _ _ _) rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hno (venv.bind cmpVar (.bool false))
          (fun u hu => venv_bind_fresh venv cmpVar u hu (.bool false)) hev
      · rw [evalCodeR_ite_asBool Φ (fuel + 1) _ hst cmpVar (.bool true) true yesCode noCode
          (VarEnv.bind_self _ _ _) rfl]
        simp only [↓reduceIte]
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
          rw [evalCodeR_ite_asBool Φ (fuel + 1) venv hst condVar cond b yesCode noCode hcondV hab]
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hev ⊢
          · exact hno venv (fun _ _ => rfl) hev
          · exact hyes venv (fun _ _ => rfl) hev
      · simp only [hc0, ↓reduceIte] at hev ⊢
        rw [evalCodeR_ite_asBool Φ (fuel + 1) venv hst condVar cond b noCode yesCode hcondV hab]
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hev ⊢
        · exact hyes venv (fun _ _ => rfl) hev
        · exact hno venv (fun _ _ => rfl) hev

/-- Mirror of `lowerStepInr_soundF` (itself a mirror of `lowerStepInr_sound`, StepCases) with
    both environments threaded; the induction hypothesis is a parameter exactly as in L1 and
    L2, so the call rule never appears here: the recursion headline instantiates it with its
    own `ih`, supplied by the induction on the fuel. The lowering fuel `fuelL` and the
    evaluation fuel `fuel` are separate binders (see the module header); `fuelL := fuel` is
    the F statement. -/
theorem lowerStepInr_soundR (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx))
    (Φ : List LNIRDecl) (fuel fuelL : Nat) (ctx : RealBridgeCtx)
    (ih : ∀ (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
      (target : Lean.Compiler.LCNF.Code .impure ⊕
        (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
      (code : LNIRCode),
      BridgeStateInv st lenv venv →
      lowerImpureStepPure fuelL ctx st target = .ok (code, st') →
      (match target with
       | .inl c => evalStepR Δ fuel ctx lenv hst (.inl c) = .ok (v, hst')
       | .inr (condVar, isBool, idx, discr?, alts) =>
         condVar < st.nextVarId ∧
         (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
         (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
         ∃ cond, venv condVar = some cond ∧
           evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
      evalCodeR Φ fuel venv hst code = .ok (v, hst'))
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (condVar : VarId) (isBool : Bool) (idx : Nat) (discr? : Option Lean.FVarId)
    (alts : List (Lean.Compiler.LCNF.Alt .impure)) (code : LNIRCode) (cond : Val)
    (hinv : BridgeStateInv st lenv venv)
    (h_lower : lowerImpureStepPure (fuelL + 1) ctx st (.inr (condVar, isBool, idx, discr?, alts)) = .ok (code, st'))
    (hcondLt : condVar < st.nextVarId)
    (hdiscr : ∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true)
    (hi1 : lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true)
    (hcondV : venv condVar = some cond)
    (h_eval : evalStepR Δ (fuel + 1) ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) :
    evalCodeR Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  dsimp only [lowerImpureStepPure] at h_lower
  rw [evalStepR.eq_def] at h_eval
  simp only at h_eval
  cases alts with
  | nil => exact nomatch h_eval
  | cons alt rest =>
    cases rest with
    | nil =>
      cases alt with
      | alt cn ps c _ =>
        dsimp only at h_lower h_eval
        cases hemp : (!ps.isEmpty) <;> simp only [hemp, ↓reduceIte, Bool.false_eq_true] at h_lower
        · exact evalCodeR_fuel_mono_step Φ fuel code venv hst v hst'
            (ih st st' lenv venv hst hst' v (.inl c) code hinv h_lower h_eval)
        · exact nomatch h_lower
      | ctorAlt info c _ =>
        dsimp only at h_lower h_eval
        rcases discr_env_inv st lenv venv discr? info.name hinv hdiscr with ⟨hinvIn, _⟩
        change (match lowerImpureStepPure fuelL ctx
            (match discr?.bind st.lookupFVar? with
             | some dv => st.setActiveCtor dv info.name | none => st)
            (.inl c) with
          | Except.ok (c0, stOut) =>
            Except.ok (c0,
                ({ stOut with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                : RealBridgeState))
          | Except.error e => Except.error e) = Except.ok (code, st') at h_lower
        cases hc : lowerImpureStepPure fuelL ctx
            (match discr?.bind st.lookupFVar? with
             | some dv => st.setActiveCtor dv info.name | none => st)
            (.inl c) with
        | error _ => rw [hc] at h_lower; exact nomatch h_lower
        | ok pr =>
          rw [hc] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
          exact evalCodeR_fuel_mono_step Φ fuel pr.1 venv hst v hst'
            (ih _ pr.2 _ venv hst hst' v (.inl c) pr.1 hinvIn hc h_eval)
      | default c =>
        exact evalCodeR_fuel_mono_step Φ fuel code venv hst v hst'
          (ih _ st' _ venv hst hst' v (.inl c) code (default_env_inv ctx st lenv venv discr? hinv hdiscr)
            h_lower h_eval)
    | cons alt2 rest2 =>
      cases alt with
      | default c =>
        exact evalCodeR_fuel_mono_step Φ fuel code venv hst v hst'
          (ih _ st' _ venv hst hst' v (.inl c) code (default_env_inv ctx st lenv venv discr? hinv hdiscr)
            h_lower h_eval)
      | ctorAlt info c _ =>
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
        dsimp only at h_eval
        rcases discr_env_inv st lenv venv discr? info.name hinv hdiscr with ⟨hinvIn, hnextIn, htyIn⟩
        cases hD : discr?.bind st.lookupFVar? with
        | none =>
          rw [hD] at h_lower hinvIn hnextIn htyIn; dsimp only at h_lower hinvIn hnextIn htyIn
          cases h1 : lowerImpureStepPure fuelL ctx st (.inl c) with
          | error _ => rw [h1] at h_lower; exact nomatch h_lower
          | ok p1 =>
            rw [h1] at h_lower; rcases p1 with ⟨yesCode, st1⟩; dsimp only at h_lower
            rcases lowerImpureStepPure_mono fuelL ctx st st1 (.inl c) yesCode h1 with ⟨hn1, ht1⟩
            have hinv1R : BridgeStateInv
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                lenv venv :=
              bridgeInv_ext st _ lenv venv hinv hn1 (fun u hu => ht1 u hu) rfl (fun _ _ => rfl) rfl
            have hinvNo : BridgeStateInv
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                (lenv.ctorAltNo discr? info.name) venv := by
              have h0 := ctorAltNo_env_inv st
                  { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                  lenv venv discr? info.name hinv hinv1R rfl hdiscr
              rw [hD] at h0; exact h0
            cases h2 : lowerImpureStepPure fuelL ctx
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) with
            | error _ => rw [h2] at h_lower; exact nomatch h_lower
            | ok p2 =>
              rw [h2] at h_lower; rcases p2 with ⟨noCode, st2⟩; dsimp only at h_lower
              rcases lowerImpureStepPure_mono fuelL ctx
                  { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                  st2 (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode h2 with ⟨hn2, _⟩
              have hgeBase : st.nextVarId ≤ st2.nextVarId := Nat.le_trans hn1 hn2
              have hyes : ∀ venvY, (∀ u, u < st2.nextVarId → venvY u = venv u) →
                  evalStepR Δ fuel ctx
                    (match discr? with
                     | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx info.name else lenv
                     | none => lenv)
                    hst (.inl c) = .ok (v, hst') →
                  evalCodeR Φ (fuel + 1) venvY hst yesCode = .ok (v, hst') := by
                intro venvY hge hev
                exact evalCodeR_fuel_mono_step Φ fuel yesCode venvY hst v hst'
                  (ih st st1 _ venvY hst hst' v (.inl c) yesCode
                    (bridgeInv_venv_agree st _ venv venvY hinvIn
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hgeBase))) h1 hev)
              have hno : ∀ venvN, (∀ u, u < st2.nextVarId → venvN u = venv u) →
                  evalStepR Δ fuel ctx (lenv.ctorAltNo discr? info.name) hst
                      (.inr (cond, isBool, idx + 1, discr?, alt2 :: rest2)) =
                    .ok (v, hst') →
                  evalCodeR Φ (fuel + 1) venvN hst noCode = .ok (v, hst') := by
                intro venvN hge hev
                exact evalCodeR_fuel_mono_step Φ fuel noCode venvN hst v hst'
                  (ih { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                    st2 (lenv.ctorAltNo discr? info.name) venvN hst hst' v
                    (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode
                    (bridgeInv_venv_agree _ _ venv venvN hinvNo
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hn2))) h2
                    ⟨Nat.lt_of_lt_of_le hcondLt hn1, fun dx hdx => by
                      have := hdiscr dx hdx
                      change (st.lookupFVar? dx).isSome = true at this
                      simp only [RealBridgeState.lookupFVar?]; exact this,
                     fun h => hi1 (by
                       have hty1R : st1.getVarType condVar = st.getVarType condVar := ht1 condVar hcondLt
                       change lnirTypeEq (st1.getVarType condVar) .i1 = true at h
                       rw [hty1R] at h; exact h),
                     cond, by rw [hge condVar (Nat.lt_of_lt_of_le hcondLt hgeBase)]; exact hcondV, hev⟩)
              exact tag_branch_soundR Δ Φ fuel ctx (lenv.ctorAltNo discr? info.name)
                (match discr? with
                 | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx info.name else lenv
                 | none => lenv)
                venv hst hst' v cond condVar
                (st.getVarType condVar) info.cidx isBool idx discr? (alt2 :: rest2) c
                yesCode noCode code st2 st' hi1 hcondV hyes hno h_lower h_eval
        | some dv =>
          rw [hD] at h_lower hinvIn hnextIn htyIn; dsimp only at h_lower hinvIn hnextIn htyIn
          let stIn := st.setActiveCtor dv info.name
          cases h1 : lowerImpureStepPure fuelL ctx stIn (.inl c) with
          | error _ => rw [h1] at h_lower; exact nomatch h_lower
          | ok p1 =>
            rw [h1] at h_lower; rcases p1 with ⟨yesCode, st1⟩; dsimp only at h_lower
            rcases lowerImpureStepPure_mono fuelL ctx stIn st1 (.inl c) yesCode h1 with ⟨hn1, ht1⟩
            have hbase1 : st.nextVarId ≤ st1.nextVarId := hn1
            have hinv1R : BridgeStateInv
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                lenv venv :=
              bridgeInv_ext st _ lenv venv hinv hbase1
                (fun u hu => ht1 u hu) rfl (fun _ _ => rfl) rfl
            have hinvNo : BridgeStateInv
                (({ st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor,
                             jpDecls := st.jpDecls, excluded := st.excluded } : RealBridgeState).addExcluded
                    dv info.name)
                (lenv.ctorAltNo discr? info.name) venv := by
              have h0 := ctorAltNo_env_inv st
                  { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                  lenv venv discr? info.name hinv hinv1R rfl hdiscr
              rw [hD] at h0; exact h0
            cases h2 : lowerImpureStepPure fuelL ctx
                (({ st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor,
                             jpDecls := st.jpDecls, excluded := st.excluded } : RealBridgeState).addExcluded
                    dv info.name)
                (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) with
            | error _ => rw [h2] at h_lower; exact nomatch h_lower
            | ok p2 =>
              rw [h2] at h_lower; rcases p2 with ⟨noCode, st2⟩; dsimp only at h_lower
              rcases lowerImpureStepPure_mono fuelL ctx
                  (({ st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor,
                               jpDecls := st.jpDecls, excluded := st.excluded } : RealBridgeState).addExcluded
                      dv info.name)
                  st2 (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode h2 with ⟨hn2, _⟩
              have hgeBase : st.nextVarId ≤ st2.nextVarId := Nat.le_trans hbase1 hn2
              have hyes : ∀ venvY, (∀ u, u < st2.nextVarId → venvY u = venv u) →
                  evalStepR Δ fuel ctx
                    (match discr? with
                     | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx info.name else lenv
                     | none => lenv)
                    hst (.inl c) = .ok (v, hst') →
                  evalCodeR Φ (fuel + 1) venvY hst yesCode = .ok (v, hst') := by
                intro venvY hge hev
                exact evalCodeR_fuel_mono_step Φ fuel yesCode venvY hst v hst'
                  (ih stIn st1 _ venvY hst hst' v (.inl c) yesCode
                    (bridgeInv_venv_agree stIn _ venv venvY hinvIn
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hgeBase))) h1 hev)
              have hno : ∀ venvN, (∀ u, u < st2.nextVarId → venvN u = venv u) →
                  evalStepR Δ fuel ctx (lenv.ctorAltNo discr? info.name) hst
                      (.inr (cond, isBool, idx + 1, discr?, alt2 :: rest2)) =
                    .ok (v, hst') →
                  evalCodeR Φ (fuel + 1) venvN hst noCode = .ok (v, hst') := by
                intro venvN hge hev
                exact evalCodeR_fuel_mono_step Φ fuel noCode venvN hst v hst'
                  (ih
                      (({ st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor,
                                   jpDecls := st.jpDecls, excluded := st.excluded } : RealBridgeState).addExcluded
                          dv info.name)
                    st2 (lenv.ctorAltNo discr? info.name) venvN hst hst' v
                    (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode
                    (bridgeInv_venv_agree _ _ venv venvN hinvNo
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hn2))) h2
                    ⟨Nat.lt_of_lt_of_le hcondLt hbase1, fun dx hdx => by
                      have := hdiscr dx hdx
                      change (st.lookupFVar? dx).isSome = true at this
                      simp only [RealBridgeState.lookupFVar?, RealBridgeState.addExcluded]; exact this,
                     fun h => hi1 (by
                       have hty1R : st1.getVarType condVar = st.getVarType condVar := ht1 condVar hcondLt
                       change lnirTypeEq (st1.getVarType condVar) .i1 = true at h
                       rw [hty1R] at h; exact h),
                     cond, by rw [hge condVar (Nat.lt_of_lt_of_le hcondLt hgeBase)]; exact hcondV, hev⟩)
              exact tag_branch_soundR Δ Φ fuel ctx (lenv.ctorAltNo discr? info.name)
                (match discr? with
                 | some dx => if (lenv.vals dx).isSome then lenv.withCtor dx info.name else lenv
                 | none => lenv)
                venv hst hst' v cond condVar
                (st.getVarType condVar) info.cidx isBool idx discr? (alt2 :: rest2) c
                yesCode noCode code st2 st' hi1 hcondV hyes hno h_lower h_eval
      | alt ctorName params c _ =>
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw,
          MonadExceptOf.throw, throwThe] at h_lower
        dsimp only at h_eval
        cases hemp : (!params.isEmpty) <;> simp only [hemp, ↓reduceIte, Bool.false_eq_true] at h_lower
        · cases h1 : lowerImpureStepPure fuelL ctx st (.inl c) with
          | error _ => rw [h1] at h_lower; exact nomatch h_lower
          | ok p1 =>
            rw [h1] at h_lower; rcases p1 with ⟨yesCode, st1⟩; dsimp only at h_lower
            rcases lowerImpureStepPure_mono fuelL ctx st st1 (.inl c) yesCode h1 with ⟨hn1, ht1⟩
            have hinv1R : BridgeStateInv
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                lenv venv :=
              bridgeInv_ext st _ lenv venv hinv hn1
                (fun u hu => by change st1.getVarType u = st.getVarType u; exact ht1 u hu) rfl
                (fun _ _ => rfl) rfl
            cases h2 : lowerImpureStepPure fuelL ctx
                { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) with
            | error _ => rw [h2] at h_lower; exact nomatch h_lower
            | ok p2 =>
              rw [h2] at h_lower; rcases p2 with ⟨noCode, st2⟩; dsimp only at h_lower
              rcases lowerImpureStepPure_mono fuelL ctx
                  { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                  st2 (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode h2 with ⟨hn2, ht2⟩
              have hcondLt2 : condVar < st2.nextVarId := Nat.lt_of_lt_of_le hcondLt (Nat.le_trans hn1 hn2)
              have hgeBase : st.nextVarId ≤ st2.nextVarId := Nat.le_trans hn1 hn2
              have hyes : ∀ venvY, (∀ u, u < st2.nextVarId → venvY u = venv u) →
                  evalStepR Δ fuel ctx lenv hst (.inl c) = .ok (v, hst') →
                  evalCodeR Φ (fuel + 1) venvY hst yesCode = .ok (v, hst') := by
                intro venvY hge hev
                exact evalCodeR_fuel_mono_step Φ fuel yesCode venvY hst v hst'
                  (ih st st1 lenv venvY hst hst' v (.inl c) yesCode
                    (bridgeInv_venv_agree st lenv venv venvY hinv
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hgeBase))) h1 hev)
              have hno : ∀ venvN, (∀ u, u < st2.nextVarId → venvN u = venv u) →
                  evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx + 1, discr?, alt2 :: rest2)) =
                    .ok (v, hst') →
                  evalCodeR Φ (fuel + 1) venvN hst noCode = .ok (v, hst') := by
                intro venvN hge hev
                exact evalCodeR_fuel_mono_step Φ fuel noCode venvN hst v hst'
                  (ih { st1 with fvarMap := st.fvarMap, activeCtor := st.activeCtor, jpDecls := st.jpDecls, excluded := st.excluded }
                    st2 lenv venvN hst hst' v
                    (.inr (condVar, isBool, idx + 1, discr?, alt2 :: rest2)) noCode
                    (bridgeInv_venv_agree _ lenv venv venvN hinv1R
                      (fun u hu => hge u (Nat.lt_of_lt_of_le hu hn2))) h2
                    ⟨Nat.lt_of_lt_of_le hcondLt hn1, fun dx hdx => by
                      have := hdiscr dx hdx
                      change (st.lookupFVar? dx).isSome = true at this
                      simp only [RealBridgeState.lookupFVar?]; exact this,
                     fun h => hi1 (by
                       have hty1R : st1.getVarType condVar = st.getVarType condVar := ht1 condVar hcondLt
                       change lnirTypeEq (st1.getVarType condVar) .i1 = true at h
                       rw [hty1R] at h; exact h),
                     cond, by rw [hge condVar (Nat.lt_of_lt_of_le hcondLt hgeBase)]; exact hcondV, hev⟩)
              exact tag_branch_soundR Δ Φ fuel ctx lenv lenv venv hst hst' v cond condVar
                (st.getVarType condVar) ((ctx.findNullaryCtor? ctorName).getD idx) isBool idx discr?
                (alt2 :: rest2) c yesCode noCode code st2 st' hi1 hcondV hyes hno
                h_lower h_eval
        · exact nomatch h_lower

/-- Mirror of `evalCtorWriteStep_soundF` (itself a mirror of `evalCtorWriteStep_sound`,
    StepCases) at a fixed `Φ` with `DeclEnvLowersR`-admitted names: the two wrapped bindings
    peel through `evalCodeR_letBind_evalExpr` (`.scalar` by constructor mismatch; the
    `lean_native_ctor_set*` intrinsic through the base-form head miss the reserved-name
    hypothesis supplies — the filtered lookup itself refuses builtins under every `Φ`, so
    the hypothesis serves only this base-form detour; see the file header). -/
theorem evalCtorWriteStep_soundR (Φ : List LNIRDecl)
    (hres : ∀ ld ∈ Φ, reservedRuntimeName ld.name = false)
    (fuel : Nat) (st : RealBridgeState) (venv : VarEnv)
    (hst hst1 hst' : HeapState) (v : Val) (objVid valVid : VarId) (objId : Nat)
    (slot : Nat) (yVal : Val) (isObj : Bool) (kCode : LNIRCode)
    (hobjLt : objVid < st.nextVarId) (hvalLt : valVid < st.nextVarId)
    (hvalV : venv objVid = some (.objPtr objId)) (hyValV : venv valVid = some yVal)
    (hwf : writeField hst objId (slot.toUInt64).toNat yVal isObj = .ok hst1)
    (hkEval : evalCodeR Φ (fuel + 1)
      ((venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)).bind ((st.freshVar .i64).2.freshVar .unit).1 .unit)
      hst1 kCode = .ok (v, hst')) :
    evalCodeR Φ (fuel + 1) venv hst
      (.letBind (st.freshVar .i64).1 .i64 (.scalar (.constU64 slot.toUInt64))
        (.letBind ((st.freshVar .i64).2.freshVar .unit).1 .unit
          (.call (if isObj then "lean_native_ctor_set" else "lean_native_ctor_set_scalar")
            [objVid, (st.freshVar .i64).1, valVid] .unit false) kCode)) =
      .ok (v, hst') := by
  have hidxId : (st.freshVar .i64).1 = st.nextVarId := (freshVar_spec st .i64).1
  have hobjV1 : (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)) objVid = some (.objPtr objId) := by
    rw [hidxId, venv_bind_fresh venv st.nextVarId objVid hobjLt]
    exact hvalV
  have hvalV1 : (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)) valVid = some yVal := by
    rw [hidxId, venv_bind_fresh venv st.nextVarId valVid hvalLt]
    exact hyValV
  have hidxV1 : (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)) (st.freshVar .i64).1 =
      some (.u64 slot.toUInt64) :=
    VarEnv.bind_self _ _ _
  have hvl : evalVarList (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64))
      [objVid, (st.freshVar .i64).1, valVid] =
      .ok [.objPtr objId, .u64 slot.toUInt64, yVal] := by
    simp only [evalVarList, hobjV1, hidxV1, hvalV1]
  have hcall : evalExpr (venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)) hst
      (.call (if isObj then "lean_native_ctor_set" else "lean_native_ctor_set_scalar")
        [objVid, (st.freshVar .i64).1, valVid] .unit false) = .ok (.unit, hst1) := by
    cases isObj
    · dsimp only [Bool.false_eq_true, ↓reduceIte, evalExpr]
      rw [hvl]
      change (hst.writeHeapObjFieldExclusive objId (slot.toUInt64).toNat yVal false).map (Val.unit, ·) =
        .ok (Val.unit, hst1)
      unfold writeField at hwf
      rw [hwf]; rfl
    · dsimp only [↓reduceIte, evalExpr]
      rw [hvl]
      change (hst.writeHeapObjFieldExclusive objId (slot.toUInt64).toNat yVal true).map (Val.unit, ·) =
        .ok (Val.unit, hst1)
      unfold writeField at hwf
      rw [hwf]; rfl
  rw [evalCodeR_letBind_evalExpr (fun _ _ _ h => by cases h)]
  dsimp only [evalExpr, evalScalarExpr]
  rw [evalCodeR_letBind_evalExpr
    (callHeadMiss_of_base (lookupFuncRec?_reserved_call
      (fn := if isObj then "lean_native_ctor_set" else "lean_native_ctor_set_scalar")
      (by cases isObj <;> first | rfl | decide | simp [reservedRuntimeName]) hres
      [objVid, (st.freshVar .i64).1, valVid] .unit))]
  rw [hcall]
  exact hkEval

/-- Mirror of `lowerSetTag_soundF` (itself a mirror of `lowerSetTag_sound`, CtorScalarCall)
    with both environments threaded, and the lowering fuel `fuelL` split from the
    evaluation fuel `fuel` (see the module header). -/
theorem lowerSetTag_soundR (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx))
    (Φ : List LNIRDecl)
    (hres : ∀ ld ∈ Φ, reservedRuntimeName ld.name = false)
    (fuel fuelL : Nat) (ctx : RealBridgeCtx)
    (ih : ∀ (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
      (target : Lean.Compiler.LCNF.Code .impure ⊕
        (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
      (code : LNIRCode),
      BridgeStateInv st lenv venv →
      lowerImpureStepPure fuelL ctx st target = .ok (code, st') →
      (match target with
       | .inl c => evalStepR Δ fuel ctx lenv hst (.inl c) = .ok (v, hst')
       | .inr (condVar, isBool, idx, discr?, alts) =>
         condVar < st.nextVarId ∧
         (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
         (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
         ∃ cond, venv condVar = some cond ∧
           evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
      evalCodeR Φ fuel venv hst code = .ok (v, hst'))
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (x : Lean.FVarId) (cidx : Nat) (k : Lean.Compiler.LCNF.Code .impure)
    (himp : Lean.Compiler.LCNF.Purity.impure = .impure) (code : LNIRCode)
    (hinv : BridgeStateInv st lenv venv)
    (h_lower : lowerImpureStepPure (fuelL + 1) ctx st (.inl (.setTag x cidx k himp)) = .ok (code, st'))
    (h_eval : evalStepR Δ (fuel + 1) ctx lenv hst (.inl (.setTag x cidx k himp)) = .ok (v, hst')) :
    evalCodeR Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  dsimp only [lowerImpureStepPure] at h_lower
  rw [evalStepR.eq_def] at h_eval
  simp only at h_eval
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    MonadExcept.throw, MonadExceptOf.throw, throwThe] at h_lower
  cases hv : st.lookupBoundFVar x <;> rw [hv] at h_lower
  · exact nomatch h_lower
  · rename_i objVid; dsimp only at h_lower
    rcases lookupBoundFVar_inv st lenv venv x objVid hinv hv with
      ⟨hluX, hobjLt, ⟨val, hvalL, hvalV⟩, _, hctorL⟩
    rw [hvalL] at h_eval
    cases hhp : (!(ctx.allowStage1DHeap && isHeapPtrType (st.getVarType objVid))) <;>
      simp only [hhp, ↓reduceIte, Bool.false_eq_true] at h_lower
    · have hresEq : lenv.resolveCtor? ctx x = st.resolveHeapCtor? ctx objVid x := by
        dsimp [LEnv.resolveCtor?, RealBridgeState.resolveHeapCtor?]; rw [hctorL]
      rw [hresEq] at h_eval
      let nextCtor? : Option Lean.Name :=
        match st.resolveHeapCtor? ctx objVid x with
        | some cur => if ctx.hasSiblingEntry cur then ctx.findSiblingCtor? cur cidx else none
        | none => none
      let st1 := st.setActiveCtorOpt objVid nextCtor?
      let st2 := (st1.freshVar .i64).2
      let st3 := (st2.freshVar .unit).2
      have h_lower' :
          ∃ pk, lowerImpureStepPure fuelL ctx st3 (.inl k) = .ok pk ∧
            code = .letBind (st1.freshVar .i64).1 .i64 (.scalar (.constU64 cidx.toUInt64))
              (.letBind (st2.freshVar .unit).1 .unit
                (.call "lean_native_ctor_set_tag" [objVid, (st1.freshVar .i64).1] .unit false) pk.1) ∧
            st' = pk.2 := by
        dsimp only [st1, st2, st3, nextCtor?]
        cases hrc : st.resolveHeapCtor? ctx objVid x
        · rw [hrc] at h_lower; dsimp only at h_lower ⊢
          cases hk : lowerImpureStepPure fuelL ctx
              (((st.setActiveCtorOpt objVid none).freshVar .i64).2.freshVar .unit).2 (.inl k)
          · rw [hk] at h_lower; exact nomatch h_lower
          · rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hc, hs⟩
            exact ⟨_, rfl, hc.symm, hs.symm⟩
        · rename_i cur
          rw [hrc] at h_lower; dsimp only at h_lower ⊢
          cases hhs : ctx.hasSiblingEntry cur
          · rw [hhs] at h_lower; simp only [Bool.false_eq_true, ↓reduceIte] at h_lower ⊢
            cases hk : lowerImpureStepPure fuelL ctx
                (((st.setActiveCtorOpt objVid none).freshVar .i64).2.freshVar .unit).2 (.inl k)
            · rw [hk] at h_lower; exact nomatch h_lower
            · rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hc, hs⟩
              exact ⟨_, rfl, hc.symm, hs.symm⟩
          · rw [hhs] at h_lower; simp only [↓reduceIte] at h_lower ⊢
            cases hfs : ctx.findSiblingCtor? cur cidx
            · rw [hfs] at h_lower; dsimp only at h_lower ⊢
              cases hk : lowerImpureStepPure fuelL ctx
                  (((st.setActiveCtorOpt objVid none).freshVar .i64).2.freshVar .unit).2 (.inl k)
              · rw [hk] at h_lower; exact nomatch h_lower
              · rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hc, hs⟩
                exact ⟨_, rfl, hc.symm, hs.symm⟩
            · rename_i nextC
              rw [hfs] at h_lower; dsimp only at h_lower ⊢
              cases hk : lowerImpureStepPure fuelL ctx
                  (((st.setActiveCtorOpt objVid (some nextC)).freshVar .i64).2.freshVar .unit).2 (.inl k)
              · rw [hk] at h_lower; exact nomatch h_lower
              · rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hc, hs⟩
                exact ⟨_, rfl, hc.symm, hs.symm⟩
      rcases h_lower' with ⟨pk, hk, rfl, rfl⟩
      cases val with
      | objPtr objId =>
        dsimp only at h_eval
        change (match hst.setHeapObjTagExclusive objId (cidx.toUInt64).toNat with
          | .ok st' => evalStepR Δ fuel ctx (lenv.withCtorOpt x nextCtor?) st' (.inl k)
          | .error e => .error e) = .ok (v, hst') at h_eval
        cases hset : hst.setHeapObjTagExclusive objId (cidx.toUInt64).toNat with
        | error _ => rw [hset] at h_eval; exact nomatch h_eval
        | ok hst1 =>
          rw [hset] at h_eval
          have hst1Next : st1.nextVarId = st.nextVarId := by
            dsimp only [st1]; cases nextCtor? <;> rfl
          have hinv1 : BridgeStateInv st1 (lenv.withCtorOpt x nextCtor?) venv :=
            bridgeInv_setActiveCtorOpt st lenv venv objVid nextCtor? x hinv hluX
          have hinv3 : BridgeStateInv st3 (lenv.withCtorOpt x nextCtor?)
              ((venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)).bind (st2.freshVar .unit).1 .unit) :=
            bridgeInv_freshVar st2 (lenv.withCtorOpt x nextCtor?)
              (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)) .unit .unit
              (bridgeInv_freshVar st1 (lenv.withCtorOpt x nextCtor?) venv .i64 (.u64 cidx.toUInt64) hinv1)
          have hkEval := evalCodeR_fuel_mono_step Φ fuel pk.1
              ((venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)).bind (st2.freshVar .unit).1 .unit)
              hst1 v hst'
            (ih st3 pk.2 (lenv.withCtorOpt x nextCtor?)
              ((venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)).bind (st2.freshVar .unit).1 .unit)
              hst1 hst' v (.inl k) pk.1 hinv3 hk h_eval)
          have htagId : (st1.freshVar .i64).1 = st.nextVarId :=
            (freshVar_spec st1 .i64).1.trans hst1Next
          have hobjV1 : (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)) objVid =
              some (.objPtr objId) := by
            rw [htagId, venv_bind_fresh venv st.nextVarId objVid hobjLt]; exact hvalV
          have htagV1 : (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)) (st1.freshVar .i64).1 =
              some (.u64 cidx.toUInt64) :=
            VarEnv.bind_self _ _ _
          have hcall : evalExpr (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64)) hst
              (.call "lean_native_ctor_set_tag" [objVid, (st1.freshVar .i64).1] .unit false) =
              .ok (.unit, hst1) := by
            have hvl : evalVarList (venv.bind (st1.freshVar .i64).1 (.u64 cidx.toUInt64))
                [objVid, (st1.freshVar .i64).1] =
                .ok [.objPtr objId, .u64 cidx.toUInt64] := by
              simp only [evalVarList, hobjV1, htagV1]
            dsimp only [evalExpr]; rw [hvl]
            change (hst.setHeapObjTagExclusive objId (cidx.toUInt64).toNat).map (Val.unit, ·) =
              .ok (Val.unit, hst1)
            rw [hset]; rfl
          rw [evalCodeR_letBind_evalExpr (fun _ _ _ h => by cases h)]
          dsimp only [evalExpr, evalScalarExpr]
          rw [evalCodeR_letBind_evalExpr
            (callHeadMiss_of_base (lookupFuncRec?_reserved_call (fn := "lean_native_ctor_set_tag")
              (by first | rfl | decide | simp [reservedRuntimeName]) hres
              [objVid, (st1.freshVar .i64).1] .unit))]
          rw [hcall]
          exact hkEval
      | _ => exact nomatch h_eval
    · exact nomatch h_lower

/-- The `.let` arm of `evalStepR` on a value that is not a `ctx`-local call: it is
    `evalLetValue`'s, continuing at the decremented fuel with `letStoredR`'s stored type and
    constructor. This replaces the dependent-matcher workaround of the F side: the R arm
    takes its call path on `ctx.findLocalCallee?`, so the hypothesis is the context's call
    test (vacuous for every value but `.fap`). -/
theorem evalStepR_let_evalLetValue (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx))
    (fuel : Nat) (ctx : RealBridgeCtx) (env : LEnv) (st : HeapState)
    (decl : Lean.Compiler.LCNF.LetDecl .impure) (k : Lean.Compiler.LCNF.Code .impure)
    (hnc : ∀ fn args h, decl.value = .fap fn args h → (ctx.findLocalCallee? fn).isSome = false)
    (hfrag : outsideCallFragment ctx (lowerGroundImpureTypeWith ctx decl.type) decl.value = false) :
    evalStepR Δ (fuel + 1) ctx env st (.inl (.let decl k)) =
      match evalLetValue ctx env st decl.value (lowerGroundImpureTypeWith ctx decl.type) with
      | .ok (v, st', ctor?) =>
        evalStepR Δ fuel ctx
          (env.bind decl.fvarId v
            (letStoredR ctx env decl.value (lowerGroundImpureTypeWith ctx decl.type) ctor?).2
            (some (letStoredR ctx env decl.value (lowerGroundImpureTypeWith ctx decl.type) ctor?).1))
          st' (.inl k)
      | .error e => .error e := by
  rw [evalStepR.eq_def]
  simp only []
  simp only [hfrag, Bool.false_eq_true, reduceIte]
  split
  · rename_i fn args h heq
    rw [hnc fn args h heq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  · rfl

/-- Mirror of `lowerLetNonScalarCtor_soundF` (itself a mirror of
    `lowerLetNonScalarCtor_sound`, CtorScalarCall) with both environments. `hnc_src` is the
    source-side call-path miss (supplied by each caller: vacuous for a non-`fap` value, the
    context's miss for a `fap` the lowering did not treat as a local call); the target-side
    miss for the abstract right-hand side comes from `lookupFuncRec?_of_evalExpr_ok`.
    Public here, where the F twin is private, so the let-step dispatcher can live in a file
    of its own. The lowering fuel `fuelL` and the evaluation fuel `fuel` are separate
    binders (see the module header). -/
theorem lowerLetNonScalarCtor_soundR (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx))
    (Φ : List LNIRDecl)
    (hres : ∀ ld ∈ Φ, reservedRuntimeName ld.name = false)
    (fuel fuelL : Nat) (ctx : RealBridgeCtx)
    (ih : ∀ (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
      (target : Lean.Compiler.LCNF.Code .impure ⊕
        (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
      (code : LNIRCode),
      BridgeStateInv st lenv venv →
      lowerImpureStepPure fuelL ctx st target = .ok (code, st') →
      (match target with
       | .inl c => evalStepR Δ fuel ctx lenv hst (.inl c) = .ok (v, hst')
       | .inr (condVar, isBool, idx, discr?, alts) =>
         condVar < st.nextVarId ∧
         (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
         (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
         ∃ cond, venv condVar = some cond ∧
           evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
      evalCodeR Φ fuel venv hst code = .ok (v, hst'))
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (decl : Lean.Compiler.LCNF.LetDecl .impure) (k : Lean.Compiler.LCNF.Code .impure) (code : LNIRCode)
    (hinv : BridgeStateInv st lenv venv)
    (hnoScCtor : ∀ info args h, decl.value = .ctor info args h →
      (ctx.allowStage1DHeap && (info.usize > 0 || info.ssize > 0)) = false)
    (hnc_src : ∀ fn args h, decl.value = .fap fn args h → (ctx.findLocalCallee? fn).isSome = false)
    (hfrag : outsideCallFragment ctx (lowerGroundImpureTypeWith ctx decl.type) decl.value = false)
    (h_lower : (do
      let rawDeclTy := lowerGroundImpureTypeWith ctx decl.type
      let (rhs, st1) ← lowerImpureLetValuePure ctx st decl.value rawDeclTy
      let isBox := match decl.value with | .box _ _ _ => true | _ => false
      let ty := inferImpureRhsTypePure st1 rhs rawDeclTy isBox
      let (dst, st2) := st1.allocFreshFVar decl.fvarId ty
      let st2' := match decl.value with
        | .ctor info _ _ => if lnirTypeEq ty .objPtr then st2.setActiveCtor dst info.name else st2
        | _ => st2
      match rhs with
      | .isExclusive _ =>
        let (exclVar, st3) := st2'.freshVar .i1
        let (kCode, st4) ← lowerImpureStepPure fuelL ctx st3 (.inl k)
        return (.letBind exclVar .i1 rhs (.letBind dst .i1 (.scalar (.unaryOp .not (.var exclVar))) kCode), st4)
      | _ =>
        let (kCode, st3) ← lowerImpureStepPure fuelL ctx st2' (.inl k)
        return (.letBind dst ty rhs kCode, st3) : Except String (LNIRCode × RealBridgeState)) = .ok (code, st'))
    (h_eval : evalStepR Δ (fuel + 1) ctx lenv hst (.inl (.let decl k)) = .ok (v, hst')) :
    evalCodeR Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  rw [evalStepR_let_evalLetValue Δ fuel ctx lenv hst decl k hnc_src hfrag] at h_eval
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
  let rawDeclTy := lowerGroundImpureTypeWith ctx decl.type
  cases hl : lowerImpureLetValuePure ctx st decl.value rawDeclTy with
  | error _ => rw [hl] at h_lower; exact nomatch h_lower
  | ok pl =>
    rw [hl] at h_lower; rcases pl with ⟨rhs, st1⟩
    cases hev : evalLetValue ctx lenv hst decl.value rawDeclTy with
    | error _ => rw [hev] at h_eval; exact nomatch h_eval
    | ok pev =>
      rw [hev] at h_eval; rcases pev with ⟨val, hst1, ctor?⟩; dsimp only at h_eval h_lower
      have hst1Eq := lowerImpureLetValuePure_st_eq ctx st st1 decl.value rawDeclTy rhs hl
      subst st1
      rcases lowerImpureLetValuePure_sound ctx st lenv venv hst hst1 decl.value rawDeclTy rhs st val ctor?
          hnoScCtor hinv hl hev with ⟨_, hrhsEval, htyEq, hctorEq⟩
      let ty := inferImpureRhsTypePure st rhs rawDeclTy
        (match decl.value with | .box _ _ _ => true | _ => false)
      have hEvalK : evalStepR Δ fuel ctx
          (lenv.bind decl.fvarId val
            (match decl.value with | .ctor _ _ _ => if lnirTypeEq ty .objPtr then ctor? else none | _ => none)
            (some ty))
          hst1 (.inl k) = .ok (v, hst') := by
        have htyEq' : ty = _ := htyEq
        have hEqEnv :
            lenv.bind decl.fvarId val
              (match decl.value with
               | .ctor _ _ _ => if lnirTypeEq ty .objPtr then ctor? else none
               | _ => none)
              (some ty) = _ :=
          congrArg (fun t =>
            lenv.bind decl.fvarId val
              (match decl.value with
               | .ctor _ _ _ => if lnirTypeEq t .objPtr then ctor? else none
               | _ => none)
              (some t)) htyEq'
        rw [hEqEnv]; exact h_eval
      let st2 := (st.allocFreshFVar decl.fvarId ty).2
      let dst := (st.allocFreshFVar decl.fvarId ty).1
      have hinv2 : BridgeStateInv st2 (lenv.bind decl.fvarId val none (some ty)) (venv.bind dst val) :=
        bridgeInv_bind_fresh st lenv venv decl.fvarId ty val hinv
      let st2' := match decl.value with
        | .ctor info _ _ => if lnirTypeEq ty .objPtr then st2.setActiveCtor dst info.name else st2
        | _ => st2
      let storedCtor := match decl.value with
        | .ctor _ _ _ => if lnirTypeEq ty .objPtr then ctor? else none
        | _ => none
      have hinv2' : BridgeStateInv st2' (lenv.bind decl.fvarId val storedCtor (some ty)) (venv.bind dst val) := by
        dsimp only [st2', storedCtor]
        cases hdv : decl.value with
        | ctor info args hh =>
          dsimp only
          cases hobj : lnirTypeEq ty .objPtr
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv2
          · simp only [↓reduceIte]
            have hct : ctor? = some info.name := by
              apply hctorEq info args hh hdv
              dsimp only [ty] at hobj; rw [hdv] at hobj; exact hobj
            rw [hct, ← lenv_bind_withCtor]
            have hluDst : st2.lookupFVar? decl.fvarId = some dst := by
              dsimp only [st2, dst]; rw [lookupFVar_allocFresh, beq_self_eq_true]; rfl
            exact bridgeInv_setActiveCtor st2 (lenv.bind decl.fvarId val none (some ty))
              (venv.bind dst val) dst info.name decl.fvarId hinv2 hluDst
        | _ => exact hinv2
      have hst2Next : st2'.nextVarId = st.nextVarId + 1 := by
        dsimp only [st2']; cases decl.value <;> try rfl
        cases lnirTypeEq ty .objPtr <;> rfl
      clear hl htyEq hctorEq
      cases rhs with
      | isExclusive objVar =>
        dsimp only at h_lower hrhsEval
        rcases hrhsEval with ⟨b, hexclEval, rfl⟩
        split at h_lower
        · exact nomatch h_lower
        · rename_i pk hk
          injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hcodeEq, _⟩
          have hkClean : lowerImpureStepPure fuelL ctx (st2'.freshVar .i1).2 (.inl k) = .ok pk := hk
          have hexclId : (st2'.freshVar .i1).1 = st2'.nextVarId := (freshVar_spec st2' .i1).1
          have hne : st2'.nextVarId ≠ dst := by
            change st2'.nextVarId ≠ st.nextVarId
            rw [hst2Next]; exact Nat.ne_of_gt (Nat.lt_succ_self _)
          have hinv3 : BridgeStateInv (st2'.freshVar .i1).2
              (lenv.bind decl.fvarId (.bool (!b)) storedCtor (some ty))
              ((venv.bind (st2'.freshVar .i1).1 (.bool b)).bind dst (.bool (!b))) := by
            rw [hexclId, varEnv_bind_comm venv st2'.nextVarId dst (.bool b) (.bool (!b)) hne, ← hexclId]
            exact bridgeInv_freshVar st2' _ (venv.bind dst (.bool (!b))) .i1 (.bool b) hinv2'
          have hkEval := evalCodeR_fuel_mono_step Φ fuel pk.1 _ hst1 v hst'
            (ih (st2'.freshVar .i1).2 pk.2 _ _ hst1 hst' v (.inl k) pk.1 hinv3 hkClean hEvalK)
          rw [← hcodeEq]
          rw [evalCodeR_letBind_evalExpr (fun _ _ _ h => by cases h)]
          rw [hexclEval]
          simp only []
          rw [evalCodeR_letBind_evalExpr (fun _ _ _ h => by cases h)]
          dsimp only [evalExpr, evalScalarExpr]
          rw [VarEnv.bind_self]; dsimp only [evalUnaryOp]
          exact hkEval
      | _ =>
        dsimp only at h_lower hrhsEval
        split at h_lower
        · exact nomatch h_lower
        · rename_i pk hk
          injection h_lower with hp; rcases Prod.mk.inj hp with ⟨hcodeEq, _⟩
          have hkClean : lowerImpureStepPure fuelL ctx st2' (.inl k) = .ok pk := hk
          have hkEval := evalCodeR_fuel_mono_step Φ fuel pk.1 (venv.bind dst val) hst1 v hst'
            (ih st2' pk.2 _ (venv.bind dst val) hst1 hst' v (.inl k) pk.1 hinv2' hkClean hEvalK)
          rw [← hcodeEq]
          rw [evalCodeR_letBind_evalExpr
            (callHeadMiss_of_base (lookupFuncRec?_of_evalExpr_ok hres hrhsEval))]
          rw [hrhsEval]
          exact hkEval

/-- Mirror of `lowerScalarSlotCtor_soundF` (itself a mirror of `lowerScalarSlotCtor_sound`,
    CtorScalarCall) with both environments, and the lowering fuel `fuelL` split from the
    evaluation fuel `fuel` (see the module header). -/
theorem lowerScalarSlotCtor_soundR (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx))
    (Φ : List LNIRDecl) (fuel fuelL : Nat) (ctx : RealBridgeCtx)
    (ih : ∀ (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
      (target : Lean.Compiler.LCNF.Code .impure ⊕
        (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
      (code : LNIRCode),
      BridgeStateInv st lenv venv →
      lowerImpureStepPure fuelL ctx st target = .ok (code, st') →
      (match target with
       | .inl c => evalStepR Δ fuel ctx lenv hst (.inl c) = .ok (v, hst')
       | .inr (condVar, isBool, idx, discr?, alts) =>
         condVar < st.nextVarId ∧
         (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
         (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
         ∃ cond, venv condVar = some cond ∧
           evalStepR Δ fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
      evalCodeR Φ fuel venv hst code = .ok (v, hst'))
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (fvarId : Lean.FVarId) (binderName : Lean.Name) (declTy : Lean.Expr)
    (info : Lean.Compiler.LCNF.CtorInfo) (args : Array (Lean.Compiler.LCNF.Arg .impure))
    (himp : Lean.Compiler.LCNF.Purity.impure = .impure)
    (k : Lean.Compiler.LCNF.Code .impure) (code : LNIRCode)
    (hinv : BridgeStateInv st lenv venv)
    (hsc : (ctx.allowStage1DHeap && (info.usize > 0 || info.ssize > 0)) = true)
    (h_lower : (do
      let some spec := ctx.findLayout? info.name
        | throw s!"[lean-native] Unknown constructor layout `{info.name}`"
      if args.size != spec.objSlots then
        throw s!"[lean-native] Ctor `{info.name}` expected {spec.objSlots} object args, got {args.size}"
      let (objVars, st1) ← lowerRealArgList ctx st true args.toList
      let objTys := objVars.map st1.getVarType
      if !(objTys.all fun t => isSupportedStage1BScalarOrTuple t ctx.arch || isHeapPtrType t) then
        throw s!"[lean-native] Unsupported object field type in `{info.name}`"
      let (zeros, stZ) := allocZeroScalarSlotsPure st1 spec.scalarSlots
      let (dst, st2) := stZ.allocFreshFVar fvarId .objPtr
      let st2' := st2.setActiveCtor dst info.name
      let (kCode, st3) ← lowerImpureStepPure fuelL ctx st2' (.inl k)
      return (wrapZeroScalarSlotsPure zeros
        (.letBind dst .objPtr (.allocCtor spec.cidx objVars (zeros.map Prod.fst)) kCode), st3) :
        Except String (LNIRCode × RealBridgeState)) = .ok (code, st'))
    (h_eval : evalStepR Δ (fuel + 1) ctx lenv hst
      (.inl (.let { fvarId := fvarId, binderName := binderName, type := declTy,
                    value := .ctor info args himp } k)) = .ok (v, hst')) :
    evalCodeR Φ (fuel + 1) venv hst code = .ok (v, hst') := by
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    MonadExcept.throw, MonadExceptOf.throw, throwThe] at h_lower
  rw [evalStepR.eq_def] at h_eval
  simp only at h_eval
  dsimp only [evalLetValue] at h_eval
  rw [hsc] at h_eval; simp only [↓reduceIte] at h_eval
  cases hlay : ctx.findLayout? info.name <;> rw [hlay] at h_lower h_eval
  · exact nomatch h_lower
  · rename_i spec; dsimp only at h_lower h_eval
    cases har : (args.size != spec.objSlots) <;>
      simp only [har, ↓reduceIte, Bool.false_eq_true] at h_lower h_eval
    · cases hargL : lowerRealArgList ctx st true args.toList with
      | error _ => rw [hargL] at h_lower; exact nomatch h_lower
      | ok pa =>
        rw [hargL] at h_lower; rcases pa with ⟨objVars, st1⟩; dsimp only at h_lower
        rcases lowerRealArgList_sound ctx st lenv venv true args.toList objVars st1 hinv hargL with
          ⟨vs, hevalArgs, hvarList, _, hst1Eq, _⟩
        have hltVars := lowerRealArgList_lt ctx true args.toList st st1 lenv venv objVars hinv hargL
        subst st1
        rw [hevalArgs] at h_eval; dsimp only at h_eval
        cases htyOk : (!(objVars.map st.getVarType).all
            (fun t => isSupportedStage1BScalarOrTuple t ctx.arch || isHeapPtrType t)) <;>
          simp only [htyOk, ↓reduceIte, Bool.false_eq_true] at h_lower
        · rcases allocZeroScalarSlotsPure_relR Φ spec.scalarSlots st lenv venv fuel hst hinv with
            ⟨venvZ, hinvZ, hagreeZ, hvlZeros, hwrapZ⟩
          let zeros := (allocZeroScalarSlotsPure st spec.scalarSlots).1
          let stZ := (allocZeroScalarSlotsPure st spec.scalarSlots).2
          let dst := (stZ.allocFreshFVar fvarId .objPtr).1
          let st2 := (stZ.allocFreshFVar fvarId .objPtr).2
          let st2' := st2.setActiveCtor dst info.name
          have hdstEq : dst = stZ.nextVarId := rfl
          have hluDst : st2.lookupFVar? fvarId = some dst := by
            dsimp only [st2, dst]; rw [lookupFVar_allocFresh, beq_self_eq_true]; rfl
          have hobjZ : evalVarList venvZ objVars = .ok vs :=
            (evalVarList_venv_agree objVars venv venvZ st.nextVarId hltVars hagreeZ).trans hvarList
          cases hk : lowerImpureStepPure fuelL ctx st2' (.inl k) with
          | error _ => rw [hk] at h_lower; exact nomatch h_lower
          | ok pk =>
            rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
            rw [hwrapZ]
            let zvals := spec.scalarSlots.map fun _ => Val.u64 0
            cases hempty : (vs.isEmpty && zvals.isEmpty)
            · dsimp only [zvals] at hempty
              rw [hempty] at h_eval; simp only [Bool.false_eq_true, ↓reduceIte] at h_eval
              cases hwf : (!vs.all Val.wfField)
              · rw [hwf] at h_eval; simp only [Bool.false_eq_true, ↓reduceIte] at h_eval
                let allocRes := hst.allocHeapCtor spec.cidx vs zvals
                have hallocEval : evalExpr venvZ hst
                    (.allocCtor spec.cidx objVars (zeros.map Prod.fst)) =
                    .ok (.objPtr allocRes.1, allocRes.2) := by
                  dsimp only [evalExpr]; rw [hobjZ, hvlZeros]
                  change (if (vs.isEmpty && zvals.isEmpty) then _ else _) = _
                  rw [hempty, hwf]; rfl
                have hinv2 : BridgeStateInv st2
                    (lenv.bind fvarId (.objPtr allocRes.1) none (some .objPtr))
                    (venvZ.bind dst (.objPtr allocRes.1)) :=
                  bridgeInv_bind_fresh stZ lenv venvZ fvarId .objPtr (.objPtr allocRes.1) hinvZ
                have hinv2' : BridgeStateInv st2'
                    (lenv.bind fvarId (.objPtr allocRes.1) (some info.name) (some .objPtr))
                    (venvZ.bind dst (.objPtr allocRes.1)) := by
                  rw [← lenv_bind_withCtor]
                  exact bridgeInv_setActiveCtor st2 _ _ dst info.name fvarId hinv2 hluDst
                have hEvalK : evalStepR Δ fuel ctx
                    (lenv.bind fvarId (.objPtr allocRes.1) (some info.name) (some .objPtr))
                    allocRes.2 (.inl k) = .ok (v, hst') := h_eval
                have hkEval := evalCodeR_fuel_mono_step Φ fuel pk.1 _ allocRes.2 v hst'
                  (ih st2' pk.2 _ _ allocRes.2 hst' v (.inl k) pk.1 hinv2' hk hEvalK)
                rw [evalCodeR_letBind_evalExpr (fun _ _ _ h => by cases h)]
                rw [hallocEval]
                exact hkEval
              · rw [hwf] at h_eval; simp only [↓reduceIte] at h_eval; exact nomatch h_eval
            · dsimp only [zvals] at hempty
              rw [hempty] at h_eval; simp only [↓reduceIte] at h_eval
              let tupVal : Val := .tuple [.u64 spec.cidx.toUInt64]
              have hallocEval : evalExpr venvZ hst
                  (.allocCtor spec.cidx objVars (zeros.map Prod.fst)) = .ok (tupVal, hst) := by
                dsimp only [evalExpr]; rw [hobjZ, hvlZeros]
                change (if (vs.isEmpty && zvals.isEmpty) then _ else _) = _
                rw [hempty]; rfl
              have hinv2 : BridgeStateInv st2
                  (lenv.bind fvarId tupVal none (some .objPtr))
                  (venvZ.bind dst tupVal) :=
                bridgeInv_bind_fresh stZ lenv venvZ fvarId .objPtr tupVal hinvZ
              have hinv2' : BridgeStateInv st2'
                  (lenv.bind fvarId tupVal (some info.name) (some .objPtr))
                  (venvZ.bind dst tupVal) := by
                rw [← lenv_bind_withCtor]
                exact bridgeInv_setActiveCtor st2 _ _ dst info.name fvarId hinv2 hluDst
              have hEvalK : evalStepR Δ fuel ctx
                  (lenv.bind fvarId tupVal (some info.name) (some .objPtr))
                  hst (.inl k) = .ok (v, hst') := h_eval
              have hkEval := evalCodeR_fuel_mono_step Φ fuel pk.1 _ hst v hst'
                (ih st2' pk.2 _ _ hst hst' v (.inl k) pk.1 hinv2' hk hEvalK)
              rw [evalCodeR_letBind_evalExpr (fun _ _ _ h => by cases h)]
              rw [hallocEval]
              exact hkEval
        · exact nomatch h_lower
    · exact nomatch h_lower

end LeanNative.Proofs
