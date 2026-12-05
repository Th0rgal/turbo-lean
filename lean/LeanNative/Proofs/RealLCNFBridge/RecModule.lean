import LeanNative.Proofs.RealLCNFBridgeProofs

/-!
# Module call tables at every depth (`RecModule.lean`)

The module-level lemma layer over `lowerRealLCNFModule`: each entry's name/symbol discipline
(`ModuleCallees`), the two inversion lemmas (`lowerRealLCNFDecl_name`, `lowerRealLCNFModule_cons`),
and the depth-indexed table relation (`funcsRel_with`, `lowerRealLCNFModule_recRel`,
`lowerRealLCNFRecModule_sound`).

Why this file exists: the environment-based re-freeze retired the `Proofs/H1` forward-simulation
files, and this layer went with them although it is stated purely over the surviving architecture
(`FuncsRel`/`funcsRel_empty` from `CallTable.lean`, `lowerRealLCNFDecl_sound_with`,
`recModuleFuncEnv`/`recFuncTable`). Main's H3.2-X library-closure proofs
(`Proofs/H3/LibClosure.lean`) consume exactly this layer, so it is re-homed here, unchanged in
statement and proof, in the stack's own namespace instead of the retired `Proofs.H1` one.

Constraints and non-goals: nothing here is in `auditedTheoremNames` on its own — the audited
library-closure theorems depend on these lemmas, so `collectAxioms` covers them transitively.
The self-call coverage accounting in `scripts/lcnf_coverage.py` (pass 2) is unchanged by this
file: these lemmas relate whole-module tables lowered under one shared context, while the
coverage driver lowers each declaration under its own context, and no audited witness
instantiates them for the corpus rows.
-/

namespace LeanNative.Proofs

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

/-- Each entry's symbol is the `ctx.localCallees` symbol of its own declaration and of no other name,
    and is not a runtime intrinsic of `evalExpr`. -/
def ModuleCallees (ctx : RealBridgeCtx) (entries : List (Decl .impure × String)) : Prop :=
  ∀ e ∈ entries, e.2 ∉ builtinCallNames ∧ ∀ fn, ctx.findLocalCallee? fn = some e.2 ↔ fn = e.1.name

theorem lowerRealLCNFDecl_name {fuel : Nat} {ctx : RealBridgeCtx} {decl : Decl .impure} {m : String}
    {d : LNIRDecl} (h : lowerRealLCNFDecl fuel ctx decl m = .ok d) : d.name = m := by
  unfold lowerRealLCNFDecl at h
  cases hdv : decl.value with
  | extern _ => rw [hdv] at h; exact nomatch h
  | code c =>
    rw [hdv] at h; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hlc : lowerRealLCNFCode fuel ctx (internRealParams ctx {} decl.params.toList).2 c with
    | error _ => rw [hlc] at h; exact nomatch h
    | ok _ => rw [hlc] at h; injection h with hd; rw [← hd]

theorem lowerRealLCNFModule_cons {fuel : Nat} {ctx : RealBridgeCtx} {decl : Decl .impure} {sym : String}
    {rest : List (Decl .impure × String)} {ds : List LNIRDecl}
    (h : lowerRealLCNFModule fuel ctx ((decl, sym) :: rest) = .ok ds) :
    ∃ d ds', lowerRealLCNFDecl fuel ctx decl sym = .ok d ∧ lowerRealLCNFModule fuel ctx rest = .ok ds' ∧
      ds = d :: ds' := by
  dsimp only [lowerRealLCNFModule, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hd : lowerRealLCNFDecl fuel ctx decl sym with
  | error _ => rw [hd] at h; exact nomatch h
  | ok d =>
    rw [hd] at h; dsimp only at h
    cases hr : lowerRealLCNFModule fuel ctx rest with
    | error _ => rw [hr] at h; exact nomatch h
    | ok ds' => rw [hr] at h; injection h with h; exact ⟨d, ds', rfl, rfl, h.symm⟩

/-- One lowered entry, run under related inner tables, extends related tables of the other entries. -/
theorem funcsRel_cons_with (fuel : Nat) (ctx : RealBridgeCtx) (decl : Decl .impure) (sym : String)
    (d : LNIRDecl) (sf rf : Name → Option FnSem) (tf rt : FuncTable)
    (hwf : sym ∉ builtinCallNames ∧ ∀ fn, ctx.findLocalCallee? fn = some sym ↔ fn = decl.name)
    (hd : lowerRealLCNFDecl fuel ctx decl sym = .ok d) (hin : FuncsRel ctx sf tf) (hrest : FuncsRel ctx rf rt) :
    FuncsRel ctx (fun n => if n == decl.name then some (fun args st => evalRealLCNFDecl fuel ctx decl args st sf)
        else rf n)
      (fun s => if s == d.name then some (evalDeclWith fuel tf d) else rt s) := by
  intro fn s f hloc hf
  have hname := lowerRealLCNFDecl_name hd
  by_cases hfn : fn = decl.name
  · subst hfn
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf
    have hs : some s = some sym := hloc.symm.trans ((hwf.2 decl.name).2 rfl)
    injection hs with hs; subst hs; subst hf
    exact ⟨hwf.1, _, by simp [hname], fun args hst r h =>
      lowerRealLCNFDecl_sound_with fuel ctx decl args hst r.2 r.1 d s sf tf hin hd h⟩
  · simp only [beq_iff_eq, hfn, ↓reduceIte] at hf
    rcases hrest fn s f hloc hf with ⟨hb, g, hg, hfg⟩
    have hs : s ≠ d.name := by rw [hname]; intro hs; subst hs; exact hfn ((hwf.2 fn).1 hloc)
    exact ⟨hb, g, by simp [hs, hg], hfg⟩

/-- A lowered module, every entry run under related inner tables, gives related call tables. -/
theorem funcsRel_with (fuel : Nat) (ctx : RealBridgeCtx) (sf : Name → Option FnSem) (tf : FuncTable)
    (hin : FuncsRel ctx sf tf) :
    ∀ (entries : List (Decl .impure × String)) (ds : List LNIRDecl),
      ModuleCallees ctx entries → lowerRealLCNFModule fuel ctx entries = .ok ds →
      FuncsRel ctx (moduleFuncEnvWith fuel ctx sf (entries.map Prod.fst)) (moduleFuncTableWith fuel tf ds)
  | [], _, _, h => by cases h; exact funcsRel_empty ctx _
  | (decl, sym) :: rest, _, hwf, h => by
    rcases lowerRealLCNFModule_cons h with ⟨d, ds', hd, hrest, rfl⟩
    exact funcsRel_cons_with fuel ctx decl sym d sf _ tf _ (hwf _ (.head _)) hd hin
      (funcsRel_with fuel ctx sf tf hin rest ds' (fun e he => hwf e (.tail _ he)) hrest)

/-- At every call depth, the recursive call tables of a lowered module are related. -/
theorem lowerRealLCNFModule_recRel (fuel : Nat) (ctx : RealBridgeCtx) (entries : List (Decl .impure × String))
    (ds : List LNIRDecl) (hwf : ModuleCallees ctx entries) (h : lowerRealLCNFModule fuel ctx entries = .ok ds) :
    ∀ depth, FuncsRel ctx (recModuleFuncEnv fuel ctx (entries.map Prod.fst) depth) (recFuncTable fuel ds depth)
  | 0 => funcsRel_empty ctx _
  | depth + 1 => funcsRel_with fuel ctx _ _ (lowerRealLCNFModule_recRel fuel ctx entries ds hwf h depth)
      entries ds hwf h

/-- Caller side: a declaration run under a lowered recursive module's depth-`depth` source table runs,
    under the module's depth-`depth` `LNIR` table, to the same result. -/
theorem lowerRealLCNFRecModule_sound (fuel : Nat) (ctx : RealBridgeCtx) (entries : List (Decl .impure × String))
    (ds : List LNIRDecl) (depth : Nat) (decl : Decl .impure) (mangled : String) (d : LNIRDecl)
    (args : List Val) (hst hst' : HeapState) (v : Val) (hwf : ModuleCallees ctx entries)
    (hmod : lowerRealLCNFModule fuel ctx entries = .ok ds) (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (recModuleFuncEnv fuel ctx (entries.map Prod.fst) depth) =
      .ok (v, hst')) :
    evalDeclWith fuel (recFuncTable fuel ds depth) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (lowerRealLCNFModule_recRel fuel ctx entries ds hwf hmod depth) hd h_eval

end LeanNative.Proofs
