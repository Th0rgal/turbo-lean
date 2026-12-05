import LeanNative.Proofs.RealLCNFBridge.CtorScalarCall

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

/-!
## L1 contract (roadmap/HORIZONS.md, H1 rung L1 "Single path")

Authoritative row (`roadmap/HORIZONS.md`): "L1 Single path — The pure lowering and dead
helpers are gone. The theorem is stated for the context the driver builds, with no unproved
post-pass (each one is proved, validated by a proved checker, or removed)." Accept:
"one lowering callee; `ΔLOC < 0`".

Current state: the per-declaration driver
(`ingestImpureDeclViaReal`) applies NO post-pass to the lowered body at all — the rung's
"or removed" option. The MODULE path (`ingestModuleDecls`) is narrower than that and OPEN:
see `normalizeAndInlineLocalDefs` under Named exclusions below.
An earlier version had gated a
`compressScalarCode` candidate behind the kernel-proved `runSymbolicValidatedDecl` checker;
the review showed the producer's candidates provably never pass that gate (straight-line
candidates are byte-identical and early-return; `ite` candidates return a fresh variable,
a shape the checker rejects; the tuple branch sat behind `codeContainsTupleOp`), so the
producer, the gate and their theorems were removed rather than kept as dead passes run
per declaration.

### The theorem of record

`lowerRealLCNFDecl_sound` (this file) is the statement of record. The driver
(`ingestImpureDeclViaReal`) calls exactly one lowering function and applies no body
transformation afterwards, so the driver-named form is a restatement under the name this
contract exports:

```
theorem lowerRealLCNFDecl_driver_sound (fuel : Nat) (ctx : RealBridgeCtx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState)
    (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst = .ok (v, hst')) :
    evalCode fuel ((d.params.zip args).foldl
      (fun acc (p, val) => acc.bind p.id val) VarEnv.empty) hst d.body = .ok (v, hst')
```

`ctx` is universally quantified and `evalRealLCNFDecl` reads the same `ctx`, which ties
the statement to the context the driver builds (`buildRealBridgeCtxM` output). The shape
is forward simulation on successful runs, HORIZONS's honest H1 shape. The L2 lane (calls)
builds against these names: L2 adds a function environment to both semantics and restates
them with that one extra binder. The earlier `cand : LNIRCode` binder is gone with the
post-pass.

### Removals (the other half of the rung)

1. The second, unproved lowering (`lowerPureCode` and its `BridgeM` helper
   cascade), the mono ingest arm, and the `BridgeM` heap path, deleted from
   `lean/LeanNative/IR/Bridge.lean` and the helper split.
2. The compression post-pass — `applyValidatedCompression`,
   `compressedBodyRetTy`, the producer file `ScalarDagAndJoinPoints.lean`
   (`compressScalarCode`, `gateCodeWithSymbolicTV` and their collectors), the dead state
   converters (`bridgeStateToRealM`, `syncRealToBridgeStateM`), and the `BridgeState`
   fields only those read. Zero-reference sweeps with planted positive controls were run
   at deletion time; the evidence that survives any squash is in the tree:
   `lean/LeanNative/Tests/BridgeHelpersSplitPin.lean` pins the surviving inventory and
   fails the build on a deleted, renamed, or leftover helper declaration.
3. A declaration explicitly requested with compiled code fails closed by name instead of
   being dropped silently; a constant with no compiled code is skipped. Specifically,
   "has compiled code" is the constant kind (a computable
   `defnInfo`/`opaqueInfo`), not base/mono LCNF visibility, and an imported name gets its
   own message — `ingestModuleDeclsWith` throws
   `[lean-native] Unsupported declaration ...: no impure LCNF form` for a local name,
   `...: imported declarations are outside the Stage 1B ingest ...` for an imported one,
   and `[lean-native] Unknown constant ...` for a request that names no environment
   constant at all (each fixed red-first, with regressions in
   `Tests/RealLCNFBridgeTests.lean`). A local `opaque` is compiled code WITH an impure
   LCNF form (Lean implements it through its `Inhabited` default), so it lowers rather
   than failing closed — pinned in the same test block.
4. The axiom audit keeps `lowerRealLCNFCode_sound` / `lowerRealLCNFDecl_sound` /
   `lowerRealLCNFDecl_driver_sound` in its required set
   (`lean/LeanNative/Proofs/AxiomAudit.lean`, exact count pinned).

### Named exclusions (recorded, not silently kept)

Steps around the proved lowering that the theorem does not cover, each named so a reader
does not infer coverage:

- `tryLowerGfSimdIntrinsic` — a named intrinsic substitution keyed on the declaration
  name; it inspects no `Code`, so it is not an LCNF lowering, and it sits outside the
  proved single path with `assurance := .tested`. Gating or removing it is H3 plugin work
  (HORIZONS: accelerator plugins last).
- `normalizeEmbeddedSliceGetBang` — the "LCNF rewrite" the H1 review found; it runs only
  under `TargetArch.isFreestandingEmbedded`, the unverified non-LLVM tier (HORIZONS H1
  rule: unverified backends get no features until H3). On the proved path the lowerer
  receives the driver's LCNF unchanged.
- `attachBaseDeclFactsM` — attaches `retainedFacts` metadata to the emitted declaration,
  matching base-declaration parameters to LNIR parameters by position; it changes neither
  `body` nor `params`, but downstream Transform passes may consume the facts.
- `localCallBindTy`'s recovered-type emission — when a local call's `let` type is an
  erased boxed object (`isHeapPtrType`, not `taggedPtr`) outside the Stage 1D heap opt-in,
  the lowering binds the emitted `.call` at the callee's recorded declared return type
  instead of the `let` type (`IR/RealLCNFShared.lean`). `localCallRetOk` is false on
  exactly those `let`s, so every `evalStep` run is refused at that step
  (`evalLocalCall_inv`, `RealLCNFBridge/LocalCall.lean`) and the soundness theorems are
  vacuous there: the recovered-type call reaches the backend lowered-but-unproved. Under
  `localCallRetOk` the recovery is the identity (`localCallBindTy_of_retOk`), so the
  proved statements are unaffected. The recovered emission is pinned by test, not proved:
  `Tests/EvalCallsTests.lean`'s bind-type recovery block pins the `evalStep` refusal and a
  value-level parity between the environment mirrors (whose call rule carries no
  `localCallRetOk` gate, so they run the call) and the lowered declaration.
- `normalizeAndInlineLocalDefs` — OPEN: an unproved
  LNIR-level inlining rewrite that `ingestModuleDeclsWith` applies to every lowered body on
  the module path. The per-declaration theorems therefore say nothing about
  `ingestModuleDecls` output, and what they say about `ingestImpureDeclViaReal` output
  rests on the TESTED (not proved) driver link — see `lowerRealLCNFDecl_driver_sound`'s
  docstring. It has already had one shadowing bug (the test-6
  regression in `Tests/RealLCNFBridgeTests.lean` pins the fix). Proving it, gating it per
  declaration behind the kernel-proved `runSymbolicValidatedDecl`, or removing it is a
  later rung's unit — recorded here, not silently kept.
- `filterNonInternalHelperDecls` — module-level filtering in `ingestModuleDeclsWith`,
  checked by executable regressions (`Tests/RealLCNFBridgeTests.lean`), not proved.

### Acceptance (quoted) and gates

- "one lowering callee": `lowerRealLCNFDecl` (via `lowerRealLCNFCode` /
  `lowerImpureStepPure`) is the only `LCNF → LNIR` lowering callee in the tree.
- "`ΔLOC < 0`" over the leaf.
- Gates: `(cd lean && lake build TurboLean LeanNative)`;
  `turbo-lean --json audit-spec lean/TurboLean/Spec.lean` and
  `lean/LeanNative/Spec.lean` (the tight-spec counts live in `AGENTS.md`'s synced
  inventory markers, kept current by `scripts/sync_docs_inventory.py --check` below —
  a plain-text copy here would drift, and did);
  `turbo-lean --json audit-spec --policy strict-proofs lean/LeanNative/Proofs/
  lean/LeanNative/Transform/ lean/TurboLean/ConLeche.lean lean/TurboLean/ElabAudit.lean`
  (ok; 0 vacuous, 0 trivial, 0 stub_defs, 0 forbidden_scope_decls);
  `python3 scripts/sync_docs_inventory.py --check`;
  `scripts/contract.d/40_verified_pass_hygiene.sh` under the contract runner
  (`CORE_BIN` exported).
-/

private theorem lowerImpureStepPure_sound_aux (fuel : Nat) (ctx : RealBridgeCtx) (tf : FuncTable) :
    StepSimIH fuel ctx tf := by
  unfold StepSimIH
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; exact nomatch h
  | succ fuel ih =>
    intro st st' lenv venv hst hst' v target code hinv h_lower h_side hrel
    cases target with
    | inr t =>
      rcases t with ⟨condVar, isBool, idx, discr?, alts⟩
      rcases h_side with ⟨hcondLt, hdiscr, hi1, cond, hcondV, h_eval⟩
      exact lowerStepInr_sound fuel ctx ih st st' lenv venv hst hst' v
        condVar isBool idx discr? alts code cond hinv h_lower hcondLt hdiscr hi1 hcondV h_eval hrel
    | inl c =>
      have h_eval : evalStep (fuel + 1) ctx lenv hst (.inl c) = .ok (v, hst') := h_side
      cases c with
      | «let» decl k =>
        exact lowerLetStep_sound fuel ctx ih st st' lenv venv hst hst' v decl k code hinv h_lower h_eval hrel
      | setTag x cidx k himp =>
        exact lowerSetTag_sound fuel ctx ih st st' lenv venv hst hst' v x cidx k himp code hinv h_lower h_eval hrel
      | «return» x =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
        cases hv : st.lookupBoundFVar x <;> rw [hv] at h_lower
        · exact nomatch h_lower
        · rename_i vid; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
          rcases lookupBoundFVar_inv st lenv venv x vid hinv hv with ⟨_, _, ⟨val, hvalL, hvalV⟩, _, _⟩
          rw [hvalL] at h_eval; injection h_eval with hpv; rcases Prod.mk.inj hpv with ⟨rfl, rfl⟩
          dsimp only [evalCode]; rw [hvalV]
      | unreach _ => dsimp only [evalStep] at h_eval; exact nomatch h_eval
      | «fun» _ _ _ => dsimp only [evalStep] at h_eval; exact nomatch h_eval
      | inc x n _ _ k _ =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
        cases hv : st.lookupBoundFVar x <;> rw [hv] at h_lower
        · exact nomatch h_lower
        · rename_i vid; dsimp only at h_lower
          rcases lookupBoundFVar_inv st lenv venv x vid hinv hv with ⟨_, _, ⟨val, hvalL, hvalV⟩, htyL, _⟩
          cases hrc : applyRc true lenv hst x n with
          | error _ => rw [hrc] at h_eval; exact nomatch h_eval
          | ok hst1 =>
            rw [hrc] at h_eval
            cases hk : lowerImpureStepPure fuel ctx st (.inl k) with
            | error _ => rw [hk] at h_lower; exact nomatch h_lower
            | ok pk =>
              rw [hk] at h_lower; dsimp only at h_lower
              cases hrop : lowerRefOpPure true vid (st.getVarType vid) n pk.1 <;> rw [hrop] at h_lower
              · exact nomatch h_lower
              · injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
                exact lowerRefOpPure_sound (fuel + 1) true vid (st.getVarType vid) n pk.1 _ lenv venv hst hst1 hst'
                  x val v htyL hvalL hvalV hrop hrc
                  (evalCode_fuel_mono_step fuel pk.1 venv hst1 v hst' (ih st pk.2 lenv venv hst1 hst' v (.inl k) pk.1 hinv hk h_eval hrel))
      | dec x n _ _ _ k _ =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
        cases hv : st.lookupBoundFVar x <;> rw [hv] at h_lower
        · exact nomatch h_lower
        · rename_i vid; dsimp only at h_lower
          rcases lookupBoundFVar_inv st lenv venv x vid hinv hv with ⟨_, _, ⟨val, hvalL, hvalV⟩, htyL, _⟩
          cases hrc : applyRc false lenv hst x n with
          | error _ => rw [hrc] at h_eval; exact nomatch h_eval
          | ok hst1 =>
            rw [hrc] at h_eval
            cases hk : lowerImpureStepPure fuel ctx st (.inl k) with
            | error _ => rw [hk] at h_lower; exact nomatch h_lower
            | ok pk =>
              rw [hk] at h_lower; dsimp only at h_lower
              cases hrop : lowerRefOpPure false vid (st.getVarType vid) n pk.1 <;> rw [hrop] at h_lower
              · exact nomatch h_lower
              · injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
                exact lowerRefOpPure_sound (fuel + 1) false vid (st.getVarType vid) n pk.1 _ lenv venv hst hst1 hst'
                  x val v htyL hvalL hvalV hrop hrc
                  (evalCode_fuel_mono_step fuel pk.1 venv hst1 v hst' (ih st pk.2 lenv venv hst1 hst' v (.inl k) pk.1 hinv hk h_eval hrel))
      | del x k _ =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower
        cases hv : st.lookupBoundFVar x <;> rw [hv] at h_lower
        · exact nomatch h_lower
        · rename_i objVid; dsimp only at h_lower
          rcases lookupBoundFVar_inv st lenv venv x objVid hinv hv with ⟨_, _, ⟨val, hvalL, hvalV⟩, htyL, _⟩
          have hisHeap : lenv.isHeapVar x = isHeapPtrType (st.getVarType objVid) := by
            dsimp only [LEnv.isHeapVar]; rw [htyL]
          rw [hvalL, hisHeap] at h_eval
          cases hhp : (ctx.allowStage1DHeap && isHeapPtrType (st.getVarType objVid)) <;>
            simp only [hhp, ↓reduceIte, Bool.false_eq_true] at h_lower h_eval
          · cases hk : lowerImpureStepPure fuel ctx st (.inl k) with
            | error _ => rw [hk] at h_lower; exact nomatch h_lower
            | ok pk =>
              rw [hk] at h_lower; dsimp only at h_lower
              cases hrop : lowerRefOpPure false objVid (st.getVarType objVid) 1 pk.1 <;> rw [hrop] at h_lower
              · exact nomatch h_lower
              · injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
                have hrcEq : ∃ hst1, applyRc false lenv hst x 1 = .ok hst1 ∧
                    evalStep fuel ctx lenv hst1 (.inl k) = .ok (v, hst') := by
                  unfold applyRc; rw [hisHeap, hvalL]
                  cases hih : isHeapPtrType (st.getVarType objVid) <;>
                    simp only [hih, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h_eval ⊢
                  · cases val <;> exact ⟨hst, rfl, h_eval⟩
                  · cases val with
                    | objPtr objId =>
                      dsimp only at h_eval ⊢
                      cases hd : hst.decRefObj objId 1 with
                      | error _ => rw [hd] at h_eval; exact nomatch h_eval
                      | ok hst1 => rw [hd] at h_eval; exact ⟨hst1, rfl, h_eval⟩
                    | sarrayId bufId =>
                      dsimp only at h_eval ⊢
                      cases hd : hst.decRefBuf bufId 1 with
                      | error _ => rw [hd] at h_eval; exact nomatch h_eval
                      | ok hst1 => rw [hd] at h_eval; exact ⟨hst1, rfl, h_eval⟩
                    | _ => exact ⟨hst, rfl, h_eval⟩
                rcases hrcEq with ⟨hst1, hrc, h_eval1⟩
                exact lowerRefOpPure_sound (fuel + 1) false objVid (st.getVarType objVid) 1 pk.1 _ lenv venv hst hst1 hst'
                  x val v htyL hvalL hvalV hrop hrc
                  (evalCode_fuel_mono_step fuel pk.1 venv hst1 v hst' (ih st pk.2 lenv venv hst1 hst' v (.inl k) pk.1 hinv hk h_eval1 hrel))
          · cases val with
            | objPtr objId =>
              dsimp only at h_eval
              cases hdel : hst.delObjShell objId with
              | error _ => rw [hdel] at h_eval; exact nomatch h_eval
              | ok hst1 =>
                rw [hdel] at h_eval
                cases hk : lowerImpureStepPure fuel ctx (st.freshVar .unit).2 (.inl k) with
                | error _ => rw [hk] at h_lower; exact nomatch h_lower
                | ok pk =>
                  rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
                  have hinv2 := bridgeInv_freshVar st lenv venv .unit .unit hinv
                  have hkEval := evalCode_fuel_mono_step fuel pk.1 _ hst1 v hst'
                    (ih (st.freshVar .unit).2 pk.2 lenv _ hst1 hst' v (.inl k) pk.1 hinv2 hk h_eval hrel)
                  have hcall : evalExpr venv hst (.call "lean_native_del_obj" [objVid] .unit false) = .ok (.unit, hst1) := by
                    unfold evalExpr; dsimp only [evalVarList]
                    rw [hvalV]; dsimp only [↓reduceIte, Bool.false_eq_true]
                    rw [hdel]; rfl
                  dsimp only [evalCode]; rw [evalExpr_ok_funcs tf hcall]; exact hkEval
            | _ => exact nomatch h_eval
      | oset x idx y k _ =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe] at h_lower
        cases hv : st.lookupBoundFVar x <;> rw [hv] at h_lower
        · exact nomatch h_lower
        · rename_i objVid; dsimp only at h_lower
          rcases lookupBoundFVar_inv st lenv venv x objVid hinv hv with ⟨_, hobjLt, ⟨val, hvalL, hvalV⟩, htyL, _⟩
          have hisHeap : lenv.isHeapVar x = isHeapPtrType (st.getVarType objVid) := by
            dsimp only [LEnv.isHeapVar]; rw [htyL]
          cases hhp : (ctx.allowStage1DHeap && isHeapPtrType (st.getVarType objVid)) <;>
            simp only [hhp, ↓reduceIte, Bool.false_eq_true] at h_lower
          · cases hunb : isUnboxedScalarOrTuple (st.getVarType objVid) <;>
              simp only [hunb, ↓reduceIte, Bool.false_eq_true] at h_lower
            · exact nomatch h_lower
            · rw [hisHeap, unboxed_not_heap _ hunb] at h_eval
              simp only [Bool.not_false, ↓reduceIte] at h_eval
              exact evalCode_fuel_mono_step fuel code venv hst v hst'
                (ih st st' lenv venv hst hst' v (.inl k) code hinv h_lower h_eval hrel)
          · have hhp2 : isHeapPtrType (st.getVarType objVid) = true := (Bool.and_eq_true _ _).mp hhp |>.2
            rw [hisHeap, hhp2, hvalL] at h_eval
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h_eval
            cases hy : lowerRealArg ctx st y true with
            | error _ => rw [hy] at h_lower; exact nomatch h_lower
            | ok py =>
              rw [hy] at h_lower; rcases py with ⟨valVid, stY⟩
              rcases lowerRealArg_sound ctx st lenv venv y true valVid stY hinv hy with
                ⟨yx, yVal, rfl, hluY, hevalY, hyValV, _, hstY⟩
              subst stY; dsimp only at h_lower
              have hvalLt : valVid < st.nextVarId := hinv.fvar_lt yx valVid hluY
              cases val with
              | objPtr objId =>
                dsimp only at h_eval; rw [hevalY] at h_eval; dsimp only at h_eval
                cases hwf : writeField hst objId (idx.toUInt64).toNat yVal true with
                | error _ => rw [hwf] at h_eval; exact nomatch h_eval
                | ok hst1 =>
                  rw [hwf] at h_eval
                  let st3 := (st.freshVar .i64).2
                  let st4 := (st3.freshVar .unit).2
                  cases hk : lowerImpureStepPure fuel ctx st4 (.inl k) with
                  | error _ => rw [hk] at h_lower; exact nomatch h_lower
                  | ok pk =>
                    rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
                    let venv1 := venv.bind (st.freshVar .i64).1 (.u64 idx.toUInt64)
                    let venv2 := venv1.bind (st3.freshVar .unit).1 .unit
                    have hinv4 : BridgeStateInv st4 lenv venv2 :=
                      bridgeInv_freshVar st3 lenv venv1 .unit .unit
                        (bridgeInv_freshVar st lenv venv .i64 (.u64 idx.toUInt64) hinv)
                    have hkEval := evalCode_fuel_mono_step fuel pk.1 venv2 hst1 v hst'
                      (ih st4 pk.2 lenv venv2 hst1 hst' v (.inl k) pk.1 hinv4 hk h_eval hrel)
                    exact evalCtorWriteStep_sound fuel st venv hst hst1 hst' v objVid valVid objId
                      idx yVal true pk.1 hobjLt hvalLt hvalV hyValV hwf hkEval
              | _ => rw [hevalY] at h_eval; exact nomatch h_eval
      | uset x i y k _ =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe] at h_lower
        cases hv : st.lookupBoundFVar x <;> rw [hv] at h_lower
        · exact nomatch h_lower
        · rename_i objVid; dsimp only at h_lower
          rcases lookupBoundFVar_inv st lenv venv x objVid hinv hv with ⟨_, hobjLt, ⟨val, hvalL, hvalV⟩, _, hctorL⟩
          have hresEq : lenv.resolveCtor? ctx x = st.resolveHeapCtor? ctx objVid x := by
            dsimp [LEnv.resolveCtor?, RealBridgeState.resolveHeapCtor?]; rw [hctorL]
          split at h_lower
          · exact nomatch h_lower
          · cases hc : st.resolveHeapCtor? ctx objVid x <;> rw [hc] at h_lower
            · exact nomatch h_lower
            · rename_i cname; dsimp only at h_lower
              cases hlay : ctx.findLayout? cname <;> rw [hlay] at h_lower
              · exact nomatch h_lower
              · rename_i spec; dsimp only at h_lower
                cases hsl : spec.usizeSlot? i <;> rw [hsl] at h_lower
                · exact nomatch h_lower
                · rename_i slp; rcases slp with ⟨slot, slotTy⟩; dsimp only at h_lower
                  cases hy : st.lookupBoundFVar y <;> rw [hy] at h_lower
                  · exact nomatch h_lower
                  · rename_i valVid; dsimp only at h_lower
                    rcases lookupBoundFVar_inv st lenv venv y valVid hinv hy with ⟨_, hvalLt, ⟨yVal, hyValL, hyValV⟩, _, _⟩
                    rw [hvalL, hyValL] at h_eval
                    cases val with
                    | objPtr objId =>
                      have hslEq : (lenv.resolveCtor? ctx x >>= ctx.findLayout? >>= (·.usizeSlot? i)) = some (slot, slotTy) := by
                        rw [hresEq, hc]; dsimp only [Bind.bind, Option.bind]
                        rw [hlay]; dsimp only; exact hsl
                      dsimp only at h_eval; rw [hslEq] at h_eval; dsimp only at h_eval
                      cases hwf : writeField hst objId (slot.toUInt64).toNat yVal false with
                      | error _ => rw [hwf] at h_eval; exact nomatch h_eval
                      | ok hst1 =>
                        rw [hwf] at h_eval
                        let st3 := (st.freshVar .i64).2
                        let st4 := (st3.freshVar .unit).2
                        cases hk : lowerImpureStepPure fuel ctx st4 (.inl k) with
                        | error _ => rw [hk] at h_lower; exact nomatch h_lower
                        | ok pk =>
                          rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
                          let venv1 := venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)
                          let venv2 := venv1.bind (st3.freshVar .unit).1 .unit
                          have hinv4 : BridgeStateInv st4 lenv venv2 :=
                            bridgeInv_freshVar st3 lenv venv1 .unit .unit
                              (bridgeInv_freshVar st lenv venv .i64 (.u64 slot.toUInt64) hinv)
                          have hkEval := evalCode_fuel_mono_step fuel pk.1 venv2 hst1 v hst'
                            (ih st4 pk.2 lenv venv2 hst1 hst' v (.inl k) pk.1 hinv4 hk h_eval hrel)
                          exact evalCtorWriteStep_sound fuel st venv hst hst1 hst' v objVid valVid objId
                            slot yVal false pk.1 hobjLt hvalLt hvalV hyValV hwf hkEval
                    | _ => exact nomatch h_eval
      | sset x n off y _ k _ =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe] at h_lower
        cases hv : st.lookupBoundFVar x <;> rw [hv] at h_lower
        · exact nomatch h_lower
        · rename_i objVid; dsimp only at h_lower
          rcases lookupBoundFVar_inv st lenv venv x objVid hinv hv with ⟨_, hobjLt, ⟨val, hvalL, hvalV⟩, _, hctorL⟩
          have hresEq : lenv.resolveCtor? ctx x = st.resolveHeapCtor? ctx objVid x := by
            dsimp [LEnv.resolveCtor?, RealBridgeState.resolveHeapCtor?]; rw [hctorL]
          split at h_lower
          · exact nomatch h_lower
          · cases hc : st.resolveHeapCtor? ctx objVid x <;> rw [hc] at h_lower
            · exact nomatch h_lower
            · rename_i cname; dsimp only at h_lower
              cases hlay : ctx.findLayout? cname <;> rw [hlay] at h_lower
              · exact nomatch h_lower
              · rename_i spec; dsimp only at h_lower
                cases hsl : spec.scalarSlot? n off <;> rw [hsl] at h_lower
                · exact nomatch h_lower
                · rename_i slp; rcases slp with ⟨slot, sfTy⟩; dsimp only at h_lower
                  cases hy : st.lookupBoundFVar y <;> rw [hy] at h_lower
                  · exact nomatch h_lower
                  · rename_i valVid; dsimp only at h_lower
                    rcases lookupBoundFVar_inv st lenv venv y valVid hinv hy with ⟨_, hvalLt, ⟨yVal, hyValL, hyValV⟩, _, _⟩
                    rw [hvalL, hyValL] at h_eval
                    cases val with
                    | objPtr objId =>
                      have hslEq : (lenv.resolveCtor? ctx x >>= ctx.findLayout? >>= (·.scalarSlot? n off)) = some (slot, sfTy) := by
                        rw [hresEq, hc]; dsimp only [Bind.bind, Option.bind]
                        rw [hlay]; dsimp only; exact hsl
                      dsimp only at h_eval; rw [hslEq] at h_eval; dsimp only at h_eval
                      cases hwf : writeField hst objId (slot.toUInt64).toNat yVal false with
                      | error _ => rw [hwf] at h_eval; exact nomatch h_eval
                      | ok hst1 =>
                        rw [hwf] at h_eval
                        let st3 := (st.freshVar .i64).2
                        let st4 := (st3.freshVar .unit).2
                        cases hk : lowerImpureStepPure fuel ctx st4 (.inl k) with
                        | error _ => rw [hk] at h_lower; exact nomatch h_lower
                        | ok pk =>
                          rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
                          let venv1 := venv.bind (st.freshVar .i64).1 (.u64 slot.toUInt64)
                          let venv2 := venv1.bind (st3.freshVar .unit).1 .unit
                          have hinv4 : BridgeStateInv st4 lenv venv2 :=
                            bridgeInv_freshVar st3 lenv venv1 .unit .unit
                              (bridgeInv_freshVar st lenv venv .i64 (.u64 slot.toUInt64) hinv)
                          have hkEval := evalCode_fuel_mono_step fuel pk.1 venv2 hst1 v hst'
                            (ih st4 pk.2 lenv venv2 hst1 hst' v (.inl k) pk.1 hinv4 hk h_eval hrel)
                          exact evalCtorWriteStep_sound fuel st venv hst hst1 hst' v objVid valVid objId
                            slot yVal false pk.1 hobjLt hvalLt hvalV hyValV hwf hkEval
                    | _ => exact nomatch h_eval
      | cases cs =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe] at h_lower
        cases hv : st.lookupBoundFVar cs.discr <;> rw [hv] at h_lower
        · exact nomatch h_lower
        · rename_i condVar; dsimp only at h_lower
          rcases lookupBoundFVar_inv st lenv venv cs.discr condVar hinv hv with
            ⟨hluC, hcondLt, ⟨discrVal, hvalL, hvalV⟩, htyL, _⟩
          have hisHeap : lenv.isHeapVar cs.discr = isHeapPtrType (st.getVarType condVar) := by
            dsimp only [LEnv.isHeapVar]; rw [htyL]
          rw [hvalL, hisHeap] at h_eval; dsimp only at h_eval
          cases hhp : ((ctx.allowStage1DHeap || cs.typeName == ``Bool) && isHeapPtrType (st.getVarType condVar)) <;>
            simp only [hhp, ↓reduceIte, Bool.false_eq_true] at h_lower h_eval
          · cases hsc : (!isSupportedStage1BScalarType (st.getVarType condVar) ctx.arch) <;>
              simp only [hsc, ↓reduceIte, Bool.false_eq_true] at h_lower
            · rw [htyL] at h_eval; dsimp only [Option.getD] at h_eval
              have hsideSc : condVar < st.nextVarId ∧
                  (∀ dx, (none : Option Lean.FVarId) = some dx → (st.lookupFVar? dx).isSome = true) ∧
                  (lnirTypeEq (st.getVarType condVar) .i1 = true →
                    (casesOnBool ctx.allowStage1DHeap cs || lnirTypeEq (st.getVarType condVar) .i1) = true) ∧
                  ∃ cond, venv condVar = some cond ∧
                    evalStep fuel ctx lenv hst
                      (.inr (cond, casesOnBool ctx.allowStage1DHeap cs || lnirTypeEq (st.getVarType condVar) .i1, 0, none,
                        orderAltsPure cs.alts.toList)) = .ok (v, hst') := by
                refine ⟨hcondLt, ?_, ?_, discrVal, hvalV, h_eval⟩
                · intro _ h; cases h
                · intro hi1; rw [hi1, Bool.or_true]
              exact evalCode_fuel_mono_step fuel code venv hst v hst'
                (ih st st' lenv venv hst hst' v
                  (.inr (condVar, casesOnBool ctx.allowStage1DHeap cs ||
                    lnirTypeEq (st.getVarType condVar) .i1, 0, none, orderAltsPure cs.alts.toList))
                  code hinv h_lower hsideSc hrel)
            · exact nomatch h_lower
          · cases htag : tagOf discrVal hst with
            | error _ => rw [htag] at h_eval; exact nomatch h_eval
            | ok tag =>
              rw [htag] at h_eval
              rcases freshVar_spec st .i64 with ⟨htagId, hfn2, hft2, hflu2, _, _⟩
              cases hk : lowerImpureStepPure fuel ctx (st.freshVar .i64).2
                  (.inr ((st.freshVar .i64).1, false, 0, some cs.discr, orderAltsPure cs.alts.toList)) with
              | error _ => rw [hk] at h_lower; exact nomatch h_lower
              | ok pk =>
                rw [hk] at h_lower; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
                have hinv2 : BridgeStateInv (st.freshVar .i64).2 lenv (venv.bind (st.freshVar .i64).1 tag) :=
                  bridgeInv_freshVar st lenv venv .i64 tag hinv
                have hsideHp : (st.freshVar .i64).1 < (st.freshVar .i64).2.nextVarId ∧
                    (∀ dx, some cs.discr = some dx → ((st.freshVar .i64).2.lookupFVar? dx).isSome = true) ∧
                    (lnirTypeEq ((st.freshVar .i64).2.getVarType (st.freshVar .i64).1) .i1 = true → false = true) ∧
                    ∃ cond, (venv.bind (st.freshVar .i64).1 tag) (st.freshVar .i64).1 = some cond ∧
                      evalStep fuel ctx lenv hst
                        (.inr (cond, false, 0, some cs.discr, orderAltsPure cs.alts.toList)) = .ok (v, hst') := by
                  refine ⟨?_, ?_, ?_, tag, VarEnv.bind_self _ _ _, h_eval⟩
                  · rw [htagId, hfn2]; exact Nat.lt_succ_self _
                  · intro dx hdx
                    injection hdx with hd; subst dx
                    rw [hflu2, hluC]; rfl
                  · intro hi1
                    simp only [htagId, hft2 st.nextVarId, beq_self_eq_true, ↓reduceIte, lnirTypeEq, lnirTypeEqFuel] at hi1
                    exact hi1
                have hkEval := evalCode_fuel_mono_step fuel pk.1 (venv.bind (st.freshVar .i64).1 tag) hst v hst'
                  (ih (st.freshVar .i64).2 pk.2 lenv (venv.bind (st.freshVar .i64).1 tag) hst hst' v
                    (.inr ((st.freshVar .i64).1, false, 0, some cs.discr, orderAltsPure cs.alts.toList))
                    pk.1 hinv2 hk hsideHp hrel)
                have hcall : evalExpr venv hst (.call "lean_native_ctor_tag" [condVar] .i64 false) = .ok (tag, hst) := by
                  unfold evalExpr; dsimp only [evalVarList]
                  rw [hvalV]; dsimp only [↓reduceIte, Bool.false_eq_true]
                  unfold tagOf at htag
                  cases discrVal with
                  | objPtr objId =>
                    dsimp only [Functor.map, Except.map] at htag ⊢
                    cases hl : hst.liveHeapObj objId with
                    | error _ => rw [hl] at htag; exact nomatch htag
                    | ok o =>
                      rw [hl] at htag; injection htag with ht
                      subst tag; rfl
                  | u64 n => injection htag with ht; subst tag; rfl
                  | bool b => injection htag with ht; subst tag; rfl
                  | tuple vs =>
                    cases vs with
                    | nil => exact nomatch htag
                    | cons v0 rest =>
                      cases v0 with
                      | u64 n => injection htag with ht; subst tag; rfl
                      | _ => exact nomatch htag
                  | _ => exact nomatch htag
                dsimp only [evalCode]; rw [evalExpr_ok_funcs tf hcall]; exact hkEval
      | jp decl k =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        cases hrec : hasJmpToPure fuel decl.fvarId (.inl decl.value) <;>
          simp only [hrec, ↓reduceIte, Bool.false_eq_true] at h_lower h_eval
        · exact evalCode_fuel_mono_step fuel code venv hst v hst'
            (ih (st.setJpDecl decl.fvarId decl.params.toList decl.value) st'
              (lenv.bindJp decl.fvarId { params := decl.params.toList, code := decl.value })
              venv hst hst' v (.inl k) code
              (bridgeInv_setJp st lenv venv decl.fvarId decl.params.toList decl.value hinv) h_lower h_eval hrel)
        · exact nomatch h_lower
      | jmp fvarId args =>
        dsimp only [lowerImpureStepPure] at h_lower
        dsimp only [evalStep] at h_eval
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, MonadExcept.throw, MonadExceptOf.throw, throwThe] at h_lower
        cases hjp : st.lookupJp? fvarId <;> rw [hjp] at h_lower
        · exact nomatch h_lower
        · rename_i jpPair; rcases jpPair with ⟨jpParams, jpBody⟩; dsimp only at h_lower
          rw [hinv.jp_sync fvarId jpParams jpBody hjp] at h_eval; dsimp only at h_eval
          cases hb : bindJpCallArgsPure ctx st jpParams args.toList with
          | error _ => rw [hb] at h_lower; exact nomatch h_lower
          | ok pb =>
            rw [hb] at h_lower; rcases pb with ⟨binds, st1⟩; dsimp only at h_lower
            rcases bindJpCallArgsPure_rel ctx tf venv st.nextVarId jpParams args.toList st st1 lenv binds
                (Nat.le_refl _) (fun y vid hy => hinv.fvar_lt y vid hy) hinv hb with
              ⟨vs, hevalArgs, hfm1, hac1, hjp1, hex1, hnext1, hty1, hstepJp⟩
            rw [hevalArgs] at h_eval; dsimp only at h_eval
            have hinvSt1 : BridgeStateInv st1 lenv venv :=
              bridgeInv_ext st st1 lenv venv hinv hnext1 hty1 hfm1
                (fun u _ => by simp only [RealBridgeState.getActiveCtor?, hac1]) hjp1 hex1
            have hst1Lt : ∀ x vid, st1.lookupFVar? x = some vid → vid < st.nextVarId := by
              intro x vid hx
              have hx' : st.lookupFVar? x = some vid := by simp only [RealBridgeState.lookupFVar?, hfm1] at hx; exact hx
              exact hinv.fvar_lt x vid hx'
            rcases hstepJp st1 lenv venv st.nextVarId (fuel + 1) hst
                (match lowerImpureStepPure fuel ctx (applyJpParamMapPure st1 binds) (.inl jpBody) with
                 | .ok (bc, _) => bc | .error _ => .unreachable)
                hinvSt1 (Nat.le_refl _) (Nat.le_refl _) rfl hst1Lt (fun _ _ => rfl) with
              ⟨lenv', venv', hbindP, hinvIn, hevalWrap⟩
            rw [hbindP] at h_eval; dsimp only at h_eval
            cases hbody : lowerImpureStepPure fuel ctx (applyJpParamMapPure st1 binds) (.inl jpBody) with
            | error _ => rw [hbody] at h_lower; exact nomatch h_lower
            | ok pbody =>
              rw [hbody] at h_lower hevalWrap; injection h_lower with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
              rw [hevalWrap]
              exact evalCode_fuel_mono_step fuel pbody.1 venv' hst v hst'
                (ih (applyJpParamMapPure st1 binds) pbody.2 lenv' venv' hst hst' v (.inl jpBody) pbody.1 hinvIn hbody h_eval
                  (by rw [bindJpParams_funcs ctx _ _ _ _ _ _ hbindP]; exact hrel))

theorem lowerImpureStepPure_sound (fuel : Nat) (ctx : RealBridgeCtx) (tf : FuncTable)
    (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (target : Lean.Compiler.LCNF.Code .impure ⊕
      (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure)))
    (code : LNIRCode) :
    BridgeStateInv st lenv venv →
    lowerImpureStepPure fuel ctx st target = .ok (code, st') →
    (match target with
      | .inl c => evalStep fuel ctx lenv hst (.inl c) = .ok (v, hst')
      | .inr (condVar, isBool, idx, discr?, alts) =>
        condVar < st.nextVarId ∧
        (∀ dx, discr? = some dx → (st.lookupFVar? dx).isSome = true) ∧
        (lnirTypeEq (st.getVarType condVar) .i1 = true → isBool = true) ∧
        ∃ cond, venv condVar = some cond ∧
          evalStep fuel ctx lenv hst (.inr (cond, isBool, idx, discr?, alts)) = .ok (v, hst')) →
    FuncsRel ctx lenv.funcs tf →
    evalCode fuel venv hst code tf = .ok (v, hst') :=
  lowerImpureStepPure_sound_aux fuel ctx tf st st' lenv venv hst hst' v target code

theorem lowerRealLCNFCode_sound (fuel : Nat) (ctx : RealBridgeCtx) (tf : FuncTable) (st : RealBridgeState)
    (lenv : LEnv) (venv : VarEnv) (hst hst' : HeapState) (v : Val)
    (code : Lean.Compiler.LCNF.Code .impure) (lnir : LNIRCode) (st' : RealBridgeState)
    (hinv : BridgeStateInv st lenv venv)
    (h_lower : lowerRealLCNFCode fuel ctx st code = .ok (lnir, st'))
    (h_eval : evalRealLCNFCode fuel ctx lenv hst code = .ok (v, hst'))
    (hrel : FuncsRel ctx lenv.funcs tf) :
    evalCode fuel venv hst lnir tf = .ok (v, hst') :=
  lowerImpureStepPure_sound fuel ctx tf st st' lenv venv hst hst' v (.inl code) lnir hinv h_lower h_eval hrel

/-- W2-L2: the declaration theorem under call tables. A declaration whose source run calls callees from
    `sf` lowers to an `LNIR` declaration that, run under any `tf` refining `sf`, returns the same result. -/
theorem lowerRealLCNFDecl_sound_with (fuel : Nat) (ctx : RealBridgeCtx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String) (sf : Lean.Name → Option FnSem) (tf : FuncTable)
    (hrel : FuncsRel ctx sf tf)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst sf = .ok (v, hst')) :
    evalDeclWith fuel tf d args hst = .ok (v, hst') := by
  unfold lowerRealLCNFDecl at h_lower; unfold evalRealLCNFDecl at h_eval
  cases hdv : decl.value with
  | extern _ => rw [hdv] at h_eval; exact nomatch h_eval
  | code c =>
    rw [hdv] at h_lower h_eval
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h_lower h_eval
    cases hbp : bindParams ctx true (LEnv.ofFuncs sf) decl.params.toList args with
    | error _ => rw [hbp] at h_eval; exact nomatch h_eval
    | ok lenv =>
      rw [hbp] at h_eval
      cases hlc : lowerRealLCNFCode fuel ctx (internRealParams ctx {} decl.params.toList).2 c with
      | error _ => rw [hlc] at h_lower; exact nomatch h_lower
      | ok plc =>
        rw [hlc] at h_lower; injection h_lower with hd
        subst d
        exact lowerRealLCNFCode_sound fuel ctx tf (internRealParams ctx {} decl.params.toList).2 lenv _
          hst hst' v c plc.1 plc.2
          (internRealParams_sound ctx decl.params.toList args {} _ lenv VarEnv.empty (bridgeInv_ofFuncs sf) hbp)
          hlc h_eval (by rw [bindParams_funcs ctx true _ _ _ _ hbp]; exact hrel)

theorem lowerRealLCNFDecl_sound (fuel : Nat) (ctx : RealBridgeCtx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst = .ok (v, hst')) :
    evalCode fuel ((d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty) hst d.body =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_empty ctx _) h_lower h_eval


/-- L1 (`roadmap/HORIZONS.md` rung L1): the L1-contract export name for
    `lowerRealLCNFDecl_sound` — statement and proof are that theorem, applied. What the
    name says about the driver is TESTED, not proved: no Lean statement relates
    `ingestImpureDeclViaReal` (or `lowerRealLCNFDeclWithState`, the function the driver
    calls) to `lowerRealLCNFDecl`. The link is pinned executably — the jp-chain `#guard`
    in `Tests/RealLCNFBridgeTests.lean` checks `lowerRealLCNFDeclWithState` returns
    exactly `lowerRealLCNFDecl`'s declaration — and the driver steps the theorem does not
    cover are the Named exclusions above. Like `lowerRealLCNFDecl_sound`, this is the
    empty-call-table instance (vacuous on local calls); `_sound_with` and `_sound_rt` are
    the non-vacuous forms. -/
theorem lowerRealLCNFDecl_driver_sound (fuel : Nat) (ctx : RealBridgeCtx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState)
    (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst = .ok (v, hst')) :
    evalCode fuel ((d.params.zip args).foldl
      (fun acc (p, val) => acc.bind p.id val) VarEnv.empty) hst d.body = .ok (v, hst') :=
  lowerRealLCNFDecl_sound fuel ctx decl args hst hst' v d mangled h_lower h_eval

/-- H3.1: the declaration theorem quantified over every pair of related call tables. Once a
    declaration lowers, each successful source run under a call table `sf` is reproduced by the
    lowered declaration under any `LNIR` table `tf` refining it — in particular under
    depth-indexed tables when its in-group (self, mutual or acyclic) callees lower too.
    Unlike `lowerRealLCNFDecl_sound` (empty tables), this is not vacuous on local calls.
    Staged reality of the recursive case: the module ingest accepts call cycles and the
    driver pipeline lowers them, but no audited witness instantiates this theorem's recursive
    instances; recursion is value-tested through the fuel-indexed R-side substrate
    (`evalRealLCNFDeclR`/`evalCodeR`, `Proofs/LowerRec.lean`,
    guards in `Tests/RealLCNFRecTests.lean`), and this statement remains the table-level fact
    behind the coverage driver's self-call classification (`scripts/lcnf_coverage.py`, pass 2). -/
theorem lowerRealLCNFDecl_sound_rt (fuel : Nat) (ctx : RealBridgeCtx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d) :
    ∀ (sf : Lean.Name → Option FnSem) (tf : FuncTable), FuncsRel ctx sf tf →
      ∀ (args : List Val) (hst hst' : HeapState) (v : Val),
        evalRealLCNFDecl fuel ctx decl args hst sf = .ok (v, hst') →
        evalDeclWith fuel tf d args hst = .ok (v, hst') :=
  fun sf tf hrel args hst hst' v h_eval =>
    lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled sf tf hrel h_lower h_eval

end LeanNative.Proofs
