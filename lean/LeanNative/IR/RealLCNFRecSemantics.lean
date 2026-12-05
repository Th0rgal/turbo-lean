import LeanNative.IR.RealLCNFSemantics

/-!
# Fuel-Indexed Recursion-Capable Real-LCNF Evaluator (`evalStepR`) — rung L3

The L3 extension of `evalStep` with a declaration environment whose local calls are
FUEL-INDEXED over the FULL environment: on a `.let` whose value is a `.fap` to a
`ctx`-local callee, the callee declaration is looked up in the WHOLE `Δ` — whose entries
PAIR each declaration with its own `RealBridgeCtx`, because the driver builds a
per-declaration context — and its body runs at the step's decremented fuel under that
paired context, so self and mutual recursion evaluate, bounded by the step budget
`evalStep` already carries. The caller's `ctx` binder governs only the caller's own
clauses. Three differences from `evalStep` remain at `Δ = []`: a lookup miss errors
`.unsupportedCall` without consulting `env.funcs`, where `evalStep` runs a `ctx`-local
callee that `env.funcs` binds; a join point whose own body jumps back to it
(`hasJmpToPure`) is refused with `.unsupportedCall "recursive join point"`, as in
`evalStepF`, where `evalStep` unfolds it once per `Code.jmp`; and a `.let` whose value
`outsideCallFragment` flags (string-literal objects, big-`Nat` cells, closure shapes) is
refused where `evalStep` evaluates it. A resolved call also evaluates its arguments with
`evalArgs`, which errors on `.erased`/`.type` arguments, so a local call that passes an
erased argument is refused here while `evalStep`'s `env.funcs` route accepts it — a
stated scope limit of the F/R fragment. Every other clause is
`evalStep`'s. With `Δ` nonempty, a name bound in both `Δ` and `env.funcs` resolves to the
`Δ` entry, and the callee body starts from `LEnv.empty`, so it carries no `env.funcs`.

This file is NEW and imports `LeanNative.IR.RealLCNFSemantics` only; it calls neither
`lowerRealLCNFCode` nor `lowerRealLCNFDecl`. It does not touch
`IR/RealLCNFCallSemantics.lean` or its names.

Two clauses follow upstream `evalStep` as of H3.1. A `cases` is a boolean dispatch when
`casesOnBool ctx.allowStage1DHeap c` holds: its type is `Bool`, or (Stage 1D heap path only) its alternatives are `Bool` constructors, as
in the reset/reuse expansion that types the `isShared` flag `UInt8`. The `.fap`
stored-type clause in `letStoredR` keeps `rawTy` for a `ctx`-local callee whose result
`localCallRetOk` admits.

The declarations live in `LeanNative.IR.RealLCNFRecSemantics`, not in
`LeanNative.IR.RealLCNFSemantics`: `scripts/shadow_inventory.json` pins that namespace to
its own module, and the shadow-semantics ratchet reports any constant defined under it
from another module as a `shadow-origin` violation.
-/

namespace LeanNative.IR.RealLCNFRecSemantics

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

/-- First entry whose declaration's `.name` is `fn`. The hit alone (no stratified
    suffix), paired with the callee's own lowering context — the callee re-runs under
    the same full `Δ`, which is what admits self and mutual recursion. -/
def lookupDeclRec? : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx) → Lean.Name →
    Option (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx)
  | [], _ => none
  | e :: Δ, fn => if e.1.name == fn then some e else lookupDeclRec? Δ fn

/-- A `lookupDeclRec?` hit is a member entry whose declaration has that name. -/
theorem lookupDeclRec?_mem : ∀ (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx))
    (fn : Lean.Name) (e : Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx),
    lookupDeclRec? Δ fn = some e → e ∈ Δ ∧ e.1.name = fn
  | [], _, _, h => nomatch h
  | e0 :: Δ, fn, e, h => by
    dsimp only [lookupDeclRec?] at h
    split at h
    · next hb =>
      injection h with h'
      subst h'
      exact ⟨List.mem_cons_self .., eq_of_beq hb⟩
    · next =>
      have ⟨hm, hn⟩ := lookupDeclRec?_mem Δ fn e h
      exact ⟨List.mem_cons_of_mem _ hm, hn⟩

/-- Copy of `evalStep`'s stored-type / active-constructor computation for a `.let` binding
    (the `storedTy`/`storedCtor` block), factored so `evalStepR` states it once. It is a
    copy of the inline block, not a proof that the two are equal. -/
def letStoredR (ctx : RealBridgeCtx) (env : LEnv)
    (declVal : Lean.Compiler.LCNF.LetValue .impure) (rawTy : LNIRType)
    (ctor? : Option Lean.Name) : LNIRType × Option Lean.Name :=
  let storedTy : LNIRType := match declVal with
    | .ctor info args _ | .reuse _ info _ args _ =>
      if ctor?.isSome then .objPtr
      else if args.isEmpty then (if isUnboxedScalarOrTuple rawTy then rawTy else .i64)
      else match ctx.findTupleArity? info.name with
        | some numFields =>
          let dropCnt := if args.size > numFields then args.size - numFields else 0
          .tuple ((args.toList.drop dropCnt).map fun
            | .fvar x => (env.tys x).getD .objPtr
            | _ => .objPtr)
        | none => rawTy
    | .box _ x _ =>
      let sty := (env.tys x).getD .objPtr
      if isUnboxedScalarOrTuple sty then sty else .i64
    | .fvar x _ | .unbox x _ | .reset _ x _ =>
      let sty := (env.tys x).getD .objPtr
      if isUnboxedScalarOrTuple rawTy then rawTy
      else if isUnboxedScalarOrTuple sty then sty else rawTy
    | .oproj idx x _ =>
      match (env.tys x).getD .objPtr with
      | .tuple fs => if isUnboxedScalarOrTuple rawTy then rawTy else fs[idx]?.getD .i64
      | _ => rawTy
    | .uproj idx x _ =>
      match (env.tys x).getD .objPtr with
      | .tuple fs => if isUnboxedScalarOrTuple rawTy then rawTy else fs[idx]?.getD .i64
      | _ => rawTy
    | .sproj _ off x _ =>
      match (env.tys x).getD .objPtr with
      | .tuple fs => if isUnboxedScalarOrTuple rawTy then rawTy else fs[off]?.getD .i64
      | _ => rawTy
    | .isShared x _ =>
      if isUnboxedScalarOrTuple ((env.tys x).getD .objPtr) then
        if isUnboxedScalarOrTuple rawTy then rawTy else .i64
      else .i1
    | .lit (.str _) => .objPtr
    | .lit (.nat n) =>
      if isBigNatLit ctx.arch rawTy n then .objPtr
      else if isUnboxedScalarOrTuple rawTy then rawTy else .i64
    | .lit _ | .erased =>
      if isUnboxedScalarOrTuple rawTy then rawTy else .i64
    | .fap fn _ _ =>
      if isUnboxedScalarOrTuple rawTy then rawTy
      else if (ctx.findLocalCallee? fn).isSome && localCallRetOk ctx rawTy then rawTy
      else .i64
    | .pap _ _ _ => rawTy
  let storedCtor : Option Lean.Name := match declVal with
    | .ctor _ _ _ => if lnirTypeEq storedTy .objPtr then ctor? else none
    | _ => none
  (storedTy, storedCtor)

/-- Fuel-indexed recursion-capable step evaluator: follows `evalStep` clause by clause
    (same fuel-structural recursion, same `evalLetValue`, same stored-type machinery via
    `letStoredR`, same `cases`, rc and mutation handling, every recursive occurrence at
    the step's decremented fuel, the same `Δ` and — on the caller's own clauses — the
    same `ctx`; the `.jp` clause refuses a recursive join point, and the `.let` clause
    first refuses values `outsideCallFragment` flags, see the module docstring) with ONE
    new rule: a `.let` whose value is a `.fap` to a `ctx`-local
    callee resolves the callee in the FULL `Δ` and runs its body at the decremented fuel
    under the CALLEE'S OWN paired context and the declaration-entry binding convention,
    and binds the result at `localCallBindTy ctx fn rawTy` (the type the resolved-call
    lowering allocates the destination at: the caller's declared lowered type, or the
    callee's declared return for an erased boxed-object call-site `let` outside the
    Stage 1D opt-in); a lookup miss is
    `.error (.unsupportedCall ...)`, the error `evalLetValue` gives a local callee that
    `env.funcs` does not bind. A resolved `.extern` entry errors before its parameters are
    bound and names the call (`fn.toString`); `evalStepF` binds the parameters first and
    names the declaration (`extern <name>`). -/
def evalStepR (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx)) (fuel : Nat)
    (ctx : RealBridgeCtx) (env : LEnv) (st : HeapState)
    (target : Lean.Compiler.LCNF.Code .impure ⊕
      (Val × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure))) :
    Except UBError (Val × HeapState) :=
  match fuel with
  | 0 => .error .fuelExhausted
  | fuel + 1 =>
    match target with
    | .inr (cond, isBool, idx, discr?, alts) =>
      match alts with
      | [] => .error (.typeError "reached unreachable code")
      | [.alt _ _ code _] =>
        evalStepR Δ fuel ctx env st (.inl code)
      | [.default code] =>
        evalStepR Δ fuel ctx (env.defaultEnv ctx discr?) st (.inl code)
      | [.ctorAlt info code _] =>
        let envIn := match discr? with
          | some dx => if (env.vals dx).isSome then env.withCtor dx info.name else env
          | none => env
        evalStepR Δ fuel ctx envIn st (.inl code)
      | alt :: rest =>
        match alt with
        | .default code => evalStepR Δ fuel ctx (env.defaultEnv ctx discr?) st (.inl code)
        | .ctorAlt info code _ =>
          let envIn := match discr? with
            | some dx => if (env.vals dx).isSome then env.withCtor dx info.name else env
            | none => env
          let envNo := env.ctorAltNo discr? info.name
          if isBool then
            match asBool cond with
            | .ok b =>
              if info.cidx == 0 then
                if b then evalStepR Δ fuel ctx envNo st (.inr (cond, isBool, idx + 1, discr?, rest))
                else evalStepR Δ fuel ctx envIn st (.inl code)
              else if info.cidx == 1 then
                if b then evalStepR Δ fuel ctx envIn st (.inl code)
                else evalStepR Δ fuel ctx envNo st (.inr (cond, isBool, idx + 1, discr?, rest))
              else evalStepR Δ fuel ctx envNo st (.inr (cond, isBool, idx + 1, discr?, rest))
            | .error e => .error e
          else
            match cond with
            | .u64 n =>
              if n == info.cidx.toUInt64 then evalStepR Δ fuel ctx envIn st (.inl code)
              else evalStepR Δ fuel ctx envNo st (.inr (cond, isBool, idx + 1, discr?, rest))
            | _ => .error (.typeError "evalBinOp: invalid operand types")
        | .alt ctorName _ code _ =>
          let cidx := (ctx.findNullaryCtor? ctorName).getD idx
          if isBool then
            match asBool cond with
            | .ok b =>
              if cidx == 0 then
                if b then evalStepR Δ fuel ctx env st (.inr (cond, isBool, idx + 1, discr?, rest))
                else evalStepR Δ fuel ctx env st (.inl code)
              else if cidx == 1 then
                if b then evalStepR Δ fuel ctx env st (.inl code)
                else evalStepR Δ fuel ctx env st (.inr (cond, isBool, idx + 1, discr?, rest))
              else evalStepR Δ fuel ctx env st (.inr (cond, isBool, idx + 1, discr?, rest))
            | .error e => .error e
          else
            match cond with
            | .u64 n =>
              if n == cidx.toUInt64 then evalStepR Δ fuel ctx env st (.inl code)
              else evalStepR Δ fuel ctx env st (.inr (cond, isBool, idx + 1, discr?, rest))
            | _ => .error (.typeError "evalBinOp: invalid operand types")
    | .inl code =>
      match code with
      | .let decl k =>
        let rawTy := lowerGroundImpureTypeWith ctx decl.type
        if outsideCallFragment ctx rawTy decl.value then
          .error (.unsupportedCall "H3.2 heap-literal/closure let outside the call fragment")
        else match decl.value with
        | .fap fn args _ =>
          if (ctx.findLocalCallee? fn).isSome then
            match lookupDeclRec? Δ fn with
            | some (sd, sdCtx) =>
              match evalArgs env.vals args.toList with
              | .error e => .error e
              | .ok vals =>
                match sd.value with
                | .extern _ => .error (.unsupportedCall fn.toString)
                | .code c =>
                  match bindParams sdCtx true LEnv.empty sd.params.toList vals with
                  | .error e => .error e
                  | .ok env' =>
                    match evalStepR Δ fuel sdCtx env' st (.inl c) with
                    | .error e => .error e
                    | .ok (v, st') =>
                      -- The continuation binds the call result at the type the
                      -- resolved-call lowering allocates its destination at, as L2's
                      -- `evalStepF` does: `localCallBindTy` (the DECLARED lowered type
                      -- `rawTy`, or the callee's declared return for an erased boxed-object
                      -- call-site `let` outside the Stage 1D opt-in), so the `.i64`
                      -- fallback of the unresolved `.fap` arm would leave a heap-typed
                      -- result untracked here while the LNIR side tracks it (a later
                      -- `dec` would free the object on the LNIR side only).
                      evalStepR Δ fuel ctx
                        (env.bind decl.fvarId v none (some (localCallBindTy ctx fn rawTy))) st' (.inl k)
            | none => .error (.unsupportedCall fn.toString)
          else
            match evalLetValue ctx env st decl.value rawTy with
            | .ok (v, st', ctor?) =>
              evalStepR Δ fuel ctx
                (env.bind decl.fvarId v (letStoredR ctx env decl.value rawTy ctor?).2
                  (some (letStoredR ctx env decl.value rawTy ctor?).1))
                st' (.inl k)
            | .error e => .error e
        | _ =>
          match evalLetValue ctx env st decl.value rawTy with
          | .ok (v, st', ctor?) =>
            evalStepR Δ fuel ctx
              (env.bind decl.fvarId v (letStoredR ctx env decl.value rawTy ctor?).2
                (some (letStoredR ctx env decl.value rawTy ctor?).1))
              st' (.inl k)
          | .error e => .error e
      | .inc x n _ _ k _ =>
        match applyRc true env st x n with
        | .ok st' => evalStepR Δ fuel ctx env st' (.inl k)
        | .error e => .error e
      | .dec x n _ _ _ k _ =>
        match applyRc false env st x n with
        | .ok st' => evalStepR Δ fuel ctx env st' (.inl k)
        | .error e => .error e
      | .del x k _ =>
        let isHeapTy := env.isHeapVar x
        match env.vals x with
        | some (.objPtr objId) =>
          let stepRes :=
            if ctx.allowStage1DHeap && isHeapTy then st.delObjShell objId
            else if isHeapTy then st.decRefObj objId 1
            else .ok st
          match stepRes with
          | .ok st' => evalStepR Δ fuel ctx env st' (.inl k)
          | .error e => .error e
        | some (.sarrayId bufId) =>
          let stepRes :=
            if ctx.allowStage1DHeap && isHeapTy then .error (.typeError "lean_native_del_obj expects (objPtr)")
            else if isHeapTy then st.decRefBuf bufId 1
            else .ok st
          match stepRes with
          | .ok st' => evalStepR Δ fuel ctx env st' (.inl k)
          | .error e => .error e
        | some _ =>
          if ctx.allowStage1DHeap && isHeapTy then .error (.typeError "lean_native_del_obj expects (objPtr)")
          else evalStepR Δ fuel ctx env st (.inl k)
        | none =>
          if isHeapTy then .error (.unboundVar 0)
          else evalStepR Δ fuel ctx env st (.inl k)
      | .setTag x cidx k _ =>
        match env.vals x with
        | some (.objPtr objId) =>
          let nextCtor? := match env.resolveCtor? ctx x with
            | some cur =>
              if ctx.hasSiblingEntry cur then ctx.findSiblingCtor? cur cidx
              else none
            | none => none
          match st.setHeapObjTagExclusive objId (cidx.toUInt64).toNat with
          | .ok st' => evalStepR Δ fuel ctx (env.withCtorOpt x nextCtor?) st' (.inl k)
          | .error e => .error e
        | none => .error (.unboundVar 0)
        | _ => .error (.typeError "lean_native_ctor_set_tag expects (objPtr, u64)")
      | .oset x i y k _ =>
        if !env.isHeapVar x then evalStepR Δ fuel ctx env st (.inl k)
        else match env.vals x with
        | some (.objPtr objId) =>
          match evalArg env.vals y with
          | .ok v =>
            match writeField st objId (i.toUInt64).toNat v true with
            | .ok st' => evalStepR Δ fuel ctx env st' (.inl k)
            | .error e => .error e
          | .error e => .error e
        | none => .error (.unboundVar 0)
        | some _ =>
          match evalArg env.vals y with
          | .ok _ => .error (.typeError "lean_native_ctor_set expects (objPtr, u64, val)")
          | .error e => .error e
      | .uset x i y k _ =>
        match env.vals x, env.vals y with
        | some (.objPtr objId), some v =>
          match env.resolveCtor? ctx x >>= ctx.findLayout? >>= (·.usizeSlot? i) with
          | some (slot, _) =>
            match writeField st objId (slot.toUInt64).toNat v false with
            | .ok st' => evalStepR Δ fuel ctx env st' (.inl k)
            | .error e => .error e
          | none => .error (.typeError "uset: no C1.2 usize slot of a statically known constructor")
        | none, _ | _, none => .error (.unboundVar 0)
        | _, _ => .error (.typeError "lean_native_ctor_set_scalar expects (objPtr, u64, val)")
      | .sset x n off y _ k _ =>
        match env.vals x, env.vals y with
        | some (.objPtr objId), some v =>
          match env.resolveCtor? ctx x >>= ctx.findLayout? >>= (·.scalarSlot? n off) with
          | some (slot, _) =>
            match writeField st objId (slot.toUInt64).toNat v false with
            | .ok st' => evalStepR Δ fuel ctx env st' (.inl k)
            | .error e => .error e
          | none => .error (.typeError "sset: no C1.2 scalar slot of a statically known constructor")
        | none, _ | _, none => .error (.unboundVar 0)
        | _, _ => .error (.typeError "lean_native_ctor_set_scalar expects (objPtr, u64, val)")
      | .cases c =>
        match env.vals c.discr with
        | none => .error (.unboundVar 0)
        | some v =>
          let ordered := orderAltsPure c.alts.toList
          if (ctx.allowStage1DHeap || c.typeName == ``Bool) && env.isHeapVar c.discr then
            match tagOf v st with
            | .ok tag => evalStepR Δ fuel ctx env st (.inr (tag, false, 0, some c.discr, ordered))
            | .error e => .error e
          else
            let isBool := casesOnBool ctx.allowStage1DHeap c || lnirTypeEq ((env.tys c.discr).getD .objPtr) .i1
            evalStepR Δ fuel ctx env st (.inr (v, isBool, 0, none, ordered))
      | .return x =>
        match env.vals x with | some v => .ok (v, st) | none => .error (.unboundVar 0)
      | .unreach _ => .error (.typeError "reached unreachable code")
      | .jp decl k =>
        if hasJmpToPure fuel decl.fvarId (.inl decl.value) then
          .error (.unsupportedCall "recursive join point")
        else
          let env' := env.bindJp decl.fvarId { params := decl.params.toList, code := decl.value }
          evalStepR Δ fuel ctx env' st (.inl k)
      | .jmp fvarId args =>
        match env.jps fvarId with
        | none => .error (.unsupportedCall "unmapped join point")
        | some body =>
          match evalJpArgs env.vals args.toList with
          | .error e => .error e
          | .ok vs =>
            match bindJpParams ctx env.tys env body.params args.toList vs with
            | .ok env' => evalStepR Δ fuel ctx env' st (.inl body.code)
            | .error e => .error e
      | .fun decl _ _ => .error (.unsupportedCall s!"local function {decl.binderName}")

/-- Mirror of `evalRealLCNFCode` over `evalStepR`. -/
def evalRealLCNFCodeR (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx)) (fuel : Nat)
    (ctx : RealBridgeCtx) (env : LEnv) (st : HeapState)
    (code : Lean.Compiler.LCNF.Code .impure) : Except UBError (Val × HeapState) :=
  evalStepR Δ fuel ctx env st (.inl code)

/-- Mirror of `evalRealLCNFDecl` over `evalStepR`: `Δ` may hold `decl` itself, paired
    with its own context (the driver's `localCallees` includes the self name), which is
    what makes self and mutual recursion run. -/
def evalRealLCNFDeclR (Δ : List (Lean.Compiler.LCNF.Decl .impure × RealBridgeCtx)) (fuel : Nat)
    (ctx : RealBridgeCtx) (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val)
    (st : HeapState := HeapState.empty) : Except UBError (Val × HeapState) :=
  match decl.value with
  | .extern _ => .error (.unsupportedCall s!"extern {decl.name}")
  | .code c =>
    match bindParams ctx true LEnv.empty decl.params.toList args with
    | .ok env => evalRealLCNFCodeR Δ fuel ctx env st c
    | .error e => .error e

end LeanNative.IR.RealLCNFRecSemantics
