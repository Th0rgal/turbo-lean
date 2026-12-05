import LeanNative.IR.BridgeHelpers.StateAndIntrinsics

set_option autoImplicit true

namespace LeanNative.IR

open Lean
open Lean.Compiler.LCNF

export LeanNative.IR.RealLCNFBridge (
  lowerScalarIntrinsicExpr? lowerBoolBinIntrinsic? lowerUnaryScalarIntrinsic?
)

/-!
L1 (`roadmap/HORIZONS.md` rung L1): the `BridgeM` constructor/heap lowering that lived
here (`lowerTupleOrEnumCtor`, `lowerTupleProj`, `lowerTuplePatternAlt`, `lowerOsetInstr`,
`withActiveCtor`, `withActiveCtor?`, `heapCtorLayoutOfM`, `lowerScalarProjM`,
`lowerRcCtorWithScalarsM`, `lowerScalarSetM`, `lowerSetTagM`, `lowerDelM`) was the deleted
second lowering's heap path; the proved path has its own pure heap lowering in
`RealLCNFBridge.lean`. What stays is the C1.2 constructor pre-pass the driver feeds into
`buildRealBridgeCtxM`.
-/

/-- H3.2-SIG-C12 (Slice 34): pure admission gate for seeding a single-constructor boxed structure
    into `knownFVarCtors` (Opus Condition 4): safe inductive, single constructor, not a runtime
    builtin, not unboxed by Lean (`!trivial`), and at least one real heap slot (object, usize, or
    scalar — never a zero-field unit-like `lean_box(0)`). Multi-ctor inductives always fail. -/
def singleCtorBoxedAdmit (isUnsafe : Bool) (numCtors : Nat) (isRuntimeBuiltin trivial : Bool)
    (objSlots usizeSlots scalarSlots : Nat) : Bool :=
  !isUnsafe && numCtors == 1 && !isRuntimeBuiltin && !trivial &&
    (objSlots > 0 || usizeSlots > 0 || scalarSlots > 0)

/-- H3.2-SIG-C12 (Slice 34): find the layout/kernel field position `j` whose `CtorFieldInfo` is
    `.object objIdx _` (never using the raw `.oproj` object index `objIdx` as a kernel field index,
    which would be wrong whenever scalar, usize, or erased fields precede it). -/
def layoutOprojFieldIndexAux (objIdx : Nat) : Nat → List Lean.Compiler.LCNF.CtorFieldInfo → Option Nat
  | _, [] => none
  | j, .object i _ :: rest => if i == objIdx then some j else layoutOprojFieldIndexAux objIdx (j + 1) rest
  | j, _ :: rest => layoutOprojFieldIndexAux objIdx (j + 1) rest

def layoutOprojFieldIndex? (fields : Array Lean.Compiler.LCNF.CtorFieldInfo) (objIdx : Nat) : Option Nat :=
  layoutOprojFieldIndexAux objIdx 0 fields.toList

/-- H3.2-SIG-C12 (Slice 34): argument index of the `Array` operand in saturated calls to admitted
    `Array` element read operations (`none` for all other callees). -/
def arrayReadArgIndex? (fn : Lean.Name) : Option Nat :=
  if fn == ``Array.getInternal || fn == ``Array.getInternalBorrowed ||
     fn == ``Array.uget || fn == ``Array.ugetBorrowed then
    some 1
  else if fn == ``Array.get!InternalBorrowed || fn == ``Array.get!Internal then
    some 2
  else none

/-- H3.2-SIG-C12 (Slice 34): argument index of the `Array` operand in saturated calls to admitted
    `Array`-preserving operations (`push`/`set`/`set!`/`uset`/`pop`/`propagateMark`/`markLinear`)
    so `monoTypes` retains `Array E` across updates. -/
def arrayPreserveArgIndex? (fn : Lean.Name) : Option Nat :=
  if fn == ``Array.push || fn == ``Array.set || fn == ``Array.set! ||
     fn == ``Array.uset || fn == ``Array.pop || fn == ``Array.propagateMark ||
     fn == ``Array.markLinear then
    some 1
  else none

/-- H3.2-SIG-C12 (Slice 34): fuel-bounded unfolding of `defnInfo` type abbreviations when the
    universe-parameter count matches. -/
def unfoldMonoType (env : Lean.Environment) : Nat → Lean.Expr → Lean.Expr
  | 0, e => e.consumeMData.headBeta
  | fuel + 1, e =>
    let e := e.consumeMData.headBeta
    match e.getAppFn with
    | .const declName us =>
      match env.find? declName with
      | some (.defnInfo dval) =>
        if dval.levelParams.length == us.length then
          unfoldMonoType env fuel ((dval.value.instantiateLevelParams dval.levelParams us).beta e.getAppArgs)
        else if us.isEmpty then
          let zs := dval.levelParams.map (fun _ => Lean.Level.zero)
          unfoldMonoType env fuel ((dval.value.instantiateLevelParams dval.levelParams zs).beta e.getAppArgs)
        else e
      | _ => e
    | _ => e

/-- H3.2-SIG-C12 (Slice 34) / H3.2-STR-BASEIO-C12 (Slice 35): resolve the instantiated mono type
    of constructor `ctorName`'s `fieldPos`-th kernel field (from `layoutOprojFieldIndex?`) on a
    scrutinee with a known **closed** mono type `xTy` matching `cval.induct`.
    Fails closed (`none`) if `xTy` has loose bvars, does not match `cval.induct` with at least
    `cval.numParams` arguments (never falling back to the generic ctor type), or if `fieldPos`
    depends on an earlier field or still has loose bvars. -/
def ctorFieldTypeAt? (env : Lean.Environment) (xTy : Lean.Expr) (ctorName : Lean.Name)
    (fieldPos : Nat) : Option Lean.Expr :=
  if xTy.hasLooseBVars then none
  else match env.find? ctorName with
  | some (.ctorInfo cval) =>
    let xTy' := unfoldMonoType env 4 xTy
    let paramInst? : Option (List Lean.Level × List Lean.Expr) :=
      match xTy'.getAppFn with
      | .const declName us =>
        if declName == cval.induct && xTy'.getAppNumArgs ≥ cval.numParams then
          if us.length == cval.levelParams.length then
            some (us, xTy'.getAppArgs.toList.take cval.numParams)
          else if us.isEmpty then
            some (cval.levelParams.map (fun _ => Lean.Level.zero), xTy'.getAppArgs.toList.take cval.numParams)
          else none
        else none
      | _ => none
    match paramInst? with
    | none => none
    | some (us, paramArgs) =>
      let rec dropGenParams : Nat → Lean.Expr → Option Lean.Expr
        | 0, rest => some rest
        | k + 1, .forallE _ _ body _ => dropGenParams k body
        | _, _ => none
      let genFields? := dropGenParams cval.numParams cval.type
      let instFields :=
        instantiateInductExprParams paramArgs cval.numParams (cval.type.instantiateLevelParams cval.levelParams us)
      match genFields? with
      | none => none
      | some genFields =>
        let rec walk (idx : Nat) : Lean.Expr → Lean.Expr → Option Lean.Expr
          | .forallE _ genDom genBody _, .forallE _ instDom instBody _ =>
            if idx == fieldPos then
              if exprMentionsBVarInRange 0 idx genDom then none
              else
                let ty := instDom.consumeMData.headBeta
                if ty.hasLooseBVars then none else some ty
            else
              walk (idx + 1) genBody (instBody.instantiate1 (Lean.mkConst ``lcErased))
          | _, _ => none
        walk 0 genFields instFields
  | _ => none

/-- One round of the C1.2 ctor pre-pass over impure LCNF. `ctx` holds the fvars whose ctor is known at this
    point (seeded single-ctor params/lets, `let x := ctor`/`reuse`, `.fvar y #[]` aliases, a `cases` alt's
    scrutinee, a known join-point param); each `jmp` records, per join-point param, the ctor of every
    non-erased argument (`none` = unknown). -/
partial def collectJmpArgCtors (known : Std.HashMap Lean.FVarId Lean.Name) (ctx : Std.HashMap Lean.FVarId Lean.Name)
    (jpParams : Std.HashMap Lean.FVarId (Array Lean.FVarId))
    (acc : Std.HashMap Lean.FVarId (List (Option Lean.Name))) :
    Lean.Compiler.LCNF.Code .impure → Std.HashMap Lean.FVarId (List (Option Lean.Name))
  | .let decl k =>
    let ctx' := match decl.value with
      | .ctor info _ _ => ctx.insert decl.fvarId info.name
      | .reuse _ info _ _ _ => ctx.insert decl.fvarId info.name
      | .fvar y args =>
        if args.isEmpty then
          match ctx[y]? with
          | some n => ctx.insert decl.fvarId n
          | none => ctx
        else ctx
      | _ => ctx
    collectJmpArgCtors known ctx' jpParams acc k
  | .jp decl k =>
    let jpParams' := jpParams.insert decl.fvarId (decl.params.map (·.fvarId))
    let ctxJp := decl.params.foldl (fun c p => match known[p.fvarId]? with | some n => c.insert p.fvarId n | none => c) ctx
    let acc' := collectJmpArgCtors known ctxJp jpParams' acc decl.value
    collectJmpArgCtors known ctx jpParams' acc' k
  | .jmp fvarId args =>
    match jpParams[fvarId]? with
    | some ps =>
      (ps.toList.zip args.toList).foldl (fun a (p, arg) =>
        match arg with
        | .erased => a
        | .fvar x => a.insert p (ctx[x]? :: a.getD p [])
        | _ => a.insert p (none :: a.getD p [])) acc
    | none => acc
  | .cases c =>
    c.alts.foldl (fun a alt =>
      match alt with
      | .ctorAlt info code _ => collectJmpArgCtors known (ctx.insert c.discr info.name) jpParams a code
      | _ => collectJmpArgCtors known ctx jpParams a alt.getCode) acc
  | .setTag x _ k _ => collectJmpArgCtors known (ctx.erase x) jpParams acc k
  | .fun _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ | .oset _ _ _ k _ | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _ => collectJmpArgCtors known ctx jpParams acc k
  | .return _ | .unreach _ => acc

/-- `let x := ctor`/`reuse` binders anywhere in the body (fvars are unique, so this is scope-independent). -/
partial def collectLetCtors (acc : Std.HashMap Lean.FVarId Lean.Name) : Lean.Compiler.LCNF.Code .impure → Std.HashMap Lean.FVarId Lean.Name
  | .let decl k =>
    let acc' := match decl.value with
      | .ctor info _ _ | .reuse _ info _ _ _ => acc.insert decl.fvarId info.name
      | _ => acc
    collectLetCtors acc' k
  | .jp decl k => collectLetCtors (collectLetCtors acc decl.value) k
  | .cases c => c.alts.foldl (fun a alt => collectLetCtors a alt.getCode) acc
  | .setTag x _ k _ => collectLetCtors (acc.erase x) k
  | .fun _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ | .oset _ _ _ k _ | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _ => collectLetCtors acc k
  | .jmp .. | .return _ | .unreach _ => acc

/-- C1.2 ctor pre-pass (Rule C): a join-point param's ctor is known iff every non-erased `jmp`
    argument has the same known ctor (fixpoint over nested reset/reuse join points, seeded with
    `seed` so seeded single-ctor params/lets propagate into join points). Anything else stays
    unknown (fail closed). -/
def collectFVarCtors (code : Lean.Compiler.LCNF.Code .impure)
    (seed : Std.HashMap Lean.FVarId Lean.Name := {}) : Std.HashMap Lean.FVarId Lean.Name := Id.run do
  let lets := collectLetCtors seed code
  let mut known : Std.HashMap Lean.FVarId Lean.Name := {}
  for _ in [0:8] do
    let obs := collectJmpArgCtors known seed {} {} code
    let next := obs.fold (fun m p vs =>
      match vs with
      | some n :: rest => if rest.all (· == some n) then m.insert p n else m
      | _ => m) ({} : Std.HashMap Lean.FVarId Lean.Name)
    if next.size == known.size then break
    known := next
  return lets.fold (fun m k v => m.insert k v) known

end LeanNative.IR
