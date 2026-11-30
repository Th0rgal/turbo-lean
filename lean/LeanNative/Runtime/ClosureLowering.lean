import LeanNative.Runtime.ClosureRuntime
import LeanNative.Runtime.NatLowering

/-!
# H3.3 Step 1: Closure & PAP Lowering, Source Semantics, and Mutants (`ClosureLowering.lean`)

Defines:
1. The pure higher-order ANF closure source fragment (`ClosureExpr`, `ClosureCode`,
   `ClosureSrcVal`, `applySrcPap`, `evalClosureCode`), covering partial applications (`pap`),
   unknown closure applications (`app`, with under-application, exact-application, and
   over-application), direct known-closure calls (`directCall`), and `ite` branching
   (`docs/H3_RUNTIME_OBJECTS.md` §3.5).
2. Deterministic fail-closed lowering (`lowerClosureCode : VarId → ClosureCode → Except UBError LNIRCode`):
   - `pap` lowers to `incRef` on captured arguments + `lean_alloc_closure` + `lean_closure_set`
     slot initialization loop (exact `lean.h:957-973` two-phase ABI);
   - `app` lowers to `incRef` on caller-retained closure and args plus `lean_apply_1..16` for
     `1 ≤ n ≤ 16` (`lean.h:984-999`). H3.3-C2 removes the C1 `k + n = a` restriction and, for
     `16 < n ≤ leanClosureMaxArity`, emits `lean_apply_m(f, n, lean_object**)` with the
     argument array packed by `.mkTuple` (`lean.h:1002`). `n = 0` and `n > leanClosureMaxArity`
     stay `.error (.unsupportedCall "lean_apply_n")`. Every emitted extern call matches its
     declared C ABI operand count;
   - `directCall` lowers to `incRef` on args + non-extern direct `.call` to `closureBoxedSym`.
3. Value, environment, and frame-polymorphic function-table refinement relations
   (`ValRefinesClosureSrc`, `EnvRefinesClosureSrc`, `FnTableRefines`) and the
   `ClosureLoweringSoundSpec` contract, supporting heap-consuming boxed functions (including
   `demoSrcFnTable`/`demoRtFnTable` heap-capturing closures).
4. Concrete demo/witness function tables, positive witness program, the five C1 mutants, and
   the H3.3-C2 under-application order mutant (args appended before `fixed`) for
   kernel-checked refutation in `LeanNative.Proofs.H3.ClosureSoundness`.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## Pure higher-order source values and partial application semantics -/

/-- Pure mathematical values in the H3.3 closure/PAP source fragment (no heap, no RC). -/
inductive ClosureSrcVal where
  | u64  : UInt64 → ClosureSrcVal
  | bool : Bool → ClosureSrcVal
  | pap  : (funId arity : Nat) → (fixed : List ClosureSrcVal) → ClosureSrcVal
  deriving Repr, Inhabited

namespace ClosureSrcVal

mutual
  def beq : ClosureSrcVal → ClosureSrcVal → Bool
    | .u64 a, .u64 b => a == b
    | .bool a, .bool b => a == b
    | .pap f1 a1 xs, .pap f2 a2 ys => f1 == f2 && a1 == a2 && beqList xs ys
    | _, _ => false

  def beqList : List ClosureSrcVal → List ClosureSrcVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => beq x y && beqList xs ys
    | _, _ => false
end

instance : BEq ClosureSrcVal := ⟨ClosureSrcVal.beq⟩

end ClosureSrcVal

/-- Source function entry in `ClosureSrcFnTable`. -/
structure ClosureSrcFn where
  funId : Nat
  arity : Nat
  sem   : List ClosureSrcVal → Except UBError ClosureSrcVal

/-- Pure source function table mapping `funId` to its pure specification. -/
abbrev ClosureSrcFnTable := Nat → Option ClosureSrcFn

/-- Source variable environment mapping `VarId` to `ClosureSrcVal`. -/
abbrev ClosureSrcEnv := VarId → Option ClosureSrcVal

namespace ClosureSrcEnv

def empty : ClosureSrcEnv := fun _ => none

def bind (env : ClosureSrcEnv) (x : VarId) (v : ClosureSrcVal) : ClosureSrcEnv :=
  fun y => if y == x then some v else env y

end ClosureSrcEnv

/-- Look up a list of variables in `ClosureSrcEnv`. -/
def evalClosureSrcVarList (env : ClosureSrcEnv) :
    List VarId → Except UBError (List ClosureSrcVal)
  | [] => .ok []
  | x :: xs =>
    match env x, evalClosureSrcVarList env xs with
    | some v, .ok vs => .ok (v :: vs)
    | none, _ => .error (.unboundVar x)
    | some _, .error err => .error err

/-- Pure mathematical partial/exact/over-application semantics (`applySrcPap`).
    - Under-application (`fixed.length + args.length < arity`): extends PAP with `fixed ++ args`.
    - Exact-application (`fixed.length + args.length == arity`): calls `sf.sem (fixed ++ args)`.
    - Over-application (`fixed.length + args.length > arity`): saturates with `arity - fixed.length`
      args and recursively applies the resulting closure to the remaining args (1 fuel unit). -/
def applySrcPap (fuel : Nat) (sfns : ClosureSrcFnTable) (sv : ClosureSrcVal)
    (args : List ClosureSrcVal) : Except UBError ClosureSrcVal :=
  if args.isEmpty then
    .error (.typeError "applySrcPap: expects at least 1 argument")
  else
    match sv with
    | .pap funId arity fixed =>
      if arity == 0 || arity > leanClosureMaxArity then
        .error (.typeError "applySrcPap: invalid arity")
      else if fixed.length ≥ arity then
        .error (.typeError "applySrcPap: num_fixed must be < arity")
      else if funId ≥ 2 ^ 64 then
        .error (.typeError "applySrcPap: funId must fit in 64 bits")
      else
        let k := fixed.length
        let n := args.length
        if k + n < arity then
          .ok (.pap funId arity (fixed ++ args))
        else if k + n == arity then
          match sfns funId with
          | none => .error (.unsupportedCall (closureBoxedSym funId))
          | some sf =>
            if sf.arity != arity then
              .error (.typeError "applySrcPap: function table arity mismatch")
            else
              sf.sem (fixed ++ args)
        else
          match fuel with
          | 0 => .error .fuelExhausted
          | fuel' + 1 =>
            let needed := arity - k
            let firstArgs := args.take needed
            let restArgs := args.drop needed
            match sfns funId with
            | none => .error (.unsupportedCall (closureBoxedSym funId))
            | some sf =>
              if sf.arity != arity then
                .error (.typeError "applySrcPap: function table arity mismatch")
              else
                match sf.sem (fixed ++ firstArgs) with
                | .error err => .error err
                | .ok resVal => applySrcPap fuel' sfns resVal restArgs
    | _ => .error (.typeError "applySrcPap: expected pap value")

/-! ## Pure ANF closure source IR (`ClosureExpr`, `ClosureCode`) -/

/-- Right-hand side expressions in the H3.3 closure/PAP ANF fragment. -/
inductive ClosureExpr where
  | u64Lit     (w : UInt64)
  | boolLit    (b : Bool)
  | var        (x : VarId)
  | pap        (funId arity : Nat) (fixedVars : List VarId)
  | app        (fnVar : VarId) (argVars : List VarId)
  | directCall (funId : Nat) (argVars : List VarId)
  deriving Repr, DecidableEq, Inhabited

/-- Structured ANF code in the H3.3 closure/PAP fragment. -/
inductive ClosureCode where
  | letBind (dst : VarId) (rhs : ClosureExpr) (k : ClosureCode)
  | ite     (cond : VarId) (thenBranch elseBranch : ClosureCode)
  | ret     (x : VarId)
  deriving Repr, DecidableEq, Inhabited

/-- Pure evaluator for `ClosureExpr`. -/
def evalClosureExpr (fuel : Nat) (sfns : ClosureSrcFnTable) (env : ClosureSrcEnv) :
    ClosureExpr → Except UBError ClosureSrcVal
  | .u64Lit w => .ok (.u64 w)
  | .boolLit b => .ok (.bool b)
  | .var x =>
    match env x with
    | some v => .ok v
    | none => .error (.unboundVar x)
  | .pap funId arity fixedVars =>
    if arity == 0 || arity > leanClosureMaxArity then
      .error (.typeError "evalClosureExpr: invalid pap arity")
    else if fixedVars.length ≥ arity then
      .error (.typeError "evalClosureExpr: pap num_fixed must be < arity")
    else if funId ≥ 2 ^ 64 then
      .error (.typeError "evalClosureExpr: pap funId must fit in 64 bits")
    else
      (evalClosureSrcVarList env fixedVars).map (.pap funId arity ·)
  | .app fnVar argVars =>
    match env fnVar with
    | none => .error (.unboundVar fnVar)
    | some fnVal =>
      match evalClosureSrcVarList env argVars with
      | .error err => .error err
      | .ok argVals => applySrcPap fuel sfns fnVal argVals
  | .directCall funId argVars =>
    match sfns funId with
    | none => .error (.unsupportedCall (closureBoxedSym funId))
    | some sf =>
      match evalClosureSrcVarList env argVars with
      | .error err => .error err
      | .ok argVals =>
        if argVals.length != sf.arity then
          .error (.typeError "evalClosureExpr: directCall arity mismatch")
        else
          sf.sem argVals

/-- Pure evaluator for `ClosureCode`. -/
def evalClosureCode (fuel : Nat) (sfns : ClosureSrcFnTable) (env : ClosureSrcEnv) :
    ClosureCode → Except UBError ClosureSrcVal
  | .letBind dst rhs k =>
    match evalClosureExpr fuel sfns env rhs with
    | .ok v => evalClosureCode fuel sfns (env.bind dst v) k
    | .error err => .error err
  | .ite cond t e =>
    match env cond with
    | some (.bool true) => evalClosureCode fuel sfns env t
    | some (.bool false) => evalClosureCode fuel sfns env e
    | some _ => .error (.typeError "evalClosureCode: ite expects bool")
    | none => .error (.unboundVar cond)
  | .ret x =>
    match env x with
    | some v => .ok v
    | none => .error (.unboundVar x)

/-- All variable IDs occurring in a list are strictly below `bound`. -/
def varsAllLt (bound : VarId) : List VarId → Prop
  | [] => True
  | x :: xs => x < bound ∧ varsAllLt bound xs

/-- All variable IDs referenced by `ClosureExpr` are strictly below `bound`, so scratch
    temporaries `bound .. bound + 4` emitted by lowering never shadow user variables. -/
def ClosureExpr.varsLt (bound : VarId) : ClosureExpr → Prop
  | .u64Lit _ => True
  | .boolLit _ => True
  | .var x => x < bound
  | .pap _ _ fixedVars => varsAllLt bound fixedVars
  | .app fnVar argVars => fnVar < bound ∧ varsAllLt bound argVars
  | .directCall _ argVars => varsAllLt bound argVars

/-- All variable IDs bound or referenced by `ClosureCode` are strictly below `bound`. -/
def ClosureCode.varsLt (bound : VarId) : ClosureCode → Prop
  | .letBind dst rhs k => dst < bound ∧ rhs.varsLt bound ∧ k.varsLt bound
  | .ite cond t e => cond < bound ∧ t.varsLt bound ∧ e.varsLt bound
  | .ret x => x < bound

/-- Every `.app` in `e` has call-site arity `1 ≤ argVars.length ≤ leanClosureMaxArity`.
    `1..16` lower to `lean_apply_1..16`; `17..leanClosureMaxArity` lower to `lean_apply_m`
    (H3.3-C2). `n = 0` and `n > leanClosureMaxArity` stay `Unsupported`. -/
def ClosureExpr.applyAritiesSupported : ClosureExpr → Prop
  | .app _ argVars => 1 ≤ argVars.length ∧ argVars.length ≤ leanClosureMaxArity
  | _ => True

/-- Every `.app` in `c` has call-site arity `1 ≤ argVars.length ≤ leanClosureMaxArity`. -/
def ClosureCode.applyAritiesSupported : ClosureCode → Prop
  | .letBind _ rhs k => rhs.applyAritiesSupported ∧ k.applyAritiesSupported
  | .ite _ t e => t.applyAritiesSupported ∧ e.applyAritiesSupported
  | .ret _ => True

/-- Every extern call in `code` targets a `ClosureRtSym` entry whose declared C ABI parameter
    count (`r.sig.args.length`) equals the emitted operand list length (`args.length`). -/
def externCallsAbiConformant : LNIRCode → Prop
  | .letBind _ _ (.call fnName args _ true) k =>
    (∃ r : ClosureRtSym, r.sym = fnName ∧ args.length = r.sig.args.length) ∧
    externCallsAbiConformant k
  | .letBind _ _ _ k => externCallsAbiConformant k
  | .rawStore _ _ _ _ k => externCallsAbiConformant k
  | .incRef _ _ k => externCallsAbiConformant k
  | .decRef _ _ k => externCallsAbiConformant k
  | .ite _ t e => externCallsAbiConformant t ∧ externCallsAbiConformant e
  | .seqFor _ _ _ _ _ _ body k => externCallsAbiConformant body ∧ externCallsAbiConformant k
  | .parFor _ _ _ _ _ k => externCallsAbiConformant k
  | .ret _ => True
  | .unreachable => True

/-! ## Deterministic fail-closed lowering to `LNIRCode` over `ClosureRtSym` -/

/-- Select the `lean.h` direct-apply runtime symbol for `n` call-site arguments:
    - `1 ≤ n ≤ 16` → `some (.apply1..apply16)` (`lean.h:984-999`, exact `n + 1`-operand ABI)
    - `n = 0` or `n > 16` → `none`. `n > 16` is lowered separately through `lean_apply_m`. -/
def applySymForArgCount? (n : Nat) : Option ClosureRtSym :=
  ClosureRtSym.applyOfArity? n

/-- Pack owned argument variables into the `lean_object**` array `lean_apply_m` consumes.
    The tuple is a pure aggregate (no RC of its own); each element is incRef'd by the caller. -/
def packApplyArray (dst : VarId) (argVars : List VarId) (k : LNIRCode) : LNIRCode :=
  .letBind dst .objPtr (.mkTuple argVars) k

/-- Emit `.incRef v 1` for each variable in `vars` before `k` (caller-side RC retention
    for owned parameters passed to `lean_closure_set` / `lean_apply_*` / `___boxed` calls). -/
def incRefVars : List VarId → LNIRCode → LNIRCode
  | [], k => k
  | v :: vs, k => .incRef v 1 (incRefVars vs k)

/-- Emit the `lean_closure_set` slot initialization sequence for `fixedVars` starting at `idx`. -/
def lowerClosureSetVars (tmpIdx tmpVoid clVar : VarId) (idx : Nat) :
    List VarId → LNIRCode → LNIRCode
  | [], k => k
  | fv :: rest, k =>
    .letBind tmpIdx .i64 (.scalar (.constU64 idx.toUInt64))
      (.letBind tmpVoid .unit (.call ClosureRtSym.closureSet.sym [clVar, tmpIdx, fv] .unit true)
        (lowerClosureSetVars tmpIdx tmpVoid clVar (idx + 1) rest k))

/-- Lower one `ClosureExpr` binding `dst := rhs; k` to `LNIRCode`, allocating reusable
    scratch temporaries at `bound .. bound + 5`. Notice `pap` allocates into fresh `tClosure`
    before running `lean_closure_set` and copying into `dst`, so even `let x := pap f [x]`
    never aliases `dst` with a captured variable in `fixedVars`. `.app` with
    `16 < n ≤ leanClosureMaxArity` emits `lean_apply_m` (H3.3-C2). `n = 0` and
    `n > leanClosureMaxArity` fail closed with `.unsupportedCall "lean_apply_n"`. -/
def lowerClosureLet (bound dst : VarId) (rhs : ClosureExpr) (k : LNIRCode) :
    Except UBError LNIRCode :=
  match rhs with
  | .u64Lit w => .ok (.letBind dst .i64 (.scalar (.constU64 w)) k)
  | .boolLit b => .ok (.letBind dst .i1 (.scalar (.constBool b)) k)
  | .var x => .ok (.letBind dst .objPtr (.scalar (.var x)) k)
  | .pap funId arity fixedVars =>
    let tFun := bound
    let tArity := bound + 1
    let tNumFixed := bound + 2
    let tIdx := bound + 3
    let tVoid := bound + 4
    let tClosure := bound + 5
    .ok (incRefVars fixedVars
      (.letBind tFun .i64 (.scalar (.constU64 funId.toUInt64))
        (.letBind tArity .i64 (.scalar (.constU64 arity.toUInt64))
          (.letBind tNumFixed .i64 (.scalar (.constU64 fixedVars.length.toUInt64))
            (.letBind tClosure .objPtr
              (.call ClosureRtSym.allocClosure.sym [tFun, tArity, tNumFixed] .objPtr true)
              (lowerClosureSetVars tIdx tVoid tClosure 0 fixedVars
                (.letBind dst .objPtr (.scalar (.var tClosure)) k)))))))
  | .app fnVar argVars =>
    match applySymForArgCount? argVars.length with
    | some r =>
      .ok (incRefVars (fnVar :: argVars)
        (.letBind dst .objPtr
          (.call r.sym (fnVar :: argVars) .objPtr true) k))
    | none =>
      if _h : argVars.length = 0 ∨ argVars.length > leanClosureMaxArity then
        .error (.unsupportedCall ClosureRtSym.applyN.sym)
      else
        .ok (incRefVars (fnVar :: argVars)
          (.letBind bound .i64 (.scalar (.constU64 argVars.length.toUInt64))
            (packApplyArray (bound + 1) argVars
              (.letBind dst .objPtr
                (.call ClosureRtSym.applyM.sym [fnVar, bound, bound + 1] .objPtr true) k))))
  | .directCall funId argVars =>
    .ok (incRefVars argVars
      (.letBind dst .objPtr
        (.call (closureBoxedSym funId) argVars .objPtr false) k))

/-- Lower a `ClosureCode` program to `LNIRCode` with scratch temporaries starting at `bound`.
    Fails closed when any `.app` has call-site arity `0` or `> leanClosureMaxArity`. -/
def lowerClosureCode (bound : VarId) : ClosureCode → Except UBError LNIRCode
  | .letBind dst rhs k =>
    match lowerClosureCode bound k with
    | .ok k' => lowerClosureLet bound dst rhs k'
    | .error err => .error err
  | .ite cond t e =>
    match lowerClosureCode bound t, lowerClosureCode bound e with
    | .ok t', .ok e' => .ok (.ite cond t' e')
    | .error err, _ => .error err
    | .ok _, .error err => .error err
  | .ret x => .ok (.ret x)

/-! ## Value, environment, and function-table refinement relations -/

mutual
  /-- Refinement relation between a pure `ClosureSrcVal` and a runtime `Val` in `st`. -/
  def ValRefinesClosureSrc (st : HeapState) : ClosureSrcVal → Val → Prop
    | .u64 w, v => v = .u64 w
    | .bool b, v => v = .bool b
    | .pap funId arity fixed, v =>
      ∃ rfixed,
        ValRepresentsClosure st v funId arity rfixed ∧
        ValListRefinesClosureSrc st fixed rfixed

  /-- Element-wise refinement for closure fixed-argument lists. -/
  def ValListRefinesClosureSrc (st : HeapState) : List ClosureSrcVal → List Val → Prop
    | [], [] => True
    | sv :: svs, v :: vs =>
      ValRefinesClosureSrc st sv v ∧ ValListRefinesClosureSrc st svs vs
    | _, _ => False
end

/-- Environment refinement on all user variables `< bound`. -/
def EnvRefinesClosureSrc (bound : VarId) (st : HeapState)
    (senv : ClosureSrcEnv) (env : VarEnv) : Prop :=
  ∀ x sv, x < bound → senv x = some sv → ∃ v, env x = some v ∧ ValRefinesClosureSrc st sv v

/-- Frame-polymorphic refinement between a source function table `sfns` and runtime boxed
    function table `rfns`. Every entry `sf` in `sfns` has a matching runtime entry `rf` in
    `rfns` with the same `arity` whose semantics refines `sf.sem` on owned refining arguments
    (`OwnedWithFrame st0 st frame rargs`), allowing `rf` to consume the ownership credits of
    `rargs` (e.g. via `decRef` or `applyClosure`) while returning an owned result
    (`OwnedWithFrame st0 st' frame [vres]`) and preserving the caller baseline (`HeapLiveExtends st0 st'`),
    all surviving cells (`HeapPreservesSurviving st st'`), `HeapIdsBounded`, `HeapAcyclic`, and
    `HeapClosed`. -/
def FnTableRefines (sfns : ClosureSrcFnTable) (rfns : ClosureFnTable) : Prop :=
  ∀ funId sf, sfns funId = some sf →
    ∃ rf, rfns funId = some rf ∧
      rf.funId = sf.funId ∧
      rf.arity = sf.arity ∧
      ∀ st0 st sargs rargs sres (frame : Nat → Nat),
        HeapIdsBounded st0 →
        HeapClosed st0 →
        HeapIdsBounded st →
        HeapAcyclic st →
        HeapClosed st →
        HeapLiveExtends st0 st →
        OwnedWithFrame st0 st frame rargs →
        ValListRefinesClosureSrc st sargs rargs →
        sf.sem sargs = .ok sres →
        ∃ vres st',
          rf.sem rargs st = .ok (vres, st') ∧
          ValRefinesClosureSrc st' sres vres ∧
          OwnedWithFrame st0 st' frame [vres] ∧
          HeapLiveExtends st0 st' ∧
          HeapPreservesSurviving st st' ∧
          HeapIdsBounded st' ∧
          HeapAcyclic st' ∧
          HeapClosed st'

/-- Forward-simulation contract for H3.3 closure/PAP lowering. -/
def ClosureLoweringSoundSpec (fuel : Nat) (bound : VarId)
    (sfns : ClosureSrcFnTable) (rfns : ClosureFnTable)
    (rt : RuntimeTable) (lower : VarId → ClosureCode → Except UBError LNIRCode) : Prop :=
  ∀ (senv : ClosureSrcEnv) (env : VarEnv) (st : HeapState)
    (c : ClosureCode) (lc : LNIRCode) (sv : ClosureSrcVal),
    c.varsLt bound →
    lower bound c = .ok lc →
    HeapIdsBounded st →
    HeapAcyclic st →
    HeapClosed st →
    EnvRefinesClosureSrc bound st senv env →
    evalClosureCode fuel sfns senv c = .ok sv →
    ∃ v st',
      evalCodeRt rt fuel env st lc (closureDirectFuncs rfns) = .ok (v, st') ∧
      ValRefinesClosureSrc st' sv v ∧
      HeapLiveExtends st st' ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      HeapClosed st'

/-! ## Concrete demo/witness function tables & programs (for soundness witnesses & tests) -/

/-- Helper to sum a list of `UInt64` source values. -/
def sumSrcU64 : List ClosureSrcVal → Except UBError UInt64
  | [] => .ok 0
  | .u64 w :: rest => (sumSrcU64 rest).map (w + ·)
  | _ :: _ => .error (.typeError "sumSrcU64: expected u64")

/-- Helper to sum a list of runtime `Val.u64` values. -/
def sumRtU64 : List Val → Except UBError UInt64
  | [] => .ok 0
  | .u64 w :: rest => (sumRtU64 rest).map (w + ·)
  | _ :: _ => .error (.typeError "sumRtU64: expected u64")

/-- Core non-recursive source function table (IDs 0..5, 8, 9) for H3.3 witnesses & tests:
    - `0`: `sub(a, b) = a - b` (arity 2, non-commutative)
    - `1`: `poly3(a, b, c) = a * 100 + b * 10 + c` (arity 3)
    - `2`: `mkAdder(x) = PAP(3, arity 2, [x])` (arity 1, returns closure for over-application)
    - `3`: `add(x, y) = x + y` (arity 2)
    - `4`: `mkCurried3(x) = PAP(5, arity 2, [x])` (arity 1, returns 2-stage curried closure)
    - `5`: `mkCurried3Step(x, y) = PAP(1, arity 3, [x, y])` (arity 2, returns 1-arg closure)
    - `8`: `sum16(a0..a15)` (arity 16, exercises `lean_apply_16`)
    - `9`: `sum18(a0..a17)` (arity 18, exercises `directCall`, staged `16+2` PAP application,
      and, since H3.3-C2, a single `lean_apply_m` of 18 arguments) -/
def coreSrcFnTable : ClosureSrcFnTable
  | 0 => some ⟨0, 2, fun args =>
      match args with
      | [.u64 a, .u64 b] => .ok (.u64 (a - b))
      | _ => .error (.typeError "sub expects 2 u64s")⟩
  | 1 => some ⟨1, 3, fun args =>
      match args with
      | [.u64 a, .u64 b, .u64 c] => .ok (.u64 (a * 100 + b * 10 + c))
      | _ => .error (.typeError "poly3 expects 3 u64s")⟩
  | 2 => some ⟨2, 1, fun args =>
      match args with
      | [.u64 x] => .ok (.pap 3 2 [.u64 x])
      | _ => .error (.typeError "mkAdder expects 1 u64")⟩
  | 3 => some ⟨3, 2, fun args =>
      match args with
      | [.u64 x, .u64 y] => .ok (.u64 (x + y))
      | _ => .error (.typeError "add expects 2 u64s")⟩
  | 4 => some ⟨4, 1, fun args =>
      match args with
      | [.u64 x] => .ok (.pap 5 2 [.u64 x])
      | _ => .error (.typeError "mkCurried3 expects 1 u64")⟩
  | 5 => some ⟨5, 2, fun args =>
      match args with
      | [.u64 x, .u64 y] => .ok (.pap 1 3 [.u64 x, .u64 y])
      | _ => .error (.typeError "mkCurried3Step expects 2 u64s")⟩
  | 8 => some ⟨8, 16, fun args =>
      if args.length == 16 then (sumSrcU64 args).map .u64
      else .error (.typeError "sum16 expects 16 u64s")⟩
  | 9 => some ⟨9, 18, fun args =>
      if args.length == 18 then (sumSrcU64 args).map .u64
      else .error (.typeError "sum18 expects 18 u64s")⟩
  | _ => none

/-- Matching runtime boxed function table for `coreSrcFnTable`, using `mkBoxedWrapper` (CC1)
    on scalar entries and `allocClosureWithFixed` on closure-returning entries. -/
def coreRtFnTable : ClosureFnTable
  | 0 => some ⟨0, closureBoxedSym 0, 2, mkBoxedWrapper fun args st =>
      match args with
      | [.u64 a, .u64 b] => .ok (.u64 (a - b), st)
      | _ => .error (.typeError "sub expects 2 u64s")⟩
  | 1 => some ⟨1, closureBoxedSym 1, 3, mkBoxedWrapper fun args st =>
      match args with
      | [.u64 a, .u64 b, .u64 c] => .ok (.u64 (a * 100 + b * 10 + c), st)
      | _ => .error (.typeError "poly3 expects 3 u64s")⟩
  | 2 => some ⟨2, closureBoxedSym 2, 1, fun args st =>
      match args with
      | [.u64 x] =>
        match allocClosureWithFixed st 3 2 [.u64 x] with
        | .ok (id, st') => .ok (.objPtr id, st')
        | .error err => .error err
      | _ => .error (.typeError "mkAdder expects 1 u64")⟩
  | 3 => some ⟨3, closureBoxedSym 3, 2, mkBoxedWrapper fun args st =>
      match args with
      | [.u64 x, .u64 y] => .ok (.u64 (x + y), st)
      | _ => .error (.typeError "add expects 2 u64s")⟩
  | 4 => some ⟨4, closureBoxedSym 4, 1, fun args st =>
      match args with
      | [.u64 x] =>
        match allocClosureWithFixed st 5 2 [.u64 x] with
        | .ok (id, st') => .ok (.objPtr id, st')
        | .error err => .error err
      | _ => .error (.typeError "mkCurried3 expects 1 u64")⟩
  | 5 => some ⟨5, closureBoxedSym 5, 2, fun args st =>
      match args with
      | [.u64 x, .u64 y] =>
        match allocClosureWithFixed st 1 3 [.u64 x, .u64 y] with
        | .ok (id, st') => .ok (.objPtr id, st')
        | .error err => .error err
      | _ => .error (.typeError "mkCurried3Step expects 2 u64s")⟩
  | 8 => some ⟨8, closureBoxedSym 8, 16, mkBoxedWrapper fun args st =>
      if args.length == 16 then (sumRtU64 args).map fun s => (.u64 s, st)
      else .error (.typeError "sum16 expects 16 u64s")⟩
  | 9 => some ⟨9, closureBoxedSym 9, 18, mkBoxedWrapper fun args st =>
      if args.length == 18 then (sumRtU64 args).map fun s => (.u64 s, st)
      else .error (.typeError "sum18 expects 18 u64s")⟩
  | _ => none

/-- Extended source table adding higher-order closure-capturing entries on top of `coreSrcFnTable`:
    - `6`: `mkCaptureApp(f, tag) = PAP(7, arity 2, [f])` (arity 2, captures heap closure `f`)
    - `7`: `applyCaptured(f, x) = applySrcPap(f, [x])` (arity 2, applies captured `core` closure `f`) -/
def demoSrcFnTable (fuel : Nat := 16) : ClosureSrcFnTable
  | 6 => some ⟨6, 2, fun args =>
      match args with
      | [f, .u64 _] => .ok (.pap 7 2 [f])
      | _ => .error (.typeError "mkCaptureApp expects (closure, u64)")⟩
  | 7 => some ⟨7, 2, fun args =>
      match args with
      | [f, x] => applySrcPap fuel coreSrcFnTable f [x]
      | _ => .error (.typeError "applyCaptured expects (closure, arg)")⟩
  | n => coreSrcFnTable n

/-- Matching extended runtime table adding higher-order closure-capturing entries `6` and `7`. -/
def demoRtFnTable (fuel : Nat := 16) : ClosureFnTable
  | 6 => some ⟨6, closureBoxedSym 6, 2, fun args st =>
      match args with
      | [f, .u64 _] =>
        match allocClosureWithFixed st 7 2 [f] with
        | .ok (id, st') => .ok (.objPtr id, st')
        | .error err => .error err
      | _ => .error (.typeError "mkCaptureApp expects (closure, u64)")⟩
  | 7 => some ⟨7, closureBoxedSym 7, 2, fun args st =>
      match args with
      | [f, x] => applyClosure fuel coreRtFnTable st f [x]
      | _ => .error (.typeError "applyCaptured expects (closure, arg)")⟩
  | n => coreRtFnTable n

/-! ## Witness programs for positive non-vacuity & mutant refutation -/

/-- Positive witness program exercising:
    1. `pap` allocation (`poly3` with 1 fixed arg `a = 3`),
    2. under-application extending PAP (`b = 4` → `m_num_fixed = 2`),
    3. exact-application saturating PAP (`c = 5` → `345`),
    4. over-application of `mkAdder` (`x = 345`, `y = 55` → `400`),
    5. shared closure reuse (applying `mkAdder` PAP twice). -/
def witnessClosureFullCode : ClosureCode :=
  .letBind 0 (.u64Lit 3)
    (.letBind 1 (.u64Lit 4)
      (.letBind 2 (.u64Lit 5)
        (.letBind 3 (.pap 1 3 [0])             -- poly3(3, _, _)
          (.letBind 4 (.app 3 [1])             -- under-app: poly3(3, 4, _)
            (.letBind 5 (.app 4 [2])           -- exact-app: 345
              (.letBind 6 (.u64Lit 55)
                (.letBind 7 (.pap 2 1 [])      -- mkAdder(_)
                  (.letBind 8 (.app 7 [5, 6])  -- over-app: mkAdder(345)(55) = 400
                    (.letBind 9 (.app 7 [8, 2]) -- shared reuse of 7: mkAdder(400)(5) = 405
                      (.ret 9))))))))))

/-- Witness program for the under-application order mutant: builds `poly3` PAP with fixed
    `[1]`, under-applies `2` (`k + n = 2 < 3`, a PAP of a PAP), then applies `3` exactly.
    Source returns `poly3 1 2 3 = 123`; appending args before `fixed` yields `[2, 1]`, so the
    mutant returns `poly3 2 1 3 = 213`. A non-empty `fixed` is required: with `fixed = []`
    the two orders coincide. -/
def witnessUnderOrderCode : ClosureCode :=
  .letBind 0 (.u64Lit 1)
    (.letBind 1 (.u64Lit 2)
      (.letBind 2 (.u64Lit 3)
        (.letBind 3 (.pap 1 3 [0])
          (.letBind 4 (.app 3 [1])
            (.letBind 5 (.app 4 [2])
              (.ret 5))))))

/-- Witness program for Mutant 1 (arity off-by-one) & Mutant 2 (wrong arg order on PAP):
    creates `sub` with 0 fixed args, under-applies `10`, then applies `3` → `10 - 3 = 7`. -/
def witnessSubPapCode : ClosureCode :=
  .letBind 0 (.u64Lit 10)
    (.letBind 1 (.u64Lit 3)
      (.letBind 2 (.pap 0 2 [])
        (.letBind 3 (.app 2 [0])
          (.letBind 4 (.app 3 [1])
            (.ret 4)))))

/-- Witness program for Mutant 3 (dropped over-application args):
    over-applies `mkAdder` (arity 1) with `[10, 5]` → `15`. -/
def witnessOverAppCode : ClosureCode :=
  .letBind 0 (.u64Lit 10)
    (.letBind 1 (.u64Lit 5)
      (.letBind 2 (.pap 2 1 [])
        (.letBind 3 (.app 2 [0, 1])
          (.ret 3))))

/-- Witness program for Mutant 5 (missing caller `incRef` on `.app`):
    applies the same closure `add10 = add(10, _)` twice (`add10 5 = 15`, `add10 20 = 30`). -/
def witnessSharedReuseCode : ClosureCode :=
  .letBind 0 (.u64Lit 10)
    (.letBind 1 (.u64Lit 5)
      (.letBind 2 (.u64Lit 20)
        (.letBind 3 (.pap 3 2 [0])
          (.letBind 4 (.app 3 [1])
            (.letBind 5 (.app 3 [2])
              (.ret 5))))))

/-- Initial well-formed 2-object heap for Mutant 4:
    - `id = 1`: `add10 = LeanClosure(funId = 3, arity = 2, fixed = [.u64 10])` with `rc = 1`
      (solely owned by `outer`);
    - `id = 2`: `outer = LeanClosure(funId = 7, arity = 2, fixed = [.objPtr 1])` with `rc = 1`
      (owned by variable `0` in `env`). -/
def witnessNestedInitHeap : HeapState :=
  { buffers := []
    nextId := 2
    storageMaps := []
    refCounts := [(true, 2, 1), (true, 1, 1)]
    heapObjs :=
      [ { id := 2, tag := leanClosureTag, objFields := [.objPtr 1],
          scalarFields := encodeClosureScalars 7 2 1 }
      , { id := 1, tag := leanClosureTag, objFields := [.u64 10],
          scalarFields := encodeClosureScalars 3 2 1 } ] }

/-- Source environment matching `witnessNestedInitHeap`: var `0` = `outer`, var `1` = `5`. -/
def witnessNestedSrcEnv : ClosureSrcEnv :=
  (ClosureSrcEnv.empty.bind 0 (.pap 7 2 [.pap 3 2 [.u64 10]])).bind 1 (.u64 5)

/-- Target environment matching `witnessNestedInitHeap`: var `0` = `.objPtr 2`, var `1` = `.u64 5`. -/
def witnessNestedVarEnv : VarEnv :=
  (VarEnv.empty.bind 0 (.objPtr 2)).bind 1 (.u64 5)

/-- Witness program for Mutant 4 (missing `incRefVals` of `fixed` on shared closure release):
    applies shared closure `outer` (var `0`) twice to `5` (var `1`). Without `incRef` of `fixed`
    on shared release, the first call steals `add10`'s only credit (`rc: 1 → 0`, freeing `id = 1`),
    so the second call crashes with `.useAfterFree 1`. -/
def witnessNestedSharedCode : ClosureCode :=
  .letBind 2 (.app 0 [1])
    (.letBind 3 (.app 0 [1])
      (.ret 3))

/-- Witness program over `demoSrcFnTable`/`demoRtFnTable` starting from `HeapState.empty`:
    allocates `add10 = pap 3 2 [10]`, builds a heap-capturing closure via `mkCaptureApp` (entry 6)
    capturing `add10`, and applies it twice via `applyCaptured` (entry 7), returning `10 + 15 = 25`. -/
def witnessCaptureAndApplyCode : ClosureCode :=
  .letBind 0 (.u64Lit 10)
    (.letBind 1 (.u64Lit 5)
      (.letBind 2 (.u64Lit 0)
        (.letBind 3 (.pap 3 2 [0])              -- add10
          (.letBind 4 (.pap 6 2 [])             -- mkCaptureApp
            (.letBind 5 (.app 4 [3, 2])         -- outer = PAP(7, 2, [add10])
              (.letBind 6 (.app 5 [1])          -- applyCaptured(add10, 5) = 15
                (.letBind 7 (.app 5 [6])        -- shared reuse: applyCaptured(add10, 15) = 25
                  (.ret 7))))))))

/-! ## 5 H3.3 Mutants for two-sided kernel refutations (`docs/H3_RUNTIME_OBJECTS.md` §3.5, G5) -/

/-- Helper to build a mutated `RuntimeTable` replacing all `lean_apply_*` semantics with `mutApply`. -/
def mkMutantApplyTable (fuel : Nat) (fns : ClosureFnTable)
    (mutApply : Nat → ClosureFnTable → HeapState → Val → List Val → Except UBError (Val × HeapState)) :
    RuntimeTable := fun s =>
  match ClosureRtSym.ofSym? s with
  | some r =>
    match r.fixedApplyArity? with
    | some k =>
      some ⟨r.sym, r.shim, r.sig, fun args st =>
        match args with
        | clVal :: callArgs =>
          if callArgs.length == k then mutApply fuel fns st clVal callArgs
          else .error (.typeError s!"mutant lean_apply_{k} expects {k} args")
        | [] => .error (.typeError "mutant apply expects closure")⟩
    | none => closureRuntimeTableFull fuel fns s
  | none => closureRuntimeTableFull fuel fns s

/-- Mutant 1 (arity off-by-one): tests `k + n ≤ a` instead of `k + n < a`, misclassifying
    exact-application as under-application (allocating a saturated PAP that fails `num_fixed < arity`). -/
def mutantApplyArityOffByOne (fuel : Nat) (fns : ClosureFnTable) (st : HeapState)
    (clVal : Val) (args : List Val) : Except UBError (Val × HeapState) :=
  if args.isEmpty then .error (.typeError "mutant: empty args")
  else if !args.all Val.wfField then .error (.typeError "mutant: bad wfField")
  else
    match decodeClosure st clVal with
    | .error err => .error err
    | .ok cv =>
      match releaseClosureForApply st cv.objId cv.fixed with
      | .error err => .error err
      | .ok st1 =>
        if cv.numFixed + args.length ≤ cv.arity then
          match allocClosureWithFixed st1 cv.funId cv.arity (cv.fixed ++ args) with
          | .ok (newId, st2) => .ok (.objPtr newId, st2)
          | .error err => .error err
        else
          applyClosure fuel fns st clVal args

def mutantTableArityOffByOne (fuel : Nat) (fns : ClosureFnTable) : RuntimeTable :=
  mkMutantApplyTable fuel fns mutantApplyArityOffByOne

/-- Mutant 2 (wrong arg order on PAP extension): prepends `args ++ cv.fixed` instead of
    `cv.fixed ++ args` when extending a partial application or invoking `m_fun`. -/
def mutantApplyWrongArgOrder (fuel : Nat) (fns : ClosureFnTable) (st : HeapState)
    (clVal : Val) (args : List Val) : Except UBError (Val × HeapState) :=
  if args.isEmpty then .error (.typeError "mutant: empty args")
  else if !args.all Val.wfField then .error (.typeError "mutant: bad wfField")
  else
    match decodeClosure st clVal with
    | .error err => .error err
    | .ok cv =>
      let k := cv.numFixed
      let a := cv.arity
      let n := args.length
      match releaseClosureForApply st cv.objId cv.fixed with
      | .error err => .error err
      | .ok st1 =>
        if k + n < a then
          match allocClosureWithFixed st1 cv.funId a (args ++ cv.fixed) with
          | .ok (newId, st2) => .ok (.objPtr newId, st2)
          | .error err => .error err
        else if k + n == a then
          match fns cv.funId with
          | none => .error (.unsupportedCall (closureBoxedSym cv.funId))
          | some fnEntry => fnEntry.sem (args ++ cv.fixed) st1
        else
          applyClosure fuel fns st clVal args

def mutantTableWrongArgOrder (fuel : Nat) (fns : ClosureFnTable) : RuntimeTable :=
  mkMutantApplyTable fuel fns mutantApplyWrongArgOrder

/-- H3.3-C2 mutant (under-application appends args before `fixed`): on `k + n < a` only,
    allocates the extended PAP with `args ++ cv.fixed` instead of `cv.fixed ++ args`.
    Exact and over application are left intact, so a saturated call does not kill it. -/
def mutantApplyUnderArgsBeforeFixed (fuel : Nat) (fns : ClosureFnTable) (st : HeapState)
    (clVal : Val) (args : List Val) : Except UBError (Val × HeapState) :=
  if args.isEmpty then .error (.typeError "mutant: empty args")
  else if !args.all Val.wfField then .error (.typeError "mutant: bad wfField")
  else
    match decodeClosure st clVal with
    | .error err => .error err
    | .ok cv =>
      let k := cv.numFixed
      let a := cv.arity
      let n := args.length
      if k + n < a then
        match releaseClosureForApply st cv.objId cv.fixed with
        | .error err => .error err
        | .ok st1 =>
          match allocClosureWithFixed st1 cv.funId a (args ++ cv.fixed) with
          | .ok (newId, st2) => .ok (.objPtr newId, st2)
          | .error err => .error err
      else
        applyClosure fuel fns st clVal args

def mutantTableUnderArgsBeforeFixed (fuel : Nat) (fns : ClosureFnTable) : RuntimeTable :=
  mkMutantApplyTable fuel fns mutantApplyUnderArgsBeforeFixed

/-- Mutant 3 (dropped over-application args): on `k + n > a`, saturates `m_fun` with `firstArgs`
    and returns `resVal` directly, silently dropping `restArgs`. -/
def mutantApplyDropOverAppArgs (fuel : Nat) (fns : ClosureFnTable) (st : HeapState)
    (clVal : Val) (args : List Val) : Except UBError (Val × HeapState) :=
  if args.isEmpty then .error (.typeError "mutant: empty args")
  else if !args.all Val.wfField then .error (.typeError "mutant: bad wfField")
  else
    match decodeClosure st clVal with
    | .error err => .error err
    | .ok cv =>
      let k := cv.numFixed
      let a := cv.arity
      let n := args.length
      if k + n > a then
        match releaseClosureForApply st cv.objId cv.fixed with
        | .error err => .error err
        | .ok st1 =>
          match fns cv.funId with
          | none => .error (.unsupportedCall (closureBoxedSym cv.funId))
          | some fnEntry =>
            fnEntry.sem (cv.fixed ++ args.take (a - k)) st1
      else
        applyClosure fuel fns st clVal args

def mutantTableDropOverAppArgs (fuel : Nat) (fns : ClosureFnTable) : RuntimeTable :=
  mkMutantApplyTable fuel fns mutantApplyDropOverAppArgs

/-- Mutant 4 (missing `incRef` of `fixed` on shared closure release): decrements `objId`
    without incrementing its `fixed` owning edges, causing heap UAF on nested closure reuse. -/
def mutantReleaseNoIncFixed (st : HeapState) (objId : Nat) : Except UBError HeapState :=
  let rc := st.getObjRefCount objId
  if rc == 0 then .error (.useAfterFree objId)
  else if rc == 1 then st.delObjShell objId
  else st.decRefObj objId 1

def mutantApplyNoIncFixedOnShared (fuel : Nat) (fns : ClosureFnTable) (st : HeapState)
    (clVal : Val) (args : List Val) : Except UBError (Val × HeapState) :=
  if args.isEmpty then .error (.typeError "mutant: empty args")
  else if !args.all Val.wfField then .error (.typeError "mutant: bad wfField")
  else
    match decodeClosure st clVal with
    | .error err => .error err
    | .ok cv =>
      let k := cv.numFixed
      let a := cv.arity
      let n := args.length
      match mutantReleaseNoIncFixed st cv.objId with
      | .error err => .error err
      | .ok st1 =>
        if k + n < a then
          match allocClosureWithFixed st1 cv.funId a (cv.fixed ++ args) with
          | .ok (newId, st2) => .ok (.objPtr newId, st2)
          | .error err => .error err
        else if k + n == a then
          match fns cv.funId with
          | none => .error (.unsupportedCall (closureBoxedSym cv.funId))
          | some fnEntry => fnEntry.sem (cv.fixed ++ args) st1
        else
          applyClosure fuel fns st clVal args

def mutantTableNoIncFixedOnShared (fuel : Nat) (fns : ClosureFnTable) : RuntimeTable :=
  mkMutantApplyTable fuel fns mutantApplyNoIncFixedOnShared

/-- Mutant 5 (lowerer omits caller `incRef` on `.app`): fails with `.useAfterFree` when a
    closure bound in the environment is applied more than once. -/
def mutantLowerClosureLetSkipIncRef (bound dst : VarId) (rhs : ClosureExpr)
    (k : LNIRCode) : Except UBError LNIRCode :=
  match rhs with
  | .app fnVar argVars =>
    match applySymForArgCount? argVars.length with
    | some r =>
      .ok (.letBind dst .objPtr (.call r.sym (fnVar :: argVars) .objPtr true) k)
    | none =>
      if _h : argVars.length = 0 ∨ argVars.length > leanClosureMaxArity then
        .error (.unsupportedCall ClosureRtSym.applyN.sym)
      else
        .ok (.letBind bound .i64 (.scalar (.constU64 argVars.length.toUInt64))
          (packApplyArray (bound + 1) argVars
            (.letBind dst .objPtr
              (.call ClosureRtSym.applyM.sym [fnVar, bound, bound + 1] .objPtr true) k)))
  | other => lowerClosureLet bound dst other k

def mutantLowerClosureCodeSkipIncRef (bound : VarId) : ClosureCode → Except UBError LNIRCode
  | .letBind dst rhs k =>
    match mutantLowerClosureCodeSkipIncRef bound k with
    | .ok k' => mutantLowerClosureLetSkipIncRef bound dst rhs k'
    | .error err => .error err
  | .ite cond t e =>
    match mutantLowerClosureCodeSkipIncRef bound t, mutantLowerClosureCodeSkipIncRef bound e with
    | .ok t', .ok e' => .ok (.ite cond t' e')
    | .error err, _ => .error err
    | .ok _, .error err => .error err
  | .ret x => .ok (.ret x)

end LeanNative.Runtime
