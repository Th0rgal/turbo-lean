import Lean.Data.Name
import LeanNative.Runtime.NatRuntime
import LeanNative.Semantics.Eval

/-!
# H3.2-N1 `Nat` lowering over `RuntimeTable` and `RuntimeTable`-aware LNIR evaluation

Defines:
1. The pure mathematical `Nat` source fragment (`NatExpr`, `NatCode`, `NatSrcVal`, `evalNatCode`),
   covering arbitrary-precision literals, `succ`/`add`/`sub`/`mul`/`div`/`mod`, comparisons
   `dec_eq`/`dec_lt`/`dec_le`, `ite` branching, and constructor allocation/projection carrying
   `Nat` fields (`docs/H3_RUNTIME_OBJECTS.md` §3.1).
2. Closed LCNF constant classification (`natLCNFTable`, `natRtSymOfLCNFName?`): admits the 9
   H3.2-N1 `Nat.*` entries and rejects out-of-scope operations (`Nat.pow`, `Nat.gcd`, etc.).
3. Deterministic lowering (`lowerNatExpr`, `lowerNatCode`) to `LeanNative.IR.LNIRCode`:
   - small literals (`n ≤ maxSmallNat arch`) lower to `.scalar (.constU64 (tagSmallWord n))`;
   - big literals (`n > maxSmallNat arch`) lower to `.call (bigNatLitSym n) [] .taggedPtr true`;
   - `Nat` operations lower to extern `.call` over `natRuntimeTableFull arch`;
   - `Nat`-bearing constructors lower to `.allocCtor` / `.ctorGetObj`.
4. `RuntimeTable`-aware operational semantics (`evalExprRt`, `evalCodeRt`) matching rule R1 of
   `docs/H3_RUNTIME_OBJECTS.md` §2.2, plus refinement relations and H3.2-N1 mutants for
   two-sided regression theorems in `LeanNative.Proofs.H3.NatLoweringProofs`.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## `Nat` operations and LCNF constant classification -/

/-- Unary `Nat` operations admitted in H3.2-N1. -/
inductive NatUnary where
  | succ
  deriving Repr, DecidableEq, Inhabited

/-- Binary arithmetic `Nat` operations admitted in H3.2-N1. -/
inductive NatOp where
  | add | sub | mul | div | mod
  deriving Repr, DecidableEq, Inhabited

/-- Binary comparison `Nat` operations admitted in H3.2-N1. -/
inductive NatCmp where
  | eq | lt | le
  deriving Repr, DecidableEq, Inhabited

def NatUnary.toRtSym : NatUnary → NatRtSym
  | .succ => .succ

def NatOp.toRtSym : NatOp → NatRtSym
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod

def NatCmp.toRtSym : NatCmp → NatRtSym
  | .eq => .decEq
  | .lt => .decLt
  | .le => .decLe

/-- Closed classification table from `Init` LCNF constant names to H3.2-N1 `NatRtSym`. -/
def natLCNFTable : List (Lean.Name × NatRtSym) :=
  [ (``Nat.succ,  .succ)
  , (``Nat.add,   .add)
  , (``Nat.sub,   .sub)
  , (``Nat.mul,   .mul)
  , (``Nat.div,   .div)
  , (``Nat.mod,   .mod)
  , (``Nat.decEq, .decEq)
  , (``Nat.beq,   .decEq)
  , (``Nat.decLt, .decLt)
  , (``Nat.blt,   .decLt)
  , (``Nat.decLe, .decLe)
  , (``Nat.ble,   .decLe)
  , (``Nat.shiftRight, .shiftr)
  , (``Nat.shiftLeft,  .shiftl)
  , (``Nat.land,       .land)
  , (``Nat.lor,        .lor)
  , (``Nat.xor,        .lxor)
  ]

/-- Look up the H3.2-N1 `NatRtSym` for an `Init` LCNF constant (`none` = fail-closed `Unsupported`). -/
def natRtSymOfLCNFName? (n : Lean.Name) : Option NatRtSym :=
  (natLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Decidable check that an LCNF `Nat.*` constant is admitted by H3.2-N1. -/
def isSupportedNatLCNFName (n : Lean.Name) : Bool :=
  (natRtSymOfLCNFName? n).isSome

/-! ## Pure mathematical source IR (`NatExpr`, `NatCode`) -/

/-- Source right-hand side expressions in the H3.2-N1 `Nat` ANF fragment. -/
inductive NatExpr where
  | lit (n : Nat)
  | boolLit (b : Bool)
  | var (x : VarId)
  | unary (op : NatUnary) (x : VarId)
  | binOp (op : NatOp) (x y : VarId)
  | cmp (op : NatCmp) (x y : VarId)
  | mkCtor (tag : Nat) (fields : List VarId)
  | projCtor (c : VarId) (idx : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Structured ANF code in the H3.2-N1 `Nat` fragment. -/
inductive NatCode where
  | letBind (dst : VarId) (rhs : NatExpr) (k : NatCode)
  | ite (cond : VarId) (thenBranch elseBranch : NatCode)
  | ret (x : VarId)
  deriving Repr, DecidableEq, Inhabited

/-- Pure mathematical values (no small/big split, no heap, no word-size dependence). -/
inductive NatSrcVal where
  | nat (n : Nat)
  | bool (b : Bool)
  | ctor (tag : Nat) (fields : List NatSrcVal)
  deriving Repr, Inhabited

/-- Source variable environment mapping `VarId` to mathematical `NatSrcVal`. -/
abbrev NatSrcEnv := VarId → Option NatSrcVal

namespace NatSrcEnv

def empty : NatSrcEnv := fun _ => none

def bind (env : NatSrcEnv) (x : VarId) (v : NatSrcVal) : NatSrcEnv :=
  fun y => if y == x then some v else env y

end NatSrcEnv

/-- Look up a list of variables in `NatSrcEnv`. -/
def evalNatSrcVarList (env : NatSrcEnv) : List VarId → Except UBError (List NatSrcVal)
  | [] => .ok []
  | x :: xs =>
    match env x, evalNatSrcVarList env xs with
    | some v, .ok vs => .ok (v :: vs)
    | none, _ => .error (.unboundVar x)
    | some _, .error err => .error err

/-- Pure mathematical semantics of `NatUnary`. -/
def evalNatUnary : NatUnary → Nat → Nat
  | .succ, a => a + 1

/-- Pure mathematical semantics of `NatOp` (total Lean `Nat` arithmetic). -/
def evalNatOp : NatOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b

/-- Pure mathematical semantics of `NatCmp`. -/
def evalNatCmp : NatCmp → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)

/-- Pure mathematical evaluator for `NatExpr`. -/
def evalNatExpr (env : NatSrcEnv) : NatExpr → Except UBError NatSrcVal
  | .lit n => .ok (.nat n)
  | .boolLit b => .ok (.bool b)
  | .var x =>
    match env x with
    | some v => .ok v
    | none => .error (.unboundVar x)
  | .unary op x =>
    match env x with
    | some (.nat a) => .ok (.nat (evalNatUnary op a))
    | some _ => .error (.typeError "evalNatExpr: unary expects nat")
    | none => .error (.unboundVar x)
  | .binOp op x y =>
    match env x, env y with
    | some (.nat a), some (.nat b) => .ok (.nat (evalNatOp op a b))
    | none, _ => .error (.unboundVar x)
    | _, none => .error (.unboundVar y)
    | _, _ => .error (.typeError "evalNatExpr: binOp expects nat operands")
  | .cmp op x y =>
    match env x, env y with
    | some (.nat a), some (.nat b) => .ok (.bool (evalNatCmp op a b))
    | none, _ => .error (.unboundVar x)
    | _, none => .error (.unboundVar y)
    | _, _ => .error (.typeError "evalNatExpr: cmp expects nat operands")
  | .mkCtor tag fields =>
    (evalNatSrcVarList env fields).map (.ctor tag ·)
  | .projCtor c idx =>
    match env c with
    | some (.ctor _ fields) =>
      match fields[idx]? with
      | some v => .ok v
      | none => .error (.outOfBounds idx fields.length)
    | some _ => .error (.typeError "evalNatExpr: projCtor expects ctor")
    | none => .error (.unboundVar c)

/-- Pure mathematical evaluator for `NatCode`. -/
def evalNatCode (env : NatSrcEnv) : NatCode → Except UBError NatSrcVal
  | .letBind dst rhs k =>
    match evalNatExpr env rhs with
    | .ok v => evalNatCode (env.bind dst v) k
    | .error err => .error err
  | .ite cond t e =>
    match env cond with
    | some (.bool true) => evalNatCode env t
    | some (.bool false) => evalNatCode env e
    | some _ => .error (.typeError "evalNatCode: ite expects bool")
    | none => .error (.unboundVar cond)
  | .ret x =>
    match env x with
    | some v => .ok v
    | none => .error (.unboundVar x)

/-- Well-formed constructor tag predicate: every `mkCtor` tag fits in `0..LeanMaxCtorTag`
    (`≤ 243 < 250 = LeanMPZ`), so constructors are disjoint from `LeanMPZ` heap objects. -/
def NatExpr.tagsValid : NatExpr → Prop
  | .mkCtor tag _ => tag ≤ leanMaxCtorTag
  | _ => True

def NatCode.tagsValid : NatCode → Prop
  | .letBind _ rhs k => rhs.tagsValid ∧ k.tagsValid
  | .ite _ t e => t.tagsValid ∧ e.tagsValid
  | .ret _ => True

/-! ## Lowering `NatExpr` / `NatCode` to `LNIR` over `RuntimeTable` -/

/-- LNIR type assigned to the result of a `NatExpr`. -/
def NatExpr.lnirType : NatExpr → LNIRType
  | .lit _ | .unary _ _ | .binOp _ _ _ | .var _ | .projCtor _ _ => .taggedPtr
  | .boolLit _ | .cmp _ _ _ => .i1
  | .mkCtor _ _ => .objPtr

/-- Lower one `NatExpr` to an `LNIRExpr` on target `arch`:
    - Small literals (`n ≤ maxSmallNat arch`) become tagged immediates with no call.
    - Big literals (`n > maxSmallNat arch`) call `bigNatLitSym n` in `RuntimeTable`.
    - `Nat` ops call their closed `NatRtSym.sym` entries with `isExtern := true`.
    - Constructors lower directly to `.allocCtor` / `.ctorGetObj`. -/
def lowerNatExpr (arch : TargetArch) : NatExpr → LNIRExpr
  | .lit n =>
    if n ≤ maxSmallNat arch then
      .scalar (.constU64 (tagSmallWord n))
    else
      .call (bigNatLitSym n) [] .taggedPtr true
  | .boolLit b => .scalar (.constBool b)
  | .var x => .scalar (.var x)
  | .unary op x => .call op.toRtSym.sym [x] .taggedPtr true
  | .binOp op x y => .call op.toRtSym.sym [x, y] .taggedPtr true
  | .cmp op x y => .call op.toRtSym.sym [x, y] .i1 true
  | .mkCtor tag fields => .allocCtor tag fields []
  | .projCtor c idx => .ctorGetObj c idx

/-- Lower a `NatCode` program to `LNIRCode` on target `arch`. -/
def lowerNatCode (arch : TargetArch) : NatCode → LNIRCode
  | .letBind dst rhs k =>
    .letBind dst rhs.lnirType (lowerNatExpr arch rhs) (lowerNatCode arch k)
  | .ite cond t e =>
    .ite cond (lowerNatCode arch t) (lowerNatCode arch e)
  | .ret x => .ret x

/-! ## `RuntimeTable`-aware LNIR evaluator (`docs/H3_RUNTIME_OBJECTS.md` R1) -/

/-- Evaluate `LNIRExpr` with an explicit `RuntimeTable` for `isExtern = true` calls (R1).
    At `RuntimeTable.empty`, this is identical to `LeanNative.Semantics.evalExpr`. -/
def evalExprRt (rt : RuntimeTable) (env : VarEnv) (st : HeapState) (e : LNIRExpr)
    (funcs : FuncTable := fun _ => none) : Except UBError (Val × HeapState) :=
  match e with
  | .call fnName args _retTy true =>
    match evalVarList env args with
    | .ok vals =>
      match rt fnName with
      | some entry => entry.sem vals st
      | none => .error (.unsupportedCall fnName)
    | .error err => .error err
  | other => evalExpr env st other funcs

/-- Evaluate `LNIRCode` with an explicit `RuntimeTable` for `isExtern = true` calls (R1). -/
def evalCodeRt (rt : RuntimeTable) (fuel : Nat) :
    VarEnv → HeapState → LNIRCode → optParam FuncTable (fun _ => none) →
      Except UBError (Val × HeapState)
  | env, st, .letBind dst _ty val k, funcs =>
    match evalExprRt rt env st val funcs with
    | .ok (v, st') => evalCodeRt rt fuel (env.bind dst v) st' k funcs
    | .error err => .error err
  | env, st, .rawStore ptrVar idxVar valVar elemTy k, funcs =>
    match env ptrVar, env idxVar, env valVar with
    | some (.rawPtrId bufId), some (.u64 idx), some (.u64 val) =>
      match st.writeElemExclusive bufId idx.toNat (maskElemVal elemTy val) with
      | .ok st' => evalCodeRt rt fuel env st' k funcs
      | .error err => .error err
    | some (.sarrayId bufId), some (.u64 idx), some (.u64 val) =>
      match st.writeElemExclusive bufId idx.toNat (maskElemVal elemTy val) with
      | .ok st' => evalCodeRt rt fuel env st' k funcs
      | .error err => .error err
    | none, _, _ => .error (.unboundVar ptrVar)
    | _, none, _ => .error (.unboundVar idxVar)
    | _, _, none => .error (.unboundVar valVar)
    | _, _, _ => .error (.typeError "rawStore requires rawPtrId/sarrayId and u64 index/value")
  | env, st, .incRef objVar count k, funcs =>
    match st.evalIncRef env objVar count with
    | .ok st' => evalCodeRt rt fuel env st' k funcs
    | .error err => .error err
  | env, st, .decRef objVar count k, funcs =>
    match st.evalDecRef env objVar count with
    | .ok st' => evalCodeRt rt fuel env st' k funcs
    | .error err => .error err
  | env, st, .ite condVar thenBranch elseBranch, funcs =>
    match env condVar with
    | some (.bool true) => evalCodeRt rt fuel env st thenBranch funcs
    | some (.bool false) => evalCodeRt rt fuel env st elseBranch funcs
    | some (.u64 n) =>
      if n != 0 then evalCodeRt rt fuel env st thenBranch funcs
      else evalCodeRt rt fuel env st elseBranch funcs
    | some (.u256 w) =>
      if w != UInt256.zero then evalCodeRt rt fuel env st thenBranch funcs
      else evalCodeRt rt fuel env st elseBranch funcs
    | some _ => .error (.typeError "ite condition must be bool, u64, or u64")
    | none => .error (.unboundVar condVar)
  | env, st, .seqFor idxVar loVar hiVar accVar accInit _accTy stepBody k, funcs =>
    match env loVar, env hiVar, env accInit with
    | some (.u64 lo), some (.u64 hi), some initVal =>
      let count := hi.toNat - lo.toNat
      match evalSeqLoop count lo.toNat idxVar accVar initVal env st
          (fun stepEnv stepSt => evalCodeRt rt fuel stepEnv stepSt stepBody funcs) with
      | .ok (finalAcc, st') => evalCodeRt rt fuel (env.bind accVar finalAcc) st' k funcs
      | .error err => .error err
    | none, _, _ => .error (.unboundVar loVar)
    | _, none, _ => .error (.unboundVar hiVar)
    | _, _, none => .error (.unboundVar accInit)
    | _, _, _ => .error (.typeError "seqFor bounds must be u64")
  | env, st, .parFor outVar lenVar inputs elemTy kernel k, funcs =>
    match evalParFor fuel env st lenVar inputs kernel elemTy with
    | .ok (outVal, st') => evalCodeRt rt fuel (env.bind outVar outVal) st' k funcs
    | .error err => .error err
  | env, st, .ret v, _ =>
    match env v with
    | some val => .ok (val, st)
    | none => .error (.unboundVar v)
  | _, _, .unreachable, _ =>
    .error (.typeError "reached unreachable code")

/-! ## Value and environment refinement relations -/

mutual
  /-- Refinement relation between a pure mathematical `NatSrcVal` and a runtime `Val` in `st`. -/
  def ValRefinesNatSrc (arch : TargetArch) (st : HeapState) : NatSrcVal → Val → Prop
    | .nat n, v => ValRepresentsNat arch st v n
    | .bool b, v => v = .bool b
    | .ctor tag [], v => tag ≤ leanMaxCtorTag ∧ v = .tuple [.u64 tag.toUInt64]
    | .ctor tag (f :: fs), v =>
      tag ≤ leanMaxCtorTag ∧
      ∃ objId o,
        v = .objPtr objId ∧
        st.liveHeapObj objId = .ok o ∧
        o.tag = tag ∧
        o.scalarFields = [] ∧
        ValListRefinesNatSrc arch st (f :: fs) o.objFields

  /-- Element-wise refinement for constructor object fields. -/
  def ValListRefinesNatSrc (arch : TargetArch) (st : HeapState) : List NatSrcVal → List Val → Prop
    | [], [] => True
    | sv :: svs, v :: vs => ValRefinesNatSrc arch st sv v ∧ ValListRefinesNatSrc arch st svs vs
    | _, _ => False
end

/-- Environment refinement: every source binding is present in the target environment with
    a refining runtime value. -/
def EnvRefinesNatSrc (arch : TargetArch) (st : HeapState) (senv : NatSrcEnv) (env : VarEnv) : Prop :=
  ∀ x sv, senv x = some sv → ∃ v, env x = some v ∧ ValRefinesNatSrc arch st sv v

/-- Forward-simulation contract for H3.2-N1 lowering under runtime table `rt` and lowerer `lower`. -/
def NatLoweringSoundSpec (arch : TargetArch) (rt : RuntimeTable) (lower : TargetArch → NatCode → LNIRCode) : Prop :=
  ∀ (fuel : Nat) (senv : NatSrcEnv) (env : VarEnv) (st : HeapState) (c : NatCode) (sv : NatSrcVal),
    c.tagsValid →
    HeapIdsBounded st →
    EnvRefinesNatSrc arch st senv env →
    evalNatCode senv c = .ok sv →
    ∃ v st',
      evalCodeRt rt fuel env st (lower arch c) = .ok (v, st') ∧
      ValRefinesNatSrc arch st' sv v ∧
      HeapExtends st st' ∧
      HeapIdsBounded st'

/-! ## H3.2-N1 mutants for two-sided regression proofs (`docs/H3_RUNTIME_OBJECTS.md` §3.1, G5) -/

/-- Mutant 1 (`add → sub`): `lean_nat_add` executes `rtNatSub` instead of `rtNatAdd`. -/
def mutantTableAddToSub (arch : TargetArch) : RuntimeTable := fun s =>
  if s == "lean_nat_add" then
    some ⟨"lean_nat_add", "lean_native_rt_nat_add", NatRtSym.add.sig, rtNatSub arch⟩
  else
    natRuntimeTableFull arch s

/-- Mutant 2 (non-saturating `sub`): returns `|a - b|` when `a < b` instead of saturating to `0`. -/
def rtNatSubNonSaturating (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match decodeNat arch st v1, decodeNat arch st v2 with
    | .ok a, .ok b =>
      let res := if a < b then b - a else a - b
      .ok (encodeNat arch st res)
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error (.typeError "mutant sub expects 2 arguments")

def mutantTableSubNonSaturating (arch : TargetArch) : RuntimeTable := fun s =>
  if s == "lean_nat_sub" then
    some ⟨"lean_nat_sub", "lean_native_rt_nat_sub", NatRtSym.sub.sig, rtNatSubNonSaturating arch⟩
  else
    natRuntimeTableFull arch s

/-- Mutant 3 (`div0 = 1`): `lean_nat_div` returns `1` on division by zero instead of `0`. -/
def rtNatDivZeroOne (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match decodeNat arch st v1, decodeNat arch st v2 with
    | .ok a, .ok b =>
      let res := if b == 0 then 1 else a / b
      .ok (encodeNat arch st res)
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error (.typeError "mutant div expects 2 arguments")

def mutantTableDivZeroOne (arch : TargetArch) : RuntimeTable := fun s =>
  if s == "lean_nat_div" then
    some ⟨"lean_nat_div", "lean_native_rt_nat_div", NatRtSym.div.sig, rtNatDivZeroOne arch⟩
  else
    natRuntimeTableFull arch s

/-- Mutant 4 (small-Nat threshold off by 1): tags `maxSmallNat arch + 1` as a scalar word
    instead of emitting a big-Nat literal call, overflowing the 63-bit/31-bit payload. -/
def mutantLowerNatExprOffByOne (arch : TargetArch) : NatExpr → LNIRExpr
  | .lit n =>
    if n ≤ maxSmallNat arch + 1 then
      .scalar (.constU64 (tagSmallWord n))
    else
      .call (bigNatLitSym n) [] .taggedPtr true
  | other => lowerNatExpr arch other

def mutantLowerNatCodeOffByOne (arch : TargetArch) : NatCode → LNIRCode
  | .letBind dst rhs k =>
    .letBind dst rhs.lnirType (mutantLowerNatExprOffByOne arch rhs) (mutantLowerNatCodeOffByOne arch k)
  | .ite cond t e =>
    .ite cond (mutantLowerNatCodeOffByOne arch t) (mutantLowerNatCodeOffByOne arch e)
  | .ret x => .ret x

end LeanNative.Runtime
