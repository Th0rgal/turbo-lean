import Lean
import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.LCNF.Passes
import Lean.Compiler.LCNF.PassManager
import Lean.Compiler.LCNF.ToImpureType
import Lean.Compiler.LCNF.SimpleGroundExpr
import Lean.Compiler.NameMangling
import Lean.Compiler.ExternAttr
import Std.Data.HashSet
import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.IR.Codec
import LeanNative.IR.LCNF
import LeanNative.IR.RealLCNFBridge
import LeanNative.Transform.EqSat
import LeanNative.Frontend.ProofRetention
import LeanNative.Runtime.InitCalls
import LeanNative.Runtime.IntLowering

set_option autoImplicit true

namespace LeanNative.IR

open Lean
open Lean.Compiler.LCNF

def hasSimpleGroundDecl (env : Lean.Environment) (declName : Lean.Name) : Bool :=
  Lean.Compiler.LCNF.isSimpleGroundDecl env declName

def mangleDeclName (declName : Lean.Name) : String :=
  if declName == `main then "_lean_main" else declName.mangle

def mangleDeclNameInEnv (env : Lean.Environment) (declName : Lean.Name) : String :=
  match Lean.getExportNameFor? env declName with
  | some exportName => exportName.toString
  | none => mangleDeclName declName

structure LCNFDeclMetadata where
  declName       : Lean.Name
  mangledSymbol  : String
  isSimpleGround : Bool
  isExtern       : Bool
  /-- H3.2-X: `@[extern]` or `@[implemented_by]` (`LeanNative.Runtime.hasForeignImpl`). -/
  hasForeignImpl : Bool
  /-- H3.2-X classification of the declaration as a callee (`LeanNative.Runtime.initReasonOf`). -/
  initReason     : LeanNative.Runtime.InitReason
  deriving Repr, DecidableEq, Inhabited, BEq

def getLCNFDeclMetadata (env : Lean.Environment) (declName : Lean.Name) : LCNFDeclMetadata := {
  declName       := declName
  mangledSymbol  := mangleDeclNameInEnv env declName
  isSimpleGround := hasSimpleGroundDecl env declName
  isExtern       := Lean.isExtern env declName
  hasForeignImpl := LeanNative.Runtime.hasForeignImpl env declName
  initReason     := LeanNative.Runtime.initReasonOf env declName
}

partial def isSignedScalarTypeExpr (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const declName _ =>
    declName == ``Int8 || declName == ``Int16 || declName == ``Int32 ||
    declName == ``Int64 || declName == ``ISize || declName == ``Int ||
    (match declName with
     | .str p _ => p == ``Int8 || p == ``Int16 || p == ``Int32 || p == ``Int64 || p == ``ISize || p == ``Int
     | _ => false)
  | _ => false

/-- H3.2-INT: a fixed-width signed scalar type name (`Int8`…`Int64`, `ISize`). -/
def isFixedSignedTypeName (n : Lean.Name) : Bool :=
  n == ``Int8 || n == ``Int16 || n == ``Int32 || n == ``Int64 || n == ``ISize

/-- H3.2-INT: the type is exactly the arbitrary-precision `Int` (a tagged word or `LeanMPZ`). -/
def isRuntimeIntTypeExpr (e : Lean.Expr) : Bool :=
  match e.consumeMData with
  | .const declName _ => declName == ``Int
  | _ => false

/-- H3.2-INT: the gate's type predicate. A fixed-width signed type (or a constant in its namespace)
    is signed; the arbitrary-precision `Int` is not (its operations are gated by name, through
    `intCalleeRejected`, and `cases` on it by `isSignedScalarTypeExpr`). -/
def isGateSignedTypeExpr (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const declName _ =>
    isFixedSignedTypeName declName ||
    (match declName with
     | .str p _ => isFixedSignedTypeName p
     | _ => false)
  | _ => false

/-- H3.2-INT: an `Int.*` callee that is not one of the six admitted shims (`intLCNFTable`). -/
def intCalleeRejected (n : Lean.Name) : Bool :=
  n != ``Int && (``Int).isPrefixOf n && (LeanNative.Runtime.intSymOfLCNFName? n).isNone

partial def exprUsesSignedScalarType : Lean.Expr → Bool
  | .forallE _ d b _ => exprUsesSignedScalarType d || exprUsesSignedScalarType b
  | .lam _ d b _ => exprUsesSignedScalarType d || exprUsesSignedScalarType b
  | .letE _ t v b _ => exprUsesSignedScalarType t || exprUsesSignedScalarType v || exprUsesSignedScalarType b
  | .app f a => isGateSignedTypeExpr (Lean.Expr.app f a) || exprUsesSignedScalarType f || exprUsesSignedScalarType a
  | .mdata _ b => exprUsesSignedScalarType b
  | .proj _ _ b => exprUsesSignedScalarType b
  | e => isGateSignedTypeExpr e

/-! ### H3.2-INT-LOCAL (Slice 19): local + 1-level callee-signature signed-scalar gate

`codeSignedLocal c calleeSigned` scans every type position of `c` (`let` types and values, `fun`/`jp`
parameters and result types, `cases` type name, result type and `alt` parameters, `unreach`, `sset`
and `box` types, `.type` arguments) and asks `calleeSigned` about each direct callee (`const`/`fap`/
`pap`). It never looks at a callee's body: `calleeSigned` is a predicate on names only
(`codeSignedLocal_mono`, `Proofs/H3/SignedGate.lean`). `declUsesSignedScalarLocally` supplies the
1-level callee-signature predicate `calleeSigSigned`. -/

/-- A `.type` argument mentions a signed scalar type. -/
def argSignedLocal : Lean.Compiler.LCNF.Arg pu → Bool
  | .type e _ => exprUsesSignedScalarType e
  | _ => false

/-- Some parameter type mentions a signed scalar type. -/
def paramsSignedLocal (ps : Array (Lean.Compiler.LCNF.Param pu)) : Bool :=
  ps.any (exprUsesSignedScalarType ·.type)

/-- The direct callee of a `let` value (`const`, `fap`, `pap`), if any. -/
def letValueCallee? : Lean.Compiler.LCNF.LetValue pu → Option Lean.Name
  | .const n _ _ _ | .fap n _ _ | .pap n _ _ => some n
  | _ => none

/-- A `let` value's own arguments or boxed type mention a signed scalar type. -/
def letValueSignedLocal : Lean.Compiler.LCNF.LetValue pu → Bool
  | .const _ _ as _ | .fvar _ as | .fap _ as _ | .pap _ as _ | .reuse _ _ _ as _ =>
    as.any argSignedLocal
  -- H3.2-INT: an `Int` constructor (`Int.ofNat`/`Int.negSucc` as a heap cell) stays rejected.
  | .ctor i as _ => isSignedScalarTypeExpr (.const i.name []) || as.any argSignedLocal
  | .box ty _ _ => exprUsesSignedScalarType ty
  -- H3.2-INT: a projection out of an `Int` (or a fixed-width signed type) stays rejected.
  | .proj tn _ _ _ => isSignedScalarTypeExpr (.const tn [])
  | _ => false

/-- A `let` declaration is signed: its type, its value, or its direct callee's signature. -/
def letDeclSignedLocal (d : Lean.Compiler.LCNF.LetDecl pu) (calleeSigned : Lean.Name → Bool) : Bool :=
  exprUsesSignedScalarType d.type || letValueSignedLocal d.value || (letValueCallee? d.value).any calleeSigned

/-- The parameters of a constructor alternative mention a signed scalar type. -/
def altParamsSignedLocal : Lean.Compiler.LCNF.Alt pu → Bool
  | .alt _ ps _ _ => paramsSignedLocal ps
  | _ => false

theorem sizeOf_alt_getCode_lt (a : Lean.Compiler.LCNF.Alt pu) : sizeOf a.getCode < sizeOf a := by
  cases a <;> simp [Lean.Compiler.LCNF.Alt.getCode] <;> omega

/-- Pure local scanner: every type position of `c`, and `calleeSigned` on each direct callee. -/
def codeSignedLocal (c : Lean.Compiler.LCNF.Code pu) (calleeSigned : Lean.Name → Bool) : Bool :=
  match c with
  | .let d k => letDeclSignedLocal d calleeSigned || codeSignedLocal k calleeSigned
  | .fun (.mk _ _ ps ty v) k _ | .jp (.mk _ _ ps ty v) k =>
    paramsSignedLocal ps || exprUsesSignedScalarType ty || codeSignedLocal v calleeSigned ||
      codeSignedLocal k calleeSigned
  | .jmp _ args => args.any argSignedLocal
  | .cases (.mk tn rty _ alts) =>
    isSignedScalarTypeExpr (.const tn []) || exprUsesSignedScalarType rty || alts.attach.any fun ⟨a, _⟩ =>
      altParamsSignedLocal a || codeSignedLocal a.getCode calleeSigned
  | .return _ => false
  | .unreach ty => exprUsesSignedScalarType ty
  | .oset _ _ y k _ => argSignedLocal y || codeSignedLocal k calleeSigned
  | .sset _ _ _ _ ty k _ => exprUsesSignedScalarType ty || codeSignedLocal k calleeSigned
  | .uset _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ =>
    codeSignedLocal k calleeSigned
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have h1 := Array.sizeOf_lt_of_mem ‹_›
       have h2 := sizeOf_alt_getCode_lt ‹Lean.Compiler.LCNF.Alt _›
       simp_all; omega)

/-- The direct callees of `c` (the names `codeSignedLocal` passes to its predicate). -/
def codeCalleesLocal (c : Lean.Compiler.LCNF.Code pu) : List Lean.Name :=
  match c with
  | .let d k => (letValueCallee? d.value).toList ++ codeCalleesLocal k
  | .fun (.mk _ _ _ _ v) k _ | .jp (.mk _ _ _ _ v) k => codeCalleesLocal v ++ codeCalleesLocal k
  | .cases (.mk _ _ _ alts) => alts.attach.toList.flatMap fun ⟨a, _⟩ => codeCalleesLocal a.getCode
  | .jmp .. | .return _ | .unreach _ => []
  | .oset _ _ _ k _ | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _ | .del _ k _ => codeCalleesLocal k
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have h1 := Array.sizeOf_lt_of_mem ‹_›
       have h2 := sizeOf_alt_getCode_lt ‹Lean.Compiler.LCNF.Alt _›
       simp_all; omega)

/-- 1-level callee signature: the base declaration's type and parameters, or the base type of a
    non-LCNF constant. Never the callee's body; an unknown name is not signed, an unreadable
    signature is (fail-closed). -/
def calleeSigSigned (n : Lean.Name) : Lean.CoreM Bool := do
  -- H3.2-INT: only the six admitted `Int` operations pass; every other `Int.*` callee is signed.
  if intCalleeRejected n then return true
  match ← Lean.Compiler.LCNF.getBaseDecl? n with
  | some d => return exprUsesSignedScalarType d.type || paramsSignedLocal d.params
  | none =>
    if !(← getEnv).contains n then return false
    try return exprUsesSignedScalarType (← Lean.Compiler.LCNF.getOtherDeclBaseType n [])
    catch _ => return true

/-- Slice 19 signed-scalar gate: the kernel type and value of `decl`, its own LCNF signature and
    code (`codeSignedLocal`), and its direct callees' signatures (`calleeSigSigned`). -/
def declUsesSignedScalarLocally (decl : Lean.Compiler.LCNF.Decl pu) : Lean.CoreM Bool := do
  if let some cinfo := (← getEnv).find? decl.name then
    if exprUsesSignedScalarType cinfo.type || cinfo.value?.any exprUsesSignedScalarType then return true
  if exprUsesSignedScalarType decl.type || paramsSignedLocal decl.params then return true
  match decl.value with
  | .code c =>
    let mut signed : Lean.NameSet := {}
    for n in codeCalleesLocal c do
      if !signed.contains n && (← calleeSigSigned n) then signed := signed.insert n
    return codeSignedLocal c (signed.contains ·)
  | .extern _ => return false

partial def nullaryEnumScalarType? (env : Lean.Environment) (e : Lean.Expr) : Option LNIRType :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const declName _ =>
    match env.find? declName with
    | some (.inductInfo ival) =>
      let n := ival.ctors.length
      if !ival.isRec && n >= 2 && n ≤ 65535 && (ival.ctors.all fun cName =>
        match env.find? cName with
        | some (.ctorInfo cval) => cval.numFields == 0
        | _ => false) then
        some (if n ≤ 255 then .i8 else .i16)
      else none
    | _ => none
  | _ => none

def isClosureOrRuntimeNatExpr (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  if e == ImpureType.tobject || e == ImpureType.tagged then true
  else match e.getAppFn with
    | .const declName _ => declName == ``Nat
    | .forallE .. | .lam .. => true
    | _ => false

/-- H3.2-C1a: the type is a function type (a closure object at runtime). -/
def isClosureTypeExpr (e : Lean.Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .forallE .. | .lam .. => true
  | _ => false

/-- H3.2-N1: the type is exactly `Nat` (not a closure, not an opaque tagged object). -/
def isRuntimeNatTypeExpr (e : Lean.Expr) : Bool :=
  match e.consumeMData with
  | .const declName _ => declName == ``Nat
  | _ => false

export LeanNative.IR.RealLCNFBridge (
  archSupportsUSize archUSizeMask archUSizeShiftMask
  scalarWidthMask? scalarShiftMask?
  isSupportedStage1BScalarType isSupportedStage1BScalarOrTuple
  isFlatUnboxedScalar isUnboxedScalarOrTuple isSupportedSliceType
)

def isSupportedScalarOrFloat (ty : LNIRType) (arch : TargetArch) : Bool :=
  isSupportedStage1BScalarType ty arch || ty == .f64

def isSupportedParamOrRetType (ty : LNIRType) (arch : TargetArch) (allowSlice : Bool := false) : Bool :=
  isSupportedStage1BScalarOrTuple ty arch || ty == .f64 || (allowSlice && isSupportedSliceType ty)

def exprCodomainIsProp (env? : Option Lean.Environment) (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  let fn := e.getAppFn
  match fn with
  | .const declName _ =>
    if declName == ``LT.lt || declName == ``LE.le || declName == ``GT.gt || declName == ``GE.ge ||
       declName == ``Eq || declName == ``Ne || declName == ``Dvd.dvd ||
       declName == ``And || declName == ``Or || declName == ``Not || declName == ``Iff ||
       declName == ``True || declName == ``False then true
    else match env?.bind (·.find? declName) with
      | some cinfo =>
        let rec returnsProp : Lean.Expr → Bool
          | .forallE _ _ b _ => returnsProp b
          | .sort u => u.isZero
          | _ => false
        returnsProp cinfo.type
      | none => false
  | _ => false

partial def lowerImpureType (e : Lean.Expr) (env? : Option Lean.Environment := none) : LNIRType :=
  let e := e.consumeMData
  if e == ImpureType.uint8 then .i8
  else if e == ImpureType.uint16 then .i16
  else if e == ImpureType.uint32 then .i32
  else if e == ImpureType.uint64 then .i64
  else if e == ImpureType.usize then .usize
  else if e == ImpureType.float32 then .f32
  else if e == ImpureType.float then .f64
  else if e == ImpureType.object then .objPtr
  else if e == ImpureType.tagged || e == ImpureType.tobject then .taggedPtr
  else if e == ImpureType.erased || e == ImpureType.void then .unit
  else if exprCodomainIsProp env? e then .unit
  -- H3.2-INT: the arbitrary-precision `Int` is a tagged word or a `LeanMPZ` object, like `Nat`.
  else if isRuntimeIntTypeExpr e then .taggedPtr
  else if isSignedScalarTypeExpr e then .objPtr
  else
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const declName _ =>
      if declName == ``UInt8 then .i8
      else if declName == ``UInt16 then .i16
      else if declName == ``UInt32 then .i32
      else if declName == ``UInt64 then .i64
      else if declName == ``Nat then .taggedPtr
      else if declName == ``LeanNative.IR.UInt256 || (match declName with | .str _ "UInt256" | .str _ "U256" => true | _ => false) then .u256
      else if (match declName with | .str _ "StorageMap" => true | _ => false) then .storageMap
      else if declName == ``USize then .usize
      else if declName == ``Float32 then .f32
      else if declName == ``Float then .f64
      else if declName == ``Bool || e.isAppOfArity ``Decidable 1 then .i1
      else if declName == ``Unit || declName == ``PUnit || declName == ``lcErased || declName == ``lcVoid then .unit
      else if declName == ``ByteArray then .sarray .i8
      else if declName == ``FloatArray then .sarray .f64
      else if declName == ``Array then .objPtr
      else if declName == ``Prod || declName == ``MProd || declName == ``PProd then
        match args[0]?, args[1]? with
        | some a, some b =>
          let ta := lowerImpureType a env?
          let tb := lowerImpureType b env?
          if isFlatUnboxedScalar ta && isFlatUnboxedScalar tb then .tuple [ta, tb] else .objPtr
        | _, _ => .objPtr
      else if let some env := env? then
        if let some enumTy := nullaryEnumScalarType? env e then enumTy
        else match env.find? declName with
          | some (.inductInfo ival) =>
            if !ival.isRec && ival.numIndices == 0 && ival.ctors.length == 1 then
              match ival.ctors.head?.bind env.find? with
              | some (.ctorInfo cval) =>
                let rec collectFields (k : Nat) (t : Lean.Expr) : List LNIRType :=
                  match k, t with
                  | 0, _ => []
                  | k + 1, .forallE _ dom body _ => lowerImpureType dom env? :: collectFields k body
                  | _, _ => [.objPtr]
                let rec dropParams (k : Nat) (t : Lean.Expr) : Lean.Expr :=
                  match k, t with
                  | 0, rest => rest
                  | k + 1, .forallE _ _ body _ => dropParams k body
                  | _, rest => rest
                let fTys := collectFields cval.numFields (dropParams cval.numParams cval.type)
                if !fTys.isEmpty && fTys.length ≤ 8 && fTys.all isFlatUnboxedScalar then .tuple fTys else .objPtr
              | _ => .objPtr
            else .objPtr
          | _ => .objPtr
      else .objPtr
    | _ => .objPtr

partial def tyContainsUSize : LNIRType → Bool
  | .usize => true
  | .tuple fs => fs.any tyContainsUSize
  | _ => false

def instantiateInductExprParams (paramArgs : List Lean.Expr) : Nat → Lean.Expr → Lean.Expr
  | 0, rest => rest
  | k + 1, .forallE _ _ body _ =>
    let arg := paramArgs[0]?.getD (Lean.mkConst ``Unit)
    instantiateInductExprParams (paramArgs.drop 1) k (body.instantiate1 arg)
  | _, rest => rest

def isStage1DHeapObjectFieldExpr (env : Lean.Environment) (arch : TargetArch) (e : Lean.Expr) : Bool :=
  if isClosureOrRuntimeNatExpr e || isSignedScalarTypeExpr e then false
  else
    let ty := lowerImpureType e (some env)
    if tyContainsUSize ty && !archSupportsUSize arch then false
    else match ty with
      | .tuple fs => !fs.isEmpty && fs.length ≤ 8 && fs.all (isSupportedStage1BScalarType · arch)
      | _ => false

def isStage1DHeapFieldExpr (env : Lean.Environment) (arch : TargetArch) (e : Lean.Expr) : Bool :=
  if isClosureOrRuntimeNatExpr e || isSignedScalarTypeExpr e then false
  else
    let ty := lowerImpureType e (some env)
    if tyContainsUSize ty && !archSupportsUSize arch then false
    else isSupportedStage1BScalarOrTuple ty arch

/-- H3.2-SIG-C12 (Slice 34): bare runtime scalar slot only (`isSupportedStage1BScalarType` excluding
    `.unit` and `.tuple _`), safe under binders because a bare scalar representation does not
    depend on outer type parameters and never admits erased/dependent `Prop` return slots. -/
def isStage1DBareScalarSlotExpr (env : Lean.Environment) (arch : TargetArch) (e : Lean.Expr) : Bool :=
  if isClosureOrRuntimeNatExpr e || isSignedScalarTypeExpr e then false
  else
    let ty := lowerImpureType e (some env)
    match ty with
    | .unit => false
    | _ =>
      if tyContainsUSize ty && !archSupportsUSize arch then false
      else isSupportedStage1BScalarType ty arch

/-- H3.1-C1: a constructor field that has no runtime slot: a type former, a proposition or a type
    lowering to `unit`. -/
def isErasedFieldExpr (env : Lean.Environment) (dom : Lean.Expr) : Bool :=
  let dom := dom.consumeMData.headBeta
  dom.getForallBody.isSort || exprCodomainIsProp (some env) dom || lowerImpureType dom (some env) == .unit

/-- H3.1-C1: the relevant (runtime) field types of `cval` at parameters `args`, in order. Earlier
    fields are instantiated with `lcErased`, so a dependent proof field (`isLt : val < n`) is
    classified by its head. `none` when a field type cannot be classified: a field mentioning a
    bound variable after instantiation, or a field whose head is not a constant, sort or `forall`. -/
def relevantCtorFieldTypes? (env : Lean.Environment) (us : List Lean.Level) (args : List Lean.Expr)
    (cval : Lean.ConstructorVal) : Option (List Lean.Expr) :=
  let rec go : Nat → Lean.Expr → Option (List Lean.Expr)
    | 0, _ => some []
    | k + 1, .forallE _ dom body _ =>
      let dom := dom.consumeMData.headBeta
      let rest := go k (body.instantiate1 (Lean.mkConst ``lcErased))
      if dom.hasLooseBVars then none
      else if isErasedFieldExpr env dom then rest
      else match dom.getAppFn with
        | .const .. | .forallE .. => rest.map (dom :: ·)
        | _ => none
    | _, _ => none
  let ty := if us.length == cval.levelParams.length then cval.type.instantiateLevelParams cval.levelParams us
    else cval.type
  go cval.numFields (instantiateInductExprParams args cval.numParams ty)

/-- H3.1-C1: a field the Stage 1D record stores as an opaque boxed object slot: a fully applied,
    safe inductive living in `Type` (never `Prop`, never a type former) whose lowered type is
    `objPtr`/`taggedPtr`, and which is not a closure or signed integer. A single-constructor
    non-recursive wrapper is unboxed by Lean when it has one relevant field (`Char`, `Fin n`,
    `Subtype p`), so it is accepted only when that field is itself an opaque object (`Fin n` is
    `Nat`; `Char` is `UInt32` and is rejected); a wrapper with no relevant field is rejected. -/
def isStage1DOpaqueObjFieldExprAux (env : Lean.Environment) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let e := e.consumeMData
    if e.hasLooseBVars || isSignedScalarTypeExpr e ||
       (isClosureOrRuntimeNatExpr e && !isRuntimeNatTypeExpr e) then false
    else match e.getAppFn with
      | .const declName _ =>
        match env.find? declName with
        | some (.inductInfo ival) =>
          let inType := match ival.type.getForallBody with
            | .sort u => u.isNeverZero
            | _ => false
          if !inType || ival.isUnsafe || e.getAppNumArgs != ival.numParams + ival.numIndices ||
             ![LNIRType.objPtr, .taggedPtr].contains (lowerImpureType e (some env)) then false
          else if Lean.Compiler.LCNF.isRuntimeBuiltinType declName then true
          else if ival.ctors.length == 1 && !ival.isRec then
            if ival.numIndices != 0 then false
            else match ival.ctors.head?.bind env.find? with
              | some (.ctorInfo cval) =>
                let us := match e.getAppFn with | .const _ us => us | _ => []
                match relevantCtorFieldTypes? env us e.getAppArgs.toList cval with
                | some [] | none => false
                | some [dom] => isStage1DOpaqueObjFieldExprAux env fuel dom
                | some _ => true
              | _ => false
          else true
        | some (.defnInfo dval) =>
          -- A type abbreviation (`HashMap`, `IO.Ref`): unfold it once, within fuel.
          if dval.levelParams.length != (match e.getAppFn with | .const _ us => us.length | _ => 0) then false
          else
            let us := match e.getAppFn with | .const _ us => us | _ => []
            let body := (dval.value.instantiateLevelParams dval.levelParams us).beta e.getAppArgs
            isStage1DOpaqueObjFieldExprAux env fuel body
        | _ => false
      | _ => false

def isStage1DOpaqueObjFieldExpr (env : Lean.Environment) (e : Lean.Expr) : Bool :=
  isStage1DOpaqueObjFieldExprAux env 4 e

/-- H3.1 Slice 5: a single-constructor type is a Stage 1D record only when its impure lowering is a
    boxed object. `Prod`/`MProd`/`PProd` of scalars lower to `.tuple` and stay Stage 1B tuples. -/
def stage1DRecordBoxed (env : Lean.Environment) (e : Lean.Expr) : Bool :=
  lowerImpureType e (some env) == .objPtr

/-- H3.1 Slice 5: the most constructor fields a Stage 1D heap layout admits (`objSlots ≤ 255` and
    `8 · scalarSlots ≤ 1024` of the LLVM leaf then hold for every admitted constructor). -/
def stage1DMaxCtorFields : Nat := 32

/-- Fuel-bounded H3.1 recogniser of a Stage 1D heap ADT. `fuel` bounds how many distinct
    inductives a field chain may visit; `seen` holds the inductives under inspection, so a
    recursive field (`MyList.cons _ (t : MyList)`) or a field of a sibling in the same mutual
    block is accepted as a boxed `objPtr` slot instead of looping. Nested inductives (`List Expr`
    fields) and indexed families stay rejected. -/
def isSupportedStage1DHeapAdtExprAux (env : Lean.Environment) (arch : TargetArch) :
    Nat → List Lean.Name → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, seen, e =>
  if isClosureOrRuntimeNatExpr e || isSignedScalarTypeExpr e then false
  else
    let fn := e.getAppFn
    let args := e.getAppArgs.toList
    match fn with
    | .const declName _ =>
      if (nullaryEnumScalarType? env e).isSome ||
         declName == ``Bool || declName == ``Unit || declName == ``PUnit || declName == ``Nat ||
         declName == ``String || declName == ``ByteArray || declName == ``FloatArray || declName == ``Array then
        false
      else
        match env.find? declName with
        | some (.inductInfo ival) =>
          if ival.numNested != 0 || ival.numIndices != 0 ||
             ival.ctors.isEmpty || ival.ctors.length > 255 || args.length != ival.numParams ||
             (ival.ctors.length == 1 &&
              (!stage1DRecordBoxed env e || ival.isUnsafe || ival.isRec ||
               !(match ival.type.getForallBody with | .sort u => u.isNeverZero | _ => false))) then
            false
          else
            let seen' := ival.all ++ declName :: seen
            -- A boxed heap-ADT field: a sibling of the mutual block / an enclosing inductive, or
            -- (within fuel) another supported heap ADT.
            let heapAdtField (dom : Lean.Expr) : Bool :=
              match dom.getAppFn with
              | .const fName _ =>
                seen'.contains fName || isSupportedStage1DHeapAdtExprAux env arch fuel seen' dom
              | _ => false
            let rec checkCtorFields (k : Nat) (t : Lean.Expr) : Bool :=
              match k, t with
              | 0, _ => true
              | k + 1, .forallE _ dom body _ =>
                !dom.hasLooseBVars && checkCtorFields k body &&
                  (isStage1DHeapObjectFieldExpr env arch dom ||
                   -- C1.2: direct `Bool`/`UIntN`/`USize` fields live in `scalarFields` (`getCtorLayout` slots)
                   (isStage1DHeapFieldExpr env arch dom &&
                    [LNIRType.i1, .i8, .i16, .i32, .i64, .usize].contains (lowerImpureType dom (some env))) ||
                   heapAdtField dom || isStage1DOpaqueObjFieldExpr env dom)
              | _, _ => false
            let hasPayload := ival.ctors.any fun cName =>
              match env.find? cName with
              | some (.ctorInfo cval) => cval.numFields ≥ 1
              | _ => false
            -- H3.1-C1: Lean unboxes a single-constructor type with at most one relevant field.
            let notTrivialRecord := ival.ctors.length ≥ 2 || ival.ctors.all fun cName =>
              match env.find? cName with
              | some (.ctorInfo cval) =>
                let us := match fn with | .const _ us => us | _ => []
                match relevantCtorFieldTypes? env us args cval with
                | some fs => fs.length ≥ 2
                | none => false
              | _ => false
            hasPayload && notTrivialRecord && ival.ctors.all fun cName =>
              match env.find? cName with
              | some (.ctorInfo cval) =>
                cval.numFields ≤ stage1DMaxCtorFields &&
                checkCtorFields cval.numFields (instantiateInductExprParams args cval.numParams cval.type)
              | _ => false
        | _ => false
    | _ => false

def isSupportedStage1DHeapAdtExpr (env : Lean.Environment) (arch : TargetArch) (e : Lean.Expr) : Bool :=
  isSupportedStage1DHeapAdtExprAux env arch 4 [] e

/-- H3.2-M1: an explicit parameter whose type is a type former (`α → Sort u`, a `match` motive or a
    predicate) has no runtime value, as for a constructor field (`isErasedFieldExpr`). A function
    whose codomain is not a sort (a real closure) and `Nat` are not erased. -/
def isErasedMotiveDomain (dom : Lean.Expr) : Bool :=
  dom.consumeMData.headBeta.getForallBody.isSort

/-- H3.2-S1b: strip leading `forallE`/`mdata` binders, returning `(binderCount, codomain)`. -/
def stripForallCount (d : Nat) : Lean.Expr → Nat × Lean.Expr
  | .forallE _ _ body _ => stripForallCount (d + 1) body
  | .mdata _ e => stripForallCount d e
  | e => (d, e)

/-- H3.2-S1b: true when `ty`'s codomain is a non-`Prop` universe (`Sort u` with `u.isNeverZero`,
    i.e. `Type _`). Such a type former never produces a `Prop`. -/
def isNonPropTypeFormer (ty : Lean.Expr) : Bool :=
  match ty.consumeMData.headBeta.getForallBody with
  | .sort u => u.isNeverZero
  | _ => false

/-- H3.2-S1b: fuel-bounded check that constructor field `dom` at zero-based index `fieldIdx` is
    guaranteed computationally relevant (never `Prop`, never `Sort`, never `Unit`/`PUnit`/
    `lcErased`/`lcVoid`, never an `opaqueInfo`/`axiomInfo`/unreadable alias) under parameter
    non-`Prop` flags `paramNonProp` (innermost parameter at index 0).
    - `inductInfo ival`: relevant iff `isNonPropTypeFormer ival.type` (an inductive in `Type _`).
    - `defnInfo dval`: unfolded within `fuel` (when universe arity matches) and re-checked, so
      aliases like `abbrev Tag := Type` or `abbrev MyProp := Prop` unfold to `.sort _` and return
      `false`; fuel exhaustion fails closed (`false`).
    - `opaqueInfo`, `axiomInfo`, `quotInfo`, `ctorInfo`, `recInfo`, `thmInfo`, missing decl:
      always `false` (fail-closed). -/
def isDefinitelyRelevantFieldAux (env : Lean.Environment) (paramNonProp : List Bool) :
    Nat → Nat → Lean.Expr → Bool
  | _, 0, _ => false
  | fieldIdx, fuel + 1, dom =>
    let dom := dom.consumeMData.headBeta
    if isErasedFieldExpr env dom then false
    else
      let (extra, cod) := stripForallCount 0 dom
      let cod := cod.consumeMData.headBeta
      if cod.isSort || exprCodomainIsProp (some env) cod || lowerImpureType cod (some env) == .unit then
        false
      else match cod.getAppFn with
        | .const declName us =>
          match env.find? declName with
          | some (.inductInfo ival) => isNonPropTypeFormer ival.type
          | some (.defnInfo dval) =>
            if dval.levelParams.length != us.length then false
            else
              let unfolded := (dval.value.instantiateLevelParams dval.levelParams us).beta cod.getAppArgs
              isDefinitelyRelevantFieldAux env paramNonProp (fieldIdx + extra) fuel unfolded
          | _ => false
        | .bvar idx =>
          if idx >= extra + fieldIdx then
            let outerIdx := idx - (extra + fieldIdx)
            paramNonProp[outerIdx]?.getD false
          else false
        | _ => false

/-- H3.2-S1b: whether constructor field `dom` at zero-based index `fieldIdx` is guaranteed
    computationally relevant under parameter non-`Prop` flags `paramNonProp`. -/
def isDefinitelyRelevantField (env : Lean.Environment) (paramNonProp : List Bool)
    (fieldIdx : Nat) (dom : Lean.Expr) : Bool :=
  isDefinitelyRelevantFieldAux env paramNonProp fieldIdx 4 dom

/-- H3.2-S1b: peel `k` parameter binders from a constructor type, recording for each parameter
    whether its type is a non-`Prop` type former (innermost parameter at index 0). -/
def collectParamNonProp : Nat → List Bool → Lean.Expr → Option (List Bool × Lean.Expr)
  | 0, acc, rest => some (acc, rest)
  | k + 1, acc, .forallE _ dom body _ => collectParamNonProp k (isNonPropTypeFormer dom :: acc) body
  | _, _, _ => none

/-- H3.2-S1b: count definitely-relevant fields across `k` remaining field binders starting at
    `fieldIdx`. -/
def countRelevantFieldsAux (env : Lean.Environment) (paramNonProp : List Bool) (fieldIdx : Nat) :
    Nat → Lean.Expr → Nat
  | 0, _ => 0
  | k + 1, .forallE _ dom body _ =>
    let n := if isDefinitelyRelevantField env paramNonProp fieldIdx dom then 1 else 0
    n + countRelevantFieldsAux env paramNonProp (fieldIdx + 1) k body
  | _, _ => 0

/-- H3.2-S1b: count constructor fields of `cval` that are guaranteed computationally relevant
    (non-`Prop`, non-`Sort`, non-`Unit`/`PUnit`/`lcErased`/`lcVoid`) independent of parameter
    instantiation. Parameter binders whose own type has a non-`Prop` universe codomain
    (`α : Type u`, `m : Type → Type u`) guarantee that fields returning them are relevant; `Prop`
    parameters (`p : Prop`, `P : α → Prop`) and `Sort u` parameters are conservatively excluded. -/
def countRelevantCtorFields (env : Lean.Environment) (cval : Lean.ConstructorVal) : Nat :=
  match collectParamNonProp cval.numParams [] cval.type with
  | some (paramNonProp, fieldsTy) => countRelevantFieldsAux env paramNonProp 0 cval.numFields fieldsTy
  | none => 0

/-- H3.2-S1b: `ival` is a non-recursive, index-free, single-constructor, non-builtin `Type`-valued
    structure whose constructor has at least two definitely-relevant fields. Lean's compiler
    (`hasTrivialStructure?` / `hasTrivialImpureStructure?`) never unboxes such a structure: its
    runtime representation is always a boxed constructor object (`.objPtr`), even when its type
    parameters mention loose bound variables (e.g. `CheckerOps #1`, `CoreFns #1`, `Pages #1`). -/
def isMultiFieldBoxedStruct (env : Lean.Environment) (ival : Lean.InductiveVal)
    (cval : Lean.ConstructorVal) : Bool :=
  !ival.isUnsafe && !ival.isRec && ival.numIndices == 0 && ival.ctors.length == 1 &&
  !Lean.Compiler.LCNF.isRuntimeBuiltinType ival.name &&
  isNonPropTypeFormer ival.type &&
  countRelevantCtorFields env cval ≥ 2

/-- H3.2-SIG-C12 (Slice 34): true when `ty`'s codomain is `Prop` (`Sort 0`). Note a polymorphic
    `Sort u` parameter (`u = .param _`) has `u.isZero = false`, so it is NOT treated as `Prop`. -/
def isPropTypeFormer (ty : Lean.Expr) : Bool :=
  match ty.consumeMData.headBeta.getForallBody with
  | .sort u => u.isZero
  | _ => false

/-- H3.2-SIG-C12 (Slice 34): peel `k` parameter binders from a generic constructor type, recording
    for each parameter whether its type is a `Prop` type former (innermost parameter at index 0). -/
def collectParamIsPropFormer : Nat → List Bool → Lean.Expr → Option (List Bool × Lean.Expr)
  | 0, acc, rest => some (acc, rest)
  | k + 1, acc, .forallE _ dom body _ => collectParamIsPropFormer k (isPropTypeFormer dom :: acc) body
  | _, _, _ => none

/-- H3.2-SIG-C12 (Slice 34): whether an expression mentions any loose bound variable in `[lo, hi)`. -/
def exprMentionsBVarInRange (lo hi : Nat) : Lean.Expr → Bool
  | .bvar i => lo ≤ i && i < hi
  | .app f a => exprMentionsBVarInRange lo hi f || exprMentionsBVarInRange lo hi a
  | .lam _ d b _ | .forallE _ d b _ =>
    exprMentionsBVarInRange lo hi d || exprMentionsBVarInRange (lo + 1) (hi + 1) b
  | .letE _ t v b _ =>
    exprMentionsBVarInRange lo hi t || exprMentionsBVarInRange lo hi v ||
      exprMentionsBVarInRange (lo + 1) (hi + 1) b
  | .mdata _ e | .proj _ _ e => exprMentionsBVarInRange lo hi e
  | _ => false

/-- H3.2-SIG-C12 (Slice 34): generic-constructor erasedness check (Opus Condition 1).
    Only drops fields that Lean's compiler definitely erases in the generic constructor:
    - `Sort _` / type formers,
    - `Prop`-valued constants (`exprCodomainIsProp`),
    - applications of a parameter binder whose own type is a `Prop` type former (`p : Prop`,
      `P : α → Prop`).
    NEVER drops a field typed by a `Sort u` parameter (`β : Sort u`) even if instantiated with a
    `Prop`, and NEVER drops `Unit`/`PUnit` (which Lean does not erase from structures). -/
def isDefinitelyErasedGenericField (env : Lean.Environment) (paramIsProp : List Bool)
    (fieldIdx : Nat) (dom : Lean.Expr) : Bool :=
  let dom := dom.consumeMData.headBeta
  let (extra, cod) := stripForallCount 0 dom
  let cod := cod.consumeMData.headBeta
  if cod.isSort || exprCodomainIsProp (some env) cod then true
  else match cod.getAppFn with
    | .bvar idx =>
      if idx >= extra + fieldIdx then
        paramIsProp[idx - (extra + fieldIdx)]?.getD false
      else false
    | _ => false

/-- H3.2-SIG-C12 (Slice 34): for a safe, non-recursive, index-free, single-constructor,
    non-builtin `Type`-valued structure applied to `args`, check in the *generic* constructor
    whether exactly one non-erased field remains (`isDefinitelyErasedGenericField`). If so (and
    that field does not depend on any earlier field), return its instantiated type. -/
def singleRelevantCtorFieldUnderBinder? (env : Lean.Environment) (us : List Lean.Level)
    (args : List Lean.Expr) (ival : Lean.InductiveVal) (cval : Lean.ConstructorVal) : Option Lean.Expr :=
  if ival.isUnsafe || ival.isRec || ival.numIndices != 0 || ival.ctors.length != 1 ||
      Lean.Compiler.LCNF.isRuntimeBuiltinType ival.name || !isNonPropTypeFormer ival.type ||
      args.length != ival.numParams || us.length != cval.levelParams.length then
    none
  else
    match collectParamIsPropFormer cval.numParams [] cval.type with
    | none => none
    | some (paramIsProp, genFieldsTy) =>
      let instFieldsTy :=
        instantiateInductExprParams args cval.numParams (cval.type.instantiateLevelParams cval.levelParams us)
      let rec go (fieldIdx : Nat) (found? : Option Lean.Expr) :
          Nat → Lean.Expr → Lean.Expr → Option Lean.Expr
        | 0, _, _ => found?
        | k + 1, .forallE _ genDom genBody _, .forallE _ instDom instBody _ =>
          let nextInstBody := instBody.instantiate1 (Lean.mkConst ``lcErased)
          if isDefinitelyErasedGenericField env paramIsProp fieldIdx genDom then
            go (fieldIdx + 1) found? k genBody nextInstBody
          else if found?.isSome || exprMentionsBVarInRange 0 fieldIdx genDom then
            none
          else
            go (fieldIdx + 1) (some instDom.consumeMData.headBeta) k genBody nextInstBody
        | _, _, _ => none
      go 0 none cval.numFields genFieldsTy instFieldsTy

/-- H3.2-S1: the type is a closure at runtime behind a name: a definition unfolding (within fuel) to a
    function type (`IO α`, `Lean.Macro`, `DecidableEq α`), or a non-recursive single-constructor
    wrapper whose only relevant field is one (`BEq α`, unboxed by Lean to the field), or an
    application of a bound type former (`m α`). Out of fuel or unreadable counts as a closure.
    H3.2-S1b: a non-recursive, index-free, single-constructor structure with ≥ 2 relevant fields
    applied to loose bound variables (`CheckerOps #1`, `Pages #1`, `IdTable #1`) is never unboxed
    by Lean and is always a boxed constructor (`.objPtr`), so it is not a hidden closure.
    H3.2-SIG-C12 (Slice 34): runtime builtin `Array` is never a hidden closure (`Array #k` is
    always a boxed `lean_array_object`); and a single-relevant-field wrapper under binders
    (`singleRelevantCtorFieldUnderBinder?`, e.g. `Jobs #0`) unwraps and recurses within `fuel`,
    rejecting a bare `.bvar _` (`Subtype`, `Id` stay fail-closed; `BEq α` recurses to closure). -/
def isHiddenClosureTypeExprAux (env : Lean.Environment) : Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    let e := e.consumeMData.headBeta
    if isClosureTypeExpr e then true
    else match e.getAppFn with
      | .const declName us =>
        if declName == ``Array then false
        else match env.find? declName with
        | some (.defnInfo dval) =>
          if dval.levelParams.length != us.length then true
          else
            let unfolded := (dval.value.instantiateLevelParams dval.levelParams us).beta e.getAppArgs
            if unfolded.consumeMData.isBVar then true
            else isHiddenClosureTypeExprAux env fuel unfolded
        | some (.inductInfo ival) =>
          if ival.ctors.length == 0 then true
          else if ival.ctors.length != 1 then false
          else if ival.isRec || ival.numIndices != 0 then true
          else match ival.ctors.head?.bind env.find? with
            | some (.ctorInfo cval) =>
              match relevantCtorFieldTypes? env us e.getAppArgs.toList cval with
              | some [] => true
              | some [dom] => isHiddenClosureTypeExprAux env fuel dom
              | some _ => false
              | none =>
                if e.hasLooseBVars && e.getAppNumArgs == ival.numParams then
                  if isMultiFieldBoxedStruct env ival cval then false
                  else match singleRelevantCtorFieldUnderBinder? env us e.getAppArgs.toList ival cval with
                    | some dom' =>
                      if dom'.consumeMData.isBVar then true
                      else isHiddenClosureTypeExprAux env fuel dom'
                    | none => true
                else true
            | _ => true
        | _ => false
      -- `m α` with `m` a bound type former (a monad): a closure for most instances.
      | .bvar _ | .fvar _ | .mvar _ => e.getAppNumArgs > 0
      | _ => false

def isHiddenClosureTypeExpr (env : Lean.Environment) (e : Lean.Expr) : Bool :=
  isHiddenClosureTypeExprAux env 8 e

/-- H3.2-S1 (Slice 14): a boxed-pointer signature slot. Its type lowers to `.objPtr`/`.taggedPtr`
    (never `.tuple`, `.sarray` or a scalar), it is not a function type (`isClosureTypeExpr`: a
    closure slot needs `allowClosures`), not one behind a name (`isHiddenClosureTypeExpr`) and not
    a signed integer. The slot is an opaque `lean_object *`
    that the body may only pass, store, return or RC-manage; every use is still checked by the bridge
    on the LCNF impure types. The type may mention earlier binders (`List α`, `CheckerOps m`): a
    value of such a type is boxed at runtime whatever the instance. -/
def isBoxedSigSlotExpr (env : Lean.Environment) (dom : Lean.Expr) : Bool :=
  let dom := dom.consumeMData
  !isClosureTypeExpr dom && !isHiddenClosureTypeExpr env dom && !isSignedScalarTypeExpr dom &&
    [LNIRType.objPtr, .taggedPtr].contains (lowerImpureType dom (some env))

/-- H3.2-S1D-CLOSURE-SIG (Slice 22): the codomain of a function type, under its own binders, is a
    runtime value: not a sort (a type former) and not a proposition (`exprCodomainIsProp`). -/
def isRelevantClosureCodomain (env : Lean.Environment) (e : Lean.Expr) : Bool :=
  let cod := (stripForallCount 0 e).2.consumeMData.headBeta
  !cod.isSort && !exprCodomainIsProp (some env) cod

/-- H3.2-S1D-CLOSURE-SIG (Slice 22): the classes of a signature slot for closure admission.
    `knownClosure` only on positive evidence; `notClosure` when it is positively something else;
    `unknown` when the evidence is missing (fuel exhausted, unreadable or opaque type). Only
    `knownClosure` admits. -/
inductive ClosureSigClass where
  | knownClosure
  | notClosure
  | unknown
  deriving DecidableEq, Repr, Inhabited

/-- H3.2-S1D-CLOSURE-SIG (Slice 22): fuel-bounded positive-evidence closure classifier. Unlike
    `isHiddenClosureTypeExprAux`, which answers `true` when unsure (fail-safe for the boxed rule),
    this answers `knownClosure` only when the slot is certainly a closure object at runtime:
    - a function type `(x : α) → β` whose codomain is a runtime value (not a sort, not a `Prop`);
    - a definition (matching universe arity) whose unfolding is a known closure within the fuel;
    - a safe, non-recursive, index-free, single-constructor, non-builtin `Type`-valued structure,
      fully applied, with exactly one field, itself a known closure (Lean unboxes it to the field);
    - an application `#k X` of a bound type former (a monadic value: a boxed object in the
      polymorphic code that receives it).
    Fuel exhaustion, opaque/axiom/missing constants, indexed or multi-field inductives and every
    other head give `unknown` or `notClosure`. -/
def closureSigClassAux (env : Lean.Environment) : Nat → Lean.Expr → ClosureSigClass
  | 0, _ => .unknown
  | fuel + 1, e =>
    let e := e.consumeMData.headBeta
    if e.isForall then (if isRelevantClosureCodomain env e then .knownClosure else .notClosure)
    else
      match e.getAppFn with
      | .const declName us =>
        match env.find? declName with
        | some (.defnInfo dval) =>
          if dval.levelParams.length != us.length then .unknown
          else closureSigClassAux env fuel
            ((dval.value.instantiateLevelParams dval.levelParams us).beta e.getAppArgs)
        | some (.inductInfo ival) =>
          if ival.isUnsafe || ival.isRec || ival.numIndices != 0 || ival.ctors.length != 1 ||
              Lean.Compiler.LCNF.isRuntimeBuiltinType ival.name || !isNonPropTypeFormer ival.type ||
              e.getAppNumArgs != ival.numParams || ival.levelParams.length != us.length then
            .notClosure
          else match ival.ctors.head?.bind env.find? with
            | some (.ctorInfo cval) =>
              if cval.numFields != 1 then .notClosure
              else
                let ty := cval.type.instantiateLevelParams cval.levelParams us
                match instantiateInductExprParams e.getAppArgs.toList cval.numParams ty with
                | .forallE _ dom _ _ => closureSigClassAux env fuel dom
                | _ => .unknown
            | _ => .unknown
        | some _ => .unknown
        | none => .unknown
      | .bvar _ => if e.getAppNumArgs > 0 then .knownClosure else .notClosure
      | _ => .unknown

/-- H3.2-S1D-CLOSURE-SIG (Slice 22): the slot is certainly a closure (or a bound-monad value) at
    runtime: `closureSigClassAux` within fuel 8 says `knownClosure`, and the slot's impure type is
    a boxed pointer (`.objPtr`/`.taggedPtr`), never a signed integer, a scalar, a tuple or a slice. -/
def isKnownClosureSigSlotExpr (env : Lean.Environment) (dom : Lean.Expr) : Bool :=
  let dom := dom.consumeMData
  closureSigClassAux env 8 dom == .knownClosure && !isSignedScalarTypeExpr dom &&
    [LNIRType.objPtr, .taggedPtr].contains (lowerImpureType dom (some env))

/-- H3.2-BA-SIG (Slice 27) / Slice 32: a kernel-signature `ByteArray` slot (parameter or return)
    that a hosted Stage 1D declaration keeps as a boxed `lean_object *` (`LeanScalarArray`,
    `m_tag = 248`, safely released by `@lean_native_dec_obj` via `@lean_dec_ref_cold`). Only with
    `allowBoxed` and never on a freestanding embedded target, which keeps its `.sarray .i8` slice. -/
def stage1DByteArrayParamSlot (arch : TargetArch) (dom : Lean.Expr) (allowBoxed _isRet : Bool) : Bool :=
  allowBoxed && !arch.isFreestandingEmbedded && dom.consumeMData.isConstOf ``ByteArray

/-- H3.2-PROP-SIG (Slice 28): a kernel-signature parameter slot whose type is a proposition
    (`exprCodomainIsProp`: `x ≤ y`, `¬ p`, `a = b`, `p ∧ q`, …, including one that mentions earlier
    binders, such as a dependent `hcut : ¬ (x ≤ y)`). Lean erases a proof (impure type `◾`), so it is
    admissible without requiring Stage 1D (`some false`). Only with `allowBoxed` (so the
    `allowBoxed = false` classifier and `declQualifiesForStage1DHeap` are unchanged) and only for a
    parameter (`isRet`). A `Decidable p`, `Bool`, `Sort _` or `Subtype` slot is not a proposition and
    is not affected. -/
def stage1DPropParamSlot (env : Lean.Environment) (dom : Lean.Expr) (allowBoxed isRet : Bool) : Bool :=
  allowBoxed && !isRet && exprCodomainIsProp (some env) dom

/-- H3.2-SIG-C12 (Slice 34): a bare scalar slot under binders (loose bound variables), such as
    fully applied `Decidable p` or an indexed nullary enum (`Sel α`), admitted as `some false`
    under `allowBoxed`. Strictly excludes `.tuple` types (which may depend on outer parameters)
    and never fires when `allowBoxed = false`. -/
def stage1DLooseScalarSlot (env : Lean.Environment) (arch : TargetArch) (dom : Lean.Expr)
    (allowBoxed : Bool) : Bool :=
  allowBoxed &&
    (dom.consumeMData.isAppOfArity ``Decidable 1 || isStage1DBareScalarSlotExpr env arch dom)

/-- H3.1 Slice 5: how a Stage 1D signature slot is classified. `none`: not admissible (closure,
    signed integer, slice, …); `some true`: a heap object that makes the declaration Stage 1D (a
    heap ADT or an opaque boxed object such as `String`); `some false`: admissible without
    requiring Stage 1D (a scalar/tuple, or a runtime `Nat`, which Stage 1B already lowers).
    H3.2-S1: with `allowBoxed`, a slot that is otherwise inadmissible is a heap slot when
    `isBoxedSigSlotExpr` holds, including under binders; the other classes are unchanged.
    H3.2-S1D-CLOSURE-SIG (Slice 22): with both `allowBoxed` and `allowClosures`, a slot that is
    positively a closure (`isKnownClosureSigSlotExpr`: `α → β`, `BEq α`, `m α`, `IO α`) is a heap
    slot too, including under binders. With `allowClosures = false` nothing changes.
    H3.2-PROP-SIG (Slice 28): a proposition parameter (`stage1DPropParamSlot`) is erased
    (`some false`), checked first so that a dependent one (with loose bound variables) is too.
    H3.2-SIG-C12 (Slice 34): under `dom.hasLooseBVars`, `stage1DLooseScalarSlot` admits bare
    scalar slots (`Decidable p`, indexed nullary enums) as `some false` under `allowBoxed`;
    `allowBoxed = false` and `declQualifiesForStage1DHeap` stay unchanged bit-for-bit. -/
def stage1DSigSlotClass (env : Lean.Environment) (arch : TargetArch) (dom : Lean.Expr)
    (allowClosures : Bool := false) (allowBoxed : Bool := false) (isRet : Bool := false) : Option Bool :=
  if stage1DPropParamSlot env dom allowBoxed isRet then some false
  else if dom.hasLooseBVars then
    if allowBoxed && (isBoxedSigSlotExpr env dom || (allowClosures && isKnownClosureSigSlotExpr env dom))
    then some true
    else if stage1DLooseScalarSlot env arch dom allowBoxed then some false
    else none
  else if allowClosures && isClosureTypeExpr dom then some true
  else if isSupportedStage1DHeapAdtExpr env arch dom then some true
  else if ((!dom.consumeMData.isAppOfArity ``Decidable 1 || allowBoxed) && isStage1DHeapFieldExpr env arch dom) ||
          isRuntimeNatTypeExpr dom || isRuntimeIntTypeExpr dom then some false
  else if isStage1DOpaqueObjFieldExpr env dom then some true
  else if allowBoxed && (isBoxedSigSlotExpr env dom || (allowClosures && isKnownClosureSigSlotExpr env dom))
  then some true
  else if stage1DByteArrayParamSlot arch dom allowBoxed isRet then some isRet
  else none

/-- H3.2-C2: `e`, under `depth` binders, is an application of a motive: its head is a bound
    variable whose binder (de Bruijn level) is in `motives`. -/
def isMotiveApp (motives : List Nat) (depth : Nat) (e : Lean.Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .bvar i => i < depth && motives.contains (depth - 1 - i)
  | _ => false

/-- H3.2-C2: `dom`, under `depth` binders, is a `match` alternative `(x : α) → … → motive t`: a
    function type whose result, under its own binders, is a motive application. At runtime it is a
    closure object (impure type `tobj`), never an erased value. -/
def isMotiveAltDomain (motives : List Nat) (depth : Nat) (dom : Lean.Expr) : Bool :=
  let rec go (d : Nat) : Lean.Expr → Bool
    | .forallE _ _ body _ => go (d + 1) body
    | .mdata _ e => go d e
    | e => d > depth && isMotiveApp motives d e
  go depth dom.consumeMData

/-- H3.1 Slice 5: `some hasHeap` when every explicit parameter and the return type of `type` are
    admissible Stage 1D slots (`stage1DSigSlotClass`), `hasHeap` telling whether one of them is a
    heap object; `none` otherwise. H3.2-C2: with `allowClosures`, a `match` alternative (a closure
    returning a motive application, `isMotiveAltDomain`) is a heap closure slot and a motive-typed
    return value is admissible; `motives` holds the de Bruijn levels of erased `α → Sort u` motive
    binders (a bare `Type` binder is not a motive). H3.2-S1: `allowBoxed` is passed to every slot,
    parameters and return alike. -/
def stage1DSignatureClass (env : Lean.Environment) (arch : TargetArch) (type : Lean.Expr)
    (allowClosures : Bool := false) (allowBoxed : Bool := false) : Option Bool :=
  let rec go (hasHeap : Bool) (motives : List Nat) (depth : Nat) : Lean.Expr → Option Bool
    | .forallE _ dom body bi =>
      let motives := if dom.consumeMData.isForall && isErasedMotiveDomain dom then depth :: motives else motives
      if dom.isSort || bi == .instImplicit || bi == .implicit || isErasedMotiveDomain dom then
        go hasHeap motives (depth + 1) body
      else if allowClosures && isMotiveAltDomain motives depth dom then go true motives (depth + 1) body
      else match stage1DSigSlotClass env arch dom allowClosures allowBoxed with
        | some h => go (hasHeap || h) motives (depth + 1) body
        | none => none
    | retExpr =>
      if allowClosures && isMotiveApp motives depth retExpr then some hasHeap
      else (stage1DSigSlotClass env arch retExpr allowClosures allowBoxed (isRet := true)).map (hasHeap || ·)
  go false [] 0 type

def declQualifiesForStage1DHeap (env : Lean.Environment) (declName : Lean.Name) (arch : TargetArch)
    (allowClosures : Bool := false) : Bool :=
  if (Lean.getExportNameFor? env declName).isSome || LeanNative.Runtime.hasForeignImpl env declName then false
  else
    match env.find? declName with
    | none => false
    | some cinfo => stage1DSignatureClass env arch cinfo.type allowClosures == some true

def validateSupportedTypeM (ctx : String) (rawTy : Lean.Expr) (ty : LNIRType) (arch : TargetArch)
    (allowInternalObj : Bool := false) (allowSlice : Bool := false) (allowFloat : Bool := true)
    (allowNat : Bool := false) (allowClosure : Bool := false) (allowInt : Bool := false) :
    Lean.CoreM Unit := do
  -- H3.2-N1: a non-exported `Nat` is the runtime tagged word / `LeanMPZ` object (`.taggedPtr`).
  if allowNat && isRuntimeNatTypeExpr rawTy && ty == .taggedPtr then return
  -- H3.2-INT: so is a non-exported `Int` (small tagged word or signed `LeanMPZ`).
  if allowInt && isRuntimeIntTypeExpr rawTy && ty == .taggedPtr then return
  if allowClosure && isClosureTypeExpr rawTy && ty == .objPtr then return
  if isClosureOrRuntimeNatExpr rawTy && !(allowInternalObj && (rawTy == ImpureType.tobject || rawTy == ImpureType.tagged)) then
    -- H3.2-M1: one message per cause, so the con-leche buckets (`big_nat`, `closure_pap`) are exact.
    if isClosureTypeExpr rawTy then
      Lean.throwError s!"[lean-native] Unsupported {ctx} type `{rawTy}` (function/closure type)"
    else if isRuntimeNatTypeExpr rawTy then
      Lean.throwError s!"[lean-native] Unsupported {ctx} type `{rawTy}` (runtime Nat)"
    else
      Lean.throwError s!"[lean-native] Unsupported {ctx} type `{rawTy}` (runtime Nat or tagged object)"
  if tyContainsUSize ty && !archSupportsUSize arch then
    Lean.throwError s!"[lean-native] Unsupported USize in {ctx} on target `{reprStr arch}`"
  let scalarTupleSliceOk :=
    isSupportedStage1BScalarOrTuple ty arch || (allowFloat && ty == .f64) ||
      (allowSlice && !arch.isWasm && isSupportedSliceType ty)
  if !(scalarTupleSliceOk || (allowInternalObj && (ty == .objPtr || ty == .taggedPtr))) then
    Lean.throwError s!"[lean-native] Unsupported non-scalar {ctx} type `{rawTy}` (lowered as `{reprStr ty}`)"

abbrev RcCtorLayoutSpec := LeanNative.IR.RealLCNFBridge.RcCtorLayoutSpec

def getRcCtorLayoutSpecM (ctorName : Lean.Name) : Lean.CoreM RcCtorLayoutSpec := do
  let env ← getEnv
  let lay ← Lean.Compiler.LCNF.getCtorLayout ctorName
  let scalars := lay.fieldInfo.filterMap fun
    | .scalar _ off irTy => some (off, lowerImpureType irTy (some env))
    | _ => none
  return { ctorName, cidx := lay.ctorInfo.cidx, objSlots := lay.ctorInfo.size, usizeSlots := lay.ctorInfo.usize
           scalarSlots := (List.replicate lay.ctorInfo.usize (none, .usize)) ++
             (scalars.qsort (·.1 < ·.1)).toList.map fun (off, ty) => (some off, ty) }

def checkEnvConstSignatureM (env : Lean.Environment) (declName : Lean.Name) (arch : TargetArch)
    (isExported : Bool) (isStage1D : Bool := !isExported && declQualifiesForStage1DHeap env declName arch)
    (allowClosures : Bool := false) (allowBoxed : Bool := false) : Lean.CoreM Unit := do
  let allowClosure := allowClosures && !isExported
  -- H3.2-S1: `allowBoxed` only reaches the non-exported branch, and only under `isStage1D`.
  let some cinfo := env.find? declName | return ()
  let rec go (idx : Nat) (t : Lean.Expr) : Lean.CoreM Unit := do
    match t with
    | .forallE pName dom body bi =>
      if dom.isSort || bi == .instImplicit || bi == .implicit then
        go idx body
      else if isErasedMotiveDomain dom then
        go (idx + 1) body
      else
        let dTy := lowerImpureType dom (some env)
        if isExported then
          if dom.consumeMData.isAppOfArity ``Decidable 1 then
            Lean.throwError s!"[lean-native] Unsupported non-scalar exported parameter `{pName}` of `{declName}` type `{dom}` (Decidable)"
          validateSupportedTypeM s!"exported parameter `{pName}` of `{declName}`" dom dTy arch false arch.isFreestandingEmbedded false
          if dTy matches (.tuple _) then
            Lean.throwError s!"[lean-native] Unsupported exported tuple parameter `{pName}` in `{declName}`"
        else if !(isStage1D && stage1DSigSlotClass env arch dom allowClosure allowBoxed == some true) then
          validateSupportedTypeM s!"parameter `{pName}` of `{declName}`" dom dTy arch false true true true allowClosure true
        go (idx + 1) body
    | retExpr =>
      if !retExpr.hasLooseBVars then
        let rTy := lowerImpureType retExpr (some env)
        if isExported then
          if retExpr.consumeMData.isAppOfArity ``Decidable 1 then
            Lean.throwError s!"[lean-native] Unsupported non-scalar exported return type of `{declName}` type `{retExpr}` (Decidable)"
          validateSupportedTypeM s!"exported return type of `{declName}`" retExpr rTy arch false false false
          if rTy matches (.tuple _) then
            Lean.throwError s!"[lean-native] Unsupported exported tuple return type in `{declName}`"
        else if !(isStage1D && stage1DSigSlotClass env arch retExpr allowClosure allowBoxed (isRet := true) == some true) then
          validateSupportedTypeM s!"return type of `{declName}`" retExpr rTy arch false false true true allowClosure true
  go 0 cinfo.type

def collectEnvExplicitParamTypes (env : Lean.Environment) (declName : Lean.Name) : List LNIRType :=
  match env.find? declName with
  | none => []
  | some cinfo =>
    let rec go (acc : List LNIRType) (t : Lean.Expr) : List LNIRType :=
      match t with
      | .forallE _ dom body bi =>
        if dom.isSort || bi == .instImplicit || bi == .implicit then go acc body
        -- H3.2-M1: an erased motive keeps its position (`.unit`) so the list stays aligned with
        -- the LCNF parameters, which keep the erased parameter.
        else if isErasedMotiveDomain dom then go (acc ++ [.unit]) body
        else go (acc ++ [lowerImpureType dom (some env)]) body
      | _ => acc
    go [] cinfo.type

def collectDeclExplicitParamTypesM (env : Lean.Environment) (declName : Lean.Name) : Lean.CoreM (List LNIRType) := do
  let fromEnv := collectEnvExplicitParamTypes env declName
  if !fromEnv.isEmpty then return fromEnv
  match ← Lean.Compiler.LCNF.getMonoDecl? declName with
  | some md => return md.params.toList.map (fun p => lowerImpureType p.type (some env))
  | none => return []

end LeanNative.IR
