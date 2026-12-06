import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.ToImpureType
import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.Runtime.NatRuntime
import Std.Data.TreeMap

namespace LeanNative.IR.RealLCNFBridge

open LeanNative.IR

/-!
# Pure Deterministic `Lean.Compiler.LCNF → LNIR` Lowering Core (`RealLCNFBridge.lean`)

Track C4: Factors the deterministic, effect-free core of `Bridge.lean` / `BridgeHelpers.lean`
directly over real upstream `Lean.Compiler.LCNF` ASTs (`LitValue`, `Arg`, `LetValue`, `Alt`,
`Code`, `Decl`). Production `Bridge.lean` and `BridgeHelpers.lean` call these functions directly
(zero model-code gap), and `RealLCNFBridgeProofs.lean` proves end-to-end semantic refinement
against the independent `RealLCNFSemantics` evaluator and `LeanNative.Semantics.evalCode`.

Every recursive definition is a single `def` with an explicit `fuel : Nat` parameter (zero `partial`,
zero mutual well-founded `_mutual`, zero nested `where` / `let rec` recursion).
-/

/-- Canonical `Lean.Name` lookup table with explicit operand width (`LNIRType`).
    Runtime `Nat` is excluded so unbounded integer operations fail closed. -/
def canonicalScalarBinOpTypedTable : List (Lean.Name × LNIRType × BinOp) := [
  (``UInt64.add, .i64, .add), (``UInt64.sub, .i64, .sub), (``UInt64.mul, .i64, .mul), (``UInt64.div, .i64, .div), (``UInt64.mod, .i64, .mod),
  (``UInt64.land, .i64, .bitAnd), (``UInt64.lor, .i64, .bitOr), (``UInt64.xor, .i64, .bitXor), (``UInt64.shiftLeft, .i64, .shl), (``UInt64.shiftRight, .i64, .shr),
  (``UInt64.decEq, .i64, .eq), (`UInt64.beq, .i64, .eq), (``UInt64.decLt, .i64, .lt), (`UInt64.blt, .i64, .lt), (``UInt64.decLe, .i64, .le), (`UInt64.ble, .i64, .le),
  (``UInt32.add, .i32, .add), (``UInt32.sub, .i32, .sub), (``UInt32.mul, .i32, .mul), (``UInt32.div, .i32, .div), (``UInt32.mod, .i32, .mod),
  (``UInt32.land, .i32, .bitAnd), (``UInt32.lor, .i32, .bitOr), (``UInt32.xor, .i32, .bitXor), (``UInt32.shiftLeft, .i32, .shl), (``UInt32.shiftRight, .i32, .shr),
  (``UInt32.decEq, .i32, .eq), (`UInt32.beq, .i32, .eq), (``UInt32.decLt, .i32, .lt), (`UInt32.blt, .i32, .lt), (``UInt32.decLe, .i32, .le), (`UInt32.ble, .i32, .le),
  (``UInt16.add, .i16, .add), (``UInt16.sub, .i16, .sub), (``UInt16.mul, .i16, .mul), (``UInt16.div, .i16, .div), (``UInt16.mod, .i16, .mod),
  (``UInt16.land, .i16, .bitAnd), (``UInt16.lor, .i16, .bitOr), (``UInt16.xor, .i16, .bitXor), (``UInt16.shiftLeft, .i16, .shl), (``UInt16.shiftRight, .i16, .shr),
  (``UInt16.decEq, .i16, .eq), (`UInt16.beq, .i16, .eq), (``UInt16.decLt, .i16, .lt), (`UInt16.blt, .i16, .lt), (``UInt16.decLe, .i16, .le), (`UInt16.ble, .i16, .le),
  (``UInt8.add, .i8, .add), (``UInt8.sub, .i8, .sub), (``UInt8.mul, .i8, .mul), (``UInt8.div, .i8, .div), (``UInt8.mod, .i8, .mod),
  (``UInt8.land, .i8, .bitAnd), (``UInt8.lor, .i8, .bitOr), (``UInt8.xor, .i8, .bitXor), (``UInt8.shiftLeft, .i8, .shl), (``UInt8.shiftRight, .i8, .shr),
  (``UInt8.decEq, .i8, .eq), (`UInt8.beq, .i8, .eq), (``UInt8.decLt, .i8, .lt), (`UInt8.blt, .i8, .lt), (``UInt8.decLe, .i8, .le), (`UInt8.ble, .i8, .le),
  (``USize.add, .usize, .add), (``USize.sub, .usize, .sub), (``USize.mul, .usize, .mul), (``USize.div, .usize, .div), (``USize.mod, .usize, .mod),
  (``USize.land, .usize, .bitAnd), (``USize.lor, .usize, .bitOr), (``USize.xor, .usize, .bitXor), (``USize.shiftLeft, .usize, .shl), (``USize.shiftRight, .usize, .shr),
  (``USize.decEq, .usize, .eq), (`USize.beq, .usize, .eq), (``USize.decLt, .usize, .lt), (`USize.blt, .usize, .lt), (``USize.decLe, .usize, .le), (`USize.ble, .usize, .le)
]

def canonicalScalarBinOpTable : List (Lean.Name × BinOp) :=
  canonicalScalarBinOpTypedTable.map fun (n, _, op) => (n, op)

def lookupCanonicalTypedBinOp? (fnName : Lean.Name) : Option (LNIRType × BinOp) :=
  (canonicalScalarBinOpTypedTable.find? (fun (n, _, _) => n == fnName)).map Prod.snd

def lookupCanonicalBinOp? (fnName : Lean.Name) : Option BinOp :=
  (lookupCanonicalTypedBinOp? fnName).map Prod.snd

def archSupportsUSize (arch : TargetArch) : Bool :=
  match arch with
  | .nvptx64 | .hybridCpuGpu => false
  | _ => true

def archUSizeMask (arch : TargetArch) : UInt64 :=
  if arch.isILP32 then 0xFFFFFFFF else 0xFFFFFFFFFFFFFFFF

def archUSizeShiftMask (arch : TargetArch) : UInt64 :=
  if arch.isILP32 then 31 else 63

def scalarWidthMask? (ty : LNIRType) (arch : TargetArch := .x86_64) : Option UInt64 :=
  match ty with
  | .i8 => some 0xFF
  | .i16 => some 0xFFFF
  | .i32 => some 0xFFFFFFFF
  | .i64 => some 0xFFFFFFFFFFFFFFFF
  | .usize => if archSupportsUSize arch then some (archUSizeMask arch) else none
  | _ => none

def scalarShiftMask? (ty : LNIRType) (arch : TargetArch := .x86_64) : Option UInt64 :=
  match ty with
  | .i8 => some 7
  | .i16 => some 15
  | .i32 => some 31
  | .i64 => some 63
  | .usize => if archSupportsUSize arch then some (archUSizeShiftMask arch) else none
  | _ => none

def isSupportedStage1BScalarType (ty : LNIRType) (arch : TargetArch) : Bool :=
  match ty with
  | .i1 | .i8 | .i16 | .i32 | .i64 | .unit => true
  | .usize => archSupportsUSize arch
  | _ => false

def isFlatUnboxedScalar : LNIRType → Bool
  | .i1 | .i8 | .i16 | .i32 | .i64 | .usize | .u256 | .i256 | .f64 => true
  | _ => false

def isSupportedSliceType : LNIRType → Bool
  | .sarray .i8 | .sarray .f64 => true
  | _ => false

def isUnboxedScalarOrTuple : LNIRType → Bool
  | .tuple fs => !fs.isEmpty && fs.all isFlatUnboxedScalar
  | ty => isFlatUnboxedScalar ty

def isSupportedStage1BScalarOrTuple (ty : LNIRType) (arch : TargetArch) : Bool :=
  if isSupportedStage1BScalarType ty arch then true
  else match ty with
    | .tuple fs => !fs.isEmpty && fs.length ≤ 8 && fs.all (isSupportedStage1BScalarType · arch)
    | _ => false

/-- Kernel-reducible fuel-bounded structural equality on `LNIRType` (`instBEqLNIRType.beq` is
    `opaque` in the Lean kernel because `LNIRType.tuple` is a nested inductive). -/
def lnirTypeEqFuel : Nat → LNIRType → LNIRType → Bool
  | 0, _, _ => false
  | _ + 1, .i1, .i1 => true
  | _ + 1, .i8, .i8 => true
  | _ + 1, .i16, .i16 => true
  | _ + 1, .i32, .i32 => true
  | _ + 1, .i64, .i64 => true
  | _ + 1, .usize, .usize => true
  | _ + 1, .u256, .u256 => true
  | _ + 1, .i256, .i256 => true
  | _ + 1, .f16, .f16 => true
  | _ + 1, .f32, .f32 => true
  | _ + 1, .f64, .f64 => true
  | _ + 1, .objPtr, .objPtr => true
  | _ + 1, .taggedPtr, .taggedPtr => true
  | _ + 1, .storageMap, .storageMap => true
  | _ + 1, .unit, .unit => true
  | fuel + 1, .sarray a, .sarray b => lnirTypeEqFuel fuel a b
  | fuel + 1, .rawPtr a, .rawPtr b => lnirTypeEqFuel fuel a b
  | _, .tuple [], .tuple [] => true
  | fuel + 1, .tuple (a :: as_), .tuple (b :: bs) =>
    lnirTypeEqFuel fuel a b && lnirTypeEqFuel fuel (.tuple as_) (.tuple bs)
  | _, _, _ => false

def lnirTypeEq (a b : LNIRType) : Bool :=
  lnirTypeEqFuel 32 a b

def lnirTypeListEq : List LNIRType → List LNIRType → Bool
  | [], [] => true
  | a :: as_, b :: bs => lnirTypeEq a b && lnirTypeListEq as_ bs
  | _, _ => false

def isHeapPtrType : LNIRType → Bool
  | .objPtr | .taggedPtr => true
  | _ => false

/-- H3.2 Batch 2B (Slice 38, C5): mirrors `LLVM.slotLLVMType ty == "ptr"`: pointer-ABI slot types. -/
def isPtrSlotType : LNIRType → Bool
  | .objPtr | .taggedPtr | .sarray _ | .rawPtr _ | .storageMap => true
  | _ => false

/-- H3.2 Batch 2B (Slice 38, C3): scalar types boxed as heap `lean_ctor_object` cells
    (`UInt64`, `USize`, `Float`, `Float32`), matching `LLVM.heapBoxWidth?` and `BoxedWrapper.boxClsOf`. -/
def isHeapBoxScalarTy : LNIRType → Bool
  | .i64 | .usize | .f64 | .f32 => true
  | _ => false

/-- H3.2 Batch 2B (Slice 38, C3): narrow scalar types boxed inline as tagged pointers
    (`(v << 1) | 1`). On ILP32 targets `.i32` does not fit in 31 bits and is excluded. -/
def isTaggedBoxScalarTy (arch : TargetArch) : LNIRType → Bool
  | .i1 | .i8 | .i16 => true
  | .i32 => !arch.isILP32
  | _ => false

/-- H3.2 Batch 2B (Slice 38, C3): hosted 64-bit CPU targets that may allocate heap-width scalar
    boxes (`i64`, `usize`, `f64`, `f32`). Excludes ILP32, freestanding embedded, and GPU targets. -/
def supportsHeapBoxArch (arch : TargetArch) : Bool :=
  !arch.isILP32 && !arch.isFreestandingEmbedded && arch != .nvptx64 && arch != .hybridCpuGpu

/-- H3.2 Batch 2B (Slice 38, C3): true iff `bty` is a valid `.boxScalar` / `.unboxScalar` class
    on `arch`. -/
def boxScalarClassOk (arch : TargetArch) (bty : LNIRType) : Bool :=
  isTaggedBoxScalarTy arch bty || (supportsHeapBoxArch arch && isHeapBoxScalarTy bty)

/-- H3.2 Batch 2B (Slice 38, C3): exclusive upper bound on nullary constructor `cidx` boxed as a
    tagged immediate (`< 2^62` on 64-bit, `< 2^30` on ILP32). -/
def maxNullaryCidxBound (arch : TargetArch) : Nat :=
  if arch.isILP32 then 2 ^ 30 else 2 ^ 62

/-- H3.2 Batch 2B (Slice 38, C1): nullary constructors eligible for raw-immediate tracking when
    typed as a heap pointer (excludes `Bool.false`/`Bool.true` and `Unit.unit`/`PUnit.unit`). -/
def isBoxableNullaryCtor (ctorName : Lean.Name) : Bool :=
  ctorName != ``Bool.false && ctorName != ``Bool.true &&
  ctorName != ``Unit.unit && ctorName != ``PUnit.unit

/-- Exact primitive names and types only: unsigned narrowing truncates low bits;
    widening masks by `min srcMask dstMask` to clamp any unmasked i64 representation.
    The search is a single fuel-bounded `def` (no `partial`, no mutual recursion) so the
    kernel can case on the concrete primitive pair. -/
def canonicalUIntCastWalk (fuel : Nat) (fnName : Lean.Name) (argTys : List LNIRType) (retTy : LNIRType)
    (arch : TargetArch) (pairs : List (Lean.Name × LNIRType × UInt64 × Lean.Name × String × LNIRType × UInt64)) :
    Option UInt64 :=
  match fuel, pairs with
  | 0, _ | _, [] => none
  | fuel + 1, (src, srcTy, srcMask, dst, toSuffix, dstTy, dstMask) :: rest =>
    if src != dst && fnName == Lean.Name.str src toSuffix &&
        lnirTypeListEq argTys [srcTy] && lnirTypeEq retTy dstTy then
      some (min srcMask dstMask)
    else
      canonicalUIntCastWalk fuel fnName argTys retTy arch rest

def canonicalUIntCastMask? (fnName : Lean.Name) (argTys : List LNIRType) (retTy : LNIRType)
    (arch : TargetArch := .x86_64) : Option UInt64 :=
  let types : List (Lean.Name × String × LNIRType × UInt64) :=
    [(``UInt8, "toUInt8", .i8, 255), (``UInt16, "toUInt16", .i16, 65535),
     (``UInt32, "toUInt32", .i32, 4294967295), (``UInt64, "toUInt64", .i64, 18446744073709551615)] ++
    (if archSupportsUSize arch then [(``USize, "toUSize", .usize, archUSizeMask arch)] else [])
  canonicalUIntCastWalk 64 fnName argTys retTy arch
    (types.flatMap fun (src, _, srcTy, srcMask) =>
      types.map fun (dst, toSuffix, dstTy, dstMask) => (src, srcTy, srcMask, dst, toSuffix, dstTy, dstMask))

/-- Lower a canonical binary scalar primitive to a pure width-masked `ScalarExpr`. -/
def lowerScalarIntrinsicExpr? (op : BinOp) (lhs rhs : VarId) (operandTy retTy : LNIRType)
    (arch : TargetArch) : Option ScalarExpr := do
  if (lnirTypeEq operandTy .usize || lnirTypeEq retTy .usize) && !archSupportsUSize arch then none else
  let wrapBool (cmp : ScalarExpr) : Option ScalarExpr :=
    if lnirTypeEq retTy .i1 then some cmp
    else if lnirTypeEq retTy .i8 then some (.select cmp (.constU64 1) (.constU64 0))
    else none
  if lnirTypeEq operandTy .i1 then
    let bL : ScalarExpr := .var lhs
    let bR : ScalarExpr := .var rhs
    match op with
    | .bitAnd => wrapBool (.select bL bR (.constBool false))
    | .bitOr  => wrapBool (.select bL (.constBool true) bR)
    | .bitXor => wrapBool (.unaryOp .not (.binOp .eq bL bR))
    | .eq     => wrapBool (.binOp .eq bL bR)
    | _       => none
  else
    let mask ← scalarWidthMask? operandTy arch
    let sMask ← scalarShiftMask? operandTy arch
    let lMasked : ScalarExpr := if mask == 0xFFFFFFFFFFFFFFFF then .var lhs else .binOp .bitAnd (.var lhs) (.constU64 mask)
    let rMasked : ScalarExpr := if mask == 0xFFFFFFFFFFFFFFFF then .var rhs else .binOp .bitAnd (.var rhs) (.constU64 mask)
    match op with
    | .add | .sub | .mul =>
      if !lnirTypeEq retTy operandTy then none
      else
        let raw := ScalarExpr.binOp op lMasked rMasked
        some (if mask == 0xFFFFFFFFFFFFFFFF then raw else .binOp .bitAnd raw (.constU64 mask))
    | .div =>
      if !lnirTypeEq retTy operandTy then none
      else some (.select (.binOp .eq rMasked (.constU64 0)) (.constU64 0) (.binOp .div lMasked rMasked))
    | .mod =>
      if !lnirTypeEq retTy operandTy then none
      else some (.select (.binOp .eq rMasked (.constU64 0)) lMasked (.binOp .mod lMasked rMasked))
    | .bitAnd | .bitOr | .bitXor =>
      if !lnirTypeEq retTy operandTy then none
      else
        let raw := ScalarExpr.binOp op lMasked rMasked
        some (if mask == 0xFFFFFFFFFFFFFFFF then raw else .binOp .bitAnd raw (.constU64 mask))
    | .shl =>
      if !lnirTypeEq retTy operandTy then none
      else
        let shAmt : ScalarExpr := if sMask == 63 then rMasked else .binOp .bitAnd rMasked (.constU64 sMask)
        let raw := ScalarExpr.binOp .shl lMasked shAmt
        some (if mask == 0xFFFFFFFFFFFFFFFF then raw else .binOp .bitAnd raw (.constU64 mask))
    | .shr =>
      if !lnirTypeEq retTy operandTy then none
      else
        let shAmt : ScalarExpr := if sMask == 63 then rMasked else .binOp .bitAnd rMasked (.constU64 sMask)
        some (.binOp .shr lMasked shAmt)
    | .eq | .lt | .le =>
      wrapBool (.binOp op lMasked rMasked)
    | _ => none

/-- Lower a canonical boolean binary primitive (`Bool.and`, `Bool.or`, `Bool.xor`, `Bool.beq`, `Bool.bne`, `bne`). -/
def lowerBoolBinIntrinsic? (fnName : Lean.Name) (lhs rhs : VarId) (argTys : List LNIRType)
    (retTy : LNIRType) : Option LNIRExpr := do
  let toCond (v : VarId) (t : LNIRType) : Option ScalarExpr :=
    if lnirTypeEq t .i1 then some (.var v)
    else if lnirTypeEq t .i8 then some (.unaryOp .not (.binOp .eq (.binOp .bitAnd (.var v) (.constU64 1)) (.constU64 0)))
    else none
  let wrapOut (bExpr : ScalarExpr) : Option LNIRExpr :=
    if lnirTypeEq retTy .i1 then some (.scalar bExpr)
    else if lnirTypeEq retTy .i8 then some (.scalar (.select bExpr (.constU64 1) (.constU64 0)))
    else none
  let [tL, tR] := argTys | none
  let cL ← toCond lhs tL
  let cR ← toCond rhs tR
  if fnName == ``Bool.and then wrapOut (.select cL cR (.constBool false))
  else if fnName == ``Bool.or then wrapOut (.select cL (.constBool true) cR)
  else if fnName == ``Bool.xor || fnName == `Bool.bne || fnName == `bne then wrapOut (.unaryOp .not (.binOp .eq cL cR))
  else if fnName == ``Bool.beq then wrapOut (.binOp .eq cL cR)
  else none

/-- Lower a canonical unary scalar/boolean primitive (`Bool.not`, `Bool.toUInt*`, `UInt*.complement`, `UInt*.neg`). -/
def lowerUnaryScalarIntrinsic? (fnName : Lean.Name) (arg : VarId) (argTys : List LNIRType)
    (retTy : LNIRType) (arch : TargetArch) : Option LNIRExpr :=
  match argTys with
  | [srcTy] =>
    if fnName == ``Bool.not then
      if lnirTypeEq srcTy .i1 && lnirTypeEq retTy .i1 then
        some (.scalar (.unaryOp .not (.var arg)))
      else if lnirTypeEq srcTy .i8 && lnirTypeEq retTy .i8 then
        let isZero := ScalarExpr.binOp .eq (.binOp .bitAnd (.var arg) (.constU64 1)) (.constU64 0)
        some (.scalar (.select isZero (.constU64 1) (.constU64 0)))
      else none
    else if fnName == ``Bool.toUInt8 || fnName == ``Bool.toUInt16 ||
            fnName == ``Bool.toUInt32 || fnName == ``Bool.toUInt64 || fnName == ``Bool.toUSize then
      let expectedRet : LNIRType :=
        if fnName == ``Bool.toUInt8 then .i8
        else if fnName == ``Bool.toUInt16 then .i16
        else if fnName == ``Bool.toUInt32 then .i32
        else if fnName == ``Bool.toUInt64 then .i64
        else .usize
      if !((lnirTypeEq srcTy .i1 || lnirTypeEq srcTy .i8) && lnirTypeEq retTy expectedRet && isSupportedStage1BScalarType expectedRet arch) then none
      else if lnirTypeEq srcTy .i1 then
        some (.scalar (.select (.var arg) (.constU64 1) (.constU64 0)))
      else
        some (.scalar (.binOp .bitAnd (.var arg) (.constU64 1)))
  else
    let spec? : Option (LNIRType × Bool) :=
      if fnName == ``UInt8.complement then some (.i8, false)
      else if fnName == ``UInt16.complement then some (.i16, false)
      else if fnName == ``UInt32.complement then some (.i32, false)
      else if fnName == ``UInt64.complement then some (.i64, false)
      else if fnName == ``USize.complement then some (.usize, false)
      else if fnName == ``UInt8.neg then some (.i8, true)
      else if fnName == ``UInt16.neg then some (.i16, true)
      else if fnName == ``UInt32.neg then some (.i32, true)
      else if fnName == ``UInt64.neg then some (.i64, true)
      else if fnName == ``USize.neg then some (.usize, true)
      else none
    match spec? with
    | none => none
    | some (expectedTy, isNeg) =>
      if !(lnirTypeEq srcTy expectedTy && lnirTypeEq retTy expectedTy) then none
      else match scalarWidthMask? expectedTy arch with
        | none => none
        | some mask =>
          let raw := if isNeg then ScalarExpr.binOp .sub (.constU64 0) (.var arg) else ScalarExpr.unaryOp .not (.var arg)
          some (.scalar (if mask == 0xFFFFFFFFFFFFFFFF then raw else .binOp .bitAnd raw (.constU64 mask)))
  | _ => none

/-- Strip erased `.unit` proof arguments (such as `h : i.toNat < a.size` on `ByteArray.uget` / `FloatArray.uget`)
    while failing closed on mismatched `(argVars, argTys)` list lengths. -/
def stripErasedSliceArgs? : List VarId → List LNIRType → Option (List VarId × List LNIRType)
  | [], [] => some ([], [])
  | v :: vs, t :: ts =>
    match stripErasedSliceArgs? vs ts with
    | some (vs', ts') =>
      some (if lnirTypeEq t .unit then (vs', ts') else (v :: vs', t :: ts'))
    | none => none
  | _, _ => none

/-- Pure canonical zero-copy `ByteArray` / `FloatArray` length & proof-indexed element intrinsic lowering:
    - `ByteArray.usize` (`[.sarray .i8] -> .usize/.i64`) → `.sarrayLen arr`
    - `FloatArray.usize` (`[.sarray .f64] -> .usize/.i64`) → `.sarrayLen arr`
    - `ByteArray.uget` (`[.sarray .i8, idxScalar, (.unit)*] -> .i8`) → `.sarrayGet arr idx .i8`
    - `FloatArray.uget` (`[.sarray .f64, idxScalar, (.unit)*] -> .f64`) → `.sarrayGet arr idx .f64`
    Strictly requires non-local canonical declarations and typed `.sarray` arguments (`fail closed` on heap `.objPtr`,
    `Nat`-returning `size`, or panicking `get!`). -/
def lowerSliceIntrinsicPure? (fnName : Lean.Name) (argVars : List VarId)
    (retTy : LNIRType) (argTys : List LNIRType := []) (isLocal : Bool := false)
    (arch : TargetArch := .x86_64) : Option LNIRExpr :=
  if isLocal || arch.isWasm then none
  else
    let validLenRet : Bool :=
      lnirTypeEq retTy .i64 || (lnirTypeEq retTy .usize && archSupportsUSize arch)
    let validIdxArg (t : LNIRType) : Bool :=
      lnirTypeEq t .i64 || (lnirTypeEq t .usize && archSupportsUSize arch)
    match stripErasedSliceArgs? argVars argTys with
    | some ([arrVar], [.sarray elemTy]) =>
      if ((fnName == ``ByteArray.usize && lnirTypeEq elemTy .i8) ||
          (fnName == ``FloatArray.usize && lnirTypeEq elemTy .f64)) && validLenRet then
        some (.sarrayLen arrVar)
      else
        none
    | some ([arrVar, idxVar], [.sarray elemTy, idxTy]) =>
      if !validIdxArg idxTy then none
      else if (fnName == ``ByteArray.uget && lnirTypeEq elemTy .i8 && lnirTypeEq retTy .i8) ||
              (fnName == ``FloatArray.uget && lnirTypeEq elemTy .f64 && lnirTypeEq retTy .f64) ||
              (arch.isFreestandingEmbedded && fnName == ``ByteArray.get! && lnirTypeEq elemTy .i8 && lnirTypeEq retTy .i8) then
        some (.sarrayGet arrVar idxVar elemTy)
      else
        none
    | _ => none

/-- Pure canonical intrinsic lowering (shared verbatim by `Bridge.tryLowerIntrinsicCall`). -/
def lowerCanonicalIntrinsicPure? (fnName : Lean.Name) (argVars : List VarId)
    (retTy : LNIRType) (argTys : List LNIRType := []) (isLocal : Bool := false)
    (arch : TargetArch := .x86_64) (gfSimd : List (Lean.Name × BinOp) := []) : Option LNIRExpr :=
  if isLocal then none
  else match argVars with
  | [lhs, rhs] =>
    match (gfSimd.find? (fun (n, _) => n == fnName)).map Prod.snd with
    | some op =>
      if lnirTypeEq retTy .i64 && (argTys.isEmpty || lnirTypeListEq argTys [.i64, .i64]) then
        some (.scalar (.binOp op (.var lhs) (.var rhs)))
      else none
    | none =>
      match lookupCanonicalTypedBinOp? fnName with
      | some (opTy, op) =>
        if !lnirTypeListEq argTys [opTy, opTy] then none
        else .scalar <$> lowerScalarIntrinsicExpr? op lhs rhs opTy retTy arch
      | none => lowerBoolBinIntrinsic? fnName lhs rhs argTys retTy
  | [arg] =>
    match canonicalUIntCastMask? fnName argTys retTy arch with
    | some effMask => some (.scalar (.binOp .bitAnd (.var arg) (.constU64 effMask)))
    | none => lowerUnaryScalarIntrinsic? fnName arg argTys retTy arch
  | _ => none

/-- Pure deterministic literal lowering (returns `Except String LNIRExpr` with exact production error messages). -/
def lowerLitValuePure (lit : Lean.Compiler.LCNF.LitValue) (retTy : LNIRType := .i64)
    (arch : TargetArch := .x86_64) (allowInternalObj : Bool := false) : Except String LNIRExpr := do
  if lnirTypeEq retTy .usize && !archSupportsUSize arch then
    throw s!"[lean-native] Unsupported USize literal on target `{reprStr arch}`"
  let raw : UInt64 ← match lit with
    | .nat n =>
      if lnirTypeEq retTy .taggedPtr || lnirTypeEq retTy .objPtr then
        if !allowInternalObj then
          throw "[lean-native] Unsupported runtime Nat literal"
        if decide (n ≤ LeanNative.Runtime.maxSmallNat arch) then
          pure (LeanNative.Runtime.tagSmallWord n)
        else
          throw "[lean-native] internal bridge error: big Nat literal outside the let step"
      else
        let m := (scalarWidthMask? retTy arch).getD 0xFFFFFFFFFFFFFFFF
        pure ((n % (2 ^ 64)).toUInt64 &&& m)
    | .uint8 v => pure v.toUInt64
    | .uint16 v => pure v.toUInt64
    | .uint32 v => pure v.toUInt64
    | .uint64 v => pure v
    | .usize v =>
      if !archSupportsUSize arch then
        throw s!"[lean-native] Unsupported USize literal on target `{reprStr arch}`"
      pure (v &&& archUSizeMask arch)
    | .str _ => throw "[lean-native] unsupported string literal"
  let masked := match scalarWidthMask? retTy arch with
    | some m => raw &&& m
    | none => raw
  if lnirTypeEq retTy .i1 then
    return .scalar (.constBool (masked != 0))
  return .scalar (.constU64 masked)

/-- Pure tag-branch lowering (`Bool` swaps `cidx == 0` / `cidx == 1`; numeric tags emit `cmpVar := (condVar == cidx)`). -/
def lowerTagBranchPure (condVar : VarId) (condTy : LNIRType) (cidx : Nat) (isBool : Bool)
    (cmpVar : VarId) (yes no : LNIRCode) : LNIRCode × Bool :=
  if isBool || lnirTypeEq condTy .i1 then
    (if cidx == 0 then .ite condVar no yes else if cidx == 1 then .ite condVar yes no else no, false)
  else
    (.letBind cmpVar .i1 (.scalar (.binOp .eq (.var condVar) (.constU64 cidx.toUInt64))) (.ite cmpVar yes no), true)

/-- A `cases` dispatching on a `Bool`: its type is `Bool`, or (H3.1, Stage 1D heap path only) its
    alternatives are `Bool` constructors, as in stock Lean's reset/reuse expansion, which types the
    `isShared` flag `UInt8`. Off the heap path, `Bool`-alt cases on a `UInt8` scrutinee keep the
    numeric-tag lowering (`cmp := cond == cidx`), which the scalar if-conversion pipeline expects. -/
def casesOnBool {pu} (allowHeap : Bool) (c : Lean.Compiler.LCNF.Cases pu) : Bool :=
  c.typeName == ``Bool || allowHeap && c.alts.any fun
    | .ctorAlt info _ _ => info.name == ``Bool.false || info.name == ``Bool.true
    | .alt n _ _ _ => n == ``Bool.false || n == ``Bool.true
    | .default _ => false

/-- Order `cases` alternatives so all constructor branches precede `.default`, matching Lean LCNF dispatch. -/
def orderAltsPure {pu} (alts : List (Lean.Compiler.LCNF.Alt pu)) : List (Lean.Compiler.LCNF.Alt pu) :=
  alts.filter (fun | .default _ => false | _ => true) ++ alts.filter (fun | .default _ => true | _ => false)

/-- Structural `Lean.Level` equality. `Level.beq` is `opaque`, so `==` on levels has no kernel value. -/
def levelStructEq : Lean.Level → Lean.Level → Bool
  | .zero, .zero => true
  | .succ u, .succ v => levelStructEq u v
  | .max u₁ u₂, .max v₁ v₂ | .imax u₁ u₂, .imax v₁ v₂ => levelStructEq u₁ v₁ && levelStructEq u₂ v₂
  | .param a, .param b => a == b
  | .mvar a, .mvar b => a == b
  | _, _ => false

def levelsStructEq : List Lean.Level → List Lean.Level → Bool
  | [], [] => true
  | u :: us, v :: vs => levelStructEq u v && levelsStructEq us vs
  | _, _ => false

/-- Computable structural `Lean.Expr` equality, used for every type comparison in the lowerer and in
    `RealLCNFSemantics`. `Expr.eqv` (`==`) is `opaque`, so a type decided by it has no kernel value.
    Like `Expr.eqv`, binder names and annotations are ignored; `mdata` payloads are ignored too. -/
def exprStructEq : Lean.Expr → Lean.Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar a, .fvar b => a == b
  | .mvar a, .mvar b => a == b
  | .sort u, .sort v => levelStructEq u v
  | .const n us, .const m vs => n == m && levelsStructEq us vs
  | .app f a, .app g b => exprStructEq f g && exprStructEq a b
  | .lam _ t b _, .lam _ t' b' _ | .forallE _ t b _, .forallE _ t' b' _ =>
    exprStructEq t t' && exprStructEq b b'
  | .letE _ t v b _, .letE _ t' v' b' _ => exprStructEq t t' && exprStructEq v v' && exprStructEq b b'
  | .lit l, .lit l' => l == l'
  | .mdata _ e, .mdata _ e' => exprStructEq e e'
  | .proj s i e, .proj s' i' e' => s == s' && i == i' && exprStructEq e e'
  | _, _ => false

/-- Pure lowering of non-tuple atomic `Lean.Compiler.LCNF.ImpureType` and ground scalar `Lean.Expr` types. -/
def lowerAtomicImpureType (e : Lean.Expr) : LNIRType :=
  if exprStructEq e Lean.Compiler.LCNF.ImpureType.uint8 then .i8
  else if exprStructEq e Lean.Compiler.LCNF.ImpureType.uint16 then .i16
  else if exprStructEq e Lean.Compiler.LCNF.ImpureType.uint32 then .i32
  else if exprStructEq e Lean.Compiler.LCNF.ImpureType.uint64 then .i64
  else if exprStructEq e Lean.Compiler.LCNF.ImpureType.usize then .usize
  else if exprStructEq e Lean.Compiler.LCNF.ImpureType.float32 then .f32
  else if exprStructEq e Lean.Compiler.LCNF.ImpureType.float then .f64
  else if exprStructEq e Lean.Compiler.LCNF.ImpureType.object then .objPtr
  else if exprStructEq e Lean.Compiler.LCNF.ImpureType.tagged || exprStructEq e Lean.Compiler.LCNF.ImpureType.tobject then .taggedPtr
  else if exprStructEq e Lean.Compiler.LCNF.ImpureType.erased || exprStructEq e Lean.Compiler.LCNF.ImpureType.void then .unit
  else match e.getAppFn with
    | .const declName _ =>
      if declName == ``UInt8 then .i8
      else if declName == ``UInt16 then .i16
      else if declName == ``UInt32 then .i32
      else if declName == ``UInt64 then .i64
      else if declName == ``USize then .usize
      else if declName == ``Bool then .i1
      else if declName == ``Unit || declName == ``PUnit || declName == ``lcErased || declName == ``lcVoid then .unit
      else .objPtr
    | _ => .objPtr

/-- Pure lowering of standard `Lean.Compiler.LCNF.ImpureType` and ground scalar/pair `Lean.Expr` types. -/
def lowerGroundImpureType (e : Lean.Expr) : LNIRType :=
  let t0 := lowerAtomicImpureType e
  if !lnirTypeEq t0 .objPtr || exprStructEq e Lean.Compiler.LCNF.ImpureType.object then t0
  else match e.getAppFn with
    | .const declName _ =>
      if declName == ``Prod || declName == ``MProd || declName == ``PProd then
        match e.getAppArgs[0]?, e.getAppArgs[1]? with
        | some a, some b =>
          let ta := lowerAtomicImpureType a
          let tb := lowerAtomicImpureType b
          if isFlatUnboxedScalar ta && isFlatUnboxedScalar tb then .tuple [ta, tb] else .objPtr
        | _, _ => .objPtr
      else .objPtr
    | _ => .objPtr

/-- HEAPOBJ_CONTRACT C1.2 constructor layout specification (shared between `RealLCNFBridge` and `BridgeHelpers`). -/
structure RcCtorLayoutSpec where
  ctorName    : Lean.Name := .anonymous
  cidx        : Nat := 0
  objSlots    : Nat := 0
  usizeSlots  : Nat := 0
  scalarSlots : List (Option Nat × LNIRType) := []
  deriving Inhabited, Repr

/-- `uproj i` / `uset i`: `usize` slot `i - objSlots` (C1.2: `lean_ctor_get_usize(o, n + k)`). -/
def RcCtorLayoutSpec.usizeSlot? (spec : RcCtorLayoutSpec) (i : Nat) : Option (Nat × LNIRType) :=
  if spec.objSlots ≤ i && i - spec.objSlots < spec.usizeSlots then some (i - spec.objSlots, .usize) else none

/-- `sproj n off` / `sset n off`: scalar slot at byte offset `off` (C1.2: requires `n = objSlots + usizeSlots`). -/
def RcCtorLayoutSpec.scalarSlot? (spec : RcCtorLayoutSpec) (n off : Nat) : Option (Nat × LNIRType) :=
  if n != spec.objSlots + spec.usizeSlots then none
  else (spec.scalarSlots.zipIdx.find? (·.1.1 == some off)).map fun ((_, ty), i) => (i, ty)

/-- Pure read-only lowering context over real `Lean.Compiler.LCNF` declarations. -/
structure RealBridgeCtx where
  arch             : TargetArch := .x86_64
  allowStage1DHeap : Bool := false
  ctorLayouts      : List (Lean.Name × RcCtorLayoutSpec) := []
  nullaryCtors     : List (Lean.Name × Nat) := []
  tupleStructCtors : List (Lean.Name × Nat) := []
  ctorSiblings     : List (Lean.Name × Nat × Lean.Name) := []
  typeOverrides    : List (Lean.Expr × LNIRType) := []
  paramTypeMap     : List (Lean.FVarId × LNIRType) := []
  localCallees     : List (Lean.Name × String) := []
  gfSimdIntrinsics : List (Lean.Name × BinOp) := []
  knownFVarCtors   : List (Lean.FVarId × Lean.Name) := []
  erasedDropCallees : List Lean.Name := []
  /-- H3.2-C1a: lower `pap` and higher-order `fvar` calls through the closure runtime shims. -/
  allowClosures    : Bool := false
  /-- H3.2-C1a: `pap` targets `(fn, funId, arity)` with a known impure arity. -/
  papTargets       : List (Lean.Name × Nat × Nat) := []
  /-- H3.2 Batch 2B (Slice 38, C2 + C4): per-callee parameter ABI `(isPtrAbi, isBorrowed)` aligned
      with `localCallArgs ctx fnName args`. Drives box-at-escape on `ptr`-ABI arguments and
      post-call `decRef` for borrowed (`@&`) heap-width boxes. -/
  calleeParamAbi   : List (Lean.Name × List (Bool × Bool)) := []
  /-- H3.2 Batch 2B (Slice 38, C2): true when the enclosing declaration returns a heap pointer
      (`ptr` ABI), so a returning `rawImm` variable is boxed via `.boxScalar` at `.return`. -/
  retIsHeapPtr     : Bool := false
  deriving Inhabited

def RealBridgeCtx.findLayout? (ctx : RealBridgeCtx) (ctorName : Lean.Name) : Option RcCtorLayoutSpec :=
  (ctx.ctorLayouts.find? (fun (n, _) => n == ctorName)).map Prod.snd

def RealBridgeCtx.findNullaryCtor? (ctx : RealBridgeCtx) (ctorName : Lean.Name) : Option Nat :=
  (ctx.nullaryCtors.find? (fun (n, _) => n == ctorName)).map Prod.snd

def RealBridgeCtx.findTupleArity? (ctx : RealBridgeCtx) (ctorName : Lean.Name) : Option Nat :=
  if ctorName == ``Prod.mk || ctorName == ``MProd.mk || ctorName == ``PProd.mk then some 2
  else (ctx.tupleStructCtors.find? (fun (n, _) => n == ctorName)).map Prod.snd

def RealBridgeCtx.findSiblingCtor? (ctx : RealBridgeCtx) (curCtor : Lean.Name) (cidx : Nat) : Option Lean.Name :=
  (ctx.ctorSiblings.find? (fun (c, i, _) => c == curCtor && i == cidx)).map fun (_, _, n) => n

def RealBridgeCtx.hasSiblingEntry (ctx : RealBridgeCtx) (curCtor : Lean.Name) : Bool :=
  ctx.ctorSiblings.any (fun (c, _, _) => c == curCtor)

/-- H3.2-C12-SHARED: two C1.2 layouts with the same object, `usize` and scalar slots. -/
def RcCtorLayoutSpec.sameShape (a b : RcCtorLayoutSpec) : Bool :=
  a.objSlots == b.objSlots && a.usizeSlots == b.usizeSlots && a.scalarSlots == b.scalarSlots

/-- All constructors of the inductive type of the seed constructor `c` (`ctorSiblings`). -/
def RealBridgeCtx.ctorSiblingsOf (ctx : RealBridgeCtx) (c : Lean.Name) : List Lean.Name :=
  (ctx.ctorSiblings.filter (fun (s, _, _) => s == c)).map fun (_, _, n) => n

/-- H3.2-C12-SHARED & Batch 2C (Slice 40A): the constructor a catch-all `.default` branch may
    assume for a heap scrutinee that the earlier `.ctorAlt` alternatives `excl` ruled out.
    Applies when `known? = none` or when `known? = some k` and `excl.contains k` (a dead default
    branch or nested `cases` whose earlier outer `sharedDefaultCtor?` representative `k` was ruled
    out); when `known? = some k` and `k ∉ excl`, stays `none` so `k` is preserved. Returns the
    first remaining sibling iff every remaining sibling has a C1.2 layout of the same shape;
    otherwise `none` (fail-closed). -/
def RealBridgeCtx.sharedDefaultCtor? (ctx : RealBridgeCtx) (known? : Option Lean.Name)
    (excl : List Lean.Name) : Option Lean.Name :=
  let allowRefine := match known? with
    | none => true
    | some k => excl.contains k
  if !allowRefine then none
  else match excl with
  | [] => none
  | first :: _ =>
    match (ctx.ctorSiblingsOf first).filter (fun s => !excl.contains s) with
    | [] => none
    | r :: rs =>
      match ctx.findLayout? r with
      | none => none
      | some spec =>
        if rs.all (fun s => match ctx.findLayout? s with
            | some sp => sp.sameShape spec
            | none => false) then some r
        else none

def RealBridgeCtx.findLocalCallee? (ctx : RealBridgeCtx) (fnName : Lean.Name) : Option String :=
  (ctx.localCallees.find? (fun (n, _) => n == fnName)).map Prod.snd

/-- H3.2-A1: a runtime-shim callee whose `lean.h` entry takes only the runtime arguments. -/
def RealBridgeCtx.dropsErasedArgs (ctx : RealBridgeCtx) (fnName : Lean.Name) : Bool :=
  ctx.erasedDropCallees.contains fnName

/-- A runtime (non-erased, non-type) call argument. -/
def isRuntimeArg : Lean.Compiler.LCNF.Arg .impure → Bool
  | .fvar _ => true
  | .erased | .type .. => false

/-- The arguments a local `.fap` passes: all of them, or (for an `erasedDropCallees` runtime shim)
    only the runtime ones, the arity of the `lean.h` entry. -/
def localCallArgs (ctx : RealBridgeCtx) (fnName : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) : List (Lean.Compiler.LCNF.Arg .impure) :=
  if ctx.dropsErasedArgs fnName then args.filter isRuntimeArg else args

/-- H3.2-C1a: synthetic local-callee name of `lean_apply_n` (never an LCNF constant). -/
def closureApplyCallee (n : Nat) : Lean.Name := .num `_lean_native.closure.apply n

/-- H3.2-C1a: synthetic local-callee name of `lean_alloc_closure`. -/
def closureAllocCallee : Lean.Name := `_lean_native.closure.alloc

/-- H3.2-C1a: synthetic local-callee name of `lean_closure_set`. -/
def closureSetCallee : Lean.Name := `_lean_native.closure.set

/-- H3.2-C1a: `(funId, arity)` of an admitted `pap` target. -/
def RealBridgeCtx.findPapTarget? (ctx : RealBridgeCtx) (fn : Lean.Name) : Option (Nat × Nat) :=
  (ctx.papTargets.find? (fun (n, _, _) => n == fn)).map fun (_, i, a) => (i, a)

/-- H3.2 Batch 2B (Slice 38, C2 + C4): lookup per-parameter `(isPtrAbi, isBorrowed)` ABI for `fn`. -/
def RealBridgeCtx.findCalleeParamAbi? (ctx : RealBridgeCtx) (fn : Lean.Name) : Option (List (Bool × Bool)) :=
  (ctx.calleeParamAbi.find? (fun (n, _) => n == fn)).map Prod.snd

/-- H3.2 Batch 2B (Slice 38, C4): true iff `ctx.calleeParamAbi` contains any borrowed `ptr`-ABI
    parameter (which emits post-call `.decRef b 1` when a heap-width `.box` escapes to it). -/
def RealBridgeCtx.hasBorrowedPtrAbi (ctx : RealBridgeCtx) : Bool :=
  ctx.calleeParamAbi.any fun (_, ps) => ps.any fun (isPtr, isBor) => isPtr && isBor

def RealBridgeCtx.findGfSimd? (ctx : RealBridgeCtx) (fnName : Lean.Name) : Option BinOp :=
  (ctx.gfSimdIntrinsics.find? (fun (n, _) => n == fnName)).map Prod.snd

def RealBridgeCtx.findKnownFVarCtor? (ctx : RealBridgeCtx) (fvarId : Lean.FVarId) : Option Lean.Name :=
  (ctx.knownFVarCtors.find? (fun (f, _) => f == fvarId)).map Prod.snd

def lowerGroundImpureTypeWith (ctx : RealBridgeCtx) (e : Lean.Expr) : LNIRType :=
  match ctx.typeOverrides.find? (fun (ex, _) => exprStructEq ex e) with
  | some (_, ty) => ty
  | none => lowerGroundImpureType e

def RealBridgeCtx.lowerParamType (ctx : RealBridgeCtx) (p : Lean.Compiler.LCNF.Param .impure) : LNIRType :=
  match ctx.paramTypeMap.find? (fun (f, _) => f == p.fvarId) with
  | some (_, ty) => ty
  | none => lowerGroundImpureTypeWith ctx p.type

/-- Pure deterministic state for lowering real `Lean.Compiler.LCNF.Code .impure` to `LNIRCode`.
    Uses association lists so proofs over variable interning and fresh SSA allocation are elementary. -/
structure RealBridgeState where
  fvarMap    : List (Lean.FVarId × VarId) := []
  varTypes   : Std.TreeMap VarId LNIRType := {}
  activeCtor : List (VarId × Lean.Name) := []
  jpDecls    : List (Lean.FVarId × List (Lean.Compiler.LCNF.Param .impure) × Lean.Compiler.LCNF.Code .impure) := []
  nextVarId  : VarId := 0
  /-- H3.2-C12-SHARED: constructors ruled out for a heap scrutinee by the `.ctorAlt`s already
      failed on the current path. -/
  excluded   : List (VarId × List Lean.Name) := []
  /-- H3.2 Batch 2B (Slice 38, C1): raw immediate / unboxed-`.box` variables that must be boxed
      via `.boxScalar` ONLY at pointer-ABI escape sites (`vid ↦ boxClassTy`). -/
  rawImm     : List (VarId × LNIRType) := []
  /-- H3.2 Batch 2B (Slice 38, C2): true when the current declaration returns a heap pointer. -/
  retIsHeapPtr : Bool := false
  deriving Inhabited

namespace RealBridgeState

def lookupFVar? (st : RealBridgeState) (fvarId : Lean.FVarId) : Option VarId :=
  (st.fvarMap.find? (fun (f, _) => f == fvarId)).map Prod.snd

def lookupJp? (st : RealBridgeState) (fvarId : Lean.FVarId) :
    Option (List (Lean.Compiler.LCNF.Param .impure) × Lean.Compiler.LCNF.Code .impure) :=
  (st.jpDecls.find? (fun (f, _, _) => f == fvarId)).map Prod.snd

def getVarType (st : RealBridgeState) (vid : VarId) : LNIRType :=
  st.varTypes.getD vid .objPtr

def getActiveCtor? (st : RealBridgeState) (vid : VarId) : Option Lean.Name :=
  (st.activeCtor.find? (fun (v, _) => v == vid)).map Prod.snd

/-- H3.2 Batch 2B (Slice 38, C1): lookup box class of a raw immediate / unboxed-`.box` variable. -/
def getRawImm? (st : RealBridgeState) (vid : VarId) : Option LNIRType :=
  (st.rawImm.find? (fun (v, _) => v == vid)).map Prod.snd

/-- H3.2 Batch 2B (Slice 38, C1): record `vid` as a raw immediate / unboxed-`.box` with class `bty`. -/
def setRawImm (st : RealBridgeState) (vid : VarId) (bty : LNIRType) : RealBridgeState :=
  { st with rawImm := (vid, bty) :: st.rawImm.filter (fun (v, _) => v != vid) }

/-- H3.2 Batch 2B (Slice 38, C1): clear any `rawImm` entry on `vid`. -/
def clearRawImm (st : RealBridgeState) (vid : VarId) : RealBridgeState :=
  { st with rawImm := st.rawImm.filter (fun (v, _) => v != vid) }

def setVarType (st : RealBridgeState) (vid : VarId) (ty : LNIRType) : RealBridgeState :=
  { st with varTypes := st.varTypes.insert vid ty }

def setActiveCtor (st : RealBridgeState) (vid : VarId) (ctorName : Lean.Name) : RealBridgeState :=
  { st with activeCtor := (vid, ctorName) :: st.activeCtor.filter (fun (v, _) => v != vid) }

/-- H3.2-C12-SHARED: constructors ruled out for `vid` on the current path. -/
def getExcluded (st : RealBridgeState) (vid : VarId) : List Lean.Name :=
  ((st.excluded.find? (fun (v, _) => v == vid)).map Prod.snd).getD []

/-- H3.2-C12-SHARED: record that `vid` is not built by `ctorName` (a failed `.ctorAlt` test). -/
def addExcluded (st : RealBridgeState) (vid : VarId) (ctorName : Lean.Name) : RealBridgeState :=
  { st with excluded := (vid, ctorName :: st.getExcluded vid) :: st.excluded.filter (fun (v, _) => v != vid) }

/-- `setTag` changes the constructor: forget both the known constructor and the exclusions of `vid`. -/
def setActiveCtorOpt (st : RealBridgeState) (vid : VarId) (ctor? : Option Lean.Name) : RealBridgeState :=
  let st0 := match ctor? with
    | some ctorName => st.setActiveCtor vid ctorName
    | none => { st with activeCtor := st.activeCtor.filter (fun (v, _) => v != vid) }
  { st0 with excluded := st.excluded.filter (fun (v, _) => v != vid) }

def resolveHeapCtor? (ctx : RealBridgeCtx) (st : RealBridgeState) (vid : VarId) (fvarId : Lean.FVarId) :
    Option Lean.Name :=
  st.getActiveCtor? vid <|> ctx.findKnownFVarCtor? fvarId

/-- H3.2-C12-SHARED: the state a catch-all `.default` alternative is lowered in: the heap
    scrutinee gets the shared-layout constructor `sharedDefaultCtor?`, if any. -/
def defaultState (ctx : RealBridgeCtx) (st : RealBridgeState) (discr? : Option Lean.FVarId) :
    RealBridgeState :=
  match discr? with
  | some dx =>
    match st.lookupFVar? dx with
    | some dv =>
      match ctx.sharedDefaultCtor? (st.resolveHeapCtor? ctx dv dx) (st.getExcluded dv) with
      | some r => st.setActiveCtor dv r
      | none => st
    | none => st
  | none => st

def setJpDecl (st : RealBridgeState) (fvarId : Lean.FVarId)
    (params : List (Lean.Compiler.LCNF.Param .impure)) (code : Lean.Compiler.LCNF.Code .impure) :
    RealBridgeState :=
  { st with jpDecls := (fvarId, params, code) :: st.jpDecls.filter (fun (f, _, _) => f != fvarId) }

def freshVar (st : RealBridgeState) (ty : LNIRType) : VarId × RealBridgeState :=
  let vid := st.nextVarId
  (vid, { (st.setVarType vid ty) with nextVarId := vid + 1 })

def allocFreshFVar (st : RealBridgeState) (fvarId : Lean.FVarId) (ty : LNIRType) :
    VarId × RealBridgeState :=
  let vid := st.nextVarId
  (vid, { (st.setVarType vid ty) with
    fvarMap := (fvarId, vid) :: st.fvarMap.filter (fun (f, _) => f != fvarId)
    activeCtor := st.activeCtor.filter (fun (v, _) => v != vid)
    excluded := st.excluded.filter (fun (v, _) => v != vid)
    rawImm := st.rawImm.filter (fun (v, _) => v != vid)
    nextVarId := vid + 1 })

def internFVar (st : RealBridgeState) (fvarId : Lean.FVarId) (ty : LNIRType := .objPtr)
    (authoritative : Bool := false) : VarId × RealBridgeState :=
  if authoritative then
    st.allocFreshFVar fvarId ty
  else
    match st.lookupFVar? fvarId with
    | some vid => (vid, st)
    | none => st.allocFreshFVar fvarId ty

def lookupBoundFVar (st : RealBridgeState) (fvarId : Lean.FVarId) : Except String VarId :=
  match st.lookupFVar? fvarId with
  | some vid => .ok vid
  | none => .error s!"[lean-native] unbound LCNF free variable `{fvarId.name}`"

end RealBridgeState

/-- Lower one `Lean.Compiler.LCNF.Arg .impure` in pure `RealBridgeState`. -/
def lowerRealArg (ctx : RealBridgeCtx) (st : RealBridgeState) (arg : Lean.Compiler.LCNF.Arg .impure)
    (allowInternalObj : Bool := false) : Except String (VarId × RealBridgeState) :=
  match arg with
  | .fvar fvarId =>
    match st.lookupFVar? fvarId with
    | none => .error s!"[lean-native] unbound LCNF free variable `{fvarId.name}`"
    | some vid =>
      let vTy := st.getVarType vid
      if isSupportedStage1BScalarOrTuple vTy ctx.arch ||
          (allowInternalObj && (isHeapPtrType vTy || isSupportedSliceType vTy || lnirTypeEq vTy .f64 || lnirTypeEq vTy .f32)) then
        .ok (vid, st)
      else
        .error s!"[lean-native] Unsupported non-scalar argument of type `{reprStr vTy}`"
  | .erased | .type .. => .error "[lean-native] unsupported erased runtime argument in pure core"

/-- Collect runtime `FVarId` arguments for canonical slice intrinsics (`ByteArray.usize`/`uget`, `FloatArray.usize`/`uget`),
    dropping erased proof/type arguments without mutating `RealBridgeState`. -/
def collectSliceCallArgsPure (st : RealBridgeState) :
    List (Lean.Compiler.LCNF.Arg .impure) → Option (List VarId × List LNIRType)
  | [] => some ([], [])
  | .erased :: rest | .type .. :: rest => collectSliceCallArgsPure st rest
  | .fvar x :: rest =>
    match st.lookupFVar? x, collectSliceCallArgsPure st rest with
    | some vid, some (vs, ts) =>
      let t := st.getVarType vid
      some (if lnirTypeEq t .unit then (vs, ts) else (vid :: vs, t :: ts))
    | _, _ => none

/-- Lower a real `.fap` call to a zero-copy `ByteArray`/`FloatArray` slice intrinsic when eligible. -/
def lowerSliceCallPure? (st : RealBridgeState) (fnName : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (retTy : LNIRType)
    (isLocal : Bool) (arch : TargetArch) : Option LNIRExpr :=
  match collectSliceCallArgsPure st args with
  | some (argVars, argTys) =>
    lowerSliceIntrinsicPure? fnName argVars retTy argTys isLocal arch
  | none => none

/-- Lower a list of `Lean.Compiler.LCNF.Arg .impure` left-to-right. -/
def lowerRealArgList (ctx : RealBridgeCtx) (st : RealBridgeState) (allowInternalObj : Bool) :
    List (Lean.Compiler.LCNF.Arg .impure) → Except String (List VarId × RealBridgeState)
  | [] => .ok ([], st)
  | a :: rest => do
    let (v, st1) ← lowerRealArg ctx st a allowInternalObj
    let (vs, st2) ← lowerRealArgList ctx st1 allowInternalObj rest
    return (v :: vs, st2)

/-- Pure constructor lowering over real `Lean.Compiler.LCNF.CtorInfo` and `Arg .impure`. -/
def lowerRealCtor (ctx : RealBridgeCtx) (st : RealBridgeState) (ctorName : Lean.Name) (cidx : Nat)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (retTy : LNIRType) :
    Except String (LNIRExpr × RealBridgeState) :=
  if args.isEmpty then
    if ctorName == ``Bool.false then
      .ok (.scalar (if lnirTypeEq retTy .i1 then .constBool false else .constU64 0), st)
    else if ctorName == ``Bool.true then
      .ok (.scalar (if lnirTypeEq retTy .i1 then .constBool true else .constU64 1), st)
    else if ctorName == ``Unit.unit || ctorName == ``PUnit.unit then
      .ok (.scalar (.constU64 0), st)
    else match ctx.findNullaryCtor? ctorName with
      | some _ =>
        if lnirTypeEq retTy .i8 || lnirTypeEq retTy .i16 || lnirTypeEq retTy .i1 ||
            (ctx.allowStage1DHeap && isHeapPtrType retTy && decide (cidx < maxNullaryCidxBound ctx.arch)) then
          .ok (.scalar (if lnirTypeEq retTy .i1 then .constBool (cidx != 0) else .constU64 cidx.toUInt64), st)
        else .error s!"[lean-native] Unsupported constructor `{ctorName}`"
      | none => .error s!"[lean-native] Unknown constructor `{ctorName}`"
  else
    let lowerTuple : Except String (LNIRExpr × RealBridgeState) :=
      match ctx.findTupleArity? ctorName with
      | some numFields =>
        let dropCnt := if args.length > numFields then args.length - numFields else 0
        match lowerRealArgList ctx st true (args.drop dropCnt) with
        | .error e => .error e
        | .ok (argVars, st1) =>
          let argTys := argVars.map st1.getVarType
          if argVars.isEmpty || !(argTys.all fun t => isSupportedStage1BScalarType t ctx.arch || isHeapPtrType t) then
            .error s!"[lean-native] Unsupported non-scalar or nested tuple/constructor fields in `{ctorName}`"
          else .ok (.mkTuple argVars, st1)
      | none => .error s!"[lean-native] Unsupported payload-carrying constructor `{ctorName}` in Stage 1B"
    if ctx.allowStage1DHeap then
      match ctx.findLayout? ctorName with
      | none => lowerTuple
      | some spec =>
        if !spec.scalarSlots.isEmpty then
          .error s!"[lean-native] Unsupported scalar-slot constructor `{ctorName}` outside the impure layout lowering"
        else
          let dropCnt := if args.length > spec.objSlots then args.length - spec.objSlots else 0
          match lowerRealArgList ctx st true (args.drop dropCnt) with
          | .error e => .error e
          | .ok (argVars, st1) =>
            let argTys := argVars.map st1.getVarType
            if !argVars.isEmpty && argTys.all (fun t => isSupportedStage1BScalarOrTuple t ctx.arch || isHeapPtrType t) then
              .ok (.allocCtor cidx argVars [], st1)
            else lowerTuple
    else lowerTuple

/-- Pure lowering of real `Lean.Compiler.LCNF.LetValue .impure` to `LNIRExpr`. -/
def lowerImpureLetValuePure (ctx : RealBridgeCtx) (st : RealBridgeState)
    (lv : Lean.Compiler.LCNF.LetValue .impure) (retTy : LNIRType) :
    Except String (LNIRExpr × RealBridgeState) := do
  match lv with
  | .lit litVal =>
    let expr ← lowerLitValuePure litVal retTy ctx.arch true
    return (expr, st)
  | .erased => return (.scalar (.constU64 0), st)
  | .fvar fvarId args =>
    if !args.isEmpty then throw "[lean-native] unsupported higher-order fvar call"
    let v ← st.lookupBoundFVar fvarId
    return (.scalar (.var v), st)
  | .ctor ctorInfo args _ =>
    lowerRealCtor ctx st ctorInfo.name ctorInfo.cidx args.toList retTy
  | .reuse slotFVar ctorInfo _ args _ =>
    let sv ← st.lookupBoundFVar slotFVar
    if isUnboxedScalarOrTuple (st.getVarType sv) then
      lowerRealCtor ctx st ctorInfo.name ctorInfo.cidx args.toList retTy
    else
      throw "[lean-native] Unsupported legacy heap reuse instruction in Stage 1B"
  | .oproj idx fvarId _ =>
    let v ← st.lookupBoundFVar fvarId
    match st.getVarType v with
    | .tuple _ => return (.projTuple v idx, st)
    | .objPtr | .taggedPtr => return (.ctorGetObj v idx, st)
    | vt => throw s!"[lean-native] Unsupported projection on `{reprStr vt}` in Stage 1B"
  | .uproj idx fvarId _ =>
    let v ← st.lookupBoundFVar fvarId
    match st.getVarType v with
    | .tuple _ => return (.projTuple v idx, st)
    | vt =>
      if !(ctx.allowStage1DHeap && isHeapPtrType vt) then
        throw s!"[lean-native] Unsupported scalar projection on `{reprStr vt}` in Stage 1B"
      let some cname := st.resolveHeapCtor? ctx v fvarId
        | throw "[lean-native] Unsupported scalar projection: constructor of the heap object is not statically known (C1.2)"
      let some spec := ctx.findLayout? cname
        | throw s!"[lean-native] Unknown constructor layout `{cname}`"
      let some (slot, ty) := spec.usizeSlot? idx
        | throw s!"[lean-native] Unsupported scalar projection [{idx},0] of `{cname}`: no C1.2 slot"
      return (.ctorGetScalar v slot ty, st)
  | .sproj n off fvarId _ =>
    let v ← st.lookupBoundFVar fvarId
    match st.getVarType v with
    | .tuple _ => return (.projTuple v off, st)
    | vt =>
      if !(ctx.allowStage1DHeap && isHeapPtrType vt) then
        throw s!"[lean-native] Unsupported scalar projection on `{reprStr vt}` in Stage 1B"
      let some cname := st.resolveHeapCtor? ctx v fvarId
        | throw "[lean-native] Unsupported scalar projection: constructor of the heap object is not statically known (C1.2)"
      let some spec := ctx.findLayout? cname
        | throw s!"[lean-native] Unknown constructor layout `{cname}`"
      let some (slot, ty) := spec.scalarSlot? n off
        | throw s!"[lean-native] Unsupported scalar projection [{n},{off}] of `{cname}`: no C1.2 slot"
      if !lnirTypeEq retTy ty then
        throw s!"[lean-native] Scalar projection type `{reprStr retTy}` ≠ slot type `{reprStr ty}` of `{cname}` (C1.2)"
      return (.ctorGetScalar v slot ty, st)
  | .fap fnName args _ =>
    let isLocal := (ctx.findLocalCallee? fnName).isSome
    match lowerSliceCallPure? st fnName args.toList retTy isLocal ctx.arch with
    | some sliceIntr => return (sliceIntr, st)
    | none =>
      let (argVars, st1) ← lowerRealArgList ctx st false args.toList
      let argTys := argVars.map st1.getVarType
      match lowerCanonicalIntrinsicPure? fnName argVars retTy argTys isLocal ctx.arch ctx.gfSimdIntrinsics with
      | some intr => return (intr, st1)
      | none => throw s!"[lean-native] Unsupported external or non-scalar call `{fnName}` in Stage 1B"
  | .pap fnName _ _ =>
    throw s!"[lean-native] Unsupported partial application (`pap {fnName}`) in Stage 1B"
  | .box _ fvarId _ =>
    let v ← st.lookupBoundFVar fvarId
    let vt := st.getVarType v
    if isUnboxedScalarOrTuple vt || lnirTypeEq vt .f32 then
      if boxScalarClassOk ctx.arch vt then
        return (.scalar (.var v), st)
      else
        throw s!"[lean-native] Unsupported scalar box width `{reprStr vt}` on target `{reprStr ctx.arch}`"
    else if isHeapPtrType vt then
      return (.scalar (.var v), st)
    else
      throw s!"[lean-native] Unsupported boxing/unboxing of `{reprStr vt}` in Stage 1B"
  | .unbox fvarId _ =>
    let v ← st.lookupBoundFVar fvarId
    let vt := st.getVarType v
    if isPtrSlotType vt then
      if boxScalarClassOk ctx.arch retTy then
        return (.unboxScalar v retTy, st)
      else
        throw s!"[lean-native] Unsupported scalar unbox width `{reprStr retTy}` on target `{reprStr ctx.arch}`"
    else if isUnboxedScalarOrTuple vt || lnirTypeEq vt .f32 then
      return (.scalar (.var v), st)
    else
      throw s!"[lean-native] Unsupported boxing/unboxing of `{reprStr vt}` in Stage 1B"
  | .isShared fvarId _ =>
    let v ← st.lookupBoundFVar fvarId
    let vt := st.getVarType v
    if isUnboxedScalarOrTuple vt then return (.scalar (.constBool true), st)
    if ctx.allowStage1DHeap && isHeapPtrType vt then return (.isExclusive v, st)
    throw "[lean-native] internal bridge error: unintercepted isShared"
  | .reset _ fvarId _ =>
    let v ← st.lookupBoundFVar fvarId
    if isUnboxedScalarOrTuple (st.getVarType v) then return (.scalar (.var v), st)
    throw "[lean-native] Unsupported heap reset instruction in Stage 1B"

/-- Pure type inference for a lowered impure right-hand side. -/
def inferImpureRhsTypePure (st : RealBridgeState) (rhs : LNIRExpr) (declTy : LNIRType) (isBox : Bool) : LNIRType :=
  if isBox then
    match rhs with
    | .scalar (.var sv) =>
      let sty := st.getVarType sv
      if isUnboxedScalarOrTuple sty then sty else .i64
    | _ => .i64
  else match rhs with
    | .allocCtor .. => .objPtr
    | .isExclusive .. => .i1
    | .scalar (.var sv) =>
      let sty := st.getVarType sv
      if isUnboxedScalarOrTuple declTy then declTy
      else if isUnboxedScalarOrTuple sty then sty else declTy
    | .scalar _ | .sarrayLen _ | .sarrayGet _ _ _ => if isUnboxedScalarOrTuple declTy then declTy else .i64
    | .mkTuple argVars => .tuple (argVars.map st.getVarType)
    | .projTuple tv idx =>
      match st.getVarType tv with
      | .tuple fs => if isUnboxedScalarOrTuple declTy then declTy else fs[idx]?.getD .i64
      | _ => declTy
    | _ => declTy

/-- Pure reference-counting instruction lowering (`Code.inc` / `Code.dec`). -/
def lowerRefOpPure (isInc : Bool) (vid : VarId) (vt : LNIRType) (n : Nat) (kCode : LNIRCode) :
    Except String LNIRCode :=
  if isUnboxedScalarOrTuple vt then .ok kCode
  else if isHeapPtrType vt then .ok (if isInc then .incRef vid n kCode else .decRef vid n kCode)
  else .error s!"[lean-native] Unsupported heap RC instruction on `{reprStr vt}` in Stage 1B"

/-- Fuel-bounded check whether `targetFVar` appears in a `Code.jmp` inside `code`/`alts`
    (detects recursive join points without `partial` or mutual well-founded recursion).
    `Lean.Compiler.LCNF.Check` puts a join point in scope only in its continuation, so compiler
    output never has one. `lowerImpureStepPure` rejects hand-built ones, since inlining a jump
    would unfold the loop until fuel runs out. Loops reach the bridge as recursive declarations,
    which `lowerRealLCNFModule` lowers and `H1.recRefinement` proves at every call depth. -/
def hasJmpToPure (fuel : Nat) (targetFVar : Lean.FVarId)
    (target : Lean.Compiler.LCNF.Code .impure ⊕ List (Lean.Compiler.LCNF.Alt .impure)) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    match target with
    | .inr [] => false
    | .inr (alt :: rest) =>
      hasJmpToPure fuel targetFVar (.inl alt.getCode) || hasJmpToPure fuel targetFVar (.inr rest)
    | .inl code =>
      match code with
      | .let _ k | .fun _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _
      | .del _ k _ | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
        hasJmpToPure fuel targetFVar (.inl k)
      | .jp d2 k2 =>
        hasJmpToPure fuel targetFVar (.inl d2.value) || hasJmpToPure fuel targetFVar (.inl k2)
      | .jmp fvarId _ => fvarId == targetFVar
      | .cases c => hasJmpToPure fuel targetFVar (.inr c.alts.toList)
      | .return _ | .unreach _ => false

/-- Allocate fresh zero-initialized SSA variables for C1.2 scalar slots (`lowerRcCtorWithScalarsPure`). -/
def allocZeroScalarSlotsPure (st : RealBridgeState) :
    List (Option Nat × LNIRType) → List (VarId × LNIRType) × RealBridgeState
  | [] => ([], st)
  | (_, ty) :: rest =>
    let (z, st1) := st.freshVar ty
    let (zs, st2) := allocZeroScalarSlotsPure st1 rest
    ((z, ty) :: zs, st2)

def wrapZeroScalarSlotsPure : List (VarId × LNIRType) → LNIRCode → LNIRCode
  | [], body => body
  | (z, ty) :: rest, body => .letBind z ty (.scalar (.constU64 0)) (wrapZeroScalarSlotsPure rest body)

/-- H3.2-S1: object tag of a `lean_string_object` (`LeanTagString`). -/
def strLitTag : Nat := 249

/-- H3.2-S1: the `m_data` buffer of a string literal: its UTF-8 bytes and the trailing NUL. -/
def strLitBytes (s : String) : List UInt8 := s.toUTF8.data.toList ++ [0]

/-- H3.2-S1: allocate one fresh `.i64` SSA variable per literal byte. -/
def allocConstBytesPure (st : RealBridgeState) : List UInt8 → List (VarId × UInt8) × RealBridgeState
  | [] => ([], st)
  | b :: rest =>
    let (z, st1) := st.freshVar .i64
    let (zs, st2) := allocConstBytesPure st1 rest
    ((z, b) :: zs, st2)

/-- H3.2-S1: bind each byte variable of `allocConstBytesPure` to its constant. -/
def wrapConstBytesPure : List (VarId × UInt8) → LNIRCode → LNIRCode
  | [], body => body
  | (z, b) :: rest, body => .letBind z .i64 (.scalar (.constU64 b.toUInt64)) (wrapConstBytesPure rest body)

/-- H3.2-N1: a `Nat` literal bound at a heap type above `maxSmallNat` is a fresh `LeanMPZ` cell. -/
def isBigNatLit (arch : TargetArch) (retTy : LNIRType) (n : Nat) : Bool :=
  isHeapPtrType retTy && !decide (n ≤ LeanNative.Runtime.maxSmallNat arch)

/-- H3.2-N1: allocate one fresh `.i64` SSA variable per `LeanMPZ` limb. -/
def allocConstWordsPure (st : RealBridgeState) : List UInt64 → List (VarId × UInt64) × RealBridgeState
  | [] => ([], st)
  | w :: rest =>
    let (z, st1) := st.freshVar .i64
    let (zs, st2) := allocConstWordsPure st1 rest
    ((z, w) :: zs, st2)

/-- H3.2-N1: bind each limb variable of `allocConstWordsPure` to its constant. -/
def wrapConstWordsPure : List (VarId × UInt64) → LNIRCode → LNIRCode
  | [], body => body
  | (z, w) :: rest, body => .letBind z .i64 (.scalar (.constU64 w)) (wrapConstWordsPure rest body)

/-- H3.2 Batch 2B (Slice 38, C2): escape-box a single SSA variable `v` for a pointer-ABI site.
    If `v` is recorded in `st.rawImm` with box class `bty` (nullary ctor / `.erased` → `.i8`,
    or `.box x` → scalar type of `x`), allocate a fresh `.objPtr` variable `b` and return
    `(b, some (b, v, bty), st1)`. Otherwise leave `v` untouched — never key boxing on slot type! -/
def escapeBoxOnePure (ctx : RealBridgeCtx) (st : RealBridgeState) (v : VarId) :
    Except String (VarId × Option (VarId × VarId × LNIRType) × RealBridgeState) :=
  match st.getRawImm? v with
  | none => .ok (v, none, st)
  | some bty =>
    if boxScalarClassOk ctx.arch bty then
      let (b, st1) := st.freshVar .objPtr
      .ok (b, some (b, v, bty), st1)
    else
      .error s!"[lean-native] Unsupported escape box class `{reprStr bty}` on target `{reprStr ctx.arch}`"

/-- H3.2 Batch 2B (Slice 38, C2): escape-box a list of SSA variables where every position has
    pointer ABI (`allocCtor` object fields). -/
def escapeBoxListPure (ctx : RealBridgeCtx) (st : RealBridgeState) :
    List VarId → Except String (List VarId × List (VarId × VarId × LNIRType) × RealBridgeState)
  | [] => .ok ([], [], st)
  | v :: rest => do
    let (v', b?, st1) ← escapeBoxOnePure ctx st v
    let (vs', bs, st2) ← escapeBoxListPure ctx st1 rest
    return (v' :: vs', match b? with | some b => b :: bs | none => bs, st2)

/-- H3.2 Batch 2B (Slice 38, C4): allocate the fresh `.unit` release binder `(decTmp, b)` when a
    borrowed (`@&`) `ptr`-ABI argument escapes a heap-width boxed scalar. -/
def allocBorrowedBoxDec (isBor : Bool) (st : RealBridgeState) :
    Option (VarId × VarId × LNIRType) → Option (VarId × VarId) × RealBridgeState
  | some (b, _, bty) =>
    if isBor && isHeapBoxScalarTy bty then
      let (tmp, st1) := st.freshVar .unit
      (some (tmp, b), st1)
    else (none, st)
  | none => (none, st)

/-- H3.2 Batch 2B (Slice 38, C2 + C4) & Batch 2D (Slice 41, C3): escape-box call arguments
    according to per-parameter `(isPtrAbi, isBorrowed)` metadata.
    * Strictly fail-closed on length mismatch (`vs.length ≠ abi.length`, closing Slice 38 N2).
    * Only positions with `isPtrAbi = true` escape-box `rawImm` variables.
    * Positions with `isPtrAbi = true && isBorrowed = true` and heap-width class
      (`isHeapBoxScalarTy bty`) allocate a fresh `.unit` binder `decTmp` and record `(decTmp, b)`
      in `borrowDecs` so `wrapBorrowedBoxDecsPure` emits `lean_native_dec_box [b]` right after the
      call (C4; lowered by `LLVM.lean` to `call void @lean_native_dec_obj(ptr %b, i64 1)`). -/
def escapeBoxCallArgsPure (ctx : RealBridgeCtx) (st : RealBridgeState) :
    List VarId → List (Bool × Bool) →
    Except String (List VarId × List (VarId × VarId × LNIRType) × List (VarId × VarId) × RealBridgeState)
  | [], [] => .ok ([], [], [], st)
  | [], _ :: _ => .error "[lean-native] calleeParamAbi length mismatch (excess ABI entries)"
  | _ :: _, [] => .error "[lean-native] calleeParamAbi length mismatch (missing ABI entries)"
  | v :: rest, (isPtr, isBor) :: abiRest =>
    if isPtr then do
      let (v', b?, st1) ← escapeBoxOnePure ctx st v
      let (dec?, st1d) := allocBorrowedBoxDec isBor st1 b?
      let (vs', bs, decs, st2) ← escapeBoxCallArgsPure ctx st1d rest abiRest
      let bs' := match b? with | some b => b :: bs | none => bs
      let decs' := match dec? with | some d => d :: decs | none => decs
      return (v' :: vs', bs', decs', st2)
    else do
      let (vs', bs, decs, st1) ← escapeBoxCallArgsPure ctx st rest abiRest
      return (v :: vs', bs, decs, st1)

/-- H3.2 Batch 2D (Slice 41, C3): resolve per-parameter `(isPtrAbi, isBorrowed)` metadata for a
    local/runtime `.fap` call, eliminating the Slice 38 N1/N2 `.getD []` fail-open path.
    * If `ctx.findCalleeParamAbi? fnName = some abi`: requires `abi.length == argVars.length`
      (else fails closed).
    * If `ctx.findCalleeParamAbi? fnName = none`: admits `[]` for 0-arg calls and all-scalar
      `(false, false)` metadata ONLY for pure Stage-1B scalar calls (`!ctx.allowStage1DHeap` and
      no `rawImm` arguments); fails closed on every Stage-1D heap call or `rawImm` argument. -/
def resolveCalleeParamAbiPure (ctx : RealBridgeCtx) (st : RealBridgeState)
    (fnName : Lean.Name) (argVars : List VarId) : Except String (List (Bool × Bool)) :=
  match ctx.findCalleeParamAbi? fnName with
  | some abi =>
    if abi.length == argVars.length then .ok abi
    else .error s!"[lean-native] calleeParamAbi length mismatch for `{fnName}`: expected {argVars.length}, got {abi.length}"
  | none =>
    if argVars.isEmpty then .ok []
    else if !ctx.allowStage1DHeap && !argVars.any (fun v => (st.getRawImm? v).isSome) then
      .ok (argVars.map fun _ => (false, false))
    else
      .error s!"[lean-native] missing calleeParamAbi for `{fnName}` ({argVars.length} args)"

/-- H3.2 Batch 2B (Slice 38, C2): prepend `let b : objPtr := .boxScalar v bty` bindings. -/
def wrapEscapeBoxPure : List (VarId × VarId × LNIRType) → LNIRCode → LNIRCode
  | [], body => body
  | (b, v, bty) :: rest, body =>
    .letBind b .objPtr (.boxScalar v bty) (wrapEscapeBoxPure rest body)

/-- H3.2 Batch 2B (Slice 38, C4): prepend `let tmp : unit := lean_native_dec_box [b]` right after
    a call for each borrowed heap-width escape box `(tmp, b)` (lowers to
    `call void @lean_native_dec_obj(ptr %b, i64 1)` in LLVM IR). -/
def wrapBorrowedBoxDecsPure : List (VarId × VarId) → LNIRCode → LNIRCode
  | [], body => body
  | (tmp, b) :: rest, body =>
    .letBind tmp .unit (.call "lean_native_dec_box" [b] .unit false)
      (wrapBorrowedBoxDecsPure rest body)

/-- Lower runtime/erased call arguments for local `.fap` helper calls. -/
def lowerCallArgsWithErasedPure (ctx : RealBridgeCtx) (st : RealBridgeState) :
    List (Lean.Compiler.LCNF.Arg .impure) →
    Except String (List VarId × List (VarId × LNIRType) × RealBridgeState)
  | [] => .ok ([], [], st)
  | a :: rest =>
    match a with
    | .erased | .type .. => do
      let (zv, st1) := st.freshVar .unit
      let st1' := if ctx.allowStage1DHeap then st1.setRawImm zv .i8 else st1
      let (vs, zs, st2) ← lowerCallArgsWithErasedPure ctx st1' rest
      return (zv :: vs, (zv, .unit) :: zs, st2)
    | _ => do
      let (v, st1) ← lowerRealArg ctx st a true
      let (vs, zs, st2) ← lowerCallArgsWithErasedPure ctx st1 rest
      return (v :: vs, zs, st2)

/-- H3.2-C1a + Batch 2B (Slice 38, C2): lower closure-call / `pap` arguments.
    * An erased or type argument is `lean_box(0)`: `z := 0; b := .boxScalar z .i8` (routed through
      `wrapEscapeBoxPure`, zero direct `lean_native_box_u64` calls).
    * A variable in `st.rawImm` is escape-boxed via `escapeBoxOnePure` (`b := .boxScalar v bty`). -/
def lowerClosureArgsPure (ctx : RealBridgeCtx) (st : RealBridgeState) :
    List (Lean.Compiler.LCNF.Arg .impure) →
    Except String (List VarId × List (Option VarId × VarId × VarId × LNIRType) × RealBridgeState)
  | [] => .ok ([], [], st)
  | a :: rest =>
    match a with
    | .erased | .type .. => do
      let (z, st1) := st.freshVar .i64
      let (b, st2) := st1.freshVar .objPtr
      let (vs, bs, st3) ← lowerClosureArgsPure ctx st2 rest
      return (b :: vs, (some z, b, z, .i8) :: bs, st3)
    | _ => do
      let (v, st1) ← lowerRealArg ctx st a true
      let (v', boxBind?, st2) ← escapeBoxOnePure ctx st1 v
      let (vs, bs, st3) ← lowerClosureArgsPure ctx st2 rest
      let bs' := match boxBind? with
        | some (b, src, bty) => (none, b, src, bty) :: bs
        | none => bs
      return (v' :: vs, bs', st3)

/-- H3.2-C1a + Batch 2B (Slice 38, C2): the `.boxScalar` bindings of `lowerClosureArgsPure`,
    routed through `wrapEscapeBoxPure`. -/
def wrapBoxedErasedPure : List (Option VarId × VarId × VarId × LNIRType) → LNIRCode → LNIRCode
  | [], body => body
  | (some z, b, src, bty) :: rest, body =>
    .letBind z .i64 (.scalar (.constU64 0))
      (wrapEscapeBoxPure [(b, src, bty)] (wrapBoxedErasedPure rest body))
  | (none, b, src, bty) :: rest, body =>
    wrapEscapeBoxPure [(b, src, bty)] (wrapBoxedErasedPure rest body)

/-- H3.2-C1a: fresh index and result variables of each `lean_closure_set` of a `pap`. -/
def papSetSlotsPure (st : RealBridgeState) (idx : Nat) :
    List VarId → List (VarId × VarId × Nat × VarId) × RealBridgeState
  | [] => ([], st)
  | a :: rest =>
    let (ti, st1) := st.freshVar .i64
    let (tu, st2) := st1.freshVar .unit
    let (bs, st3) := papSetSlotsPure st2 (idx + 1) rest
    ((ti, tu, idx, a) :: bs, st3)

/-- H3.2-C1a: the `lean_closure_set(cl, i, a)` sequence of a `pap`. -/
def wrapPapSetsPure (cl : VarId) (setSym : String) :
    List (VarId × VarId × Nat × VarId) → LNIRCode → LNIRCode
  | [], body => body
  | (ti, tu, i, a) :: rest, body =>
    .letBind ti .i64 (.scalar (.constU64 i.toUInt64))
      (.letBind tu .unit (.call setSym [cl, ti, a] .unit false) (wrapPapSetsPure cl setSym rest body))

/-- H3.2 Batch 2C (Slice 40A): partition an argument list into non-empty chunks of size `1..16`
    (`LEAN_CLOSURE_MAX_ARGS = 16`). Empty input yields `[]`; lists of length `1..16` yield the
    singleton `[xs]`; longer lists split off 16-element prefixes and finish with a final chunk of
    length `1..16` (never `0`, never `lean_apply_0`). -/
def chunkArgs16 {α : Type} : List α → List (List α)
  | [] => []
  | a :: rest =>
    let xs := a :: rest
    if h : xs.length ≤ 16 then [xs]
    else
      have : (xs.drop 16).length < xs.length := by
        simp only [List.length_drop]
        omega
      xs.take 16 :: chunkArgs16 (xs.drop 16)
termination_by xs => xs.length

/-- H3.2 Batch 2C (Slice 40A): lower a non-empty list of argument chunks (each of length `1..16`)
    into staged `lean_apply_16` calls on fresh `.objPtr` intermediates ending in a final
    `lean_apply_k` (`1 ≤ k ≤ 16`) binding `fvarId : ty`. -/
def lowerClosureApplyChunksPure (ctx : RealBridgeCtx) (st : RealBridgeState) (curFn : VarId)
    (fvarId : Lean.FVarId) (ty : LNIRType) :
    List (List VarId) → Except String ((LNIRCode → LNIRCode) × RealBridgeState)
  | [] => throw "[lean-native] unsupported higher-order fvar call with 0 arguments"
  | [lastChunk] => do
    let some sym := ctx.findLocalCallee? (closureApplyCallee lastChunk.length)
      | throw s!"[lean-native] unsupported higher-order fvar call with {lastChunk.length} arguments"
    let (dst, st1) := st.allocFreshFVar fvarId ty
    return (fun kCode => .letBind dst ty (.call sym (curFn :: lastChunk) ty false) kCode, st1)
  | chunk :: rest => do
    let some sym := ctx.findLocalCallee? (closureApplyCallee chunk.length)
      | throw s!"[lean-native] unsupported higher-order fvar call with {chunk.length} arguments"
    let (mid, st1) := st.freshVar .objPtr
    let (wrapRest, st2) ← lowerClosureApplyChunksPure ctx st1 mid fvarId ty rest
    return (fun kCode => .letBind mid .objPtr (.call sym (curFn :: chunk) .objPtr false) (wrapRest kCode), st2)

/-- H3.2-C1a & Batch 2C (Slice 40A): `let x := f args` for a closure `f` lowers to
    `lean_apply_n(f, args)` when `1 ≤ args.length ≤ 16`, or to a staged chain of `lean_apply_16`
    intermediates ending in `lean_apply_k` (`1 ≤ k ≤ 16`) via `chunkArgs16` when `args.length > 16`
    (erased arguments boxed, never `lean_apply_0`). -/
def lowerClosureApplyPure (ctx : RealBridgeCtx) (st : RealBridgeState) (f : Lean.FVarId)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (fvarId : Lean.FVarId) (ty : LNIRType) :
    Except String ((LNIRCode → LNIRCode) × RealBridgeState) := do
  if args.isEmpty then
    throw "[lean-native] unsupported higher-order fvar call with 0 arguments"
  if !isHeapPtrType ty then throw "[lean-native] closure application with a non-object result"
  let fv ← st.lookupBoundFVar f
  if !isHeapPtrType (st.getVarType fv) then throw "[lean-native] closure application of a non-object"
  let (argVars, binds, st1) ← lowerClosureArgsPure ctx st args
  let (wrapChain, st2) ← lowerClosureApplyChunksPure ctx st1 fv fvarId ty (chunkArgs16 argVars)
  return (fun kCode => wrapBoxedErasedPure binds (wrapChain kCode), st2)

/-- H3.2-C1a: `let x := pap fn args` lowers to `lean_alloc_closure(funId, arity, args.size)` and one
    `lean_closure_set` per argument (erased arguments boxed), for a known target of `ctx.papTargets`.
    H3.2-C1b: an empty `pap` (`args.size = 0`) is admitted; a saturated one (`args.size = arity`)
    and a zero-arity target stay rejected, as in `lean_alloc_closure` (`lean.h:957`). -/
def lowerPapPure (ctx : RealBridgeCtx) (st : RealBridgeState) (fn : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (fvarId : Lean.FVarId) (ty : LNIRType) :
    Except String ((LNIRCode → LNIRCode) × RealBridgeState) := do
  let some (funId, arity) := ctx.findPapTarget? fn
    | throw s!"[lean-native] Unsupported partial application (`pap {fn}`) of an unknown target"
  let some allocSym := ctx.findLocalCallee? closureAllocCallee
    | throw "[lean-native] closure runtime unavailable"
  let some setSym := ctx.findLocalCallee? closureSetCallee
    | throw "[lean-native] closure runtime unavailable"
  if !isHeapPtrType ty then throw "[lean-native] partial application with a non-object result"
  if !(0 < arity && args.length < arity) then
    throw s!"[lean-native] Unsupported partial application (`pap {fn}`) arity"
  let (argVars, binds, st1) ← lowerClosureArgsPure ctx st args
  let (tFun, st2) := st1.freshVar .i64
  let (tAr, st3) := st2.freshVar .i64
  let (tNF, st4) := st3.freshVar .i64
  let (tCl, st5) := st4.freshVar .objPtr
  let (sets, st6) := papSetSlotsPure st5 0 argVars
  let (dst, st7) := st6.allocFreshFVar fvarId ty
  return (fun kCode => wrapBoxedErasedPure binds
    (.letBind tFun .i64 (.scalar (.constU64 funId.toUInt64))
      (.letBind tAr .i64 (.scalar (.constU64 arity.toUInt64))
        (.letBind tNF .i64 (.scalar (.constU64 args.length.toUInt64))
          (.letBind tCl .objPtr (.call allocSym [tFun, tAr, tNF] .objPtr false)
            (wrapPapSetsPure tCl setSym sets (.letBind dst ty (.scalar (.var tCl)) kCode)))))), st7)

/-- Allocate fresh SSA variables for a join-point call site, returning `(paramFVar, freshVid, pTy, argVid?)` tuples. -/
def bindJpCallArgsPure (ctx : RealBridgeCtx) (st : RealBridgeState) :
    List (Lean.Compiler.LCNF.Param .impure) → List (Lean.Compiler.LCNF.Arg .impure) →
    Except String (List (Lean.FVarId × VarId × LNIRType × Option VarId) × RealBridgeState)
  | [], [] => .ok ([], st)
  | p :: ps, a :: as_ => do
    let rawPTy := lowerGroundImpureTypeWith ctx p.type
    let (argVid?, st1) ← match a with
      | .erased | .type .. => .ok ((none : Option VarId), st)
      | _ => (lowerRealArg ctx st a true).map fun (v, s1) => (some v, s1)
    let pTy := match argVid? with
      | some v =>
        let vt := st1.getVarType v
        if isUnboxedScalarOrTuple vt && isHeapPtrType rawPTy then vt else rawPTy
      | none => if !ctx.allowStage1DHeap && isHeapPtrType rawPTy then .i64 else rawPTy
    let (freshVid, st2) := st1.freshVar pTy
    let (rest, st3) ← bindJpCallArgsPure ctx st2 ps as_
    return ((p.fvarId, freshVid, pTy, argVid?) :: rest, st3)
  | _, _ => .error "[lean-native] join point arity mismatch"

/-- Apply `(paramFVar ↦ freshVid)` overrides in `RealBridgeState.fvarMap` (clearing stale
    `activeCtor`/`excluded` on `freshVid`, propagating `rawImm` from `argVid?` when present and
    clearing `rawImm` on `freshVid` when the argument is not in `rawImm`, per C1). -/
def applyJpParamMapPure (st : RealBridgeState) :
    List (Lean.FVarId × VarId × LNIRType × Option VarId) → RealBridgeState
  | [] => st
  | (fvarId, freshVid, pTy, argVid?) :: rest =>
    let rawImm' := match argVid?.bind st.getRawImm? with
      | some bty => (freshVid, bty) :: st.rawImm.filter (fun (v, _) => v != freshVid)
      | none => st.rawImm.filter (fun (v, _) => v != freshVid)
    let st1 := { (st.setVarType freshVid pTy) with
      fvarMap := (fvarId, freshVid) :: st.fvarMap.filter (fun (f, _) => f != fvarId)
      activeCtor := st.activeCtor.filter (fun (v, _) => v != freshVid)
      excluded := st.excluded.filter (fun (v, _) => v != freshVid)
      rawImm := rawImm' }
    applyJpParamMapPure st1 rest

/-- Prepend `let freshVid : pTy := argVid` (or `0` for `.erased`/`.type`) bindings before a lowered join-point body. -/
def wrapJpCallBindsPure : List (Lean.FVarId × VarId × LNIRType × Option VarId) → LNIRCode → LNIRCode
  | [], body => body
  | (_, freshVid, pTy, some argVid) :: rest, body =>
    .letBind freshVid pTy (.scalar (.var argVid)) (wrapJpCallBindsPure rest body)
  | (_, freshVid, pTy, none) :: rest, body =>
    .letBind freshVid pTy (.scalar (.constU64 0)) (wrapJpCallBindsPure rest body)

/-- Single-`def` fuel-bounded lowering of real `Lean.Compiler.LCNF.Code .impure` and `Alt .impure` lists
    (mode `Sum`: `Sum.inl code` lowers a code block; `Sum.inr (condVar, isBool, idx, discr?, alts)` lowers
    ordered `cases` alternatives without mutual well-founded recursion). -/
def lowerImpureStepPure (fuel : Nat) (ctx : RealBridgeCtx) (st : RealBridgeState)
    (target : Lean.Compiler.LCNF.Code .impure ⊕
      (VarId × Bool × Nat × Option Lean.FVarId × List (Lean.Compiler.LCNF.Alt .impure))) :
    Except String (LNIRCode × RealBridgeState) :=
  match fuel with
  | 0 => .error "[lean-native] lowering fuel exhausted"
  | fuel + 1 =>
    match target with
    | .inr (condVar, isBool, idx, discr?, alts) =>
      match alts with
      | [] => .ok (.unreachable, st)
      | [.alt ctorName params code _] =>
        if !params.isEmpty then .error s!"[lean-native] unsupported constructor payload pattern in {ctorName}"
        else lowerImpureStepPure fuel ctx st (.inl code)
      | [.ctorAlt info code _] =>
        let savedFVars := st.fvarMap
        let savedActive := st.activeCtor
        let savedJps := st.jpDecls
        let savedExcl := st.excluded
        let savedRawImm := st.rawImm
        let stIn := match discr?.bind st.lookupFVar? with | some dv => st.setActiveCtor dv info.name | none => st
        match lowerImpureStepPure fuel ctx stIn (.inl code) with
        | .ok (c, stOut) => .ok (c, { stOut with fvarMap := savedFVars, activeCtor := savedActive, jpDecls := savedJps, excluded := savedExcl, rawImm := savedRawImm })
        | .error e => .error e
      | [.default code] =>
        lowerImpureStepPure fuel ctx (st.defaultState ctx discr?) (.inl code)
      | alt :: rest =>
        match alt with
        | .default code =>
          lowerImpureStepPure fuel ctx (st.defaultState ctx discr?) (.inl code)
        | .ctorAlt info code _ => do
          let condTy := st.getVarType condVar
          let savedFVars := st.fvarMap
          let savedActive := st.activeCtor
          let savedJps := st.jpDecls
          let savedExcl := st.excluded
          let savedRawImm := st.rawImm
          let stIn := match discr?.bind st.lookupFVar? with | some dv => st.setActiveCtor dv info.name | none => st
          let (yesCode, st1) ← lowerImpureStepPure fuel ctx stIn (.inl code)
          let st1Restored := { st1 with fvarMap := savedFVars, activeCtor := savedActive, jpDecls := savedJps, excluded := savedExcl, rawImm := savedRawImm }
          -- H3.2-C12-SHARED: on the "no" path the heap scrutinee is not built by `info.name`.
          let stNo := match discr?.bind st.lookupFVar? with
            | some dv => st1Restored.addExcluded dv info.name | none => st1Restored
          let (noCode, st2) ← lowerImpureStepPure fuel ctx stNo (.inr (condVar, isBool, idx + 1, discr?, rest))
          if isBool || lnirTypeEq condTy .i1 then
            let (branched, _) := lowerTagBranchPure condVar condTy info.cidx isBool 0 yesCode noCode
            return (branched, st2)
          else
            let (cmpVar, st3) := st2.freshVar .i1
            let (branched, _) := lowerTagBranchPure condVar condTy info.cidx isBool cmpVar yesCode noCode
            return (branched, st3)
        | .alt ctorName params code _ => do
          if !params.isEmpty then
            throw s!"[lean-native] unsupported constructor payload pattern in {ctorName}"
          let condTy := st.getVarType condVar
          let cidx := (ctx.findNullaryCtor? ctorName).getD idx
          let savedFVars := st.fvarMap
          let savedActive := st.activeCtor
          let savedJps := st.jpDecls
          let savedExcl := st.excluded
          let savedRawImm := st.rawImm
          let (yesCode, st1) ← lowerImpureStepPure fuel ctx st (.inl code)
          let st1Restored := { st1 with fvarMap := savedFVars, activeCtor := savedActive, jpDecls := savedJps, excluded := savedExcl, rawImm := savedRawImm }
          let (noCode, st2) ← lowerImpureStepPure fuel ctx st1Restored (.inr (condVar, isBool, idx + 1, discr?, rest))
          if isBool || lnirTypeEq condTy .i1 then
            let (branched, _) := lowerTagBranchPure condVar condTy cidx isBool 0 yesCode noCode
            return (branched, st2)
          else
            let (cmpVar, st3) := st2.freshVar .i1
            let (branched, _) := lowerTagBranchPure condVar condTy cidx isBool cmpVar yesCode noCode
            return (branched, st3)
    | .inl code =>
      match code with
      | .let decl k => do
        let rawDeclTy := lowerGroundImpureTypeWith ctx decl.type
        match decl.value with
        | .ctor info args _ =>
          if ctx.allowStage1DHeap && (info.usize > 0 || info.ssize > 0) then
            let some spec := ctx.findLayout? info.name
              | throw s!"[lean-native] Unknown constructor layout `{info.name}`"
            if args.size != spec.objSlots then
              throw s!"[lean-native] Ctor `{info.name}` expected {spec.objSlots} object args, got {args.size}"
            let (objVars, st1) ← lowerRealArgList ctx st true args.toList
            let (objVars', boxBinds, st1b) ← escapeBoxListPure ctx st1 objVars
            let objTys := objVars'.map st1b.getVarType
            if !(objTys.all fun t => isSupportedStage1BScalarOrTuple t ctx.arch || isHeapPtrType t) then
              throw s!"[lean-native] Unsupported object field type in `{info.name}`"
            let (zeros, stZ) := allocZeroScalarSlotsPure st1b spec.scalarSlots
            let (dst, st2) := stZ.allocFreshFVar decl.fvarId .objPtr
            let st2' := st2.setActiveCtor dst info.name
            let (kCode, st3) ← lowerImpureStepPure fuel ctx st2' (.inl k)
            return (wrapEscapeBoxPure boxBinds (wrapZeroScalarSlotsPure zeros
              (.letBind dst .objPtr (.allocCtor spec.cidx objVars' (zeros.map Prod.fst)) kCode)), st3)
          else
            let (rhs, st1) ← lowerImpureLetValuePure ctx st decl.value rawDeclTy
            match rhs with
            | .allocCtor cidx argVars scVars =>
              let (argVars', boxBinds, st1b) ← escapeBoxListPure ctx st1 argVars
              let (dst, st2) := st1b.allocFreshFVar decl.fvarId .objPtr
              let st2' := st2.setActiveCtor dst info.name
              let (kCode, st3) ← lowerImpureStepPure fuel ctx st2' (.inl k)
              return (wrapEscapeBoxPure boxBinds
                (.letBind dst .objPtr (.allocCtor cidx argVars' scVars) kCode), st3)
            | _ =>
              let ty := inferImpureRhsTypePure st1 rhs rawDeclTy false
              let (dst, st2) := st1.allocFreshFVar decl.fvarId ty
              let st2' :=
                if args.isEmpty && isBoxableNullaryCtor info.name && ctx.allowStage1DHeap && isHeapPtrType rawDeclTy then
                  st2.setRawImm dst .i8
                else if lnirTypeEq ty .objPtr then
                  st2.setActiveCtor dst info.name
                else st2
              let (kCode, st3) ← lowerImpureStepPure fuel ctx st2' (.inl k)
              return (.letBind dst ty rhs kCode, st3)
        | .fap fnName args _ =>
          match ctx.findLocalCallee? fnName with
          | some sym =>
            let (argVars, zeroBinds, st1) ← lowerCallArgsWithErasedPure ctx st (localCallArgs ctx fnName args.toList)
            let abi ← resolveCalleeParamAbiPure ctx st1 fnName argVars
            let (argVars', boxBinds, borrowDecs, st1b) ← escapeBoxCallArgsPure ctx st1 argVars abi
            let (dst, st2) := st1b.allocFreshFVar decl.fvarId rawDeclTy
            let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
            return (wrapZeroScalarSlotsPure zeroBinds (wrapEscapeBoxPure boxBinds
              (.letBind dst rawDeclTy (.call sym argVars' rawDeclTy false)
                (wrapBorrowedBoxDecsPure borrowDecs kCode))), st3)
          | none =>
            let (rhs, st1) ← lowerImpureLetValuePure ctx st decl.value rawDeclTy
            let ty := inferImpureRhsTypePure st1 rhs rawDeclTy false
            let (dst, st2) := st1.allocFreshFVar decl.fvarId ty
            let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
            return (.letBind dst ty rhs kCode, st3)
        | .lit (.str s) =>
          -- H3.2-S1: a string literal is a fresh `rc = 1` string object (tag 249, no object
          -- fields, one scalar field holding the UTF-8 bytes and the NUL), built in-IR.
          let bytes := strLitBytes s
          let (byteVars, st1) := allocConstBytesPure st bytes
          let tupTy : LNIRType := .tuple (bytes.map fun _ => .i64)
          let (tupVar, st2) := st1.freshVar tupTy
          let (dst, st3) := st2.allocFreshFVar decl.fvarId .objPtr
          let (kCode, st4) ← lowerImpureStepPure fuel ctx st3 (.inl k)
          return (wrapConstBytesPure byteVars
            (.letBind tupVar tupTy (.mkTuple (byteVars.map Prod.fst))
              (.letBind dst .objPtr (.allocCtor strLitTag [] [tupVar]) kCode)), st4)
        | .lit (.nat n) =>
          -- H3.2-N1: a big `Nat` literal is a fresh `rc = 1` `LeanMPZ` cell (tag 250, no object
          -- fields, one scalar field per canonical limb), built in-IR; small ones are tagged words.
          if isBigNatLit ctx.arch rawDeclTy n then
            let (limbVars, st1) := allocConstWordsPure st (LeanNative.Runtime.natToLimbs n)
            let (dst, st2) := st1.allocFreshFVar decl.fvarId .objPtr
            let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
            return (wrapConstWordsPure limbVars
              (.letBind dst .objPtr (.allocCtor LeanNative.Runtime.leanMPZTag [] (limbVars.map Prod.fst)) kCode), st3)
          else
            let (rhs, st1) ← lowerImpureLetValuePure ctx st decl.value rawDeclTy
            let isBox := match decl.value with | .box _ _ _ => true | _ => false
            let ty := inferImpureRhsTypePure st1 rhs rawDeclTy isBox
            let (dst, st2) := st1.allocFreshFVar decl.fvarId ty
            match rhs with
            | .isExclusive _ =>
              let (exclVar, st3) := st2.freshVar .i1
              let (kCode, st4) ← lowerImpureStepPure fuel ctx st3 (.inl k)
              return (.letBind exclVar .i1 rhs (.letBind dst .i1 (.scalar (.unaryOp .not (.var exclVar))) kCode), st4)
            | _ =>
              let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
              return (.letBind dst ty rhs kCode, st3)
        | .fvar f args =>
          if ctx.allowClosures && !args.isEmpty then
            let (wrap, st2) ← lowerClosureApplyPure ctx st f args.toList decl.fvarId rawDeclTy
            let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
            return (wrap kCode, st3)
          else
            let (rhs, st1) ← lowerImpureLetValuePure ctx st decl.value rawDeclTy
            let isBox := match decl.value with | .box _ _ _ => true | _ => false
            let ty := inferImpureRhsTypePure st1 rhs rawDeclTy isBox
            let (dst, st2) := st1.allocFreshFVar decl.fvarId ty
            let st2' := match st.lookupFVar? f >>= st.getRawImm? with
              | some bty => st2.setRawImm dst bty
              | none => st2
            match rhs with
            | .isExclusive _ =>
              let (exclVar, st3) := st2'.freshVar .i1
              let (kCode, st4) ← lowerImpureStepPure fuel ctx st3 (.inl k)
              return (.letBind exclVar .i1 rhs (.letBind dst .i1 (.scalar (.unaryOp .not (.var exclVar))) kCode), st4)
            | _ =>
              let (kCode, st3) ← lowerImpureStepPure fuel ctx st2' (.inl k)
              return (.letBind dst ty rhs kCode, st3)
        | .pap fn args _ =>
          if ctx.allowClosures then
            let (wrap, st2) ← lowerPapPure ctx st fn args.toList decl.fvarId rawDeclTy
            let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
            return (wrap kCode, st3)
          else
            let (rhs, st1) ← lowerImpureLetValuePure ctx st decl.value rawDeclTy
            let isBox := match decl.value with | .box _ _ _ => true | _ => false
            let ty := inferImpureRhsTypePure st1 rhs rawDeclTy isBox
            let (dst, st2) := st1.allocFreshFVar decl.fvarId ty
            match rhs with
            | .isExclusive _ =>
              let (exclVar, st3) := st2.freshVar .i1
              let (kCode, st4) ← lowerImpureStepPure fuel ctx st3 (.inl k)
              return (.letBind exclVar .i1 rhs (.letBind dst .i1 (.scalar (.unaryOp .not (.var exclVar))) kCode), st4)
            | _ =>
              let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
              return (.letBind dst ty rhs kCode, st3)
        | _ =>
          let (rhs, st1) ← lowerImpureLetValuePure ctx st decl.value rawDeclTy
          match rhs with
          | .allocCtor cidx argVars scVars =>
            let (argVars', boxBinds, st1b) ← escapeBoxListPure ctx st1 argVars
            let (dst, st2) := st1b.allocFreshFVar decl.fvarId .objPtr
            let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
            return (wrapEscapeBoxPure boxBinds
              (.letBind dst .objPtr (.allocCtor cidx argVars' scVars) kCode), st3)
          | _ =>
            let isBox := match decl.value with | .box _ _ _ => true | _ => false
            let ty := inferImpureRhsTypePure st1 rhs rawDeclTy isBox
            let (dst, st2) := st1.allocFreshFVar decl.fvarId ty
            let st2' :=
              if ctx.allowStage1DHeap then
                match decl.value with
                | .erased => st2.setRawImm dst .i8
                | .box _ x _ =>
                  match st.lookupFVar? x with
                  | some srcVid =>
                    let svt := st.getVarType srcVid
                    if (isUnboxedScalarOrTuple svt || lnirTypeEq svt .f32) && boxScalarClassOk ctx.arch svt then
                      st2.setRawImm dst svt
                    else st2
                  | none => st2
                | _ => st2
              else st2
            match rhs with
            | .isExclusive _ =>
              let (exclVar, st3) := st2'.freshVar .i1
              let (kCode, st4) ← lowerImpureStepPure fuel ctx st3 (.inl k)
              return (.letBind exclVar .i1 rhs (.letBind dst .i1 (.scalar (.unaryOp .not (.var exclVar))) kCode), st4)
            | _ =>
              let (kCode, st3) ← lowerImpureStepPure fuel ctx st2' (.inl k)
              return (.letBind dst ty rhs kCode, st3)
      | .inc fvarId n _ _ k _ => do
        let v ← st.lookupBoundFVar fvarId
        let vt := st.getVarType v
        let (kCode, st2) ← lowerImpureStepPure fuel ctx st (.inl k)
        let code' ← lowerRefOpPure true v vt n kCode
        return (code', st2)
      | .dec fvarId n _ _ _ k _ => do
        let v ← st.lookupBoundFVar fvarId
        let vt := st.getVarType v
        let (kCode, st2) ← lowerImpureStepPure fuel ctx st (.inl k)
        let code' ← lowerRefOpPure false v vt n kCode
        return (code', st2)
      | .del fvarId k _ => do
        let objVid ← st.lookupBoundFVar fvarId
        let vt := st.getVarType objVid
        if ctx.allowStage1DHeap && isHeapPtrType vt then
          let (unitVid, st2) := st.freshVar .unit
          let (kCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inl k)
          return (.letBind unitVid .unit (.call "lean_native_del_obj" [objVid] .unit false) kCode, st3)
        else
          let (kCode, st2) ← lowerImpureStepPure fuel ctx st (.inl k)
          let code' ← lowerRefOpPure false objVid vt 1 kCode
          return (code', st2)
      | .setTag fvarId cidx k _ => do
        let objVid ← st.lookupBoundFVar fvarId
        let vt := st.getVarType objVid
        if !(ctx.allowStage1DHeap && isHeapPtrType vt) then
          throw "[lean-native] unsupported constructor tag mutation"
        let nextCtor? ← match st.resolveHeapCtor? ctx objVid fvarId with
          | some cur =>
            if ctx.hasSiblingEntry cur then
              match ctx.findSiblingCtor? cur cidx with
              | some nextC => .ok (some nextC)
              | none => .ok none
            else .ok none
          | none => .ok none
        let st1 := st.setActiveCtorOpt objVid nextCtor?
        let (tagVid, st2) := st1.freshVar .i64
        let (unitVid, st3) := st2.freshVar .unit
        let (kCode, st4) ← lowerImpureStepPure fuel ctx st3 (.inl k)
        return (.letBind tagVid .i64 (.scalar (.constU64 cidx.toUInt64))
          (.letBind unitVid .unit (.call "lean_native_ctor_set_tag" [objVid, tagVid] .unit false) kCode), st4)
      | .oset fvarId idx y k _ => do
        let objVid ← st.lookupBoundFVar fvarId
        let objTy := st.getVarType objVid
        if ctx.allowStage1DHeap && isHeapPtrType objTy then
          let (valVid, st2) ← lowerRealArg ctx st y true
          let (valVid', boxBind?, st2b) ← escapeBoxOnePure ctx st2 valVid
          let (idxVid, st3) := st2b.freshVar .i64
          let (unitVid, st4) := st3.freshVar .unit
          let (kCode, st5) ← lowerImpureStepPure fuel ctx st4 (.inl k)
          let boxBinds := match boxBind? with | some b => [b] | none => []
          return (wrapEscapeBoxPure boxBinds
            (.letBind idxVid .i64 (.scalar (.constU64 idx.toUInt64))
              (.letBind unitVid .unit (.call "lean_native_ctor_set" [objVid, idxVid, valVid'] .unit false) kCode)), st5)
        else if isUnboxedScalarOrTuple objTy then
          lowerImpureStepPure fuel ctx st (.inl k)
        else
          throw "[lean-native] Unsupported heap field mutation in Stage 1B"
      | .uset fvarId i y k _ => do
        let objVid ← st.lookupBoundFVar fvarId
        let objTy := st.getVarType objVid
        if isUnboxedScalarOrTuple objTy || !ctx.allowStage1DHeap || !isHeapPtrType objTy then
          throw "[lean-native] Unsupported heap field mutation in Stage 1B"
        let some cname := st.resolveHeapCtor? ctx objVid fvarId
          | throw "[lean-native] Unsupported scalar field mutation: constructor of the heap object is not statically known (C1.2)"
        let some spec := ctx.findLayout? cname
          | throw s!"[lean-native] Unknown constructor layout `{cname}`"
        let some (slot, _) := spec.usizeSlot? i
          | throw s!"[lean-native] Unsupported scalar mutation [{i},0] of `{cname}`: no C1.2 slot"
        let valVid ← st.lookupBoundFVar y
        let (idxVid, st3) := st.freshVar .i64
        let (unitVid, st4) := st3.freshVar .unit
        let (kCode, st5) ← lowerImpureStepPure fuel ctx st4 (.inl k)
        return (.letBind idxVid .i64 (.scalar (.constU64 slot.toUInt64))
          (.letBind unitVid .unit (.call "lean_native_ctor_set_scalar" [objVid, idxVid, valVid] .unit false) kCode), st5)
      | .sset fvarId n off y _ k _ => do
        let objVid ← st.lookupBoundFVar fvarId
        let objTy := st.getVarType objVid
        if isUnboxedScalarOrTuple objTy || !ctx.allowStage1DHeap || !isHeapPtrType objTy then
          throw "[lean-native] Unsupported heap field mutation in Stage 1B"
        let some cname := st.resolveHeapCtor? ctx objVid fvarId
          | throw "[lean-native] Unsupported scalar field mutation: constructor of the heap object is not statically known (C1.2)"
        let some spec := ctx.findLayout? cname
          | throw s!"[lean-native] Unknown constructor layout `{cname}`"
        let some (slot, _) := spec.scalarSlot? n off
          | throw s!"[lean-native] Unsupported scalar mutation [{n},{off}] of `{cname}`: no C1.2 slot"
        let valVid ← st.lookupBoundFVar y
        let (idxVid, st3) := st.freshVar .i64
        let (unitVid, st4) := st3.freshVar .unit
        let (kCode, st5) ← lowerImpureStepPure fuel ctx st4 (.inl k)
        return (.letBind idxVid .i64 (.scalar (.constU64 slot.toUInt64))
          (.letBind unitVid .unit (.call "lean_native_ctor_set_scalar" [objVid, idxVid, valVid] .unit false) kCode), st5)
      | .cases c => do
        let condVar ← st.lookupBoundFVar c.discr
        let condTy := st.getVarType condVar
        let ordered := orderAltsPure c.alts.toList
        if (ctx.allowStage1DHeap || c.typeName == ``Bool) && isHeapPtrType condTy then
          let (tagVar, st2) := st.freshVar .i64
          let (altsCode, st3) ← lowerImpureStepPure fuel ctx st2 (.inr (tagVar, false, 0, some c.discr, ordered))
          return (.letBind tagVar .i64 (.call "lean_native_ctor_tag" [condVar] .i64 false) altsCode, st3)
        else if !isSupportedStage1BScalarType condTy ctx.arch then
          throw s!"[lean-native] Unsupported cases scrutinee type `{c.typeName}`"
        else
          lowerImpureStepPure fuel ctx st (.inr (condVar, casesOnBool ctx.allowStage1DHeap c || lnirTypeEq condTy .i1, 0, none, ordered))
      | .return fvarId => do
        let v ← st.lookupBoundFVar fvarId
        if ctx.retIsHeapPtr || st.retIsHeapPtr then
          let (v', boxBind?, st1) ← escapeBoxOnePure ctx st v
          let boxBinds := match boxBind? with | some b => [b] | none => []
          return (wrapEscapeBoxPure boxBinds (.ret v'), st1)
        else
          return (.ret v, st)
      | .unreach _ =>
        .ok (.unreachable, st)
      | .fun decl _ _ =>
        .error s!"[lean-native] Unsupported local function `{decl.binderName}` in pure core"
      | .jp decl k =>
        if hasJmpToPure fuel decl.fvarId (.inl decl.value) then
          .error <| s!"[lean-native] unsupported recursive join point `{decl.fvarId.name}`: " ++
            "LCNF scopes a join point only in its continuation and LNIR has no loop"
        else
          let stWithJp := st.setJpDecl decl.fvarId decl.params.toList decl.value
          lowerImpureStepPure fuel ctx stWithJp (.inl k)
      | .jmp fvarId args => do
        let some (jpParams, jpBody) := st.lookupJp? fvarId
          | throw s!"[lean-native] unsupported unmapped join point `{fvarId.name}`"
        let (binds, st1) ← bindJpCallArgsPure ctx st jpParams args.toList
        let savedFVars := st1.fvarMap
        let savedActive := st1.activeCtor
        let savedJps := st1.jpDecls
        let savedExcl := st1.excluded
        let savedRawImm := st1.rawImm
        let stIn := applyJpParamMapPure st1 binds
        let (bodyCode, stOut) ← lowerImpureStepPure fuel ctx stIn (.inl jpBody)
        return (wrapJpCallBindsPure binds bodyCode,
          { stOut with fvarMap := savedFVars, activeCtor := savedActive, jpDecls := savedJps, excluded := savedExcl, rawImm := savedRawImm })

/-- Lower a real `Lean.Compiler.LCNF.Code .impure` block in pure `RealBridgeState`. -/
def lowerRealLCNFCode (fuel : Nat) (ctx : RealBridgeCtx) (st : RealBridgeState)
    (code : Lean.Compiler.LCNF.Code .impure) : Except String (LNIRCode × RealBridgeState) :=
  lowerImpureStepPure fuel ctx st (.inl code)

/-- Infer the returned LNIRType of a lowered `LNIRCode` block when a `.tuple` is returned. -/
def inferReturnedTypePure : Nat → LNIRCode → Option LNIRType
  | 0, _ => none
  | _ + 1, .letBind dst ty _ (.ret rv) => if dst == rv then some ty else none
  | fuel + 1, .letBind _ _ _ k => inferReturnedTypePure fuel k
  | fuel + 1, .rawStore _ _ _ _ k => inferReturnedTypePure fuel k
  | fuel + 1, .incRef _ _ k => inferReturnedTypePure fuel k
  | fuel + 1, .decRef _ _ k => inferReturnedTypePure fuel k
  | fuel + 1, .parFor _ _ _ _ _ k => inferReturnedTypePure fuel k
  | fuel + 1, .ite _ t e => inferReturnedTypePure fuel t <|> inferReturnedTypePure fuel e
  | _, _ => none

/-- Intern parameter list of a real `Lean.Compiler.LCNF.Decl .impure` left-to-right. -/
def internRealParams (ctx : RealBridgeCtx) (st : RealBridgeState) :
    List (Lean.Compiler.LCNF.Param .impure) → List LNIRParam × RealBridgeState
  | [] => ([], st)
  | p :: ps =>
    let pTy := ctx.lowerParamType p
    let (vid, st1) := st.internFVar p.fvarId pTy true
    let param : LNIRParam := { id := vid, name := p.binderName.toString, ty := pTy, borrow := p.borrow }
    let (rest, st2) := internRealParams ctx st1 ps
    (param :: rest, st2)

/-- Lower a real `Lean.Compiler.LCNF.Decl .impure` in pure `RealBridgeState` (`lowerRealDecl`). -/
def lowerRealLCNFDecl (fuel : Nat) (ctx : RealBridgeCtx) (decl : Lean.Compiler.LCNF.Decl .impure)
    (mangledName : String := decl.name.toString) : Except String LNIRDecl := do
  match decl.value with
  | .extern _ =>
    throw s!"[lean-native] Unsupported `@[extern]` declaration `{decl.name}` in Stage 1B"
  | .code c =>
    let (lnirParams, stParams0) := internRealParams ctx {} decl.params.toList
    let retTy := lowerGroundImpureTypeWith ctx decl.type
    let stParams := { stParams0 with retIsHeapPtr := ctx.allowStage1DHeap && isHeapPtrType retTy }
    let (body, _) ← lowerRealLCNFCode fuel ctx stParams c
    let effRetTy := match inferReturnedTypePure (fuel + 16) body with
      | some (.tuple fs) => .tuple fs
      | _ => retTy
    return {
      name := mangledName
      params := lnirParams
      retTy := effRetTy
      body := body
      assurance := .tested
      isGpuCand := lnirParams.all (fun p => p.ty.isGpuCompatible) && effRetTy.isGpuCompatible
    }

/-- `lowerRealLCNFDecl` together with the final `RealBridgeState` of its body lowering, so the
    driver lowers a body once (`lowerRealLCNFDeclWithState_fst` relates the two). -/
def lowerRealLCNFDeclWithState (fuel : Nat) (ctx : RealBridgeCtx) (decl : Lean.Compiler.LCNF.Decl .impure)
    (mangledName : String := decl.name.toString) : Except String (LNIRDecl × RealBridgeState) := do
  match decl.value with
  | .extern _ =>
    throw s!"[lean-native] Unsupported `@[extern]` declaration `{decl.name}` in Stage 1B"
  | .code c =>
    let (lnirParams, stParams0) := internRealParams ctx {} decl.params.toList
    let retTy := lowerGroundImpureTypeWith ctx decl.type
    let stParams := { stParams0 with retIsHeapPtr := ctx.allowStage1DHeap && isHeapPtrType retTy }
    let (body, stEnd) ← lowerRealLCNFCode fuel ctx stParams c
    let effRetTy := match inferReturnedTypePure (fuel + 16) body with
      | some (.tuple fs) => .tuple fs
      | _ => retTy
    return ({
      name := mangledName
      params := lnirParams
      retTy := effRetTy
      body := body
      assurance := .tested
      isGpuCand := lnirParams.all (fun p => p.ty.isGpuCompatible) && effRetTy.isGpuCompatible
    }, stEnd)

/-- The declaration half of `lowerRealLCNFDeclWithState` is exactly `lowerRealLCNFDecl`. -/
theorem lowerRealLCNFDeclWithState_fst (fuel : Nat) (ctx : RealBridgeCtx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (mangledName : String) :
    (lowerRealLCNFDeclWithState fuel ctx decl mangledName).map Prod.fst =
      lowerRealLCNFDecl fuel ctx decl mangledName := by
  unfold lowerRealLCNFDeclWithState lowerRealLCNFDecl
  cases decl.value with
  | extern _ => rfl
  | code c =>
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases lowerRealLCNFCode fuel ctx
      { (internRealParams ctx {} decl.params.toList).2 with
        retIsHeapPtr := ctx.allowStage1DHeap && isHeapPtrType (lowerGroundImpureTypeWith ctx decl.type) } c <;> rfl

/-- Lower a module of first-order declarations, each under its mangled symbol (W2-L2). A `.fap` to a
    `ctx.localCallees` entry lowers to an `LNIR` `.call` of that entry's symbol. -/
def lowerRealLCNFModule (fuel : Nat) (ctx : RealBridgeCtx) :
    List (Lean.Compiler.LCNF.Decl .impure × String) → Except String (List LNIRDecl)
  | [] => .ok []
  | (decl, sym) :: rest => do
    let d ← lowerRealLCNFDecl fuel ctx decl sym
    let ds ← lowerRealLCNFModule fuel ctx rest
    return d :: ds

end LeanNative.IR.RealLCNFBridge
