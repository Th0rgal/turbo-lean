import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.RuntimeAbiTable

namespace LeanNative.Backend.LLVM

open LeanSys.Par
open LeanNative.IR
open LeanNative.Backend.TargetIR (IntWidth RegName)
open LeanNative.Backend.LLVMAst (LLVMInstr Operand)

/-- Typed-AST emission for the fragment accepted by `LLVMLower`, retaining its
explicit failure result for unsupported declarations. -/
def emitDeclLLVMViaAST (d : LNIRDecl) : Option String :=
  (LLVMLower.lowerModuleWithFacts d).map LLVMAst.PP.ppModule

def sanitizeSymbol (s : String) : String :=
  let res := String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')
  if res.isEmpty then "ln_anon" else res

def targetDataLayout (t : TargetArch) : String :=
  t.dataLayout

def cpuTriple : TargetArch → String
  | .nvptx64 | .hybridCpuGpu => "x86_64-pc-linux-gnu"
  | t => t.llvmTriple

def tupleFieldLLVMType (f : LNIRType) : String := if f.is256Bit then "i256" else "i64"

def slotLLVMType : LNIRType → String
  | .objPtr | .taggedPtr | .sarray _ | .rawPtr _ | .storageMap => "ptr"
  | .u256 | .i256 => "i256"
  | .tuple fs => "{ " ++ String.intercalate ", " (fs.map tupleFieldLLVMType) ++ " }"
  | _ => "i64"

def sigLLVMType (target : TargetArch := .x86_64) : LNIRType → String
  | .unit => "void"
  | .i1 | .i8 => "i8"
  | .i16 => "i16"
  | .i32 => "i32"
  | .f64 => "double"
  | .usize => if target.isILP32 then "i32" else "i64"
  | ty => slotLLVMType ty

def sigLLVMAttr (target : TargetArch := .x86_64) : LNIRType → String
  | .i1 | .i8 | .i16 => if target == .arm64 || target == .androidArm64 then "" else "zeroext "
  | _ => ""

/-- H3.1 (C4.2): the stock-layout ctor runtime helpers the RC-ADT LLVM leaf calls, with each
    argument's ABI kind (`true` = `ptr`, `false` = `i64`). -/
def rcAdtCtorCallSig? : String → Option (List Bool)
  | "lean_native_ctor_set" => some [true, false, true]
  | "lean_native_ctor_set_scalar" => some [true, false, false]
  | "lean_native_ctor_set_tag" => some [true, false]
  | "lean_native_del_obj" => some [true]
  | "lean_native_ctor_tag" => some [true]
  | "lean_native_dec_box" => some [true]
  | _ => none

/-- Heap-object pointer types: never `noalias` (two arguments may share one object). -/
def isCtorObjType : LNIRType → Bool | .objPtr | .taggedPtr => true | _ => false

def isNarrowSigType (target : TargetArch) (ty : LNIRType) : Bool :=
  let sTy := sigLLVMType target ty
  sTy == "i8" || sTy == "i16" || sTy == "i32"

partial def collectScalarVars : ScalarExpr → List (VarId × LNIRType)
  | .constU64 _ | .constBool _ => []
  | .var id => [(id, .i64)]
  | .binOp _ l r => collectScalarVars l ++ collectScalarVars r
  | .unaryOp _ a => collectScalarVars a
  | .select c t e | .fma c t e => collectScalarVars c ++ collectScalarVars t ++ collectScalarVars e

def collectExprVars : LNIRExpr → List (VarId × LNIRType)
  | .scalar e => collectScalarVars e
  | .constU256 _ => []
  | .mulDivDown a b d | .mulDivUp a b d => [(a, .u256), (b, .u256), (d, .u256)]
  | .storageLoad m s => [(m, .storageMap), (s, .u256)]
  | .storageStore m s v => [(m, .storageMap), (s, .u256), (v, .u256)]
  | .mkTuple fs => fs.map (·, .i64)
  | .projTuple tv _ => [(tv, .i64)]
  | .allocCtor _ ofs sfs => ofs.map (·, .objPtr) ++ sfs.map (·, .i64)
  | .ctorGetObj v _ | .ctorGetScalar v _ _ | .isExclusive v | .sarrayLen v | .unboxScalar v _ => [(v, .objPtr)]
  | .sarrayDataPtr av et | .sarrayEnsureExclusive av et => [(av, .sarray et)]
  | .sarrayGet av iv et => [(av, .sarray et), (iv, .i64)]
  | .sarraySet av iv vv et => [(av, .sarray et), (iv, .i64), (vv, et)]
  | .rawLoad pv iv et => [(pv, .rawPtr et), (iv, .i64)]
  | .boxScalar vv ty => [(vv, ty)]
  | .call _ args _ _ => args.map (·, .i64)

/-- Collect all `(VarId, LNIRType)` bindings and references in an `LNIRCode` block so we can pre-allocate
    type-consistent `alloca` slots in the function `entry` block. -/
partial def collectCodeVars (code : LNIRCode) : List (VarId × LNIRType) :=
  match code with
  | .letBind dst ty rhs k => (dst, ty) :: collectExprVars rhs ++ collectCodeVars k
  | .rawStore pv iv vv et k => (pv, .rawPtr et) :: (iv, .i64) :: (vv, et) :: collectCodeVars k
  | .incRef ov _ k => (ov, .objPtr) :: collectCodeVars k
  | .decRef ov _ k => (ov, .objPtr) :: collectCodeVars k
  | .ite cv t e => (cv, .i64) :: collectCodeVars t ++ collectCodeVars e
  | .seqFor idxVar loVar hiVar accVar accInit accTy stepBody k =>
    (idxVar, .i64) :: (loVar, .i64) :: (hiVar, .i64) :: (accVar, accTy) :: (accInit, accTy) ::
      (collectCodeVars stepBody ++ collectCodeVars k)
  | .parFor outVar lenVar inputs elemTy kernel k =>
    let kVars := match kernel with
      | .customScalar iv ins body => (iv, .i64) :: ins.map (fun v => (v, elemTy)) ++ collectScalarVars body
      | _ => []
    (outVar, .sarray elemTy) :: (lenVar, .i64) ::
      (inputs.map (fun v => (v, .sarray elemTy))) ++ kVars ++ collectCodeVars k
  | .ret v => [(v, .i64)]
  | .unreachable => []

/-- Binding sites only (`letBind`, loop index/accumulator, `parFor` output and kernel index):
    their declared types are authoritative over the fallbacks guessed from references. -/
partial def collectCodeDecls : LNIRCode → List (VarId × LNIRType)
  | .letBind dst ty _ k => (dst, ty) :: collectCodeDecls k
  | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k => collectCodeDecls k
  | .ite _ t e => collectCodeDecls t ++ collectCodeDecls e
  | .seqFor idxVar _ _ accVar _ accTy stepBody k =>
    (idxVar, .i64) :: (accVar, accTy) :: (collectCodeDecls stepBody ++ collectCodeDecls k)
  | .parFor outVar _ _ elemTy kernel k =>
    let kDecls := match kernel with
      | .customScalar iv _ _ => [(iv, .i64)]
      | _ => []
    (outVar, .sarray elemTy) :: kDecls ++ collectCodeDecls k
  | .ret _ | .unreachable => []

/-- Deduplicate variable declarations, keeping the first recorded type for each `VarId`. -/
def dedupVars (vars : List (VarId × LNIRType)) : List (VarId × LNIRType) :=
  vars.foldl (fun acc (vid, ty) =>
    if acc.any (fun (id, _) => id == vid) then acc
    else acc ++ [(vid, ty)]
  ) []

/-- Slot types for a declaration: parameters, then binding sites, then reference fallbacks. -/
def declSlotVars (d : LNIRDecl) : List (VarId × LNIRType) :=
  dedupVars (d.params.map (fun p => (p.id, p.ty)) ++ collectCodeDecls d.body ++ collectCodeVars d.body)

/-- Syntactic check whether an `LNIRExpr` performs heap allocation, boxing, or CoW exclusivity checks. -/
def exprHasHeapOps : LNIRExpr → Bool
  | .allocCtor _ _ _ | .sarrayEnsureExclusive _ _ | .boxScalar _ _ => true
  | _ => false

/-- Syntactic check whether an `LNIRCode` block performs RC or heap operations. -/
def codeHasHeapOps : LNIRCode → Bool
  | .incRef _ _ _ | .decRef _ _ _ => true
  | .letBind _ _ rhs k => exprHasHeapOps rhs || codeHasHeapOps k
  | .rawStore _ _ _ _ k => codeHasHeapOps k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => codeHasHeapOps t || codeHasHeapOps e
  | .parFor _ _ _ _ _ k => true || codeHasHeapOps k
  | .ret _ | .unreachable => false

/-- Syntactic check whether an `LNIRCode` block contains a data-parallel `parFor` loop. -/
def codeHasParFor : LNIRCode → Bool
  | .parFor _ _ _ _ _ _ => true
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k => codeHasParFor k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => codeHasParFor t || codeHasParFor e
  | .ret _ | .unreachable => false

/-- Syntactic check whether an `LNIRCode` block contains EVM 256-bit `.storageLoad` or `.storageStore`. -/
def codeHasStorageOps : LNIRCode → Bool
  | .letBind _ _ (.storageLoad _ _) _ | .letBind _ _ (.storageStore _ _ _) _ => true
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k => codeHasStorageOps k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => codeHasStorageOps t || codeHasStorageOps e
  | .ret _ | .unreachable => false

/-- Syntactic check whether a `ScalarExpr` exercises AArch64 crypto/carryless intrinsics (`clmul64`, `clmul64Hi`, `eor3`). -/
partial def scalarHasCryptoOps : ScalarExpr → Bool
  | .constU64 _ | .constBool _ | .var _ => false
  | .binOp .clmul64 _ _ | .binOp .clmul64Hi _ _ | .binOp .eor3 _ _ => true
  | .binOp _ l r => scalarHasCryptoOps l || scalarHasCryptoOps r
  | .unaryOp _ a => scalarHasCryptoOps a
  | .select c t e | .fma c t e => scalarHasCryptoOps c || scalarHasCryptoOps t || scalarHasCryptoOps e

def exprHasCryptoOps : LNIRExpr → Bool
  | .scalar e => scalarHasCryptoOps e
  | _ => false

/-- Syntactic check whether an `LNIRCode` block exercises AArch64 crypto/carryless intrinsics (`pmull64`, `eor3u`). -/
partial def codeHasCryptoOps : LNIRCode → Bool
  | .letBind _ _ rhs k => exprHasCryptoOps rhs || codeHasCryptoOps k
  | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k => codeHasCryptoOps k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => codeHasCryptoOps t || codeHasCryptoOps e
  | .parFor _ _ _ _ (.customScalar _ _ body) k => scalarHasCryptoOps body || codeHasCryptoOps k
  | .parFor _ _ _ _ _ k => codeHasCryptoOps k
  | .ret _ | .unreachable => false

/-- Select and certify the optimal `RcMode` for `d` from its LNIR AST via `RcMode.verifySafe`:
    - Pure scalar / slice declarations (`hasHeap = 0`) -> `.freestanding` (`0`)
    - Single-threaded heap declarations (`hasHeap = 1, isMt = 0`) -> `.singleThreaded` (`1`)
    - Multi-threaded / `parFor` declarations (`hasHeap = 1, isMt = 1`) -> `.atomic` (`2`) -/
def selectDeclRcMode (d : LNIRDecl) : RcMode :=
  let hasHeap : UInt8 := if codeHasHeapOps d.body then 1 else 0
  let isMt : UInt8 := if codeHasParFor d.body then 1 else 0
  let cand : RcMode :=
    if hasHeap == 0 then .freestanding
    else if isMt == 0 then .singleThreaded
    else .atomic
  if RcMode.verifySafe cand.toCode hasHeap isMt == 1 then cand else .atomic

/-- Intrinsic hardware capabilities that `d` can exercise on an unconstrained AArch64 target.
    Note: `LNIRDecl` operates on integer/pointer/256-bit types, so `fp16`, `dotprod`, `i8mm`, `bf16`,
    and `sme2` are `false`; `sve2`/`sveBitperm` are exercised iff `d` contains a `parFor` loop;
    `sha3` is exercised iff `d` contains `clmul64`/`clmul64Hi`/`eor3`; `lse` iff `selectDeclRcMode d == .atomic`. -/
def declIntrinsicRequires (d : LNIRDecl) : IsaLevel :=
  let usesAtomic := selectDeclRcMode d == .atomic
  let usesSimd := codeHasParFor d.body
  let usesCrypto := codeHasCryptoOps d.body
  let base : ArmBase :=
    if usesSimd then .v9_0
    else if usesCrypto then .v8_5
    else if usesAtomic then .v8_2
    else .v8_0
  { base       := base
    neon       := true
    fp16       := false
    dotprod    := false
    i8mm       := false
    bf16       := false
    sve2       := usesSimd
    sveBitperm := usesSimd
    sme2       := false
    lse        := usesAtomic
    sha3       := usesCrypto }

/-- Exact `IsaLevel` capability profile exercised by `emitDeclLLVM` when lowering `d` under `targetIsa`.
    Each capability flag directly mirrors the exact guard in `emitDeclLLVM` / `emitScalarExpr` / `emitMetadataFooter`
    (never attributing `fp16`/`dotprod`/`i8mm`/`bf16` to integer `parFor` loops, and gating `pmull64`/`eor3u` on `targetIsa.sha3`). -/
def codegenRequires (d : LNIRDecl) (targetIsa : IsaLevel := IsaLevel.arm64Baseline) : IsaLevel :=
  let usesAtomic := (selectDeclRcMode d == .atomic) && targetIsa.lse
  let usesSimd := codeHasParFor d.body
  let usesCrypto := codeHasCryptoOps d.body && targetIsa.sha3
  let emitSve2 := usesSimd && targetIsa.sve2
  let emitBitperm := emitSve2 && targetIsa.sveBitperm
  let reqRank :=
    if emitSve2 then 4
    else if usesCrypto then 2
    else if usesAtomic then 1
    else 0
  { base       := ArmBase.ofRank (Nat.min reqRank targetIsa.base.rank)
    neon       := targetIsa.neon
    fp16       := false
    dotprod    := false
    i8mm       := false
    bf16       := false
    sve2       := emitSve2
    sveBitperm := emitBitperm
    sme2       := false
    lse        := usesAtomic
    sha3       := usesCrypto }

theorem codegen_rank_le_target (s c a : Bool) (b : ArmBase) :
    decide ((ArmBase.ofRank (Nat.min (if s then 4 else if c then 2 else if a then 1 else 0) b.rank)).rank ≤ b.rank) = true := by
  cases s <;> cases c <;> cases a <;> cases b <;> rfl

/-- Formal capability admission theorem: for every `LNIRDecl` `d` and target `IsaLevel` `targetIsa`,
    the capabilities exercised by `emitDeclLLVM` (`codegenRequires d targetIsa`) satisfy `≤ targetIsa`. -/
theorem codegen_requires_le_target (d : LNIRDecl) (targetIsa : IsaLevel) :
    (codegenRequires d targetIsa).le targetIsa = true := by
  unfold codegenRequires IsaLevel.le
  dsimp only
  rw [codegen_rank_le_target]
  simp only [IsaLevel.bool_imp_self, IsaLevel.bool_and_imp_right, Bool.not_false, Bool.true_or, Bool.and_self]

/-- Pure list-based prefix check (reduces cleanly in the Lean kernel). -/
def strHasPrefix (s pfx : String) : Bool :=
  pfx.toList.isPrefixOf s.toList

/-- Pure list-based suffix check (reduces cleanly in the Lean kernel). -/
def strHasSuffix (s sfx : String) : Bool :=
  sfx.toList.reverse.isPrefixOf s.toList.reverse

/-- H3.4 (Slice 41, C1): deterministic boxed entry-point symbol for closure target `funId`
    (identical to `LeanNative.Runtime.closureBoxedSym`). -/
def closureBoxedSymLLVM (funId : Nat) : String :=
  "lean_closure_fn_" ++ toString funId ++ "___boxed"

/-- H3.4 (Slice 41, C1/C2): true iff `name` is a generated `closureBoxedSym` wrapper declaration. -/
def isClosureBoxedWrapperName (name : String) : Bool :=
  strHasPrefix name "lean_closure_fn_" && strHasSuffix name "___boxed"

/-- H3.4 (Slice 41, C2): maximum closure arity using direct `ptr` parameters (`lean_apply_1..16`). -/
def closureWrapperMaxDirectArity : Nat := 16

/-- H3.4 (Slice 41, C2): true iff `d` is a boxed closure wrapper with `arity > 16`, which must
    emit stock `libleanshared`'s single `lean_object**` (`ptr %arg_arr`) parameter signature. -/
def closureWrapperUsesArgArray (d : LNIRDecl) : Bool :=
  isClosureBoxedWrapperName d.name && d.params.length > closureWrapperMaxDirectArity

/-- H3.4 (Slice 41, C4): UTF-8 scalar-value count (number of non-continuation bytes) for
    `lean_mk_string_unchecked(ptr, byteLen, charLen)`. -/
def utf8CharLenLLVM (bytes : List UInt8) : Nat :=
  (bytes.filter fun b => (b &&& 0xC0) != 0x80).length

/-- Uppercase hexadecimal digit for LLVM `c"...\XX"` byte escapes. -/
private def hexDigitCharLLVM (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'A' | 11 => 'B' | 12 => 'C' | 13 => 'D' | 14 => 'E' | _ => 'F'

/-- Format a byte sequence as an LLVM IR NUL-terminated string constant body (without `c"..."`). -/
def formatLLVMByteString (bytes : List UInt8) : String :=
  let esc (b : UInt8) : String :=
    let n := b.toNat
    if 32 ≤ n && n ≤ 126 && n != 34 && n != 92 then
      String.ofList [Char.ofNat n]
    else
      String.ofList ['\\', hexDigitCharLLVM (n / 16), hexDigitCharLLVM (n % 16)]
  String.join (bytes.map esc) ++ "\\00"

/-- H3.4 (Slice 41, C4): extract the static UTF-8 byte sequence (without trailing NUL) from an
    `allocCtor 249 [] [tupVar]` string literal lowered by `RealLCNFBridge`. Fails closed (`none`)
    if `scalars` is not a single constant byte-tuple ending in `0` with every byte `< 256`. -/
def extractConstStrBytes? (constU64s : List (VarId × UInt64))
    (constTuples : List (VarId × List VarId)) (scalars : List VarId) : Option (List UInt8) :=
  match scalars with
  | [tupVar] =>
    match constTuples.lookup tupVar with
    | none => none
    | some elemVars =>
      let bytes? := elemVars.mapM fun v =>
        match constU64s.lookup v with
        | some w => if w.toNat < 256 then some (UInt8.ofNat w.toNat) else none
        | none => none
      match bytes? with
      | some bs =>
        if !bs.isEmpty && bs.getLast? == some 0 then some bs.dropLast else none
      | none => none
  | _ => none

/-- Reconstruct an arbitrary-precision `Nat` from canonical little-endian base-`2^64` limbs. -/
def limbsToNatLLVM (limbs : List UInt64) : Nat :=
  limbs.foldr (fun w acc => acc * (2 ^ 64) + w.toNat) 0

/-- H3.4 (Slice 41, C4): extract the static big-`Nat` value from an `allocCtor 250 [] limbVars`
    literal lowered by `RealLCNFBridge`. Fails closed (`none`) if `scalars` is empty or any limb
    is not statically known. -/
def extractConstBigNat? (constU64s : List (VarId × UInt64)) (scalars : List VarId) : Option Nat :=
  if scalars.isEmpty then none
  else (scalars.mapM fun v => constU64s.lookup v).map limbsToNatLLVM

/-- H3.4 (Slice 41, C4): hosted 64-bit literal constructor extern declarations (`libleanshared.so`). -/
def hostedLiteralExternDecls : List String := [
  "declare ptr @lean_mk_string_unchecked(ptr, i64, i64)",
  "declare ptr @lean_cstr_to_nat(ptr)",
  "declare ptr @lean_big_usize_to_nat(i64)"
]

/-- Collect tuple variables that ONLY feed `allocCtor 249 [] [tupVar]` (never used anywhere else),
    so huge string-literal byte tuples do not allocate multi-hundred-field stack aggregates. -/
private partial def collectNonStr249Uses : LNIRCode → List VarId
  | .letBind _ _ (.allocCtor 249 [] [_]) k => collectNonStr249Uses k
  | .letBind _ _ rhs k => (collectExprVars rhs).map Prod.fst ++ collectNonStr249Uses k
  | .rawStore pv iv vv _ k => [pv, iv, vv] ++ collectNonStr249Uses k
  | .incRef ov _ k | .decRef ov _ k => ov :: collectNonStr249Uses k
  | .ite cv t e => cv :: collectNonStr249Uses t ++ collectNonStr249Uses e
  | .seqFor _ lo hi _ accInit _ body k =>
    [lo, hi, accInit] ++ collectNonStr249Uses body ++ collectNonStr249Uses k
  | .parFor _ len inputs _ kernel k =>
    let kVars := match kernel with
      | .customScalar _ ins body => ins ++ (collectScalarVars body).map Prod.fst
      | _ => []
    len :: inputs ++ kVars ++ collectNonStr249Uses k
  | .ret v => [v]
  | .unreachable => []

private partial def collectStr249TupleCandidates : LNIRCode → List VarId
  | .letBind _ _ (.allocCtor 249 [] [tupVar]) k => tupVar :: collectStr249TupleCandidates k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    collectStr249TupleCandidates k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    collectStr249TupleCandidates t ++ collectStr249TupleCandidates e
  | .ret _ | .unreachable => []

private def strLitOnlyTupleVars (d : LNIRDecl) : List VarId :=
  let cands := collectStr249TupleCandidates d.body
  if cands.isEmpty then []
  else
    let otherUses := (d.params.map (·.id)) ++ collectNonStr249Uses d.body
    cands.filter fun v => !otherUses.contains v

/-- Mutable state for emitting LLVM instructions within a single declaration. -/
structure EmitState where
  optimized : Bool
  target    : TargetArch := .x86_64
  isa       : IsaLevel := IsaLevel.arm64Baseline
  rcMode    : RcMode := .atomic
  localScalarSigs : List (String × List LNIRType × LNIRType) := []
  closureBoxedDecls : List String := []
  strLitSkipTuples  : List VarId := []
  declGlobalPrefix  : String := "ln"
  retainedFacts : FactEnv := []
  varTypes  : List (VarId × LNIRType)
  nextTmp   : Nat := 0
  scalarBindings : List (VarId × String) := []
  ptrBindings    : List (VarId × String) := []
  constU64Bindings   : List (VarId × UInt64) := []
  constTupleBindings : List (VarId × List VarId) := []
  emittedGlobals   : List String := []
  usedRuntimeShims : List RuntimeShimAbi := []
  lines     : List String := []
  deriving Inhabited

/-- Retained `nsw`/`nuw` flags for `lhs op rhs`, via the typed `LLVMLower` fact lookups. -/
def retainedOverflowFlags (facts : FactEnv) (op : BinOp) : ScalarExpr → ScalarExpr → LLVMAst.OverflowFlags
  | .var a, .var b =>
    match op with
    | .add => LLVMLower.overflowOf facts false a b
    | .sub => LLVMLower.subFlagsOf facts a b
    | .mul => LLVMLower.overflowOf facts true a b
    | _ => .none
  | _, _ => .none

def retainedAlignForPtr (facts : FactEnv) (ptrVar : VarId) (fallback : Nat := 8) : Nat :=
  let rec go : FactEnv → Nat
    | [] => fallback
    | .alignedPtr p n :: rest =>
      if p == ptrVar && n > fallback && (n &&& (n - 1)) == 0 && n % fallback == 0 then n
      else go rest
    | _ :: rest => go rest
  go facts

abbrev EmitM := StateM EmitState

/-- Fresh `"{prefixStr}_{k}"` name: a block label, or an `LLVMAst` register (no `%`). -/
def freshLabel (prefixStr : String := "bb") : EmitM String :=
  modifyGet fun st => (s!"{prefixStr}_{st.nextTmp}", { st with nextTmp := st.nextTmp + 1 })

def freshTmp (prefixStr : String := "t") : EmitM String := return "%" ++ (← freshLabel prefixStr)

/-- `LLVMAst` register operand for a `%name` SSA value from the string-level helpers. -/
def regOp (v : String) : Operand := .reg (v.drop 1).toString

def emitLine (line : String) : EmitM Unit := do
  modify fun st => { st with lines := st.lines ++ [line] }

/-- Emit typed `LLVMAst` instructions through the proved `LLVMAst.PP.ppInstr` printer. -/
def emitInstrs (is : List LLVMInstr) : EmitM Unit :=
  modify fun st => { st with lines := st.lines ++ is.map ("  " ++ LLVMAst.PP.ppInstr ·) }

/-- Run a counter-indexed `LLVMLower` builder on the shared counter (its `t{k}` registers
never collide with the `_`-suffixed `freshTmp` names) and emit its instructions. -/
def emitBuilt (b : Nat → RegName × Nat × List LLVMInstr) : EmitM Operand := do
  let (r, k, is) := b (← get).nextTmp
  modify fun st => { st with nextTmp := k }
  emitInstrs is
  return .reg r

def getVarSlotType (vid : VarId) : EmitM LNIRType := do
  return ((← get).varTypes.lookup vid).getD .i64

private def loadVarSlotRaw (vid : VarId) (pfx : String) : EmitM (String × String) := do
  let llvmTy := slotLLVMType (← getVarSlotType vid)
  let raw ← freshTmp pfx
  emitLine s!"  {raw} = load {llvmTy}, ptr %slot_v{vid}, align 8"
  return (llvmTy, raw)

/-- Load a `VarId` as an `i64` SSA value (converting `ptr` via `ptrtoint` or `i256` via `trunc` if necessary). -/
def loadVarAsI64 (vid : VarId) : EmitM String := do
  let (llvmTy, raw) ← loadVarSlotRaw vid "ld"
  if llvmTy == "i64" then return raw
  else if llvmTy == "i256" then
    let c ← freshTmp "tr64"
    emitLine s!"  {c} = trunc i256 {raw} to i64"
    return c
  else if llvmTy == "ptr" then
    let c ← freshTmp "p2i"
    emitLine s!"  {c} = ptrtoint ptr {raw} to i64"
    return c
  else
    let c ← freshTmp "extr"
    emitLine s!"  {c} = extractvalue {llvmTy} {raw}, 0"
    return c

/-- Load a `VarId` as an `i256` SSA value (converting `i64` via `zext` if necessary). -/
def loadVarAsI256 (vid : VarId) : EmitM String := do
  let (llvmTy, raw) ← loadVarSlotRaw vid "ld256"
  if llvmTy == "i256" then return raw
  let v64 ← if llvmTy == "i64" then pure raw else loadVarAsI64 vid
  let c ← freshTmp "zext256"
  emitLine s!"  {c} = zext i64 {v64} to i256"
  return c

/-- Load a `VarId` as an LLVM `ptr` SSA value (converting `i64` via `inttoptr` if necessary). -/
def loadVarAsPtr (vid : VarId) : EmitM String := do
  match (← get).ptrBindings.lookup vid with
  | some v => return v
  | none =>
    let (llvmTy, raw) ← loadVarSlotRaw vid "ldp"
    if llvmTy == "ptr" then return raw
    else if llvmTy == "i64" || llvmTy == "i256" then
      let v64 ← if llvmTy == "i64" then pure raw else do
        let tr ← freshTmp "tr64"
        emitLine s!"  {tr} = trunc i256 {raw} to i64"
        pure tr
      let c ← freshTmp "i2p"
      emitLine s!"  {c} = inttoptr i64 {v64} to ptr"
      return c
    else return "null"

/-- Store an `i64` SSA value into `%slot_v{dst}`, coercing to the slot's type if needed. -/
def storeI64ToVar (dst : VarId) (valI64 : String) : EmitM Unit := do
  modify fun st => { st with ptrBindings := st.ptrBindings.filter (·.1 != dst) }
  let llvmTy := slotLLVMType (← getVarSlotType dst)
  if llvmTy == "i64" then
    emitLine s!"  store i64 {valI64}, ptr %slot_v{dst}, align 8"
  else if llvmTy == "i256" then
    let z ← freshTmp "zext256"
    emitLine s!"  {z} = zext i64 {valI64} to i256"
    emitLine s!"  store i256 {z}, ptr %slot_v{dst}, align 8"
  else if llvmTy == "ptr" then
    let p ← freshTmp "i2p"
    emitLine s!"  {p} = inttoptr i64 {valI64} to ptr"
    emitLine s!"  store ptr {p}, ptr %slot_v{dst}, align 8"
  else
    emitLine s!"  ; tuple slot %slot_v{dst} skipped scalar store"

/-- Store an `i256` SSA value into `%slot_v{dst}`, coercing to the slot's type if needed. -/
def storeI256ToVar (dst : VarId) (valI256 : String) : EmitM Unit := do
  modify fun st => { st with ptrBindings := st.ptrBindings.filter (·.1 != dst) }
  let llvmTy := slotLLVMType (← getVarSlotType dst)
  if llvmTy == "i256" then
    emitLine s!"  store i256 {valI256}, ptr %slot_v{dst}, align 8"
  else if llvmTy == "i64" || llvmTy == "ptr" then
    let tr ← freshTmp "tr64"
    emitLine s!"  {tr} = trunc i256 {valI256} to i64"
    storeI64ToVar dst tr
  else
    emitLine s!"  ; tuple slot %slot_v{dst} skipped i256 store"

/-- Store a `ptr` SSA value into `%slot_v{dst}`, coercing to the slot's type if needed. -/
def storePtrToVar (dst : VarId) (valPtr : String) : EmitM Unit := do
  modify fun st => { st with ptrBindings := st.ptrBindings.filter (·.1 != dst) }
  let llvmTy := slotLLVMType (← getVarSlotType dst)
  if llvmTy == "ptr" then
    emitLine s!"  store ptr {valPtr}, ptr %slot_v{dst}, align 8"
  else if llvmTy == "i64" || llvmTy == "i256" then
    let i ← freshTmp "p2i"
    emitLine s!"  {i} = ptrtoint ptr {valPtr} to i64"
    storeI64ToVar dst i
  else
    emitLine s!"  ; tuple slot %slot_v{dst} skipped ptr store"

/-- Copy value from `%slot_v{src}` to `%slot_v{dst}`. -/
def copyVarSlot (dst src : VarId) : EmitM Unit := do
  let llvmDst := slotLLVMType (← getVarSlotType dst)
  if llvmDst == "ptr" then storePtrToVar dst (← loadVarAsPtr src)
  else if llvmDst == "i256" then storeI256ToVar dst (← loadVarAsI256 src)
  else if llvmDst == "i64" then storeI64ToVar dst (← loadVarAsI64 src)
  else
    let llvmSrc := slotLLVMType (← getVarSlotType src)
    if llvmSrc == llvmDst then
      let tmp ← freshTmp "tup"
      emitLine s!"  {tmp} = load {llvmDst}, ptr %slot_v{src}, align 8"
      emitLine s!"  store {llvmDst} {tmp}, ptr %slot_v{dst}, align 8"
    else
      storeI64ToVar dst (← loadVarAsI64 src)

/-- Check whether a `ScalarExpr` references any 256-bit variable or 256-bit operator. -/
partial def scalarExprIs256Bit : ScalarExpr → EmitM Bool
  | .constU64 _ | .constBool _ => return false
  | .var id => return (← getVarSlotType id).is256Bit
  | .binOp (.addChecked256) _ _ | .binOp (.subChecked256) _ _ | .binOp (.mulChecked256) _ _ => return true
  | .binOp _ l r => return (← scalarExprIs256Bit l) || (← scalarExprIs256Bit r)
  | .unaryOp .clz256 _ => return true
  | .unaryOp _ a => scalarExprIs256Bit a
  | .select c t e | .fma c t e => return (← scalarExprIs256Bit c) || (← scalarExprIs256Bit t) || (← scalarExprIs256Bit e)

partial def scalarExprIsBoolValued : ScalarExpr → EmitM Bool
  | .constBool _ => return true
  | .constU64 _ => return false
  | .var id => return (← getVarSlotType id) == .i1
  | .binOp (.eq) _ _ | .binOp (.lt) _ _ | .binOp (.le) _ _ => return true
  | .binOp _ _ _ => return false
  | .unaryOp .not a => scalarExprIsBoolValued a
  | .unaryOp _ _ => return false
  | .select _ t e => return (← scalarExprIsBoolValued t) && (← scalarExprIsBoolValued e)
  | .fma _ _ _ => return false

abbrev LNIRScalarExpr := ScalarExpr

/-- HEAPOBJ_CONTRACT C2.3: branch to a fresh block reached only through `p ≠ null` **and** `p & 1 = 0`
    (a real `lean_object*`). The immediate/null path goes to `immLbl` (created by the caller). -/
def emitHeapGuard (p pfx immLbl : String) : EmitM Unit := do
  let isNull ← freshTmp (pfx ++ "_null")
  let pInt ← freshTmp (pfx ++ "_pint")
  let tagBit ← freshTmp (pfx ++ "_tbit")
  let isTagged ← freshTmp (pfx ++ "_tagged")
  let tagLbl ← freshLabel (pfx ++ "_tag")
  let heapLbl ← freshLabel (pfx ++ "_heap")
  emitLine s!"  {isNull} = icmp eq ptr {p}, null\n  br i1 {isNull}, label %{immLbl}, label %{tagLbl}"
  emitLine s!"{tagLbl}:\n  {pInt} = ptrtoint ptr {p} to i64\n  {tagBit} = and i64 {pInt}, 1"
  emitLine s!"  {isTagged} = icmp ne i64 {tagBit}, 0\n  br i1 {isTagged}, label %{immLbl}, label %{heapLbl}"
  emitLine s!"{heapLbl}:"

/-- C2.1: `UInt64`/`USize`/`Float`/`Float32` never fit the 63-bit in-pointer `lean_box` payload, so they are boxed
    as heap scalar objects (`lean_box_uint64`/`_usize`/`_float`/`_float32` layout: a 0-object ctor whose scalar
    area at byte `8` holds the bits). Returns the scalar byte width; narrower integers stay in-pointer. -/
def heapBoxWidth? : LNIRType → Option Nat
  | .i64 | .usize | .f64 => some 8
  | .f32 => some 4
  | _ => none

/-- Byte shift (`0` for 1B, `1` for 2B, `2` for 4B, `3` for 8B) and helper suffix for scalar-array elements. -/
private def sarrayElemSuffix : LNIRType → String
  | .i1 | .i8 => "_e1"
  | .i16 => "_e2"
  | .i32 | .f32 => "_e4"
  | _ => ""

/-- Emit target-aware `lean_sarray_object.m_size` load (byte offset 8, `size_t` = `i32` on ILP32 targets, `i64` on 64-bit). -/
private def emitSarraySizeLoad (pfx arrPtr : String) : EmitM String := do
  let target := (← get).target
  let szPtr ← freshTmp (pfx ++ "_ptr")
  emitLine s!"  {szPtr} = getelementptr inbounds i8, ptr {arrPtr}, i64 8"
  if target.isILP32 then
    let sz32 ← freshTmp (pfx ++ "_u32")
    let szVal ← freshTmp (pfx ++ "_val")
    emitLine s!"  {sz32} = load i32, ptr {szPtr}, align 4"
    emitLine s!"  {szVal} = zext i32 {sz32} to i64"
    return szVal
  else
    let szVal ← freshTmp (pfx ++ "_val")
    emitLine s!"  {szVal} = load i64, ptr {szPtr}, align 8"
    return szVal

/-- Element byte width stored in `lean_sarray_object.m_header.m_other` (`1`, `2`, `4`, or `8`). -/
private def sarrayElemByteSize : LNIRType → Nat
  | .i1 | .i8 => 1
  | .i16 => 2
  | .i32 | .f32 => 4
  | _ => 8

/-- Emit complete `lean_sarray_object` header (`m_rc = 1`, `m_cs_sz = 0`, `m_other = elemBytes`,
    `m_tag = LeanScalarArray = 248`) and target-aware `m_size`/`m_capacity` writes. -/
private def emitSarrayHeaderStores (pfx outArr nVal : String) (elemBytes : Nat) : EmitM Unit := do
  let target := (← get).target
  let csPtr ← freshTmp (pfx ++ "_cs_ptr")
  let otPtr ← freshTmp (pfx ++ "_ot_ptr")
  let tgPtr ← freshTmp (pfx ++ "_tg_ptr")
  let szPtr ← freshTmp (pfx ++ "_sz_ptr")
  let capPtr ← freshTmp (pfx ++ "_cap_ptr")
  emitLine s!"  store i32 1, ptr {outArr}, align 4"
  emitLine s!"  {csPtr} = getelementptr inbounds i8, ptr {outArr}, i64 4"
  emitLine s!"  store i16 0, ptr {csPtr}, align 2"
  emitLine s!"  {otPtr} = getelementptr inbounds i8, ptr {outArr}, i64 6"
  emitLine s!"  store i8 {elemBytes}, ptr {otPtr}, align 1"
  emitLine s!"  {tgPtr} = getelementptr inbounds i8, ptr {outArr}, i64 7"
  emitLine s!"  store i8 248, ptr {tgPtr}, align 1"
  emitLine s!"  {szPtr} = getelementptr inbounds i8, ptr {outArr}, i64 8"
  if target.isILP32 then
    let n32 ← freshTmp (pfx ++ "_n32")
    emitLine s!"  {n32} = trunc i64 {nVal} to i32"
    emitLine s!"  store i32 {n32}, ptr {szPtr}, align 4"
    emitLine s!"  {capPtr} = getelementptr inbounds i8, ptr {outArr}, i64 12"
    emitLine s!"  store i32 {n32}, ptr {capPtr}, align 4"
  else
    emitLine s!"  store i64 {nVal}, ptr {szPtr}, align 8"
    emitLine s!"  {capPtr} = getelementptr inbounds i8, ptr {outArr}, i64 16"
    emitLine s!"  store i64 {nVal}, ptr {capPtr}, align 8"

/-- Byte offset of `lean_sarray_object.m_data[]` (`16` on 32-bit ILP32 targets, `24` on 64-bit targets). -/
private def sarrayDataByteOffset (target : TargetArch) : Nat :=
  if target.isILP32 then 16 else 24

private def emitSarrayDataPtr (pfx arrPtr : String) : EmitM String := do
  let target := (← get).target
  let dataPtr ← freshTmp pfx
  emitLine s!"  {dataPtr} = getelementptr inbounds i8, ptr {arrPtr}, i64 {sarrayDataByteOffset target}"
  return dataPtr

/-- Emit target-ABI raw object allocation (`@malloc(i32)` on ILP32 targets; hosted/standalone
    unified `@lean_native_alloc_raw(i64)` on 64-bit targets) with `size_t` overflow trap.
    Every caller (`parFor` dot/non-dot) immediately initializes a complete `lean_sarray_object`
    header (`m_rc = 1`, `m_cs_sz = 0`, `m_other = elemBytes`, `m_tag = 248`, `m_size = m_capacity`). -/
private def emitTargetMalloc (pfx outArr bytesVal : String) (elemBound? : Option (String × UInt64) := none) : EmitM Unit := do
  let target := (← get).target
  let emitTrapIf (ovfCond : String) : EmitM Unit := do
    let trapLbl ← freshLabel (pfx ++ "_alloc_trap")
    let okLbl ← freshLabel (pfx ++ "_alloc_ok")
    emitLine s!"  br i1 {ovfCond}, label %{trapLbl}, label %{okLbl}"
    emitLine s!"{trapLbl}:\n  call void @llvm.trap()\n  unreachable\n{okLbl}:"
  if target.isILP32 then
    let ovfBytes ← freshTmp (pfx ++ "_ovf_b")
    let ovfCond ← match elemBound? with
      | some (nVal, maxElems) =>
        let ovfN ← freshTmp (pfx ++ "_ovf_n")
        let ovfAny ← freshTmp (pfx ++ "_ovf")
        emitLine s!"  {ovfN} = icmp ugt i64 {nVal}, {maxElems}"
        emitLine s!"  {ovfBytes} = icmp ugt i64 {bytesVal}, 4294967295"
        emitLine s!"  {ovfAny} = or i1 {ovfN}, {ovfBytes}"
        pure ovfAny
      | none =>
        emitLine s!"  {ovfBytes} = icmp ugt i64 {bytesVal}, 4294967295"
        pure ovfBytes
    emitTrapIf ovfCond
    let sz32 ← freshTmp (pfx ++ "_sz32")
    emitLine s!"  {sz32} = trunc i64 {bytesVal} to i32"
    emitLine s!"  {outArr} = call noalias ptr @malloc(i32 {sz32})"
  else
    match elemBound? with
    | some (nVal, maxElems) =>
      let ovfN ← freshTmp (pfx ++ "_ovf_n")
      emitLine s!"  {ovfN} = icmp ugt i64 {nVal}, {maxElems}"
      emitTrapIf ovfN
    | none => pure ()
    emitLine s!"  {outArr} = call noalias ptr @lean_native_alloc_raw(i64 {bytesVal})"

/-- Emit an element-width `getelementptr inbounds` + `load` (zero-extended to `i64`) at `idxVal` from `basePtr`. -/
private def emitTypedArrayLoadValue (pfx basePtr idxVal : String) (elemTy : LNIRType)
    (defaultAlign : Nat := 8) (valPfx? : Option String := none) : EmitM String := do
  let elemPtr ← freshTmp (pfx ++ "_gep")
  let vPfx := valPfx?.getD (pfx ++ "_val")
  match elemTy with
  | .i1 | .i8 =>
    let rawVal ← freshTmp (pfx ++ "_i8")
    let elemVal ← freshTmp vPfx
    emitLine s!"  {elemPtr} = getelementptr inbounds i8, ptr {basePtr}, i64 {idxVal}"
    emitLine s!"  {rawVal} = load i8, ptr {elemPtr}, align 1"
    emitLine s!"  {elemVal} = zext i8 {rawVal} to i64"
    return elemVal
  | .i16 =>
    let rawVal ← freshTmp (pfx ++ "_i16")
    let elemVal ← freshTmp vPfx
    emitLine s!"  {elemPtr} = getelementptr inbounds i16, ptr {basePtr}, i64 {idxVal}"
    emitLine s!"  {rawVal} = load i16, ptr {elemPtr}, align 2"
    emitLine s!"  {elemVal} = zext i16 {rawVal} to i64"
    return elemVal
  | .i32 | .f32 =>
    let rawVal ← freshTmp (pfx ++ "_i32")
    let elemVal ← freshTmp vPfx
    emitLine s!"  {elemPtr} = getelementptr inbounds i32, ptr {basePtr}, i64 {idxVal}"
    emitLine s!"  {rawVal} = load i32, ptr {elemPtr}, align 4"
    emitLine s!"  {elemVal} = zext i32 {rawVal} to i64"
    return elemVal
  | _ =>
    let elemVal ← freshTmp vPfx
    emitLine s!"  {elemPtr} = getelementptr inbounds i64, ptr {basePtr}, i64 {idxVal}"
    emitLine s!"  {elemVal} = load i64, ptr {elemPtr}, align {defaultAlign}"
    return elemVal

private def emitTypedArrayLoad (dst : VarId) (pfx basePtr idxVal : String) (elemTy : LNIRType)
    (defaultAlign : Nat := 8) : EmitM Unit := do
  let elemVal ← emitTypedArrayLoadValue pfx basePtr idxVal elemTy defaultAlign
  storeI64ToVar dst elemVal

/-- Emit an element-width `getelementptr inbounds` + `store` (truncated from `i64`) at `idxVal` into `basePtr`. -/
private def emitTypedArrayStore (pfx basePtr idxVal valI64 : String) (elemTy : LNIRType) : EmitM Unit := do
  let elemPtr ← freshTmp (pfx ++ "_gep")
  match elemTy with
  | .i1 | .i8 =>
    let tr ← freshTmp (pfx ++ "_tr8")
    emitLine s!"  {elemPtr} = getelementptr inbounds i8, ptr {basePtr}, i64 {idxVal}"
    emitLine s!"  {tr} = trunc i64 {valI64} to i8"
    emitLine s!"  store i8 {tr}, ptr {elemPtr}, align 1"
  | .i16 =>
    let tr ← freshTmp (pfx ++ "_tr16")
    emitLine s!"  {elemPtr} = getelementptr inbounds i16, ptr {basePtr}, i64 {idxVal}"
    emitLine s!"  {tr} = trunc i64 {valI64} to i16"
    emitLine s!"  store i16 {tr}, ptr {elemPtr}, align 2"
  | .i32 | .f32 =>
    let tr ← freshTmp (pfx ++ "_tr32")
    emitLine s!"  {elemPtr} = getelementptr inbounds i32, ptr {basePtr}, i64 {idxVal}"
    emitLine s!"  {tr} = trunc i64 {valI64} to i32"
    emitLine s!"  store i32 {tr}, ptr {elemPtr}, align 4"
  | _ =>
    emitLine s!"  {elemPtr} = getelementptr inbounds i64, ptr {basePtr}, i64 {idxVal}"
    emitLine s!"  store i64 {valI64}, ptr {elemPtr}, align 8"

private def emitChecked256Op (opName pfx lVal rVal res : String) : EmitM String := do
  let ov ← freshTmp (pfx ++ "_ov")
  let flag ← freshTmp (pfx ++ "_flag")
  let trapLbl ← freshLabel (pfx ++ "_trap")
  let okLbl ← freshLabel (pfx ++ "_ok")
  let useLimbs := (← get).target.isAArch64 && (opName == "uadd" || opName == "usub")
  let callee := if useLimbs then s!"@lean_native_u256_{opName}_limbs" else s!"@llvm.{opName}.with.overflow.i256"
  emitLine s!"  {ov} = call \{ i256, i1 } {callee}(i256 {lVal}, i256 {rVal})"
  emitLine s!"  {flag} = extractvalue \{ i256, i1 } {ov}, 1"
  emitLine s!"  br i1 {flag}, label %{trapLbl}, label %{okLbl}"
  emitLine s!"{trapLbl}:"
  emitLine "  call void @llvm.trap()"
  emitLine "  unreachable"
  emitLine s!"{okLbl}:"
  emitLine s!"  {res} = extractvalue \{ i256, i1 } {ov}, 0"
  return res

partial def emitScalarExprWithWidth (w : IntWidth) (e : LNIRScalarExpr) : EmitM Operand := do
  let is256 := w == .i256
  let sfx := if is256 then "256" else ""
  let pp := LLVMAst.PP.ppVal
  let cw := LLVMLower.cW w
  let emitSub (x : LNIRScalarExpr) : EmitM Operand := emitScalarExprWithWidth w x
  let emit256 (x : LNIRScalarExpr) : EmitM Operand := emitScalarExprWithWidth .i256 x
  let emitConst (v : Nat) (pfx : String) : EmitM Operand := do
    if is256 then
      let res ← freshLabel pfx
      emitInstrs [.add res .none .i256 (cw 0) (cw v)]
      return .reg res
    else return cw v
  match e with
  | .constU64 v => emitConst v.toNat "c256"
  | .constBool b => emitConst (if b then 1 else 0) "b256"
  | .var id =>
    match (← get).scalarBindings.lookup id with
    | none => return regOp (← if is256 then loadVarAsI256 id else loadVarAsI64 id)
    | some v =>
      if !is256 then return regOp v
      else
        let wide ← freshLabel "bound256"
        emitInstrs [.zext wide .i64 (regOp v) .i256]
        return .reg wide
  | .binOp .bitXor (.binOp .bitXor a b) c =>
    let st ← get
    if !is256 && st.optimized && st.target.isAArch64 && st.isa.sha3 then
      let aVal := pp (← emitSub a)
      let bVal := pp (← emitSub b)
      let cVal := pp (← emitSub c)
      let va ← freshTmp "eor3_va"; let vb ← freshTmp "eor3_vb"; let vc ← freshTmp "eor3_vc"
      let vp ← freshTmp "eor3_vp"; let res ← freshTmp "eor3_res"
      emitLine s!"  {va} = insertelement <2 x i64> zeroinitializer, i64 {aVal}, i64 0\n  {vb} = insertelement <2 x i64> zeroinitializer, i64 {bVal}, i64 0\n  {vc} = insertelement <2 x i64> zeroinitializer, i64 {cVal}, i64 0\n  {vp} = call <2 x i64> @llvm.aarch64.crypto.eor3u.v2i64(<2 x i64> {va}, <2 x i64> {vb}, <2 x i64> {vc})\n  {res} = extractelement <2 x i64> {vp}, i64 0"
      return regOp res
    else
      let lVal ← emitSub (.binOp .bitXor a b)
      let rVal ← emitSub c
      let res ← freshLabel ("alu" ++ sfx)
      emitInstrs [.xor res w lVal rVal]
      return .reg res
  | .binOp op lhs rhs =>
    if is256 && (op == .clmul64 || op == .clmul64Hi || op == .gf2Affine || op == .eor3) then
      let v64 ← emitScalarExprWithWidth .i64 e
      let res ← freshLabel "alu256_gf"
      emitInstrs [.zext res .i64 v64 .i256]
      return .reg res
    else
    let lVal ← emitSub lhs
    let rVal ← emitSub rhs
    let res ← freshLabel ("alu" ++ sfx)
    let (lS, rS, resS) := (pp lVal, pp rVal, "%" ++ res)
    let emit (mk : RegName → LLVMInstr) : EmitM Operand := do emitInstrs [mk res]; return .reg res
    let emitChecked (intr : String) : EmitM Operand :=
      if is256 then regOp <$> emitChecked256Op intr intr lS rS resS
      else do let v256 ← emit256 e; emit (.trunc · .i256 v256 .i64)
    let emitDivRem (isMod : Bool) : EmitM Operand :=
      match is256, rhs with
      | false, .constU64 d =>
        emit fun r => if d == 0 then .add r .none w (if isMod then lVal else cw 0) (cw 0)
          else if isMod then .urem r w lVal rVal else .udiv r false w lVal rVal
      | _, _ => emitBuilt (LLVMLower.emitDivRem · isMod lVal rVal w)
    let emitShift (op : BinOp) : EmitM Operand :=
      match is256, rhs with
      | false, .constU64 k => emit (LLVMLower.shiftInstr op · w lVal (cw (k &&& 63).toNat))
      | _, _ => emitBuilt (LLVMLower.emitShift · op lVal rVal w)
    let emitCmp (pred : LLVMAst.ICmpPred) : EmitM Operand := emitBuilt (LLVMLower.emitCmp · pred lVal rVal w)
    let facts := (← get).retainedFacts
    let fl : LLVMAst.OverflowFlags := if is256 then .none else retainedOverflowFlags facts op lhs rhs
    match op with
    | .add    => emit (.add · fl w lVal rVal)
    | .sub    => emit (.sub · fl w lVal rVal)
    | .mul    =>
      let st ← get
      if !is256 && st.target == .thumbv6m && st.rcMode == .freestanding then
        -- ARMv6-M (`thumbv6m-none-eabi`) has native single-cycle 32-bit `muls` (`i32`)
        -- without any 64-bit multiply instruction, so `mul i64` lowers to an undefined
        -- `__aeabi_lmul` runtime libcall in freestanding builds. Emit four 32-bit `mul i32`
        -- partial products (`a0*b0`, `a0*b1`, `a1*b0` -> `muls` directly, `0` libcalls!).
        let a0 ← freshTmp "m64_a0"; let aHi ← freshTmp "m64_ahi"; let a1 ← freshTmp "m64_a1"
        let b0 ← freshTmp "m64_b0"; let bHi ← freshTmp "m64_bhi"; let b1 ← freshTmp "m64_b1"
        let a0L ← freshTmp "m64_a0l"; let a0H ← freshTmp "m64_a0h"
        let b0L ← freshTmp "m64_b0l"; let b0H ← freshTmp "m64_b0h"
        let p00 ← freshTmp "m64_p00"; let p01 ← freshTmp "m64_p01"
        let p10 ← freshTmp "m64_p10"; let p11 ← freshTmp "m64_p11"
        let p00H ← freshTmp "m64_p00h"; let p01L ← freshTmp "m64_p01l"; let p10L ← freshTmp "m64_p10l"
        let m1a ← freshTmp "m64_m1a"; let m1 ← freshTmp "m64_m1"
        let p00L ← freshTmp "m64_p00l"; let m1Sh ← freshTmp "m64_m1sh"; let lo32 ← freshTmp "m64_lo32"
        let p01H ← freshTmp "m64_p01h"; let p10H ← freshTmp "m64_p10h"; let m1H ← freshTmp "m64_m1h"
        let c1 ← freshTmp "m64_c1"; let c2 ← freshTmp "m64_c2"; let hiBase ← freshTmp "m64_hib"
        let abCross1 ← freshTmp "m64_x1"; let abCross2 ← freshTmp "m64_x2"
        let crossSum ← freshTmp "m64_xs"; let hi32 ← freshTmp "m64_hi32"
        let lo64 ← freshTmp "m64_lo64"; let hi64 ← freshTmp "m64_hi64"; let hiSh ← freshTmp "m64_hish"
        emitLine s!"  {a0} = trunc i64 {lS} to i32\n  {aHi} = lshr i64 {lS}, 32\n  {a1} = trunc i64 {aHi} to i32"
        emitLine s!"  {b0} = trunc i64 {rS} to i32\n  {bHi} = lshr i64 {rS}, 32\n  {b1} = trunc i64 {bHi} to i32"
        emitLine s!"  {a0L} = and i32 {a0}, 65535\n  {a0H} = lshr i32 {a0}, 16\n  {b0L} = and i32 {b0}, 65535\n  {b0H} = lshr i32 {b0}, 16"
        emitLine s!"  {p00} = mul i32 {a0L}, {b0L}\n  {p01} = mul i32 {a0L}, {b0H}\n  {p10} = mul i32 {a0H}, {b0L}\n  {p11} = mul i32 {a0H}, {b0H}"
        emitLine s!"  {p00H} = lshr i32 {p00}, 16\n  {p01L} = and i32 {p01}, 65535\n  {p10L} = and i32 {p10}, 65535"
        emitLine s!"  {m1a} = add i32 {p00H}, {p01L}\n  {m1} = add i32 {m1a}, {p10L}"
        emitLine s!"  {p00L} = and i32 {p00}, 65535\n  {m1Sh} = shl i32 {m1}, 16\n  {lo32} = or i32 {p00L}, {m1Sh}"
        emitLine s!"  {p01H} = lshr i32 {p01}, 16\n  {p10H} = lshr i32 {p10}, 16\n  {m1H} = lshr i32 {m1}, 16"
        emitLine s!"  {c1} = add i32 {p11}, {p01H}\n  {c2} = add i32 {c1}, {p10H}\n  {hiBase} = add i32 {c2}, {m1H}"
        emitLine s!"  {abCross1} = mul i32 {a0}, {b1}\n  {abCross2} = mul i32 {a1}, {b0}"
        emitLine s!"  {crossSum} = add i32 {abCross1}, {abCross2}\n  {hi32} = add i32 {hiBase}, {crossSum}"
        emitLine s!"  {lo64} = zext i32 {lo32} to i64\n  {hi64} = zext i32 {hi32} to i64\n  {hiSh} = shl i64 {hi64}, 32"
        emitLine s!"  {resS} = or i64 {hiSh}, {lo64}"
        return .reg res
      else emit (.mul · fl w lVal rVal)
    | .bitAnd => emit (.and_ · w lVal rVal)
    | .bitOr  => emit (.or_ · w lVal rVal)
    | .bitXor => emit (.xor · w lVal rVal)
    | .div    => emitDivRem false
    | .mod    => emitDivRem true
    | .shl    => emitShift .shl
    | .shr    => emitShift .shr
    | .sar    => emitShift .sar
    | .eq     => emitCmp .eq
    | .lt     => emitCmp .ult
    | .le     => emitCmp .ule
    | .addChecked256 => emitChecked "uadd"
    | .subChecked256 => emitChecked "usub"
    | .mulChecked256 => emitChecked "umul"
    | .clmul64 | .clmul64Hi =>
      let st ← get
      let isHi := op == .clmul64Hi
      let lane := if isHi then "1" else "0"
      if st.optimized && (st.target == .x86_64 || st.target == .hybridCpuGpu) then
        let va ← freshTmp "cl_va"; let vb ← freshTmp "cl_vb"; let vp ← freshTmp "cl_vp"
        emitLine s!"  {va} = insertelement <2 x i64> zeroinitializer, i64 {lS}, i64 0\n  {vb} = insertelement <2 x i64> zeroinitializer, i64 {rS}, i64 0\n  {vp} = call <2 x i64> @llvm.x86.pclmulqdq(<2 x i64> {va}, <2 x i64> {vb}, i8 0)\n  {resS} = extractelement <2 x i64> {vp}, i64 {lane}"
        return .reg res
      else if st.optimized && st.target.isAArch64 && st.isa.sha3 then
        let vp8 ← freshTmp "cl_vp8"; let vp ← freshTmp "cl_vp"
        emitLine s!"  {vp8} = call <16 x i8> @llvm.aarch64.neon.pmull64(i64 {lS}, i64 {rS})\n  {vp} = bitcast <16 x i8> {vp8} to <2 x i64>\n  {resS} = extractelement <2 x i64> {vp}, i64 {lane}"
        return .reg res
      else
        let mut acc := "0"
        for i in [(if isHi then 1 else 0):64] do
          let bit ← freshTmp "cl_bit"; let low ← freshTmp "cl_low"; let mask ← freshTmp "cl_mask"
          let shifted ← freshTmp "cl_shift"; let term ← freshTmp "cl_term"; let next ← freshTmp "cl_acc"
          let shInstr := if isHi then s!"lshr i64 {lS}, {64 - i}" else s!"shl i64 {lS}, {i}"
          emitLine s!"  {bit} = lshr i64 {rS}, {i}\n  {low} = and i64 {bit}, 1\n  {mask} = sub i64 0, {low}\n  {shifted} = {shInstr}\n  {term} = and i64 {shifted}, {mask}\n  {next} = xor i64 {acc}, {term}"; acc := next
        return regOp acc
    | .gf2Affine =>
      let mut acc := "0"
      for i in [0:8] do
        let row ← freshTmp "gf_row"; let bits ← freshTmp "gf_bits"; let byte ← freshTmp "gf_byte"
        emitLine s!"  {row} = lshr i64 {rS}, {i * 8}\n  {bits} = and i64 {row}, {lS}\n  {byte} = and i64 {bits}, 255"
        let mut parity := byte
        for shift in [4, 2, 1] do
          let hi ← freshTmp "gf_hi"; let folded ← freshTmp "gf_fold"
          emitLine s!"  {hi} = lshr i64 {parity}, {shift}\n  {folded} = xor i64 {parity}, {hi}"; parity := folded
        let bit ← freshTmp "gf_bit"; let placed ← freshTmp "gf_placed"; let next ← freshTmp "gf_acc"
        emitLine s!"  {bit} = and i64 {parity}, 1\n  {placed} = shl i64 {bit}, {i}\n  {next} = or i64 {acc}, {placed}"; acc := next
      return regOp acc
    | .eor3 =>
      let st ← get
      let hi ← freshTmp "eor3_hi"; let lo ← freshTmp "eor3_lo"
      if st.optimized && st.target.isAArch64 && st.isa.sha3 then
        let va ← freshTmp "eor3_va"; let vb ← freshTmp "eor3_vb"; let vc ← freshTmp "eor3_vc"; let vp ← freshTmp "eor3_vp"
        emitLine s!"  {hi} = lshr i64 {rS}, 32\n  {lo} = and i64 {rS}, 4294967295\n  {va} = insertelement <2 x i64> zeroinitializer, i64 {lS}, i64 0\n  {vb} = insertelement <2 x i64> zeroinitializer, i64 {hi}, i64 0\n  {vc} = insertelement <2 x i64> zeroinitializer, i64 {lo}, i64 0\n  {vp} = call <2 x i64> @llvm.aarch64.crypto.eor3u.v2i64(<2 x i64> {va}, <2 x i64> {vb}, <2 x i64> {vc})\n  {resS} = extractelement <2 x i64> {vp}, i64 0"
        return .reg res
      else
        let hiXor ← freshTmp "eor3_hi_xor"
        emitLine s!"  {hi} = lshr i64 {rS}, 32\n  {lo} = and i64 {rS}, 4294967295\n  {hiXor} = xor i64 {lS}, {hi}\n  {resS} = xor i64 {hiXor}, {lo}"
        return .reg res
  | .unaryOp op arg =>
    if !is256 && op == .clz256 then
      let v256 ← emit256 e
      let res ← freshLabel "un"
      emitInstrs [.trunc res .i256 v256 .i64]
      return .reg res
    else
      let aVal ← emitSub arg
      let res ← freshLabel ("un" ++ sfx)
      let isBool ← if op == .not then scalarExprIsBoolValued arg else pure false
      emitInstrs [match op with
        | .not => .xor res w aVal (cw (if isBool then 1 else 2 ^ w.bits - 1))
        | .neg => .sub res .none w (cw 0) aVal
        | .clz256 => .call (some res) (.int .i256) "llvm.ctlz.i256" [(.int .i256, aVal), (.int .i1, LLVMLower.cW .i1 0)]]
      return .reg res
  | .select cond thenVal elseVal =>
    let cVal ← emitSub cond
    let tVal ← emitSub thenVal
    let eVal ← emitSub elseVal
    let cBool ← freshLabel ("sel" ++ sfx ++ "_cond")
    let res ← freshLabel ("sel" ++ sfx)
    emitInstrs [.icmp cBool .ne (.int w) cVal (cw 0), .select res (.reg cBool) (.int w) tVal eVal]
    return .reg res
  | .fma a b c =>
    let aVal ← emitSub a
    let bVal ← emitSub b
    let cVal ← emitSub c
    let mulTmp ← freshLabel ("fma" ++ sfx ++ "_mul")
    let res ← freshLabel ("fma" ++ sfx ++ "_add")
    emitInstrs [.mul mulTmp .none w aVal bVal, .add res .none w (.reg mulTmp) cVal]
    return .reg res

/-- Lower a `ScalarExpr` into `i256` SSA instructions, returning the resulting `i256` SSA value string. -/
def emitScalarExpr256 (e : LNIRScalarExpr) (s : EmitState) : String × EmitState :=
  (LLVMAst.PP.ppVal <$> emitScalarExprWithWidth .i256 e) s

/-- Lower a `ScalarExpr` into `i64` SSA instructions, returning the resulting `i64` SSA value string. -/
def emitScalarExpr (e : LNIRScalarExpr) (s : EmitState) : String × EmitState :=
  (LLVMAst.PP.ppVal <$> emitScalarExprWithWidth .i64 e) s

/-- Emit 512-bit exact `mulDivDown` (`roundUp = false`) or `mulDivUp` (`roundUp = true`) for 256-bit EVM values. -/
def emitMulDiv512 (dst aVar bVar denomVar : VarId) (roundUp : Bool) : EmitM Unit := do
  let aVal ← loadVarAsI256 aVar
  let bVal ← loadVarAsI256 bVar
  let dVal ← loadVarAsI256 denomVar
  let a512 ← freshTmp "zext512_a"
  let b512 ← freshTmp "zext512_b"
  let d512 ← freshTmp "zext512_d"
  let prod512 ← freshTmp "mul512"
  let isZero ← freshTmp "d512_z"
  let safeD512 ← freshTmp "safe_d512"
  for line in [
    s!"  {a512} = zext i256 {aVal} to i512",
    s!"  {b512} = zext i256 {bVal} to i512",
    s!"  {d512} = zext i256 {dVal} to i512",
    s!"  {prod512} = mul nuw i512 {a512}, {b512}",
    s!"  {isZero} = icmp eq i512 {d512}, 0",
    s!"  {safeD512} = select i1 {isZero}, i512 1, i512 {d512}"
  ] do emitLine line
  let num512 ← if roundUp then do
    let dMinus1 ← freshTmp "dm1_512"
    let numTmp ← freshTmp "num512"
    emitLine s!"  {dMinus1} = sub i512 {safeD512}, 1"
    emitLine s!"  {numTmp} = add i512 {prod512}, {dMinus1}"
    pure numTmp
  else pure prod512
  let quot512 ← freshTmp "udiv512"
  let res256 ← freshTmp "trunc256"
  emitLine s!"  {quot512} = udiv i512 {num512}, {safeD512}"
  emitLine s!"  {res256} = trunc i512 {quot512} to i256"
  storeI256ToVar dst res256

/-- Lower an `LNIRExpr` and store its result into `%slot_v{dst}`. -/
def emitLetExpr (dst : VarId) (ty : LNIRType) (expr : LNIRExpr) : EmitM Unit := do
  let st ← get
  let opt := st.optimized
  let clearConsts (v : VarId) : EmitM Unit :=
    modify fun s => {
      s with
      constU64Bindings := s.constU64Bindings.filter (·.1 != v)
      constTupleBindings := s.constTupleBindings.filter (·.1 != v)
    }
  let recordShim (rtAbi : RuntimeShimAbi) : EmitM Unit :=
    modify fun s =>
      if s.usedRuntimeShims.any (·.llvmCallee == rtAbi.llvmCallee) then s
      else { s with usedRuntimeShims := s.usedRuntimeShims ++ [rtAbi] }
  let emitTypedLocalCallArg (argVar : VarId) (pTy : LNIRType) : EmitM String := do
    let curTarget := (← get).target
    let llvmPTy := sigLLVMType curTarget pTy
    let pAttr := sigLLVMAttr curTarget pTy
    if llvmPTy == "void" then
      pure "ptr null"
    else if llvmPTy == "ptr" then
      let p ← loadVarAsPtr argVar
      pure s!"ptr {p}"
    else
      let v64 ← loadVarAsI64 argVar
      let v64' ← if pTy == .i1 then do
        let m ← freshTmp "call_bmask"
        emitLine s!"  {m} = and i64 {v64}, 1"
        pure m
      else pure v64
      if llvmPTy == "i64" then
        pure s!"i64 {v64'}"
      else if llvmPTy == "double" then
        let bc ← freshTmp "call_dbc"
        emitLine s!"  {bc} = bitcast i64 {v64'} to double"
        pure s!"double {bc}"
      else
        let tr ← freshTmp "call_tr"
        emitLine s!"  {tr} = trunc i64 {v64'} to {llvmPTy}"
        pure s!"{llvmPTy} {pAttr}{tr}"
  clearConsts dst
  match expr with
  | .scalar e =>
    match e with
    | .constU64 c =>
      modify fun s => { s with constU64Bindings := (dst, c) :: s.constU64Bindings }
    | _ => pure ()
    let dstIsPtr := slotLLVMType (← getVarSlotType dst) == "ptr"
    match e with
    | .var src =>
      let srcIsPtr := slotLLVMType (← getVarSlotType src) == "ptr"
      if dstIsPtr && srcIsPtr then
        copyVarSlot dst src
      else
        let is256 ← scalarExprIs256Bit e
        if ty.is256Bit || is256 then
          let val256 ← emitScalarExpr256 e
          storeI256ToVar dst val256
        else
          let val ← emitScalarExpr e
          storeI64ToVar dst val
    | _ =>
      let is256 ← scalarExprIs256Bit e
      if ty.is256Bit || is256 then
        let val256 ← emitScalarExpr256 e
        storeI256ToVar dst val256
      else
        let val ← emitScalarExpr e
        storeI64ToVar dst val
  | .constU256 w =>
    let cVal ← freshTmp "c256"
    emitLine s!"  {cVal} = add i256 0, {w.toNat}"
    storeI256ToVar dst cVal
  | .mulDivDown aVar bVar denomVar =>
    emitMulDiv512 dst aVar bVar denomVar false
  | .mulDivUp aVar bVar denomVar =>
    emitMulDiv512 dst aVar bVar denomVar true
  | .storageLoad mapVar slotVar =>
    let mapPtr ← loadVarAsPtr mapVar
    let slotVal ← loadVarAsI256 slotVar
    let loadedVal ← freshTmp "sload_val"
    for line in [
      s!"  store i256 {slotVal}, ptr %evm_scratch_slot, align 8\n  store i256 0, ptr %evm_scratch_val, align 8",
      s!"  call void @lean_native_evm_sload(ptr {mapPtr}, ptr %evm_scratch_slot, ptr %evm_scratch_val)",
      s!"  {loadedVal} = load i256, ptr %evm_scratch_val, align 8"
    ] do emitLine line
    storeI256ToVar dst loadedVal
  | .storageStore mapVar slotVar valVar =>
    let mapPtr ← loadVarAsPtr mapVar
    let slotVal ← loadVarAsI256 slotVar
    let val256 ← loadVarAsI256 valVar
    for line in [
      s!"  store i256 {slotVal}, ptr %evm_scratch_slot, align 8\n  store i256 {val256}, ptr %evm_scratch_val, align 8",
      s!"  call void @lean_native_evm_sstore(ptr {mapPtr}, ptr %evm_scratch_slot, ptr %evm_scratch_val)"
    ] do emitLine line
    storePtrToVar dst mapPtr
  | .mkTuple fields =>
    modify fun s => { s with constTupleBindings := (dst, fields) :: s.constTupleBindings }
    if (← get).strLitSkipTuples.contains dst then
      return ()
    let dstSlotTy ← getVarSlotType dst
    let llvmTy := slotLLVMType dstSlotTy
    let rcMode := (← get).rcMode
    if !opt && rcMode != .freestanding then
      -- In baseline mode, simulate boxed heap tuple allocation cost
      let f0 ← match fields[0]? with
        | some v => loadVarAsI64 v
        | none => pure "0"
      let boxed ← freshTmp "box_tup"
      emitLine s!"  {boxed} = call ptr @lean_native_box_u64(i64 {f0})"
    if let .tuple fieldTys := dstSlotTy then
      let mut curAgg := "undef"
      for idx in [0 : fields.length] do
        if let some fVar := fields[idx]? then
          let fTy := tupleFieldLLVMType (fieldTys[idx]?.getD .i64)
          let fVal ← if fTy == "i256" then loadVarAsI256 fVar else loadVarAsI64 fVar
          let nextAgg ← freshTmp "tup_ins"
          emitLine s!"  {nextAgg} = insertvalue {llvmTy} {curAgg}, {fTy} {fVal}, {idx}"
          curAgg := nextAgg
      emitLine s!"  store {llvmTy} {curAgg}, ptr %slot_v{dst}, align 8"
    else
      match fields[0]? with
      | some f0 => copyVarSlot dst f0
      | none => storeI64ToVar dst "0"
  | .projTuple tupleVar idx =>
    let tupSlotTy ← getVarSlotType tupleVar
    let llvmTupTy := slotLLVMType tupSlotTy
    if let .tuple fieldTys := tupSlotTy then
      let tupVal ← freshTmp "tup_ld"
      let extr ← freshTmp "tup_proj"
      emitLine s!"  {tupVal} = load {llvmTupTy}, ptr %slot_v{tupleVar}, align 8"
      emitLine s!"  {extr} = extractvalue {llvmTupTy} {tupVal}, {idx}"
      if tupleFieldLLVMType (fieldTys[idx]?.getD .i64) == "i256" then storeI256ToVar dst extr
      else storeI64ToVar dst extr
    else
      let v ← loadVarAsI64 tupleVar
      storeI64ToVar dst v
  | .allocCtor tag objFields scalarFields =>
    if tag == 249 then
      -- H3.4 (Slice 41, C4): string literal → private UTF-8 global + `@lean_mk_string_unchecked`.
      -- Never emit `@lean_alloc_ctor(249, ...)`.
      let cur ← get
      if targetSupportsHostedRuntimeTable cur.target && objFields.isEmpty then
        match extractConstStrBytes? cur.constU64Bindings cur.constTupleBindings scalarFields with
        | some bytes =>
          let gid := cur.emittedGlobals.length
          let gname := s!"@.{cur.declGlobalPrefix}_str_{gid}"
          let gdef := s!"{gname} = private unnamed_addr constant [{bytes.length + 1} x i8] c\"{formatLLVMByteString bytes}\", align 1"
          modify fun s => { s with emittedGlobals := s.emittedGlobals ++ [gdef] }
          let o ← freshTmp "str_lit"
          emitLine s!"  {o} = call ptr @lean_mk_string_unchecked(ptr {gname}, i64 {bytes.length}, i64 {utf8CharLenLLVM bytes})"
          storePtrToVar dst o
        | none =>
          emitLine "  call void @llvm.trap()"
          storePtrToVar dst "null"
      else
        emitLine "  call void @llvm.trap()"
        storePtrToVar dst "null"
    else if tag == 250 then
      -- H3.4 (Slice 41, C4): big-Nat literal → `@lean_big_usize_to_nat` (1-limb) or
      -- private decimal C-string global + `@lean_cstr_to_nat` (multi-limb). Never `@lean_alloc_ctor(250, ...)`.
      let cur ← get
      if targetSupportsHostedRuntimeTable cur.target && objFields.isEmpty then
        match extractConstBigNat? cur.constU64Bindings scalarFields with
        | some n =>
          let o ← freshTmp "bignat_lit"
          if scalarFields.length == 1 && n < 2 ^ 64 then
            emitLine s!"  {o} = call ptr @lean_big_usize_to_nat(i64 {n})"
          else
            let decBytes := (toString n).toUTF8.toList
            let gid := cur.emittedGlobals.length
            let gname := s!"@.{cur.declGlobalPrefix}_bignat_{gid}"
            let gdef := s!"{gname} = private unnamed_addr constant [{decBytes.length + 1} x i8] c\"{formatLLVMByteString decBytes}\", align 1"
            modify fun s => { s with emittedGlobals := s.emittedGlobals ++ [gdef] }
            emitLine s!"  {o} = call ptr @lean_cstr_to_nat(ptr {gname})"
          storePtrToVar dst o
        | none =>
          emitLine "  call void @llvm.trap()"
          storePtrToVar dst "null"
      else
        emitLine "  call void @llvm.trap()"
        storePtrToVar dst "null"
    else if objFields.isEmpty && scalarFields.isEmpty then
      -- C2.1: a nullary ctor is the immediate `lean_box(tag)` = `inttoptr (2·tag + 1)`, never `null`
      let boxed ← freshTmp "ctor_nullary"
      emitLine s!"  {boxed} = inttoptr i64 {2 * tag + 1} to ptr"
      storePtrToVar dst boxed
    else
      -- `lean_alloc_ctor(tag, numObjs, scalarBytes)`; object fields at `8 + 8·i`, scalars after them (C1.2)
      let o ← freshTmp "ctor"
      emitLine s!"  {o} = call ptr @lean_alloc_ctor(i32 {tag}, i32 {objFields.length}, i32 {8 * scalarFields.length})"
      for (f, i) in (objFields ++ scalarFields).zipIdx do
        let a ← freshTmp "ctor_fld"
        emitLine s!"  {a} = getelementptr inbounds i8, ptr {o}, i64 {8 + 8 * i}"
        if i < objFields.length then
          emitLine s!"  store ptr {← loadVarAsPtr f}, ptr {a}, align 8"
        else
          emitLine s!"  store i64 {← loadVarAsI64 f}, ptr {a}, align 8"
      storePtrToVar dst o
  | .ctorGetScalar ctorVar idx _ =>
    -- C1.2 / H3.1: `allocCtor` writes scalar slot `i` as an 8-byte word after the object words,
    -- and `lean_alloc_ctor` stores `numObjs` in header byte `m_other` (offset 6), so the slot is
    -- at `o + 8 + 8·m_other + 8·i` (`lean_ctor_get_usize(o, numObjs + i)`). Guarded (C2.3).
    let p ← loadVarAsPtr ctorVar
    let trapLbl ← freshLabel "sproj_imm"
    emitHeapGuard p "sproj" trapLbl
    let nA ← freshTmp "sproj_nobjs_addr"
    let n8 ← freshTmp "sproj_nobjs8"
    let n64 ← freshTmp "sproj_nobjs"
    let wOff ← freshTmp "sproj_woff"
    let off ← freshTmp "sproj_off"
    let a ← freshTmp "sproj_addr"
    let v ← freshTmp "sproj_val"
    emitLine s!"  {nA} = getelementptr inbounds i8, ptr {p}, i64 6"
    emitLine s!"  {n8} = load i8, ptr {nA}, align 1"
    emitLine s!"  {n64} = zext i8 {n8} to i64"
    emitLine s!"  {wOff} = shl i64 {n64}, 3"
    emitLine s!"  {off} = add i64 {wOff}, {8 + 8 * idx}"
    emitLine s!"  {a} = getelementptr inbounds i8, ptr {p}, i64 {off}"
    emitLine s!"  {v} = load i64, ptr {a}, align 8"
    storeI64ToVar dst v
    let contLbl ← freshLabel "sproj_cont"
    emitLine s!"  br label %{contLbl}\n{trapLbl}:\n  call void @llvm.trap()"
    emitLine s!"  unreachable\n{contLbl}:"
  | .ctorGetObj ctorVar idx =>
    -- C2.3: guarded `lean_ctor_get(o, i)` = load from `o + 8 + 8·i`; projecting an immediate is UB (trap).
    let p ← loadVarAsPtr ctorVar
    let trapLbl ← freshLabel "proj_imm"
    emitHeapGuard p "proj" trapLbl
    let a ← freshTmp "proj_addr"
    let v ← freshTmp "proj_val"
    emitLine s!"  {a} = getelementptr inbounds i8, ptr {p}, i64 {8 + 8 * idx}"
    emitLine s!"  {v} = load ptr, ptr {a}, align 8"
    storePtrToVar dst v
    let contLbl ← freshLabel "proj_cont"
    emitLine s!"  br label %{contLbl}\n{trapLbl}:\n  call void @llvm.trap()\n  unreachable\n{contLbl}:"
    if slotLLVMType (← getVarSlotType dst) == "ptr" then
      modify fun st => { st with ptrBindings := (dst, v) :: st.ptrBindings.filter (·.1 != dst) }
  | .isExclusive objVar =>
    -- C2.3 / P-cert C5: `lean_is_exclusive` tests null and the tag bit before reading `m_rc`;
    -- an immediate is (trivially) exclusive, matching `Eval` on tagged scalars.
    let p ← loadVarAsPtr objVar
    let immLbl ← freshLabel "isx_imm"
    let joinLbl ← freshLabel "isx_join"
    emitHeapGuard p "isx" immLbl
    let rc ← freshTmp "rc_val"
    let eq1 ← freshTmp "is_excl"
    let eq1_64 ← freshTmp "is_excl64"
    emitLine s!"  {rc} = load i32, ptr {p}, align 4"
    emitLine s!"  {eq1} = icmp eq i32 {rc}, 1"
    emitLine s!"  {eq1_64} = zext i1 {eq1} to i64"
    storeI64ToVar dst eq1_64
    emitLine s!"  br label %{joinLbl}\n{immLbl}:"
    storeI64ToVar dst "1"
    emitLine s!"  br label %{joinLbl}\n{joinLbl}:"
  | .sarrayLen arrVar =>
    let arrPtr ← loadVarAsPtr arrVar
    let szVal ← emitSarraySizeLoad "sz" arrPtr
    storeI64ToVar dst szVal
  | .sarrayDataPtr arrVar _ =>
    let arrPtr ← loadVarAsPtr arrVar
    let dataPtr ← emitSarrayDataPtr "data_ptr" arrPtr
    storePtrToVar dst dataPtr
  | .sarrayEnsureExclusive arrVar elemTy =>
    let arrPtr ← loadVarAsPtr arrVar
    let cowFn := "@lean_native_ensure_exclusive" ++ sarrayElemSuffix elemTy
    if opt then
      -- Inline fast-path exclusivity check with @llvm.expect.i1
      let rcVal ← freshTmp "cow_rc"
      let isExcl ← freshTmp "cow_excl"
      let expExcl ← freshTmp "cow_exp"
      let fastLbl ← freshLabel "cow_fast"
      let slowLbl ← freshLabel "cow_slow"
      let mergeLbl ← freshLabel "cow_merge"
      let clonedPtr ← freshTmp "cow_cloned"
      emitLine s!"  {rcVal} = load i32, ptr {arrPtr}, align 4"
      emitLine s!"  {isExcl} = icmp eq i32 {rcVal}, 1"
      emitLine s!"  {expExcl} = call i1 @llvm.expect.i1(i1 {isExcl}, i1 true)"
      emitLine s!"  br i1 {expExcl}, label %{fastLbl}, label %{slowLbl}"
      emitLine s!"{fastLbl}:"
      storePtrToVar dst arrPtr
      emitLine s!"  br label %{mergeLbl}"
      emitLine s!"{slowLbl}:"
      emitLine s!"  {clonedPtr} = call ptr {cowFn}(ptr {arrPtr})"
      storePtrToVar dst clonedPtr
      emitLine s!"  br label %{mergeLbl}"
      emitLine s!"{mergeLbl}:"
    else
      let exclPtr ← freshTmp "cow_base"
      emitLine s!"  {exclPtr} = call ptr {cowFn}(ptr {arrPtr})"
      storePtrToVar dst exclPtr
  | .sarrayGet arrVar idxVar elemTy =>
    let arrPtr ← loadVarAsPtr arrVar
    let idxVal ← loadVarAsI64 idxVar
    let dataPtr ← emitSarrayDataPtr "sget_data" arrPtr
    emitTypedArrayLoad dst "sget" dataPtr idxVal elemTy
  | .sarraySet arrVar idxVar valVar elemTy =>
    let arrPtr ← loadVarAsPtr arrVar
    let idxVal ← loadVarAsI64 idxVar
    let valI64 ← loadVarAsI64 valVar
    let cowFn := "@lean_native_ensure_exclusive" ++ sarrayElemSuffix elemTy
    let targetArr ←
      if opt then
        pure arrPtr
      else do
        let excl ← freshTmp "sset_excl"
        emitLine s!"  {excl} = call ptr {cowFn}(ptr {arrPtr})"
        pure excl
    let dataPtr ← emitSarrayDataPtr "sset_data" targetArr
    emitTypedArrayStore "sset" dataPtr idxVal valI64 elemTy
    storePtrToVar dst targetArr
  | .rawLoad ptrVar idxVar elemTy =>
    let rawPtr ← loadVarAsPtr ptrVar
    let idxVal ← loadVarAsI64 idxVar
    let curFacts := (← get).retainedFacts
    let al := if idxVal == "0" then retainedAlignForPtr curFacts ptrVar 8 else 8
    emitTypedArrayLoad dst "rld" rawPtr idxVal elemTy al
  | .boxScalar valVar bty =>
    let v ← loadVarAsI64 valVar
    if let some w := heapBoxWidth? bty then
      -- slot bits are stored at the scalar offset `8`; a `Float32` occupies the low 4 bytes (little-endian targets)
      let o ← freshTmp "box_heap"
      let a ← freshTmp "box_fld"
      emitLine s!"  {o} = call ptr @lean_alloc_ctor(i32 0, i32 0, i32 {Nat.max w 8})"
      emitLine s!"  {a} = getelementptr inbounds i8, ptr {o}, i64 8"
      -- the whole 8-byte slot is written (the payload is zero-extended), so the area is `max w 8` bytes
      emitLine s!"  store i64 {v}, ptr {a}, align 8"
      storePtrToVar dst o
    else if opt then
      -- Inline tagged pointer scalar boxing: (v << 1) | 1
      let sh ← freshTmp "tag_shl"
      let tagged ← freshTmp "tag_or"
      let taggedPtr ← freshTmp "tag_ptr"
      emitLine s!"  {sh} = shl i64 {v}, 1"
      emitLine s!"  {tagged} = or i64 {sh}, 1"
      emitLine s!"  {taggedPtr} = inttoptr i64 {tagged} to ptr"
      storePtrToVar dst taggedPtr
    else
      let boxed ← freshTmp "box_call"
      emitLine s!"  {boxed} = call ptr @lean_native_box_u64(i64 {v})"
      storePtrToVar dst boxed
  | .unboxScalar boxVar bty =>
    let p ← loadVarAsPtr boxVar
    if let some w := heapBoxWidth? bty then
      let a ← freshTmp "unbox_fld"
      let r ← freshTmp "unbox_heap"
      emitLine s!"  {a} = getelementptr inbounds i8, ptr {p}, i64 8"
      if w == 8 then
        emitLine s!"  {r} = load i64, ptr {a}, align 8"
        storeI64ToVar dst r
      else
        let z ← freshTmp "unbox_zx"
        emitLine s!"  {r} = load i32, ptr {a}, align 4\n  {z} = zext i32 {r} to i64"
        storeI64ToVar dst z
    else if opt then
      let pInt ← freshTmp "untag_int"
      let uVal ← freshTmp "untag_shr"
      emitLine s!"  {pInt} = ptrtoint ptr {p} to i64"
      emitLine s!"  {uVal} = lshr i64 {pInt}, 1"
      storeI64ToVar dst uVal
    else
      let uVal ← freshTmp "unbox_call"
      emitLine s!"  {uVal} = call i64 @lean_native_unbox_u64(ptr {p})"
      storeI64ToVar dst uVal
  | .call callee args _ isExt =>
    let st ← get
    let localSig? := (st.localScalarSigs.find? (fun (nm, pTys, _) => nm == callee && pTys.length == args.length)).map Prod.snd
    if !isExt && callee == "lean_native_box_u64" && args.length == 1 && slotLLVMType ty == "ptr" then
      let v ← loadVarAsI64 args.head!
      let boxed ← freshTmp "call_box"
      emitLine s!"  {boxed} = call ptr @lean_native_box_u64(i64 {v})"
      storePtrToVar dst boxed
    else if !isExt && callee == "lean_native_unbox_u64" && args.length == 1 && slotLLVMType ty == "i64" then
      let p ← loadVarAsPtr args.head!
      let uVal ← freshTmp "call_unbox"
      emitLine s!"  {uVal} = call i64 @lean_native_unbox_u64(ptr {p})"
      storeI64ToVar dst uVal
    else if !isExt && callee == "lean_native_ensure_exclusive" && args.length == 1 && slotLLVMType ty == "ptr" then
      let argVar := args.head!
      let elemTy := match (← getVarSlotType argVar), ty with
        | .sarray eTy, _ => eTy
        | _, .sarray eTy => eTy
        | _, _ => .i64
      let cowFn := "@lean_native_ensure_exclusive" ++ sarrayElemSuffix elemTy
      let p ← loadVarAsPtr argVar
      let excl ← freshTmp "call_excl"
      emitLine s!"  {excl} = call ptr {cowFn}(ptr {p})"
      storePtrToVar dst excl
    else if !isExt && callee == "lean_native_sarray_len" && args.length == 1 && slotLLVMType ty == "i64" then
      let arrPtr ← loadVarAsPtr args.head!
      let szVal ← emitSarraySizeLoad "sz" arrPtr
      storeI64ToVar dst szVal
    else if !isExt && (rcAdtCtorCallSig? callee).any (·.length == args.length) then
      -- H3.1 (C4.2): `oset`/`sset`/`setTag`/`del`/ctor-tag on a stock `lean_ctor_object`
      let sig := (rcAdtCtorCallSig? callee).getD []
      let argStrs ← (args.zip sig).mapM fun (v, isPtr) => do
        if isPtr then pure s!"ptr {← loadVarAsPtr v}" else pure s!"i64 {← loadVarAsI64 v}"
      if callee == "lean_native_ctor_tag" then
        -- an unboxed scrutinee (`u64` tag / `Bool`) is its own tag, as in `evalCode`
        if slotLLVMType (← getVarSlotType args.head!) == "ptr" then
          let t ← freshTmp "ctag"
          emitLine s!"  {t} = call i64 @lean_native_ctor_tag({", ".intercalate argStrs})"
          storeI64ToVar dst t
        else storeI64ToVar dst (← loadVarAsI64 args.head!)
      else if callee == "lean_native_dec_box" then
        -- H3.2 Batch 2B (Slice 38, C4): release a fresh temporary `.boxScalar` allocation after a
        -- borrowed (`@&`) call via `@lean_native_dec_obj(ptr %b, i64 1)`.
        if st.rcMode != .freestanding then
          emitLine s!"  call void @lean_native_dec_obj({", ".intercalate argStrs}, i64 1)"
        storeI64ToVar dst "0"
      else
        emitLine s!"  call void @{callee}({", ".intercalate argStrs})"
        storeI64ToVar dst "0"
    else if !isExt && callee == "lean_native_rt_alloc_closure" then
      -- H3.4 (Slice 41, C1): emit real C function pointer `@lean_closure_fn_<funId>___boxed` for
      -- `m_fun` in `lean_native_rt_alloc_closure(void*, unsigned, unsigned)`; never `inttoptr funId`.
      let cur ← get
      match lookupRuntimeShimAbi? cur.target callee, args with
      | some rtAbi, [funVar, arVar, nfVar] =>
        match cur.constU64Bindings.lookup funVar with
        | some funId =>
          let fnSym := closureBoxedSymLLVM funId.toNat
          if cur.closureBoxedDecls.contains fnSym then
            recordShim rtAbi
            let ar64 ← loadVarAsI64 arVar
            let nf64 ← loadVarAsI64 nfVar
            let ar32 ← freshTmp "cl_ar32"
            let nf32 ← freshTmp "cl_nf32"
            let clObj ← freshTmp "cl_obj"
            emitLine s!"  {ar32} = trunc i64 {ar64} to i32"
            emitLine s!"  {nf32} = trunc i64 {nf64} to i32"
            emitLine s!"  {clObj} = call ptr @{rtAbi.llvmCallee}(ptr @{fnSym}, i32 {ar32}, i32 {nf32})"
            storePtrToVar dst clObj
          else
            emitLine "  call void @llvm.trap()"
            storePtrToVar dst "null"
        | none =>
          emitLine "  call void @llvm.trap()"
          storePtrToVar dst "null"
      | _, _ =>
        emitLine "  call void @llvm.trap()"
        storePtrToVar dst "null"
    else if !isExt && strHasPrefix callee "lean_native_rt_" then
      -- H3.4 (Slice 41, C5): verified closed `RuntimeTable` shim dispatch.
      match lookupRuntimeShimAbi? st.target callee with
      | some rtAbi =>
        if rtAbi.sig.args.length == args.length && runtimeShimRetSlotOk ty rtAbi.sig.ret then
          recordShim rtAbi
          let argVals ← (args.zip rtAbi.sig.args).mapM fun (argVar, mode) => do
            if argModeIsPtr mode then
              pure s!"ptr {← loadVarAsPtr argVar}"
            else
              let lt := argModeLLVMType mode
              let v64 ← loadVarAsI64 argVar
              if lt == "i64" then pure s!"i64 {v64}"
              else
                let tr ← freshTmp "rt_tr"
                emitLine s!"  {tr} = trunc i64 {v64} to {lt}"
                pure s!"{lt} {tr}"
          let argSig := String.intercalate ", " argVals
          let retLLVM := retModeLLVMType rtAbi.sig.ret
          if retLLVM == "void" then
            emitLine s!"  call void @{rtAbi.llvmCallee}({argSig})"
            storeI64ToVar dst "0"
          else if retLLVM == "ptr" then
            let r ← freshTmp "rt_ptr"
            emitLine s!"  {r} = call ptr @{rtAbi.llvmCallee}({argSig})"
            storePtrToVar dst r
          else if retLLVM == "i64" then
            let r ← freshTmp "rt_i64"
            emitLine s!"  {r} = call i64 @{rtAbi.llvmCallee}({argSig})"
            storeI64ToVar dst r
          else
            let r ← freshTmp "rt_sc"
            let zx ← freshTmp "rt_zx"
            emitLine s!"  {r} = call {retLLVM} @{rtAbi.llvmCallee}({argSig})"
            emitLine s!"  {zx} = zext {retLLVM} {r} to i64"
            storeI64ToVar dst zx
        else
          emitLine "  call void @llvm.trap()"
          if slotLLVMType ty == "ptr" then storePtrToVar dst "null" else storeI64ToVar dst "0"
      | none =>
        emitLine "  call void @llvm.trap()"
        if slotLLVMType ty == "ptr" then storePtrToVar dst "null" else storeI64ToVar dst "0"
    else if !isExt && slotLLVMType ty == "ptr" && (localSig?.any fun (_, r) => sigLLVMType st.target r == "ptr") then
      -- H3.1 / H3.4 (C4): a local call returning a heap/tagged object (`ptr` ABI); arguments use exact param ABI types.
      let some (paramTys, _) := localSig? | storePtrToVar dst "null"
      let argVals ← (args.zip paramTys).mapM fun (argVar, pTy) => emitTypedLocalCallArg argVar pTy
      let r ← freshTmp "call_obj"
      emitLine s!"  {r} = call ptr @{sanitizeSymbol callee}({", ".intercalate argVals})"
      storePtrToVar dst r
    else if !isExt && slotLLVMType ty == "i64" then
      match localSig? with
      | some (paramTys, retSigTy) =>
        let argVals ← (args.zip paramTys).mapM fun (argVar, pTy) => emitTypedLocalCallArg argVar pTy
        let argSig := String.intercalate ", " argVals
        let llvmRTy := sigLLVMType st.target retSigTy
        let rAttr := sigLLVMAttr st.target retSigTy
        if llvmRTy == "void" then
          emitLine s!"  call void @{sanitizeSymbol callee}({argSig})"
          storeI64ToVar dst "0"
        else
          let callRes ← freshTmp "call"
          emitLine s!"  {callRes} = call {rAttr}{llvmRTy} @{sanitizeSymbol callee}({argSig})"
          let callRes64 ← if llvmRTy == "i64" then pure callRes
            else if llvmRTy == "double" then do
              let bc ← freshTmp "call_rbc"
              emitLine s!"  {bc} = bitcast double {callRes} to i64"
              pure bc
            else do
              let zx ← freshTmp "call_zx"
              emitLine s!"  {zx} = zext {llvmRTy} {callRes} to i64"
              pure zx
          storeI64ToVar dst callRes64
      | none =>
        emitLine "  call void @llvm.trap()"
        storeI64ToVar dst "0"
    else
      emitLine "  call void @llvm.trap()"
      let sTy := slotLLVMType ty
      if sTy == "ptr" then storePtrToVar dst "null"
      else if sTy == "i256" then storeI256ToVar dst "0"
      else storeI64ToVar dst "0"

/-- Emit inline or baseline reference count adjustment (`incRef` / `decRef`) under `RcMode`.
    H3.2 Batch 2C (Slice 40A): on hosted 64-bit targets (`!isFreestandingEmbedded && !isILP32`),
    `count == 0` is a no-op, `incRef` with `count > 65536` (`LEAN_RC_INC_MAX`) delegates to
    `@lean_native_inc`, and the `-O3` inline `rc <= 0` cold branch across ALL hosted `rcMode`s
    calls out-of-line `@lean_native_inc` / `@lean_native_dec` so MT (`m_rc < 0`) and persistent/sticky
    objects obey exact pinned `v4.35.0` `lean.h` semantics. Freestanding and ILP32 stay unchanged. -/
def emitRefCountOp (isInc : Bool) (objVar : VarId) (count : Nat) : EmitM Unit := do
  let st ← get
  if st.rcMode == .freestanding then return ()
  let hosted64 := !st.target.isFreestandingEmbedded && !st.target.isILP32
  if hosted64 && count == 0 then return ()
  let objPtr ← loadVarAsPtr objVar
  if !isInc && st.rcMode == .singleThreaded && isCtorObjType (← getVarSlotType objVar) then
    -- H3.1 / Slice 40A: `@lean_native_dec_obj` handles both ST (`rc == c` release) and hosted 64-bit MT (`rc < 0`).
    emitLine s!"  call void @lean_native_dec_obj(ptr {objPtr}, i64 {count})"
  else if st.optimized && hosted64 && isInc && count > 65536 then
    emitLine s!"  call void @lean_native_inc(ptr {objPtr}, i64 {count})"
  else if st.optimized then
    let isNull ← freshTmp "rc_null"
    let chkTagLbl ← freshLabel "rc_tag"
    let chkLbl ← freshLabel "rc_chk"
    let updLbl ← freshLabel "rc_upd"
    let doneLbl ← freshLabel "rc_done"
    let pInt ← freshTmp "rc_pint"
    let tagBit ← freshTmp "rc_tbit"
    let isTagged ← freshTmp "rc_tagged"
    let rcVal ← freshTmp "rc_cur"
    let isPos ← freshTmp "rc_pos"
    let expPos ← freshTmp "rc_exp"
    let nextRc ← freshTmp "rc_next"
    let updBody :=
      if st.rcMode == .atomic then
        let rmwOp := if isInc then "add" else "sub"
        let ord := if isInc then "monotonic" else "acq_rel"
        s!"{updLbl}:\n  {nextRc} = atomicrmw {rmwOp} ptr {objPtr}, i32 {count} {ord}, align 4\n  br label %{doneLbl}"
      else
        let opStr := if isInc then (if hosted64 then "add" else "add nsw") else "sub nsw"
        s!"{updLbl}:\n  {nextRc} = {opStr} i32 {rcVal}, {count}\n  store i32 {nextRc}, ptr {objPtr}, align 4\n  br label %{doneLbl}"
    if hosted64 then
      let coldLbl ← freshLabel "rc_cold"
      let coldFn := if isInc then "@lean_native_inc" else "@lean_native_dec"
      for line in [
        s!"  {isNull} = icmp eq ptr {objPtr}, null\n  br i1 {isNull}, label %{doneLbl}, label %{chkTagLbl}",
        s!"{chkTagLbl}:\n  {pInt} = ptrtoint ptr {objPtr} to i64\n  {tagBit} = and i64 {pInt}, 1\n  {isTagged} = icmp ne i64 {tagBit}, 0\n  br i1 {isTagged}, label %{doneLbl}, label %{chkLbl}",
        s!"{chkLbl}:\n  {rcVal} = load i32, ptr {objPtr}, align 4\n  {isPos} = icmp sgt i32 {rcVal}, 0",
        s!"  {expPos} = call i1 @llvm.expect.i1(i1 {isPos}, i1 true)\n  br i1 {expPos}, label %{updLbl}, label %{coldLbl}",
        updBody,
        s!"{coldLbl}:\n  call void {coldFn}(ptr {objPtr}, i64 {count})\n  br label %{doneLbl}\n{doneLbl}:"
      ] do emitLine line
    else
      for line in [
        s!"  {isNull} = icmp eq ptr {objPtr}, null\n  br i1 {isNull}, label %{doneLbl}, label %{chkTagLbl}",
        s!"{chkTagLbl}:\n  {pInt} = ptrtoint ptr {objPtr} to i64\n  {tagBit} = and i64 {pInt}, 1\n  {isTagged} = icmp ne i64 {tagBit}, 0\n  br i1 {isTagged}, label %{doneLbl}, label %{chkLbl}",
        s!"{chkLbl}:\n  {rcVal} = load i32, ptr {objPtr}, align 4\n  {isPos} = icmp sgt i32 {rcVal}, 0",
        s!"  {expPos} = call i1 @llvm.expect.i1(i1 {isPos}, i1 true)\n  br i1 {expPos}, label %{updLbl}, label %{doneLbl}",
        s!"{updBody}\n{doneLbl}:"
      ] do emitLine line
  else
    let fn := if isInc then "@lean_native_inc" else "@lean_native_dec"
    emitLine s!"  call void {fn}(ptr {objPtr}, i64 {count})"

/-- Emit a `parFor` data-parallel loop in LLVM IR with direct SSA `phi` induction variable
    and fresh output `sarray` allocation of exact length `nVal` (matching `evalParFor` fresh-buffer semantics). -/
def emitParForLoop (outVar lenVar : VarId) (inputs : List VarId) (elemTy : LNIRType)
    (kernel : ParallelKernelKind) : EmitM Unit := do
  let st ← get
  let opt := st.optimized
  let nVal ← loadVarAsI64 lenVar
  let in0Var := inputs[0]?.getD outVar
  let in1Var := inputs[1]?.getD in0Var
  let in0Arr ← loadVarAsPtr in0Var
  let in1Arr ← loadVarAsPtr in1Var
  let in0ElemTy := match (← getVarSlotType in0Var) with | .sarray eTy => eTy | _ => elemTy
  let in1ElemTy := match (← getVarSlotType in1Var) with | .sarray eTy => eTy | _ => elemTy
  emitLine "  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition"
  let outArr ← freshTmp "par_out"
  let isDot := match kernel with | .dotProduct => true | _ => false
  if isDot then do
    let dotElemBytes := sarrayElemByteSize elemTy
    let dotAllocBytes := sarrayDataByteOffset st.target + dotElemBytes
    emitTargetMalloc "dot" outArr s!"{dotAllocBytes}"
    emitSarrayHeaderStores "dot" outArr "1" dotElemBytes
  else do
    let (bytesData, elemShift) ←
      match elemTy with
      | .i1 | .i8 => pure (nVal, 0)
      | .i16 =>
        let b ← freshTmp "par_b16"
        emitLine s!"  {b} = shl i64 {nVal}, 1"
        pure (b, 1)
      | .i32 | .f32 =>
        let b ← freshTmp "par_b32"
        emitLine s!"  {b} = shl i64 {nVal}, 2"
        pure (b, 2)
      | _ =>
        let b ← freshTmp "par_b64"
        emitLine s!"  {b} = shl i64 {nVal}, 3"
        pure (b, 3)
    let totalBytes ← freshTmp "par_tot_bytes"
    let hdrBytes := sarrayDataByteOffset st.target
    emitLine s!"  {totalBytes} = add i64 {bytesData}, {hdrBytes}"
    let maxAllocBytes : UInt64 := if st.target.isWasm then 4294967295 else (0 : UInt64) - 1
    let maxElems : UInt64 := (maxAllocBytes - hdrBytes.toUInt64) >>> elemShift.toUInt64
    emitTargetMalloc "par" outArr totalBytes (some (nVal, maxElems))
    emitSarrayHeaderStores "par" outArr nVal (sarrayElemByteSize elemTy)
  storePtrToVar outVar outArr
  let outData ← emitSarrayDataPtr "par_out_data" outArr
  let in0Data ← emitSarrayDataPtr "par_in0_data" in0Arr
  let in1Data ← emitSarrayDataPtr "par_in1_data" in1Arr

  let preHdrLbl ← freshLabel "par_prehdr"
  let condLbl ← freshLabel "par_cond"
  let bodyLbl ← freshLabel "par_body"
  let latchLbl ← freshLabel "par_latch"
  let exitLbl ← freshLabel "par_exit"
  let ivVal ← freshTmp "par_iv"
  let nextIv ← freshTmp "par_iv_next"
  let cmpVal ← freshTmp "par_cmp"
  let accVal ← freshTmp "par_acc"
  let nextAcc ← freshTmp "par_acc_next"
  emitLine s!"  br label %{preHdrLbl}\n{preHdrLbl}:\n  br label %{condLbl}\n{condLbl}:"
  emitLine s!"  {ivVal} = phi i64 [ 0, %{preHdrLbl} ], [ {nextIv}, %{latchLbl} ]"
  if isDot then
    emitLine s!"  {accVal} = phi i64 [ 0, %{preHdrLbl} ], [ {nextAcc}, %{latchLbl} ]"
  emitLine s!"  {cmpVal} = icmp ult i64 {ivVal}, {nVal}"
  emitLine s!"  br i1 {cmpVal}, label %{bodyLbl}, label %{exitLbl}"
  emitLine s!"{bodyLbl}:"

  let loadIn0 : EmitM String := emitTypedArrayLoadValue "p_in0" in0Data ivVal in0ElemTy
  let loadIn1 : EmitM String := emitTypedArrayLoadValue "p_in1" in1Data ivVal in1ElemTy
  let resVal ← match kernel with
    | .mapScaleAdd scale bias => do
      let v0 ← loadIn0; let m ← freshTmp "msa_mul"; let a ← freshTmp "msa_add"
      emitLine s!"  {m} = mul i64 {v0}, {scale}\n  {a} = add i64 {m}, {bias}"; pure a
    | .zipAdd => do
      let v0 ← loadIn0; let v1 ← loadIn1; let a ← freshTmp "za_add"
      emitLine s!"  {a} = add i64 {v0}, {v1}"; pure a
    | .zipMul | .dotProduct => do
      let v0 ← loadIn0; let v1 ← loadIn1; let m ← freshTmp "zm_mul"
      emitLine s!"  {m} = mul i64 {v0}, {v1}"; pure m
    | .saxpy alphaBits => do
      let v0 ← loadIn0; let v1 ← loadIn1; let m ← freshTmp "sax_mul"; let a ← freshTmp "sax_add"
      emitLine s!"  {m} = mul i64 {v0}, {alphaBits}\n  {a} = add i64 {m}, {v1}"; pure a
    | .stencil1D3Pt wLeft wCenter wRight => do
      let vCenter ← loadIn0
      let stPreLbl ← freshLabel "st_pre"
      let stIntLbl ← freshLabel "st_int"
      let stJoinLbl ← freshLabel "st_join"
      let isZero ← freshTmp "st_iz"
      let ivPlus1 ← freshTmp "st_ip1"
      let atEnd ← freshTmp "st_end"
      let isBnd ← freshTmp "st_bnd"
      let ivMinus1 ← freshTmp "st_im1"
      let mL ← freshTmp "st_ml"
      let mC ← freshTmp "st_mc"
      let mR ← freshTmp "st_mr"
      let sLC ← freshTmp "st_slc"
      let sAll ← freshTmp "st_sall"
      let stRes ← freshTmp "st_res"
      emitLine s!"  br label %{stPreLbl}\n{stPreLbl}:"
      emitLine s!"  {isZero} = icmp eq i64 {ivVal}, 0"
      emitLine s!"  {ivPlus1} = add i64 {ivVal}, 1"
      emitLine s!"  {atEnd} = icmp uge i64 {ivPlus1}, {nVal}"
      emitLine s!"  {isBnd} = or i1 {isZero}, {atEnd}"
      emitLine s!"  br i1 {isBnd}, label %{stJoinLbl}, label %{stIntLbl}\n{stIntLbl}:"
      emitLine s!"  {ivMinus1} = sub i64 {ivVal}, 1"
      let vLeft ← emitTypedArrayLoadValue "p_st_l" in0Data ivMinus1 in0ElemTy
      let vRight ← emitTypedArrayLoadValue "p_st_r" in0Data ivPlus1 in0ElemTy
      emitLine s!"  {mL} = mul i64 {vLeft}, {wLeft}"
      emitLine s!"  {mC} = mul i64 {vCenter}, {wCenter}"
      emitLine s!"  {mR} = mul i64 {vRight}, {wRight}"
      emitLine s!"  {sLC} = add i64 {mL}, {mC}"
      emitLine s!"  {sAll} = add i64 {sLC}, {mR}"
      emitLine s!"  br label %{stJoinLbl}\n{stJoinLbl}:"
      emitLine s!"  {stRes} = phi i64 [ {vCenter}, %{stPreLbl} ], [ {sAll}, %{stIntLbl} ]"
      pure stRes
    | .customScalar idxVar inVars body => do
      let saved := (← get).scalarBindings
      let savedFacts := (← get).retainedFacts
      let shadowed := idxVar :: inVars
      let keepFact (f : RetainedFact) : Bool :=
        match f with
        | .idxLt i n => !shadowed.contains i && !shadowed.contains n
        | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ =>
          !shadowed.contains a && !shadowed.contains b
        | .alignedPtr p _ => !shadowed.contains p
        | .disjointSlices a b la lb =>
          !shadowed.contains a && !shadowed.contains b &&
          !shadowed.contains la && !shadowed.contains lb
        | .exclusiveObj o => !shadowed.contains o
      let mut bindings := [(idxVar, ivVal)]
      for (bound, input) in inVars.zip inputs do
        let arr ← loadVarAsPtr input
        let inETy := match (← getVarSlotType input) with | .sarray eTy => eTy | _ => elemTy
        let ptr ← emitSarrayDataPtr "cs_ptr" arr
        let value ← emitTypedArrayLoadValue "cs_at" ptr ivVal inETy 8 (some "cs_value")
        bindings := bindings ++ [(bound, value)]
      modify fun s => {
        s with
        scalarBindings := bindings ++ saved
        retainedFacts := savedFacts.filter keepFact }
      let value := LLVMAst.PP.ppVal (← emitScalarExprWithWidth .i64 body)
      modify fun s => { s with scalarBindings := saved, retainedFacts := savedFacts }; pure value
  if isDot then do
    emitLine s!"  {nextAcc} = add i64 {accVal}, {resVal}"
  else do
    emitTypedArrayStore "p_out" outData ivVal resVal elemTy
  let addOp := if opt then "add nuw i64" else "add i64"
  let loopMd := if opt then ", !llvm.loop !0" else ", !llvm.loop !3"
  emitLine s!"  br label %{latchLbl}\n{latchLbl}:\n  {nextIv} = {addOp} {ivVal}, 1\n  br label %{condLbl}{loopMd}\n{exitLbl}:"
  if isDot then
    emitTypedArrayStore "dot_out" outData "0" accVal elemTy

/-- Check if a loop body accesses contiguous memory (`rawLoad`, `rawStore`, `sarrayGet`, `sarraySet`). -/
partial def loopBodyHasArrayMem : LNIRCode → Bool
  | .letBind _ _ (.rawLoad _ _ _) _ | .letBind _ _ (.sarrayGet _ _ _) _
  | .letBind _ _ (.sarraySet _ _ _ _) _ | .rawStore _ _ _ _ _ | .parFor _ _ _ _ _ _ => true
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => loopBodyHasArrayMem k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => loopBodyHasArrayMem t || loopBodyHasArrayMem e
  | .ret _ | .unreachable => false

/-- Try to extract a multi-way tag comparison `ite` chain on a single discriminant `VarId`:
    `let cmp_i = (discr == tag_i); ite cmp_i branch_i rest`.
    Returns `some (discrVar, [(cmpVar_i, tag_i, branch_i), ...], defaultBranch)`. -/
partial def collectSwitchChain (expectedDiscr : Option VarId) (code : LNIRCode) :
    Option (VarId × List (VarId × UInt64 × LNIRCode) × LNIRCode) :=
  match code with
    | .letBind cmpVar _ (.scalar (.binOp .eq (.var discrVar) (.constU64 tagVal)))
        (.ite condVar thenBranch elseBranch) =>
      if cmpVar == condVar && (expectedDiscr.isNone || expectedDiscr == some discrVar) then
        match collectSwitchChain (some discrVar) elseBranch with
        | some (_, moreCases, defBranch) => some (discrVar, (cmpVar, tagVal, thenBranch) :: moreCases, defBranch)
        | none => some (discrVar, [(cmpVar, tagVal, thenBranch)], elseBranch)
      else none
    | _ => none

/-- Recursively lower an `LNIRCode` block into LLVM 18 instructions.
    When `loopAccTarget` is `some (accVar, latchLbl)`, `.ret v` inside a `seqFor` step body
    copies `v` into `accVar` and branches to `latchLbl` instead of returning from the function. -/
partial def emitCode (code : LNIRCode) (retTy : LNIRType)
    (loopAccTarget : Option (VarId × String) := none) : EmitM Unit := do
  let opt := (← get).optimized
  match code with
  | .letBind dst ty val k =>
    let killVarFacts (v : VarId) : EmitM Unit :=
      modify fun s => { s with retainedFacts := s.retainedFacts.filter fun
        | .idxLt i n => i != v && n != v
        | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ => a != v && b != v
        | .alignedPtr p _ => p != v
        | .disjointSlices a b la lb => a != v && b != v && la != v && lb != v
        | .exclusiveObj o => o != v }
    match collectSwitchChain none code with
    | some (discrVar, rawCases, defaultBranch) =>
      let dedupCases := rawCases.foldl (fun acc item@(_, tagVal, _) =>
        if acc.any (fun (_, t, _) => t == tagVal) then acc else acc ++ [item]) []
      if dedupCases.length >= 2 then
        let discrVal ← loadVarAsI64 discrVar
        let defLbl ← freshLabel "sw_default"
        let mut labeledCases : List (String × UInt64 × LNIRCode) := []
        for (_, tagVal, brCode) in dedupCases do
          labeledCases := labeledCases ++ [(← freshLabel s!"sw_case_{tagVal}", tagVal, brCode)]
        emitLine s!"  switch i64 {discrVal}, label %{defLbl} ["
        for (caseLbl, tagVal, _) in labeledCases do emitLine s!"    i64 {tagVal}, label %{caseLbl}"
        emitLine "  ]"
        for (caseLbl, _, brCode) in labeledCases do
          let savedPtrs := (← get).ptrBindings
          let savedFacts := (← get).retainedFacts
          let savedC64 := (← get).constU64Bindings
          let savedCTup := (← get).constTupleBindings
          emitLine s!"{caseLbl}:"; emitCode brCode retTy loopAccTarget
          modify fun s => { s with ptrBindings := savedPtrs, retainedFacts := savedFacts, constU64Bindings := savedC64, constTupleBindings := savedCTup }
        let savedPtrs := (← get).ptrBindings
        let savedFacts := (← get).retainedFacts
        let savedC64 := (← get).constU64Bindings
        let savedCTup := (← get).constTupleBindings
        emitLine s!"{defLbl}:"; emitCode defaultBranch retTy loopAccTarget
        modify fun s => { s with ptrBindings := savedPtrs, retainedFacts := savedFacts, constU64Bindings := savedC64, constTupleBindings := savedCTup }
      else emitLetExpr dst ty val; killVarFacts dst; emitCode k retTy loopAccTarget
    | none =>
      let st ← get
      let isArm := st.optimized && st.target.isAArch64 && st.isa.sha3
      match isArm, ty, val, k with
      | true, .i64, .scalar (.binOp .bitXor (.var a) (.var b)),
          .letBind dst2 .i64 (.scalar (.binOp .bitXor (.var c) (.var d))) k2 =>
        if c == dst || d == dst then
          let thirdVar := if c == dst then d else c
          let aVal ← loadVarAsI64 a
          let bVal ← loadVarAsI64 b
          let x1 ← freshTmp "xor_pair"
          emitLine s!"  {x1} = xor i64 {aVal}, {bVal}"
          storeI64ToVar dst x1
          killVarFacts dst
          let cVal ← loadVarAsI64 thirdVar
          let va ← freshTmp "eor3_va"; let vb ← freshTmp "eor3_vb"; let vc ← freshTmp "eor3_vc"
          let vp ← freshTmp "eor3_vp"; let res ← freshTmp "eor3_res"
          emitLine s!"  {va} = insertelement <2 x i64> zeroinitializer, i64 {aVal}, i64 0\n  {vb} = insertelement <2 x i64> zeroinitializer, i64 {bVal}, i64 0\n  {vc} = insertelement <2 x i64> zeroinitializer, i64 {cVal}, i64 0\n  {vp} = call <2 x i64> @llvm.aarch64.crypto.eor3u.v2i64(<2 x i64> {va}, <2 x i64> {vb}, <2 x i64> {vc})\n  {res} = extractelement <2 x i64> {vp}, i64 0"
          storeI64ToVar dst2 res
          killVarFacts dst2
          emitCode k2 retTy loopAccTarget
        else
          emitLetExpr dst ty val; killVarFacts dst; emitCode k retTy loopAccTarget
      | _, _, _, _ =>
        emitLetExpr dst ty val; killVarFacts dst; emitCode k retTy loopAccTarget
  | .rawStore ptrVar idxVar valVar elemTy k =>
    let rawPtr ← loadVarAsPtr ptrVar
    let idxVal ← loadVarAsI64 idxVar
    let valI64 ← loadVarAsI64 valVar
    emitTypedArrayStore "rst" rawPtr idxVal valI64 elemTy
    emitCode k retTy loopAccTarget
  | .incRef objVar count k =>
    emitRefCountOp true objVar count
    emitCode k retTy loopAccTarget
  | .decRef objVar count k =>
    emitRefCountOp false objVar count
    emitCode k retTy loopAccTarget
  | .ite condVar thenBranch elseBranch =>
    let condTy ← getVarSlotType condVar
    let cBool ← freshTmp "ite_cond"
    let thenLbl ← freshLabel "ite_then"
    let elseLbl ← freshLabel "ite_else"
    if slotLLVMType condTy == "i256" then
      let cVal ← loadVarAsI256 condVar
      emitLine s!"  {cBool} = icmp ne i256 {cVal}, 0"
    else
      let cVal ← loadVarAsI64 condVar
      emitLine s!"  {cBool} = icmp ne i64 {cVal}, 0"
    emitLine s!"  br i1 {cBool}, label %{thenLbl}, label %{elseLbl}"
    let savedPtrs := (← get).ptrBindings
    let savedFacts := (← get).retainedFacts
    let savedC64 := (← get).constU64Bindings
    let savedCTup := (← get).constTupleBindings
    emitLine s!"{thenLbl}:"
    emitCode thenBranch retTy loopAccTarget
    modify fun s => { s with ptrBindings := savedPtrs, retainedFacts := savedFacts, constU64Bindings := savedC64, constTupleBindings := savedCTup }
    emitLine s!"{elseLbl}:"
    emitCode elseBranch retTy loopAccTarget
    modify fun s => { s with ptrBindings := savedPtrs, retainedFacts := savedFacts, constU64Bindings := savedC64, constTupleBindings := savedCTup }
  | .seqFor idxVar loVar hiVar accVar accInit _ stepBody k =>
    let loVal ← loadVarAsI64 loVar
    let hiVal ← loadVarAsI64 hiVar
    copyVarSlot accVar accInit
    let preHdrLbl ← freshLabel "loop_prehdr"
    let hdrLbl ← freshLabel "loop_hdr"
    let bodyLbl ← freshLabel "loop_body"
    let latchLbl ← freshLabel "loop_latch"
    let exitLbl ← freshLabel "loop_exit"
    let curIdx ← freshTmp "loop_idx"
    let idxNext ← freshTmp "loop_next"
    let cmp ← freshTmp "loop_cmp"
    emitLine s!"  br label %{preHdrLbl}\n{preHdrLbl}:\n  br label %{hdrLbl}\n{hdrLbl}:"
    emitLine s!"  {curIdx} = phi i64 [ {loVal}, %{preHdrLbl} ], [ {idxNext}, %{latchLbl} ]"
    storeI64ToVar idxVar curIdx
    emitLine s!"  {cmp} = icmp ult i64 {curIdx}, {hiVal}"
    emitLine s!"  br i1 {cmp}, label %{bodyLbl}, label %{exitLbl}"
    let savedPtrs := (← get).ptrBindings
    let savedFacts := (← get).retainedFacts
    let savedC64 := (← get).constU64Bindings
    let savedCTup := (← get).constTupleBindings
    modify fun s => { s with
      retainedFacts := []
      constU64Bindings := s.constU64Bindings.filter (fun p => p.1 != accVar && p.1 != idxVar)
      constTupleBindings := s.constTupleBindings.filter (fun p => p.1 != accVar && p.1 != idxVar)
    }
    emitLine s!"{bodyLbl}:"
    emitCode stepBody retTy (some (accVar, latchLbl))
    modify fun s => {
      s with
      ptrBindings := savedPtrs.filter (·.1 != accVar)
      constU64Bindings := savedC64.filter (fun p => p.1 != accVar && p.1 != idxVar)
      constTupleBindings := savedCTup.filter (fun p => p.1 != accVar && p.1 != idxVar)
      retainedFacts := savedFacts.filter fun
        | .idxLt i n => i != accVar && i != idxVar && n != accVar && n != idxVar
        | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ =>
          a != accVar && a != idxVar && b != accVar && b != idxVar
        | .alignedPtr p _ => p != accVar && p != idxVar
        | .disjointSlices a b la lb =>
          a != accVar && a != idxVar && b != accVar && b != idxVar &&
          la != accVar && la != idxVar && lb != accVar && lb != idxVar
        | .exclusiveObj o => o != accVar && o != idxVar }
    emitLine s!"{latchLbl}:"
    let addOp := if opt then "add nuw i64" else "add i64"
    emitLine s!"  {idxNext} = {addOp} {curIdx}, 1"
    let isVecLoop := loopBodyHasArrayMem stepBody
    let loopMd :=
      if !opt then ", !llvm.loop !3"
      else if isVecLoop then ", !llvm.loop !0"
      else ", !llvm.loop !6"
    emitLine s!"  br label %{hdrLbl}{loopMd}"
    emitLine s!"{exitLbl}:"
    emitCode k retTy loopAccTarget
  | .parFor outVar lenVar inputs elemTy kernel k =>
    emitParForLoop outVar lenVar inputs elemTy kernel
    modify fun s => { s with retainedFacts := s.retainedFacts.filter fun
      | .idxLt i n => i != outVar && n != outVar
      | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ =>
        a != outVar && b != outVar
      | .alignedPtr p _ => p != outVar
      | .disjointSlices a b la lb =>
        a != outVar && b != outVar && la != outVar && lb != outVar
      | .exclusiveObj _ => false }
    emitCode k retTy loopAccTarget
  | .ret v =>
    match loopAccTarget with
    | some (accVar, latchLbl) =>
      copyVarSlot accVar v
      emitLine s!"  br label %{latchLbl}"
    | none =>
      let target := (← get).target
      let llvmRet := sigLLVMType target retTy
      if llvmRet == "void" then emitLine "  ret void"
      else if llvmRet == "ptr" then emitLine s!"  ret ptr {← loadVarAsPtr v}"
      else if llvmRet == "i256" then emitLine s!"  ret i256 {← loadVarAsI256 v}"
      else if llvmRet == "i64" then
        let raw64 ← loadVarAsI64 v
        if retTy == .i1 then
          let b64 ← freshTmp "ret_bmask"
          emitLine s!"  {b64} = and i64 {raw64}, 1\n  ret i64 {b64}"
        else emitLine s!"  ret i64 {raw64}"
      else if llvmRet == "double" then
        let raw64 ← loadVarAsI64 v
        let dbl ← freshTmp "ret_dbl"
        emitLine s!"  {dbl} = bitcast i64 {raw64} to double\n  ret double {dbl}"
      else if llvmRet == "i8" || llvmRet == "i16" || llvmRet == "i32" then
        let raw64 ← loadVarAsI64 v
        let src64 ← if retTy == .i1 then do
          let b64 ← freshTmp "ret_bmask"
          emitLine s!"  {b64} = and i64 {raw64}, 1"
          pure b64
        else pure raw64
        let tr ← freshTmp "ret_tr"
        emitLine s!"  {tr} = trunc i64 {src64} to {llvmRet}\n  ret {llvmRet} {tr}"
      else
        let tup ← freshTmp "ret_tup"
        emitLine s!"  {tup} = load {llvmRet}, ptr %slot_v{v}, align 8\n  ret {llvmRet} {tup}"
  | .unreachable =>
    match loopAccTarget with
    | some (_, latchLbl) =>
      emitLine s!"  br label %{latchLbl}"
    | none =>
      let llvmRet := sigLLVMType (← get).target retTy
      emitLine (if llvmRet == "void" then "  ret void" else if llvmRet == "ptr" then "  ret ptr null"
                else if llvmRet == "i256" then "  ret i256 0"
                else if llvmRet == "double" then "  ret double 0.0"
                else if llvmRet == "i8" || llvmRet == "i16" || llvmRet == "i32" || llvmRet == "i64" then s!"  ret {llvmRet} 0"
                else s!"  ret {llvmRet} zeroinitializer")

/-- Emit an LLVM 18 function definition for a single `LNIRDecl` along with any emitted private
    literal globals (C4) and referenced `RuntimeTable` shims (C5).
    H3.4 (Slice 41, C2): `closureBoxedSym` wrappers with `arity > 16` emit stock `libleanshared`'s
    single `lean_object**` (`ptr noundef %arg_arr`) parameter signature and load each argument from
    `%arg_arr[idx]` at function entry. -/
def emitDeclLLVMWithMeta (optimized : Bool) (d : LNIRDecl) (target : TargetArch := .x86_64)
    (localScalarSigs : List (String × List LNIRType × LNIRType) := [])
    (isaOverride? : Option IsaLevel := none)
    (closureBoxedDecls : List String := [])
    (declGlobalPrefix : String := "ln") : String × List String × List RuntimeShimAbi :=
  let fnSym := sanitizeSymbol d.name
  let retTypeStr := sigLLVMAttr target d.retTy ++ sigLLVMType target d.retTy
  let usesArgArray := closureWrapperUsesArgArray d
  let isWordParam (id : VarId) : Bool :=
    match d.params.find? (·.id == id) with
    | some p => p.ty == .i64 || (p.ty == .usize && !target.isILP32)
    | none => false
  let isRawPtrParam (id : VarId) : Bool :=
    match d.params.find? (·.id == id) with
    | some p => match p.ty with | .rawPtr _ => true | _ => false
    | none => false
  let initFacts := d.retainedFacts.filter fun
    | .idxLt i n => isWordParam i && isWordParam n
    | .noOverflowAdd a b _ _ | .noOverflowSub a b _ _ | .noOverflowMul a b _ _ =>
      isWordParam a && isWordParam b
    | .alignedPtr p _ => isRawPtrParam p || isWordParam p
    | .disjointSlices a b la lb =>
      isRawPtrParam a && isRawPtrParam b && isWordParam la && isWordParam lb
    | .exclusiveObj o =>
      match d.params.find? (·.id == o) with
      | some p => match p.ty with | .sarray _ | .objPtr => true | _ => false
      | none => false
  let paramSigStr :=
    if usesArgArray then
      "ptr noundef %arg_arr"
    else
      let paramSigs := d.params.map fun p =>
        let rawPTy := sigLLVMType target p.ty
        let pTy := if rawPTy == "void" then "ptr" else rawPTy
        let zAttr := sigLLVMAttr target p.ty
        let attrs :=
          if pTy == "ptr" then
            if optimized && !isCtorObjType p.ty then " noalias noundef" else " noundef"
          else if pTy == "i8" || pTy == "i16" || pTy == "i32" || pTy == "i64" || pTy == "i256" || pTy == "double" then
            " " ++ zAttr ++ "noundef"
          else if zAttr != "" then " zeroext"
          else ""
        s!"{pTy}{attrs} %arg_v{p.id}"
      String.intercalate ", " paramSigs
  let fnAttr := if optimized then "#0" else "#1"
  let skipTuples := strLitOnlyTupleVars d
  let allVars := declSlotVars d
  let allocaLines := allVars.foldl (fun acc (vid, ty) =>
    if skipTuples.contains vid then acc
    else
      let sTy := slotLLVMType ty
      let zeroVal := if sTy == "ptr" then "null" else if sTy == "i64" || sTy == "i256" then "0" else "zeroinitializer"
      acc ++ [s!"  %slot_v{vid} = alloca {sTy}, align 8\n  store {sTy} {zeroVal}, ptr %slot_v{vid}, align 8"]
  ) []
  let storeArgLines :=
    if usesArgArray then
      (d.params.zipIdx).map fun (p, idx) =>
        s!"  %arg_gep_v{p.id} = getelementptr inbounds ptr, ptr %arg_arr, i64 {idx}\n  %arg_v{p.id} = load ptr, ptr %arg_gep_v{p.id}, align 8\n  store ptr %arg_v{p.id}, ptr %slot_v{p.id}, align 8"
    else
      d.params.map fun p =>
        let sigTy := sigLLVMType target p.ty
        let sTy := slotLLVMType p.ty
        if sigTy == "void" then
          s!"  store {sTy} 0, ptr %slot_v{p.id}, align 8"
        else if sigTy == "double" then
          s!"  %arg_bc_v{p.id} = bitcast double %arg_v{p.id} to i64\n  store i64 %arg_bc_v{p.id}, ptr %slot_v{p.id}, align 8"
        else if isNarrowSigType target p.ty then
          let extLines :=
            if p.ty == .i1 then
              s!"  %arg_ext_v{p.id} = zext {sigTy} %arg_v{p.id} to i64\n  %arg_b_v{p.id} = and i64 %arg_ext_v{p.id}, 1\n  store i64 %arg_b_v{p.id}, ptr %slot_v{p.id}, align 8"
            else
              s!"  %arg_ext_v{p.id} = zext {sigTy} %arg_v{p.id} to i64\n  store i64 %arg_ext_v{p.id}, ptr %slot_v{p.id}, align 8"
          extLines
        else if p.ty == .i1 && sTy == "i64" then
          s!"  %arg_b_v{p.id} = and i64 %arg_v{p.id}, 1\n  store i64 %arg_b_v{p.id}, ptr %slot_v{p.id}, align 8"
        else
          s!"  store {sTy} %arg_v{p.id}, ptr %slot_v{p.id}, align 8"
  let evmScratchLines :=
    if codeHasStorageOps d.body then
      ["  %evm_scratch_slot = alloca i256, align 8\n  %evm_scratch_val = alloca i256, align 8"]
    else []
  let rcMode := selectDeclRcMode d
  let targetIsa := isaOverride?.getD target.isaLevel
  let declIsa := codegenRequires d targetIsa
  let (_, finalState) := (emitCode d.body d.retTy none).run {
    optimized, target, isa := declIsa, rcMode, localScalarSigs,
    closureBoxedDecls, strLitSkipTuples := skipTuples, declGlobalPrefix,
    retainedFacts := initFacts, varTypes := allVars
  }
  let fnStr := String.intercalate "\n" ([
    s!"; LNIRDecl: {d.name} (assurance={d.assurance}, isGpuCand={d.isGpuCand}, rcMode={repr rcMode}, isaMask={declIsa.hwcapMask})",
    s!"define dso_local {retTypeStr} @{fnSym}({paramSigStr}) {fnAttr} \{\nentry:"
  ] ++ allocaLines ++ evmScratchLines ++ storeArgLines ++ finalState.lines ++ ["}"])
  (fnStr, finalState.emittedGlobals, finalState.usedRuntimeShims)

/-- Emit an LLVM 18 function definition for a single `LNIRDecl`, parameterized by `IsaLevel`. -/
def emitDeclLLVM (optimized : Bool) (d : LNIRDecl) (target : TargetArch := .x86_64)
    (localScalarSigs : List (String × List LNIRType × LNIRType) := []) (isaOverride? : Option IsaLevel := none) : String :=
  let (fnStr, globals, _) := emitDeclLLVMWithMeta optimized d target localScalarSigs isaOverride?
  if globals.isEmpty then fnStr
  else String.intercalate "\n" globals ++ "\n\n" ++ fnStr

/-- Slice 32: `extern_weak` declaration of Lean's `lean_dec_ref_cold`, resolved to `libleanshared`
    in hosted builds and `null` (fail-closed `@abort`) in standalone builds. -/
def decRefColdDecl : String :=
  "declare extern_weak void @lean_dec_ref_cold(ptr)"

/-- Slice 40A (Batch 2C): `extern_weak` declaration of Lean's `lean_inc_ref_huge_n`, resolved to
    `libleanshared` in hosted 64-bit builds and `null` (fail-closed `@abort`) in standalone builds;
    never emitted on freestanding or ILP32 targets. -/
def incRefHugeNDecl : String :=
  "declare extern_weak void @lean_inc_ref_huge_n(ptr, i64)"

/-- Slice 40A (Batch 2C): LLVM IR lines of `@lean_native_inc(ptr %obj, i64 %count)`.
    On hosted 64-bit targets (`isILP32 = false`), implements pinned `v4.35.0` `lean.h:694-712`
    `lean_inc_ref_n`:
    * `%count == 0`, `null`, or tagged immediate → immediate return.
    * `%count > 65536` (`LEAN_RC_INC_MAX = 0x10000`) → `@lean_inc_ref_huge_n` if linked, else `@abort()`.
    * `m_rc > 0` (ST) → wrapping `add i32 %rc, %c32` (matches `lean.h:702` ST→sticky saturation).
    * `m_rc <= 0`: unsigned `icmp ugt i32 %rc, -1879048192` (`LEAN_RC_STICKY = 0x90000000`) selects
      unstuck MT objects (`atomicrmw sub ptr %obj, i32 %c32 monotonic`, matching `lean.h:706`) while
      leaving persistent (`m_rc == 0`) and sticky (`INT_MIN..LEAN_RC_STICKY`) objects untouched.
    On ILP32 targets, stays on the original ST-only path. -/
def incFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    s!"define weak_odr dso_local void @lean_native_inc(ptr %obj, i64 %count) {attr} \{",
    "entry:\n  %is_null = icmp eq ptr %obj, null\n  br i1 %is_null, label %done, label %check",
    "check:\n  %p_int = ptrtoint ptr %obj to i64\n  %tag = and i64 %p_int, 1\n  %is_scalar = icmp ne i64 %tag, 0\n  br i1 %is_scalar, label %done, label %upd",
    "upd:\n  %rc = load i32, ptr %obj, align 4\n  %is_pos = icmp sgt i32 %rc, 0\n  br i1 %is_pos, label %do_inc, label %done",
    "do_inc:\n  %c32 = trunc i64 %count to i32\n  %rc_prev = atomicrmw add ptr %obj, i32 %c32 monotonic, align 4\n  br label %done",
    "done:\n  ret void\n}"
  ] else [
    s!"define weak_odr dso_local void @lean_native_inc(ptr %obj, i64 %count) {attr} \{",
    "entry:",
    "  %c_zero = icmp eq i64 %count, 0",
    "  br i1 %c_zero, label %done, label %chk_null",
    "chk_null:",
    "  %is_null = icmp eq ptr %obj, null",
    "  br i1 %is_null, label %done, label %check",
    "check:",
    "  %p_int = ptrtoint ptr %obj to i64",
    "  %tag = and i64 %p_int, 1",
    "  %is_scalar = icmp ne i64 %tag, 0",
    "  br i1 %is_scalar, label %done, label %chk_huge",
    "chk_huge:",
    "  %is_huge = icmp ugt i64 %count, 65536",
    "  br i1 %is_huge, label %huge, label %upd",
    "huge:",
    "  %has_huge = icmp ne ptr @lean_inc_ref_huge_n, null",
    "  br i1 %has_huge, label %call_huge, label %fail_huge",
    "call_huge:",
    "  tail call void @lean_inc_ref_huge_n(ptr %obj, i64 %count)",
    "  ret void",
    "fail_huge:",
    "  call void @abort()",
    "  unreachable",
    "upd:",
    "  %rc = load i32, ptr %obj, align 4",
    "  %c32 = trunc i64 %count to i32",
    "  %is_pos = icmp sgt i32 %rc, 0",
    "  br i1 %is_pos, label %do_inc, label %chk_mt",
    "do_inc:",
    "  %rc_st = add i32 %rc, %c32",
    "  store i32 %rc_st, ptr %obj, align 4",
    "  br label %done",
    "chk_mt:",
    "  %is_unstuck_mt = icmp ugt i32 %rc, -1879048192",
    "  br i1 %is_unstuck_mt, label %do_mt_inc, label %done",
    "do_mt_inc:",
    "  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 monotonic, align 4",
    "  br label %done",
    "done:",
    "  ret void",
    "}"
  ]

/-- Slice 40A (Batch 2C): LLVM IR lines of `@lean_native_dec(ptr %obj, i64 %count)`.
    On hosted 64-bit targets (`isILP32 = false`), adds pre-loop `%count == 0` guard and full
    pinned `v4.35.0` `lean.h` MT (`m_rc < 0`) support:
    * Persistent (`m_rc == 0`) and sticky (`(uint32_t)m_rc <= LEAN_RC_STICKY_DROP = 0xA0000000`,
      i.e., `icmp ule i32 %mr, -1610612736`) return immediately with zero atomic operations.
    * Unstuck MT loops `%count` times performing `atomicrmw add ptr %obj, i32 1 acq_rel, align 4`;
      when old `m_rc == -1` (the `-1 → 0` final release transition), restores `store i32 1, ptr %obj, align 4`
      and delegates to `@lean_dec_ref_cold(ptr %obj)` (fail-closed `@abort()` if unlinked).
    On ILP32 targets, stays on the original ST-only path. -/
def decFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    s!"define weak_odr dso_local void @lean_native_dec(ptr %obj, i64 %count) {attr} \{",
    "entry:\n  %is_null = icmp eq ptr %obj, null\n  br i1 %is_null, label %done, label %check",
    "check:\n  %p_int = ptrtoint ptr %obj to i64\n  %tag = and i64 %p_int, 1\n  %is_scalar = icmp ne i64 %tag, 0\n  br i1 %is_scalar, label %done, label %upd",
    "upd:\n  %rc = load i32, ptr %obj, align 4\n  %is_pos = icmp sgt i32 %rc, 0\n  br i1 %is_pos, label %do_dec, label %done",
    "do_dec:\n  %c32 = trunc i64 %count to i32\n  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 acq_rel, align 4\n  br label %done",
    "done:\n  ret void\n}"
  ] else [
    s!"define weak_odr dso_local void @lean_native_dec(ptr %obj, i64 %count) {attr} \{",
    "entry:",
    "  %c_zero = icmp eq i64 %count, 0",
    "  br i1 %c_zero, label %done, label %chk_null",
    "chk_null:",
    "  %is_null = icmp eq ptr %obj, null",
    "  br i1 %is_null, label %done, label %check",
    "check:",
    "  %p_int = ptrtoint ptr %obj to i64",
    "  %tag = and i64 %p_int, 1",
    "  %is_scalar = icmp ne i64 %tag, 0",
    "  br i1 %is_scalar, label %done, label %upd",
    "upd:",
    "  %rc = load i32, ptr %obj, align 4",
    "  %is_pos = icmp sgt i32 %rc, 0",
    "  br i1 %is_pos, label %do_dec, label %mt_loop",
    "do_dec:",
    "  %c32 = trunc i64 %count to i32",
    "  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 acq_rel, align 4",
    "  br label %done",
    "mt_loop:",
    "  %mi = phi i64 [ 0, %upd ], [ %mi1, %mt_next ]",
    "  %mr = load atomic i32, ptr %obj monotonic, align 4",
    "  %never_free = icmp ule i32 %mr, -1610612736",
    "  br i1 %never_free, label %done, label %mt_step",
    "mt_step:",
    "  %mold = atomicrmw add ptr %obj, i32 1 acq_rel, align 4",
    "  %was_last = icmp eq i32 %mold, -1",
    "  br i1 %was_last, label %mt_free, label %mt_next",
    "mt_free:",
    "  store i32 1, ptr %obj, align 4",
    "  %has_cold = icmp ne ptr @lean_dec_ref_cold, null",
    "  br i1 %has_cold, label %call_cold, label %mt_abort",
    "call_cold:",
    "  call void @lean_dec_ref_cold(ptr %obj)",
    "  br label %done",
    "mt_abort:",
    "  call void @abort()",
    "  unreachable",
    "mt_next:",
    "  %mi1 = add nuw i64 %mi, 1",
    "  %mmore = icmp ult i64 %mi1, %count",
    "  br i1 %mmore, label %mt_loop, label %done",
    "done:",
    "  ret void",
    "}"
  ]

/-- Slice 32 & Slice 40A (Batch 2C): LLVM IR lines of `@lean_native_dec_obj(ptr %o, i64 %c)`.
    When ST `rc == c` reaches 0, dispatches on byte 7 (`m_tag`):
    * `m_tag ≤ 243` (`LeanMaxCtorTag` in `lean.h`): decrement object fields and call `@lean_native_free_obj`.
    * `m_tag > 243` (non-ctor runtime objects: `LeanPromise 244`, `Closure 245`, `Array 246`,
      `StructArray 247`, `ScalarArray`/`ByteArray 248`, `String 249`, `LeanMPZ 250`, …):
      restore `m_rc = 1` (`store i32 1, ptr %o, align 4`, satisfying `lean_dec_ref_cold`'s
      precondition even when `c > 1`) and delegate to `@lean_dec_ref_cold(ptr %o)` (fail-closed
      `@abort` when no Lean runtime is linked).
    On hosted 64-bit targets (`isILP32 = false`), additionally guards `%c == 0` up front and handles
    MT (`m_rc < 0`) objects via `LEAN_RC_STICKY_DROP` (`-1610612736`), `atomicrmw add ptr %o, i32 1 acq_rel`,
    and `%non_ctor` (`store i32 1` + `@lean_dec_ref_cold`) on the `-1 → 0` transition.
    On ILP32 targets (`isILP32 = true`), stays on the ST-only path. -/
def decObjFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    s!"define weak_odr dso_local void @lean_native_dec_obj(ptr %o, i64 %c) {attr} \{",
    "entry:",
    "  %nul = icmp eq ptr %o, null",
    "  br i1 %nul, label %done, label %chk",
    "chk:",
    "  %pi = ptrtoint ptr %o to i64",
    "  %tb = and i64 %pi, 1",
    "  %imm = icmp ne i64 %tb, 0",
    "  br i1 %imm, label %done, label %rc",
    "rc:",
    "  %r = load i32, ptr %o, align 4",
    "  %pos = icmp sgt i32 %r, 0",
    "  br i1 %pos, label %sub, label %done",
    "sub:",
    "  %cbig = icmp ugt i64 %c, 4294967295",
    "  br i1 %cbig, label %over, label %cmp",
    "cmp:",
    "  %c32 = trunc i64 %c to i32",
    "  %live = icmp ugt i32 %r, %c32",
    "  br i1 %live, label %keep, label %last",
    "keep:",
    "  %nr = sub i32 %r, %c32",
    "  store i32 %nr, ptr %o, align 4",
    "  br label %done",
    "last:",
    "  %eq = icmp eq i32 %r, %c32",
    "  br i1 %eq, label %rel, label %over",
    "over:",
    "  call void @abort()",
    "  unreachable",
    "rel:",
    "  %tga = getelementptr inbounds i8, ptr %o, i64 7",
    "  %t8 = load i8, ptr %tga, align 1",
    "  %is_ctor = icmp ule i8 %t8, 243",
    "  br i1 %is_ctor, label %ctor_rel, label %non_ctor",
    "non_ctor:",
    "  store i32 1, ptr %o, align 4",
    "  %has_cold = icmp ne ptr @lean_dec_ref_cold, null",
    "  br i1 %has_cold, label %call_cold, label %over",
    "call_cold:",
    "  call void @lean_dec_ref_cold(ptr %o)",
    "  br label %done",
    "ctor_rel:",
    "  %ota = getelementptr inbounds i8, ptr %o, i64 6",
    "  %n8 = load i8, ptr %ota, align 1",
    "  %n = zext i8 %n8 to i64",
    "  br label %loop",
    "loop:",
    "  %i = phi i64 [ 0, %ctor_rel ], [ %i1, %body ]",
    "  %more = icmp ult i64 %i, %n",
    "  br i1 %more, label %body, label %free",
    "body:",
    "  %w = shl i64 %i, 3",
    "  %off = add i64 %w, 8",
    "  %fa = getelementptr inbounds i8, ptr %o, i64 %off",
    "  %f = load ptr, ptr %fa, align 8",
    "  call void @lean_native_dec_obj(ptr %f, i64 1)",
    "  %i1 = add i64 %i, 1",
    "  br label %loop",
    "free:",
    "  call void @lean_native_free_obj(ptr %o)",
    "  br label %done",
    "done:",
    "  ret void",
    "}"
  ] else [
    s!"define weak_odr dso_local void @lean_native_dec_obj(ptr %o, i64 %c) {attr} \{",
    "entry:",
    "  %c0 = icmp eq i64 %c, 0",
    "  br i1 %c0, label %done, label %chk_null",
    "chk_null:",
    "  %nul = icmp eq ptr %o, null",
    "  br i1 %nul, label %done, label %chk",
    "chk:",
    "  %pi = ptrtoint ptr %o to i64",
    "  %tb = and i64 %pi, 1",
    "  %imm = icmp ne i64 %tb, 0",
    "  br i1 %imm, label %done, label %rc",
    "rc:",
    "  %r = load i32, ptr %o, align 4",
    "  %pos = icmp sgt i32 %r, 0",
    "  br i1 %pos, label %sub, label %mt_loop",
    "mt_loop:",
    "  %mi = phi i64 [ 0, %rc ], [ %mi1, %mt_next ]",
    "  %mr = load atomic i32, ptr %o monotonic, align 4",
    "  %never_free = icmp ule i32 %mr, -1610612736",
    "  br i1 %never_free, label %done, label %mt_step",
    "mt_step:",
    "  %mold = atomicrmw add ptr %o, i32 1 acq_rel, align 4",
    "  %was_last = icmp eq i32 %mold, -1",
    "  br i1 %was_last, label %non_ctor, label %mt_next",
    "mt_next:",
    "  %mi1 = add nuw i64 %mi, 1",
    "  %mmore = icmp ult i64 %mi1, %c",
    "  br i1 %mmore, label %mt_loop, label %done",
    "sub:",
    "  %cbig = icmp ugt i64 %c, 4294967295",
    "  br i1 %cbig, label %over, label %cmp",
    "cmp:",
    "  %c32 = trunc i64 %c to i32",
    "  %live = icmp ugt i32 %r, %c32",
    "  br i1 %live, label %keep, label %last",
    "keep:",
    "  %nr = sub i32 %r, %c32",
    "  store i32 %nr, ptr %o, align 4",
    "  br label %done",
    "last:",
    "  %eq = icmp eq i32 %r, %c32",
    "  br i1 %eq, label %rel, label %over",
    "over:",
    "  call void @abort()",
    "  unreachable",
    "rel:",
    "  %tga = getelementptr inbounds i8, ptr %o, i64 7",
    "  %t8 = load i8, ptr %tga, align 1",
    "  %is_ctor = icmp ule i8 %t8, 243",
    "  br i1 %is_ctor, label %ctor_rel, label %non_ctor",
    "non_ctor:",
    "  store i32 1, ptr %o, align 4",
    "  %has_cold = icmp ne ptr @lean_dec_ref_cold, null",
    "  br i1 %has_cold, label %call_cold, label %over",
    "call_cold:",
    "  call void @lean_dec_ref_cold(ptr %o)",
    "  br label %done",
    "ctor_rel:",
    "  %ota = getelementptr inbounds i8, ptr %o, i64 6",
    "  %n8 = load i8, ptr %ota, align 1",
    "  %n = zext i8 %n8 to i64",
    "  br label %loop",
    "loop:",
    "  %i = phi i64 [ 0, %ctor_rel ], [ %i1, %body ]",
    "  %more = icmp ult i64 %i, %n",
    "  br i1 %more, label %body, label %free",
    "body:",
    "  %w = shl i64 %i, 3",
    "  %off = add i64 %w, 8",
    "  %fa = getelementptr inbounds i8, ptr %o, i64 %off",
    "  %f = load ptr, ptr %fa, align 8",
    "  call void @lean_native_dec_obj(ptr %f, i64 1)",
    "  %i1 = add i64 %i, 1",
    "  br label %loop",
    "free:",
    "  call void @lean_native_free_obj(ptr %o)",
    "  br label %done",
    "done:",
    "  ret void",
    "}"
  ]

/-- H3.2 Batch 2B (Slice 38, C6): LLVM IR lines of `@lean_native_ctor_tag(ptr %o)` with a NULL
    guard (`icmp eq ptr %o, null → ret i64 0`, matching `Eval.lean:446`) before inspecting the
    tagged-immediate low bit or reading `m_tag` at byte offset `7`. -/
def ctorTagFnLines (attr : String) : List String := [
  s!"define weak_odr dso_local i64 @lean_native_ctor_tag(ptr %o) {attr} \{",
  "entry:",
  "  %is_null = icmp eq ptr %o, null",
  "  br i1 %is_null, label %null_ret, label %nonnull",
  "null_ret:",
  "  ret i64 0",
  "nonnull:",
  "  %pi = ptrtoint ptr %o to i64",
  "  %tb = and i64 %pi, 1",
  "  %imm = icmp ne i64 %tb, 0",
  "  br i1 %imm, label %box, label %heap",
  "box:",
  "  %u = lshr i64 %pi, 1",
  "  ret i64 %u",
  "heap:",
  "  %a = getelementptr inbounds i8, ptr %o, i64 7",
  "  %t8 = load i8, ptr %a, align 1",
  "  %t = zext i8 %t8 to i64",
  "  ret i64 %t",
  "}"
]

/-- Slice 36 (Batch 2A): `extern_weak` declarations for hosted 64-bit allocator unification.
    Resolved to `lean_native_rt.o` / `libleanshared.so` in hosted builds and `null` in standalone
    builds; never emitted on freestanding or ILP32 targets. Load-time mode binding: a standalone
    module must not share objects across a later `dlopen` of `libleanshared`. -/
def hostedAllocExternDecls : List String := [
  "declare extern_weak ptr @lean_native_rt_alloc_ctor(i32, i32, i32)",
  "declare extern_weak ptr @lean_alloc_object(i64)",
  "declare extern_weak void @lean_free_object(ptr)"
]

/-- Slice 36 (Batch 2A): LLVM IR lines of `@lean_native_alloc_raw(i64 %sz)` (64-bit targets).
    Enforces strict allocate/free symmetry: dispatches to `@lean_alloc_object` iff BOTH
    `@lean_alloc_object` and `@lean_free_object` are non-null, to `@malloc` iff BOTH are null,
    and fails closed via `@abort()` if they disagree. -/
def allocRawFnLines (attr : String) : List String := [
  s!"define weak_odr dso_local ptr @lean_native_alloc_raw(i64 %sz) {attr} \{",
  "entry:",
  "  %has_alloc = icmp ne ptr @lean_alloc_object, null",
  "  %has_free = icmp ne ptr @lean_free_object, null",
  "  %both = and i1 %has_alloc, %has_free",
  "  br i1 %both, label %hosted, label %chk_std",
  "hosted:",
  "  %ho = tail call ptr @lean_alloc_object(i64 %sz)",
  "  ret ptr %ho",
  "chk_std:",
  "  %either = or i1 %has_alloc, %has_free",
  "  br i1 %either, label %mismatch, label %standalone",
  "standalone:",
  "  %mo = tail call noalias ptr @malloc(i64 %sz)",
  "  ret ptr %mo",
  "mismatch:",
  "  call void @abort()",
  "  unreachable",
  "}"
]

/-- Slice 36 (Batch 2A): LLVM IR lines of `@lean_native_free_obj(ptr %o)`.
    On 64-bit targets, structurally mirrors `@lean_native_alloc_raw`: dispatches to
    `@lean_free_object` iff BOTH `@lean_alloc_object` and `@lean_free_object` are non-null,
    to `@free` iff BOTH are null, and fails closed via `@abort()` on mismatch.
    On ILP32 targets, stays on `@free(ptr %o)`. -/
def freeObjFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    s!"define weak_odr dso_local void @lean_native_free_obj(ptr %o) {attr} \{",
    "entry:",
    "  call void @free(ptr %o)",
    "  ret void",
    "}"
  ] else [
    s!"define weak_odr dso_local void @lean_native_free_obj(ptr %o) {attr} \{",
    "entry:",
    "  %has_alloc = icmp ne ptr @lean_alloc_object, null",
    "  %has_free = icmp ne ptr @lean_free_object, null",
    "  %both = and i1 %has_alloc, %has_free",
    "  br i1 %both, label %hosted, label %chk_std",
    "hosted:",
    "  tail call void @lean_free_object(ptr %o)",
    "  ret void",
    "chk_std:",
    "  %either = or i1 %has_alloc, %has_free",
    "  br i1 %either, label %mismatch, label %standalone",
    "standalone:",
    "  tail call void @free(ptr %o)",
    "  ret void",
    "mismatch:",
    "  call void @abort()",
    "  unreachable",
    "}"
  ]

/-- Slice 36 (Batch 2A): LLVM IR lines of `@lean_alloc_ctor(i32 %tag, i32 %nobjs, i32 %ssz)`.
    On 64-bit targets:
    * Priority 1: if `@lean_native_rt_alloc_ctor != null`, asserts `@lean_free_object != null`
      (`@abort()` otherwise) and tail-calls `@lean_native_rt_alloc_ctor(%tag, %nobjs, %ssz)`.
    * Priority 2 & 3: computes `align8(sz) = (sz + 7) & ~7`, allocates via `@lean_native_alloc_raw`
      (which dispatches symmetrically to `@lean_alloc_object` or `@malloc`, aborting on mismatch),
      zeroes the trailing 8-byte word when `align8(sz) > sz` (matching `lean.h:532-557`), and stores
      `m_rc = 1`, `m_cs_sz = trunc(align8(sz)) to i16`, `m_other = nobjs`, `m_tag = tag`.
    On ILP32 targets, stays on `@malloc(i32)`. -/
def allocCtorFnLines (attr : String) (isILP32 : Bool := false) : List String :=
  if isILP32 then [
    s!"define weak_odr dso_local ptr @lean_alloc_ctor(i32 %tag, i32 %nobjs, i32 %ssz) {attr} \{",
    "entry:",
    "  %n64 = zext i32 %nobjs to i64",
    "  %s64 = zext i32 %ssz to i64",
    "  %w64 = shl i64 %n64, 2",
    "  %b0 = add i64 %w64, %s64",
    "  %b64 = add i64 %b0, 8",
    "  %c_ovf = icmp ugt i64 %b64, 4294967295",
    "  br i1 %c_ovf, label %ctor_trap, label %ctor_ok",
    "ctor_trap:",
    "  call void @llvm.trap()",
    "  unreachable",
    "ctor_ok:",
    "  %b = trunc i64 %b64 to i32",
    "  %o = call noalias ptr @malloc(i32 %b)",
    "  store i32 1, ptr %o, align 4",
    "  %cs = getelementptr inbounds i8, ptr %o, i64 4",
    "  %b16 = trunc i64 %b64 to i16",
    "  store i16 %b16, ptr %cs, align 2",
    "  %ot = getelementptr inbounds i8, ptr %o, i64 6",
    "  %n8 = trunc i32 %nobjs to i8",
    "  store i8 %n8, ptr %ot, align 1",
    "  %tg = getelementptr inbounds i8, ptr %o, i64 7",
    "  %t8 = trunc i32 %tag to i8",
    "  store i8 %t8, ptr %tg, align 1",
    "  ret ptr %o",
    "}"
  ] else [
    s!"define weak_odr dso_local ptr @lean_alloc_ctor(i32 %tag, i32 %nobjs, i32 %ssz) {attr} \{",
    "entry:",
    "  %has_rt = icmp ne ptr @lean_native_rt_alloc_ctor, null",
    "  br i1 %has_rt, label %chk_rt_free, label %fallback",
    "chk_rt_free:",
    "  %has_rt_free = icmp ne ptr @lean_free_object, null",
    "  br i1 %has_rt_free, label %rt_call, label %mismatch",
    "rt_call:",
    "  %rto = tail call ptr @lean_native_rt_alloc_ctor(i32 %tag, i32 %nobjs, i32 %ssz)",
    "  ret ptr %rto",
    "mismatch:",
    "  call void @abort()",
    "  unreachable",
    "fallback:",
    "  %n64 = zext i32 %nobjs to i64",
    "  %s64 = zext i32 %ssz to i64",
    "  %w64 = shl i64 %n64, 3",
    "  %b0 = add i64 %w64, %s64",
    "  %sz = add i64 %b0, 8",
    "  %sz7 = add i64 %sz, 7",
    "  %sz_al = and i64 %sz7, -8",
    "  %o = call ptr @lean_native_alloc_raw(i64 %sz_al)",
    "  %need_zero = icmp ugt i64 %sz_al, %sz",
    "  br i1 %need_zero, label %zero_tail, label %init_hdr",
    "zero_tail:",
    "  %tail_off = sub i64 %sz_al, 8",
    "  %tail_ptr = getelementptr inbounds i8, ptr %o, i64 %tail_off",
    "  store i64 0, ptr %tail_ptr, align 8",
    "  br label %init_hdr",
    "init_hdr:",
    "  store i32 1, ptr %o, align 4",
    "  %cs = getelementptr inbounds i8, ptr %o, i64 4",
    "  %b16 = trunc i64 %sz_al to i16",
    "  store i16 %b16, ptr %cs, align 2",
    "  %ot = getelementptr inbounds i8, ptr %o, i64 6",
    "  %n8 = trunc i32 %nobjs to i8",
    "  store i8 %n8, ptr %ot, align 1",
    "  %tg = getelementptr inbounds i8, ptr %o, i64 7",
    "  %t8 = trunc i32 %tag to i8",
    "  store i8 %t8, ptr %tg, align 1",
    "  ret ptr %o",
    "}"
  ]

/-- Emit self-contained `weak_odr` runtime and C ABI benchmark kernels in LLVM 18 opaque-pointer IR. -/
def emitRuntimeAndCAbiHelpers (optimized : Bool) (target : TargetArch := .x86_64) : String :=
  let attr := if optimized then "#0" else "#1"
  let loopMd := if optimized then ", !llvm.loop !0" else ", !llvm.loop !3"
  let clmulDecl :=
    if target.isAArch64 then
      "declare <16 x i8> @llvm.aarch64.neon.pmull64(i64, i64) #2\ndeclare <2 x i64> @llvm.aarch64.crypto.eor3u.v2i64(<2 x i64>, <2 x i64>, <2 x i64>) #2\ndeclare i64 @llvm.vscale.i64() #2"
    else "declare <2 x i64> @llvm.x86.pclmulqdq(<2 x i64>, <2 x i64>, i8 immarg) #2"
  -- Both formats share the block grid, reference averaging, and reductions.
  -- Decode before averaging: UInt16 values above 1023 wrap exactly like ByteArray extraction.
  let mkLumaAcceptance16x16Fn (u16 : Bool) : String :=
    let suffix := if u16 then "u16le" else "u8"
    let elem := if u16 then "i16" else "i8"
    let splat (n : Nat) := "<" ++ String.intercalate ", " (List.replicate 16 s!"i32 {n}") ++ ">"
    let widen (name raw : String) :=
      if u16 then
        s!"%{name}raw = zext <16 x i16> %{raw} to <16 x i32>\n  %{name}shift = lshr <16 x i32> %{name}raw, {splat 2}\n  %{name} = and <16 x i32> %{name}shift, {splat 255}"
      else s!"%{name} = zext <16 x i8> %{raw} to <16 x i32>"
    let scalar (name : String) :=
      if u16 then
        s!"  %{name}wide = zext i16 %{name}raw to i32\n  %{name}shift = lshr i32 %{name}wide, 2\n  %{name} = and i32 %{name}shift, 255"
      else s!"  %{name} = zext i8 %{name}raw to i32"
    let thirdLane (x : Nat) :=
      let prev := if x == 0 then "poison" else s!"%third{x - 1}"
      s!"  %tx{x} = add i64 %bxi, {x}\n  %txs{x} = mul i64 %tx{x}, 3\n  %tb{x} = add i64 %tr, %txs{x}\n  %t{x}_0row = mul i64 %srcW, 0\n  %t{x}_0off = add i64 %t{x}_0row, 0\n  %t{x}_0idx = add i64 %tb{x}, %t{x}_0off\n  %t{x}_0ptr = getelementptr {elem}, ptr %src, i64 %t{x}_0idx\n  %t{x}_0raw = load {elem}, ptr %t{x}_0ptr, align 1\n{scalar s!"t{x}_0"}\n  %t{x}_1row = mul i64 %srcW, 0\n  %t{x}_1off = add i64 %t{x}_1row, 1\n  %t{x}_1idx = add i64 %tb{x}, %t{x}_1off\n  %t{x}_1ptr = getelementptr {elem}, ptr %src, i64 %t{x}_1idx\n  %t{x}_1raw = load {elem}, ptr %t{x}_1ptr, align 1\n{scalar s!"t{x}_1"}\n  %t{x}_2row = mul i64 %srcW, 0\n  %t{x}_2off = add i64 %t{x}_2row, 2\n  %t{x}_2idx = add i64 %tb{x}, %t{x}_2off\n  %t{x}_2ptr = getelementptr {elem}, ptr %src, i64 %t{x}_2idx\n  %t{x}_2raw = load {elem}, ptr %t{x}_2ptr, align 1\n{scalar s!"t{x}_2"}\n  %t{x}_3row = mul i64 %srcW, 1\n  %t{x}_3off = add i64 %t{x}_3row, 0\n  %t{x}_3idx = add i64 %tb{x}, %t{x}_3off\n  %t{x}_3ptr = getelementptr {elem}, ptr %src, i64 %t{x}_3idx\n  %t{x}_3raw = load {elem}, ptr %t{x}_3ptr, align 1\n{scalar s!"t{x}_3"}\n  %t{x}_4row = mul i64 %srcW, 1\n  %t{x}_4off = add i64 %t{x}_4row, 1\n  %t{x}_4idx = add i64 %tb{x}, %t{x}_4off\n  %t{x}_4ptr = getelementptr {elem}, ptr %src, i64 %t{x}_4idx\n  %t{x}_4raw = load {elem}, ptr %t{x}_4ptr, align 1\n{scalar s!"t{x}_4"}\n  %t{x}_5row = mul i64 %srcW, 1\n  %t{x}_5off = add i64 %t{x}_5row, 2\n  %t{x}_5idx = add i64 %tb{x}, %t{x}_5off\n  %t{x}_5ptr = getelementptr {elem}, ptr %src, i64 %t{x}_5idx\n  %t{x}_5raw = load {elem}, ptr %t{x}_5ptr, align 1\n{scalar s!"t{x}_5"}\n  %t{x}_6row = mul i64 %srcW, 2\n  %t{x}_6off = add i64 %t{x}_6row, 0\n  %t{x}_6idx = add i64 %tb{x}, %t{x}_6off\n  %t{x}_6ptr = getelementptr {elem}, ptr %src, i64 %t{x}_6idx\n  %t{x}_6raw = load {elem}, ptr %t{x}_6ptr, align 1\n{scalar s!"t{x}_6"}\n  %t{x}_7row = mul i64 %srcW, 2\n  %t{x}_7off = add i64 %t{x}_7row, 1\n  %t{x}_7idx = add i64 %tb{x}, %t{x}_7off\n  %t{x}_7ptr = getelementptr {elem}, ptr %src, i64 %t{x}_7idx\n  %t{x}_7raw = load {elem}, ptr %t{x}_7ptr, align 1\n{scalar s!"t{x}_7"}\n  %t{x}_8row = mul i64 %srcW, 2\n  %t{x}_8off = add i64 %t{x}_8row, 2\n  %t{x}_8idx = add i64 %tb{x}, %t{x}_8off\n  %t{x}_8ptr = getelementptr {elem}, ptr %src, i64 %t{x}_8idx\n  %t{x}_8raw = load {elem}, ptr %t{x}_8ptr, align 1\n{scalar s!"t{x}_8"}\n  %ts{x}_1 = add i32 %t{x}_0, %t{x}_1\n  %ts{x}_2 = add i32 %ts{x}_1, %t{x}_2\n  %ts{x}_3 = add i32 %ts{x}_2, %t{x}_3\n  %ts{x}_4 = add i32 %ts{x}_3, %t{x}_4\n  %ts{x}_5 = add i32 %ts{x}_4, %t{x}_5\n  %ts{x}_6 = add i32 %ts{x}_5, %t{x}_6\n  %ts{x}_7 = add i32 %ts{x}_6, %t{x}_7\n  %ts{x}_8 = add i32 %ts{x}_7, %t{x}_8\n  %ta{x} = add i32 %ts{x}_8, 4\n  %tm{x} = mul i32 %ta{x}, 7282\n  %tv{x} = lshr i32 %tm{x}, 16\n  %third{x} = insertelement <16 x i32> {prev}, i32 %tv{x}, i64 {x}"
    let q8Lane (x : Nat) :=
      let prev := if x == 0 then "poison" else s!"%q8v{x - 1}"
      s!"  %qdx{x} = add i64 %bxi, {x}\n  %qx{x}prod = mul i64 %qdx{x}, %srcW\n  %qx{x}num = shl i64 %qx{x}prod, 8\n  %qx{x}q = udiv i64 %qx{x}num, %dstW\n  %qx{x}raw0 = lshr i64 %qx{x}q, 8\n  %qx{x}last = sub i64 %srcW, 1\n  %qx{x}in = icmp ult i64 %qx{x}raw0, %srcW\n  %qx{x}0 = select i1 %qx{x}in, i64 %qx{x}raw0, i64 %qx{x}last\n  %qx{x}next = add i64 %qx{x}0, 1\n  %qx{x}more = icmp ult i64 %qx{x}next, %srcW\n  %qx{x}1 = select i1 %qx{x}more, i64 %qx{x}next, i64 %qx{x}0\n  %qx{x}frac64 = and i64 %qx{x}q, 255\n  %qx{x}f = trunc i64 %qx{x}frac64 to i32\n  %qx{x}inv = sub i32 256, %qx{x}f\n  %qp{x}_00idx = add i64 %qr0, %qx{x}0\n  %qp{x}_00ptr = getelementptr {elem}, ptr %src, i64 %qp{x}_00idx\n  %qp{x}_00raw = load {elem}, ptr %qp{x}_00ptr, align 1\n{scalar s!"qp{x}_00"}\n  %qp{x}_00w = mul i32 %qp{x}_00, %qx{x}inv\n  %qp{x}_01idx = add i64 %qr0, %qx{x}1\n  %qp{x}_01ptr = getelementptr {elem}, ptr %src, i64 %qp{x}_01idx\n  %qp{x}_01raw = load {elem}, ptr %qp{x}_01ptr, align 1\n{scalar s!"qp{x}_01"}\n  %qp{x}_01w = mul i32 %qp{x}_01, %qx{x}f\n  %qp{x}_10idx = add i64 %qr1, %qx{x}0\n  %qp{x}_10ptr = getelementptr {elem}, ptr %src, i64 %qp{x}_10idx\n  %qp{x}_10raw = load {elem}, ptr %qp{x}_10ptr, align 1\n{scalar s!"qp{x}_10"}\n  %qp{x}_10w = mul i32 %qp{x}_10, %qx{x}inv\n  %qp{x}_11idx = add i64 %qr1, %qx{x}1\n  %qp{x}_11ptr = getelementptr {elem}, ptr %src, i64 %qp{x}_11idx\n  %qp{x}_11raw = load {elem}, ptr %qp{x}_11ptr, align 1\n{scalar s!"qp{x}_11"}\n  %qp{x}_11w = mul i32 %qp{x}_11, %qx{x}f\n  %qt{x} = add i32 %qp{x}_00w, %qp{x}_01w\n  %qb{x} = add i32 %qp{x}_10w, %qp{x}_11w\n  %qtw{x} = mul i32 %qt{x}, %qyinv\n  %qbw{x} = mul i32 %qb{x}, %qyf\n  %qs{x} = add i32 %qtw{x}, %qbw{x}\n  %qa{x} = add i32 %qs{x}, 32768\n  %qv{x} = lshr i32 %qa{x}, 16\n  %q8v{x} = insertelement <16 x i32> {prev}, i32 %qv{x}, i64 {x}"
    let extra := String.intercalate "\n" (
      ["choose2:\n  br i1 %two, label %half, label %choose3\nchoose3:\n  br i1 %three, label %third, label %q8\nthird:\n  %ty = mul i64 %dy, 3\n  %tr = mul i64 %ty, %srcW"] ++
      (List.range 16).map thirdLane ++
      ["  br label %reduce\nq8:\n  %qyprod = mul i64 %dy, %srcH\n  %qynum = shl i64 %qyprod, 8\n  %qyq = udiv i64 %qynum, %dstH\n  %qyraw0 = lshr i64 %qyq, 8\n  %qylast = sub i64 %srcH, 1\n  %qyin = icmp ult i64 %qyraw0, %srcH\n  %qy0 = select i1 %qyin, i64 %qyraw0, i64 %qylast\n  %qynext = add i64 %qy0, 1\n  %qymore = icmp ult i64 %qynext, %srcH\n  %qy1 = select i1 %qymore, i64 %qynext, i64 %qy0\n  %qyfrac64 = and i64 %qyq, 255\n  %qyf = trunc i64 %qyfrac64 to i32\n  %qyinv = sub i32 256, %qyf\n  %qr0 = mul i64 %qy0, %srcW\n  %qr1 = mul i64 %qy1, %srcW"] ++
      (List.range 16).map q8Lane ++ ["  br label %reduce"])
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_luma_acceptance_16x16_{suffix}(ptr noalias noundef readonly %src, i64 noundef %srcW, i64 noundef %srcH, ptr noalias noundef readonly %dst, i64 noundef %dstW, i64 noundef %dstH, ptr noalias noundef writeonly %outMetrics4) {attr} \{",
      "entry:\n  store i64 0, ptr %outMetrics4, align 8\n  %o1 = getelementptr i64, ptr %outMetrics4, i64 1\n  %o2 = getelementptr i64, ptr %outMetrics4, i64 2\n  %o3 = getelementptr i64, ptr %outMetrics4, i64 3\n  store i64 0, ptr %o1, align 8\n  store i64 0, ptr %o2, align 8\n  store i64 1, ptr %o3, align 8\n  %wok = icmp uge i64 %dstW, 16\n  %hok = icmp uge i64 %dstH, 16\n  %ok = and i1 %wok, %hok\n  %oneW = icmp eq i64 %srcW, %dstW\n  %oneH = icmp eq i64 %srcH, %dstH\n  %one = and i1 %oneW, %oneH\n  %twoWsize = mul i64 %dstW, 2\n  %twoW = icmp eq i64 %srcW, %twoWsize\n  %twoHsize = mul i64 %dstH, 2\n  %twoH = icmp eq i64 %srcH, %twoHsize\n  %two = and i1 %twoW, %twoH\n  %threeWsize = mul i64 %dstW, 3\n  %threeW = icmp eq i64 %srcW, %threeWsize\n  %threeHsize = mul i64 %dstH, 3\n  %threeH = icmp eq i64 %srcH, %threeHsize\n  %three = and i1 %threeW, %threeH\n  %wide = icmp uge i64 %dstW, 256\n  %tall = icmp uge i64 %dstH, 256\n  %sx = select i1 %wide, i64 64, i64 16\n  %sy = select i1 %tall, i64 64, i64 16\n  %xlim = sub i64 %dstW, 16\n  %ylim = sub i64 %dstH, 16\n  br i1 %ok, label %by, label %exit",
      "by:\n  %byi = phi i64 [ 0, %entry ], [ %byn, %nexty ]\n  %oldmaxy = phi i64 [ 0, %entry ], [ %newmax, %nexty ]\n  %oldsqy = phi i64 [ 0, %entry ], [ %newsq, %nexty ]\n  %oldpixy = phi i64 [ 0, %entry ], [ %newpix, %nexty ]\n  %oldoky = phi i64 [ 1, %entry ], [ %newok, %nexty ]\n  br label %bx",
      "bx:\n  %bxi = phi i64 [ 0, %by ], [ %bxn, %blockend ]\n  %oldmax = phi i64 [ %oldmaxy, %by ], [ %newmax, %blockend ]\n  %oldsq = phi i64 [ %oldsqy, %by ], [ %newsq, %blockend ]\n  %oldpix = phi i64 [ %oldpixy, %by ], [ %newpix, %blockend ]\n  %oldok = phi i64 [ %oldoky, %by ], [ %newok, %blockend ]\n  br label %row",
      s!"row:\n  %y = phi i64 [ 0, %bx ], [ %yn, %reduce ]\n  %sad = phi i32 [ 0, %bx ], [ %sadn, %reduce ]\n  %black = phi i32 [ 0, %bx ], [ %blackn, %reduce ]\n  %refsum = phi i32 [ 0, %bx ], [ %refn, %reduce ]\n  %sse = phi i32 [ 0, %bx ], [ %ssen, %reduce ]\n  %dy = add i64 %byi, %y\n  %dr = mul i64 %dy, %dstW\n  %di = add i64 %dr, %bxi\n  %dp = getelementptr {elem}, ptr %dst, i64 %di\n  %db = load <16 x {elem}>, ptr %dp, align 1\n  {widen "d" "db"}\n  br i1 %one, label %same, label %choose2",
      s!"same:\n  %sp = getelementptr {elem}, ptr %src, i64 %di\n  %sb = load <16 x {elem}>, ptr %sp, align 1\n  {widen "r1" "sb"}\n  br label %reduce",
      s!"half:\n  %sr = mul i64 %dy, %srcW\n  %si0 = add i64 %sr, %bxi\n  %si = shl i64 %si0, 1\n  %si1 = add i64 %si, %srcW\n  %p0 = getelementptr {elem}, ptr %src, i64 %si\n  %p1 = getelementptr {elem}, ptr %src, i64 %si1\n  %a = load <32 x {elem}>, ptr %p0, align 1\n  %b = load <32 x {elem}>, ptr %p1, align 1\n  %ae8 = shufflevector <32 x {elem}> %a, <32 x {elem}> poison, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>\n  {widen "ae" "ae8"}\n  %ao8 = shufflevector <32 x {elem}> %a, <32 x {elem}> poison, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>\n  {widen "ao" "ao8"}\n  %be8 = shufflevector <32 x {elem}> %b, <32 x {elem}> poison, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>\n  {widen "be" "be8"}\n  %bo8 = shufflevector <32 x {elem}> %b, <32 x {elem}> poison, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>\n  {widen "bo" "bo8"}\n  %ab = add <16 x i32> %ae, %ao\n  %bb = add <16 x i32> %be, %bo\n  %sum = add <16 x i32> %ab, %bb\n  %rounded = add <16 x i32> %sum, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>\n  %r2 = lshr <16 x i32> %rounded, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>\n  br label %reduce",
      extra,
      "reduce:\n  %r = phi <16 x i32> [ %r1, %same ], [ %r2, %half ], [ %third15, %third ], [ %q8v15, %q8 ]\n  %dge = icmp uge <16 x i32> %d, %r\n  %drd = sub <16 x i32> %d, %r\n  %rdd = sub <16 x i32> %r, %d\n  %ad = select <16 x i1> %dge, <16 x i32> %drd, <16 x i32> %rdd\n  %rge = icmp uge <16 x i32> %r, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>\n  %r16 = sub <16 x i32> %r, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>\n  %b16 = sub <16 x i32> <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>, %r\n  %bd = select <16 x i1> %rge, <16 x i32> %r16, <16 x i32> %b16\n  %sq = mul <16 x i32> %ad, %ad\n  %rsad = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %ad)\n  %rblack = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %bd)\n  %rref = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %r)\n  %rsse = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %sq)\n  %sadn = add i32 %sad, %rsad\n  %blackn = add i32 %black, %rblack\n  %refn = add i32 %refsum, %rref\n  %ssen = add i32 %sse, %rsse\n  %yn = add i64 %y, 1\n  %rowdone = icmp eq i64 %yn, 16\n  br i1 %rowdone, label %blockend, label %row",
      "blockend:\n  %sad64 = zext i32 %sadn to i64\n  %sq64 = zext i32 %ssen to i64\n  %larger = icmp ugt i64 %sad64, %oldmax\n  %newmax = select i1 %larger, i64 %sad64, i64 %oldmax\n  store i64 %newmax, ptr %outMetrics4, align 8\n  %newsq = add i64 %oldsq, %sq64\n  store i64 %newsq, ptr %o1, align 8\n  %newpix = add i64 %oldpix, 256\n  store i64 %newpix, ptr %o2, align 8\n  %bright = icmp uge i32 %refn, 6144\n  %worse = icmp uge i32 %sadn, %blackn\n  %bad = and i1 %bright, %worse\n  %newok = select i1 %bad, i64 0, i64 %oldok\n  store i64 %newok, ptr %o3, align 8\n  %bxn = add i64 %bxi, %sx\n  %morex = icmp ule i64 %bxn, %xlim\n  br i1 %morex, label %bx, label %nexty",
      "nexty:\n  %byn = add i64 %byi, %sy\n  %morey = icmp ule i64 %byn, %ylim\n  br i1 %morey, label %by, label %exit",
      "exit:\n  ret void\n}"
    ]
  -- Q8 weights sum to 65536. Even 65535 * 65536 + 32768 fits unsigned i32.
  -- Keep the logical shift before the 10-bit clamp; signed arithmetic corrupts U16.
  let mkQ8Body (u16 : Bool) : String :=
    let body := String.intercalate "\n" [
      "check.tab:\n  br i1 %use_tab, label %init.xtab, label %row",
      "init.xtab:\n  %tx = phi i64 [ 0, %check.tab ], [ %tx_next, %init.xtab ]\n  %tnx = mul i64 %tx, %scaleX\n  %tqx = udiv i64 %tnx, %dstW\n  %trawX = lshr i64 %tqx, 8\n  %txIn = icmp ult i64 %trawX, %srcW\n  %tsx0 = select i1 %txIn, i64 %trawX, i64 %lastX\n  %txPlus = add i64 %tsx0, 1\n  %txNextIn = icmp ult i64 %txPlus, %srcW\n  %tsx1 = select i1 %txNextIn, i64 %txPlus, i64 %tsx0\n  %tfx64 = and i64 %tqx, 255\n  %tfx = trunc i64 %tfx64 to i32\n  %tsx0p = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %tx\n  store i64 %tsx0, ptr %tsx0p, align 8\n  %tsx1p = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %tx\n  store i64 %tsx1, ptr %tsx1p, align 8\n  %tfxp = getelementptr inbounds [4096 x i32], ptr %fx_tab, i64 0, i64 %tx\n  store i32 %tfx, ptr %tfxp, align 4\n  %tx_next = add nuw i64 %tx, 1\n  %tdone = icmp eq i64 %tx_next, %dstW\n  br i1 %tdone, label %row, label %init.xtab",
      "row:\n  %dy = phi i64 [ 0, %check.tab ], [ 0, %init.xtab ], [ %nextY, %rowEnd ]\n  %ny = mul i64 %dy, %scaleY\n  %qy = udiv i64 %ny, %dstH\n  %rawY = lshr i64 %qy, 8\n  %yIn = icmp ult i64 %rawY, %srcH\n  %sy0 = select i1 %yIn, i64 %rawY, i64 %lastY\n  %yPlus = add i64 %sy0, 1\n  %yNextIn = icmp ult i64 %yPlus, %srcH\n  %sy1 = select i1 %yNextIn, i64 %yPlus, i64 %sy0\n  %fy64 = and i64 %qy, 255\n  %fy = trunc i64 %fy64 to i32\n  %ify = sub i32 256, %fy\n  %r0 = mul i64 %sy0, %srcStride\n  %r1 = mul i64 %sy1, %srcStride\n  %dr = mul i64 %dy, %dstW\n  %fy_seed = insertelement <4 x i32> poison, i32 %fy, i64 0\n  %fy4 = shufflevector <4 x i32> %fy_seed, <4 x i32> poison, <4 x i32> zeroinitializer\n  %ify_seed = insertelement <4 x i32> poison, i32 %ify, i64 0\n  %ify4 = shufflevector <4 x i32> %ify_seed, <4 x i32> poison, <4 x i32> zeroinitializer\n  br i1 %use_tab, label %vec.check, label %col",
      "vec.check:\n  %dx4 = phi i64 [ 0, %row ], [ %next4, %vec.body ]\n  %next4 = add nuw i64 %dx4, 4\n  %fits4 = icmp ule i64 %next4, %dstW\n  br i1 %fits4, label %vec.body, label %tail.check",
      "vec.body:\n  %fxp4 = getelementptr inbounds [4096 x i32], ptr %fx_tab, i64 0, i64 %dx4\n  %fx4 = load <4 x i32>, ptr %fxp4, align 16\n  %ifx4 = sub <4 x i32> <i32 256, i32 256, i32 256, i32 256>, %fx4\n  %vx0 = add i64 %dx4, 0\n  %vsx0p0 = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %vx0\n  %vsx0_0 = load i64, ptr %vsx0p0, align 8\n  %vsx1p0 = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %vx0\n  %vsx1_0 = load i64, ptr %vsx1p0, align 8\n  %vi00_0 = add i64 %r0, %vsx0_0\n  %va00_0 = getelementptr i8, ptr %src, i64 %vi00_0\n  %vb00_0 = load i8, ptr %va00_0, align 1\n  %vp00_0 = zext i8 %vb00_0 to i32\n  %v00_0 = insertelement <4 x i32> poison, i32 %vp00_0, i64 0\n  %vi01_0 = add i64 %r0, %vsx1_0\n  %va01_0 = getelementptr i8, ptr %src, i64 %vi01_0\n  %vb01_0 = load i8, ptr %va01_0, align 1\n  %vp01_0 = zext i8 %vb01_0 to i32\n  %v01_0 = insertelement <4 x i32> poison, i32 %vp01_0, i64 0\n  %vi10_0 = add i64 %r1, %vsx0_0\n  %va10_0 = getelementptr i8, ptr %src, i64 %vi10_0\n  %vb10_0 = load i8, ptr %va10_0, align 1\n  %vp10_0 = zext i8 %vb10_0 to i32\n  %v10_0 = insertelement <4 x i32> poison, i32 %vp10_0, i64 0\n  %vi11_0 = add i64 %r1, %vsx1_0\n  %va11_0 = getelementptr i8, ptr %src, i64 %vi11_0\n  %vb11_0 = load i8, ptr %va11_0, align 1\n  %vp11_0 = zext i8 %vb11_0 to i32\n  %v11_0 = insertelement <4 x i32> poison, i32 %vp11_0, i64 0\n  %vx1 = add i64 %dx4, 1\n  %vsx0p1 = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %vx1\n  %vsx0_1 = load i64, ptr %vsx0p1, align 8\n  %vsx1p1 = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %vx1\n  %vsx1_1 = load i64, ptr %vsx1p1, align 8\n  %vi00_1 = add i64 %r0, %vsx0_1\n  %va00_1 = getelementptr i8, ptr %src, i64 %vi00_1\n  %vb00_1 = load i8, ptr %va00_1, align 1\n  %vp00_1 = zext i8 %vb00_1 to i32\n  %v00_1 = insertelement <4 x i32> %v00_0, i32 %vp00_1, i64 1\n  %vi01_1 = add i64 %r0, %vsx1_1\n  %va01_1 = getelementptr i8, ptr %src, i64 %vi01_1\n  %vb01_1 = load i8, ptr %va01_1, align 1\n  %vp01_1 = zext i8 %vb01_1 to i32\n  %v01_1 = insertelement <4 x i32> %v01_0, i32 %vp01_1, i64 1\n  %vi10_1 = add i64 %r1, %vsx0_1\n  %va10_1 = getelementptr i8, ptr %src, i64 %vi10_1\n  %vb10_1 = load i8, ptr %va10_1, align 1\n  %vp10_1 = zext i8 %vb10_1 to i32\n  %v10_1 = insertelement <4 x i32> %v10_0, i32 %vp10_1, i64 1\n  %vi11_1 = add i64 %r1, %vsx1_1\n  %va11_1 = getelementptr i8, ptr %src, i64 %vi11_1\n  %vb11_1 = load i8, ptr %va11_1, align 1\n  %vp11_1 = zext i8 %vb11_1 to i32\n  %v11_1 = insertelement <4 x i32> %v11_0, i32 %vp11_1, i64 1\n  %vx2 = add i64 %dx4, 2\n  %vsx0p2 = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %vx2\n  %vsx0_2 = load i64, ptr %vsx0p2, align 8\n  %vsx1p2 = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %vx2\n  %vsx1_2 = load i64, ptr %vsx1p2, align 8\n  %vi00_2 = add i64 %r0, %vsx0_2\n  %va00_2 = getelementptr i8, ptr %src, i64 %vi00_2\n  %vb00_2 = load i8, ptr %va00_2, align 1\n  %vp00_2 = zext i8 %vb00_2 to i32\n  %v00_2 = insertelement <4 x i32> %v00_1, i32 %vp00_2, i64 2\n  %vi01_2 = add i64 %r0, %vsx1_2\n  %va01_2 = getelementptr i8, ptr %src, i64 %vi01_2\n  %vb01_2 = load i8, ptr %va01_2, align 1\n  %vp01_2 = zext i8 %vb01_2 to i32\n  %v01_2 = insertelement <4 x i32> %v01_1, i32 %vp01_2, i64 2\n  %vi10_2 = add i64 %r1, %vsx0_2\n  %va10_2 = getelementptr i8, ptr %src, i64 %vi10_2\n  %vb10_2 = load i8, ptr %va10_2, align 1\n  %vp10_2 = zext i8 %vb10_2 to i32\n  %v10_2 = insertelement <4 x i32> %v10_1, i32 %vp10_2, i64 2\n  %vi11_2 = add i64 %r1, %vsx1_2\n  %va11_2 = getelementptr i8, ptr %src, i64 %vi11_2\n  %vb11_2 = load i8, ptr %va11_2, align 1\n  %vp11_2 = zext i8 %vb11_2 to i32\n  %v11_2 = insertelement <4 x i32> %v11_1, i32 %vp11_2, i64 2\n  %vx3 = add i64 %dx4, 3\n  %vsx0p3 = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %vx3\n  %vsx0_3 = load i64, ptr %vsx0p3, align 8\n  %vsx1p3 = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %vx3\n  %vsx1_3 = load i64, ptr %vsx1p3, align 8\n  %vi00_3 = add i64 %r0, %vsx0_3\n  %va00_3 = getelementptr i8, ptr %src, i64 %vi00_3\n  %vb00_3 = load i8, ptr %va00_3, align 1\n  %vp00_3 = zext i8 %vb00_3 to i32\n  %v00_3 = insertelement <4 x i32> %v00_2, i32 %vp00_3, i64 3\n  %vi01_3 = add i64 %r0, %vsx1_3\n  %va01_3 = getelementptr i8, ptr %src, i64 %vi01_3\n  %vb01_3 = load i8, ptr %va01_3, align 1\n  %vp01_3 = zext i8 %vb01_3 to i32\n  %v01_3 = insertelement <4 x i32> %v01_2, i32 %vp01_3, i64 3\n  %vi10_3 = add i64 %r1, %vsx0_3\n  %va10_3 = getelementptr i8, ptr %src, i64 %vi10_3\n  %vb10_3 = load i8, ptr %va10_3, align 1\n  %vp10_3 = zext i8 %vb10_3 to i32\n  %v10_3 = insertelement <4 x i32> %v10_2, i32 %vp10_3, i64 3\n  %vi11_3 = add i64 %r1, %vsx1_3\n  %va11_3 = getelementptr i8, ptr %src, i64 %vi11_3\n  %vb11_3 = load i8, ptr %va11_3, align 1\n  %vp11_3 = zext i8 %vb11_3 to i32\n  %v11_3 = insertelement <4 x i32> %v11_2, i32 %vp11_3, i64 3\n  %w004 = mul <4 x i32> %ifx4, %v00_3\n  %w014 = mul <4 x i32> %fx4, %v01_3\n  %w104 = mul <4 x i32> %ifx4, %v10_3\n  %w114 = mul <4 x i32> %fx4, %v11_3\n  %top4 = add <4 x i32> %w004, %w014\n  %bot4 = add <4 x i32> %w104, %w114\n  %wt4 = mul <4 x i32> %ify4, %top4\n  %wb4 = mul <4 x i32> %fy4, %bot4\n  %sum4 = add <4 x i32> %wt4, %wb4\n  %rounded4 = add <4 x i32> %sum4, <i32 32768, i32 32768, i32 32768, i32 32768>\n  %res4 = lshr <4 x i32> %rounded4, <i32 16, i32 16, i32 16, i32 16>\n  %bytes4 = trunc <4 x i32> %res4 to <4 x i8>\n  %di4 = add i64 %dr, %dx4\n  %dp4 = getelementptr i8, ptr %dst, i64 %di4\n  store <4 x i8> %bytes4, ptr %dp4, align 1\n  br label %vec.check",
      "tail.check:\n  %has_tail = icmp ult i64 %dx4, %dstW\n  br i1 %has_tail, label %col, label %rowEnd",
      "col:\n  %dx = phi i64 [ 0, %row ], [ %dx4, %tail.check ], [ %nextX, %col.compute ]\n  br i1 %use_tab, label %col.from_tab, label %col.from_div",
      "col.from_tab:\n  %sx0p = getelementptr inbounds [4096 x i64], ptr %sx0_tab, i64 0, i64 %dx\n  %sx0_t = load i64, ptr %sx0p, align 8\n  %sx1p = getelementptr inbounds [4096 x i64], ptr %sx1_tab, i64 0, i64 %dx\n  %sx1_t = load i64, ptr %sx1p, align 8\n  %fxp = getelementptr inbounds [4096 x i32], ptr %fx_tab, i64 0, i64 %dx\n  %fx_t = load i32, ptr %fxp, align 4\n  br label %col.compute",
      "col.from_div:\n  %nx = mul i64 %dx, %scaleX\n  %qx_d = udiv i64 %nx, %dstW\n  %drawX = lshr i64 %qx_d, 8\n  %dxIn = icmp ult i64 %drawX, %srcW\n  %dsx0 = select i1 %dxIn, i64 %drawX, i64 %lastX\n  %dxPlus = add i64 %dsx0, 1\n  %dxNextIn = icmp ult i64 %dxPlus, %srcW\n  %dsx1 = select i1 %dxNextIn, i64 %dxPlus, i64 %dsx0\n  %dfx64 = and i64 %qx_d, 255\n  %dfx = trunc i64 %dfx64 to i32\n  br label %col.compute",
      "col.compute:\n  %sx0 = phi i64 [ %sx0_t, %col.from_tab ], [ %dsx0, %col.from_div ]\n  %sx1 = phi i64 [ %sx1_t, %col.from_tab ], [ %dsx1, %col.from_div ]\n  %fx = phi i32 [ %fx_t, %col.from_tab ], [ %dfx, %col.from_div ]\n  %ifx = sub i32 256, %fx\n  %i00 = add i64 %r0, %sx0\n  %a00 = getelementptr i8, ptr %src, i64 %i00\n  %b00 = load i8, ptr %a00, align 1\n  %p00 = zext i8 %b00 to i32\n  %w00 = mul i32 %p00, %ifx\n  %i01 = add i64 %r0, %sx1\n  %a01 = getelementptr i8, ptr %src, i64 %i01\n  %b01 = load i8, ptr %a01, align 1\n  %p01 = zext i8 %b01 to i32\n  %w01 = mul i32 %p01, %fx\n  %i10 = add i64 %r1, %sx0\n  %a10 = getelementptr i8, ptr %src, i64 %i10\n  %b10 = load i8, ptr %a10, align 1\n  %p10 = zext i8 %b10 to i32\n  %w10 = mul i32 %p10, %ifx\n  %i11 = add i64 %r1, %sx1\n  %a11 = getelementptr i8, ptr %src, i64 %i11\n  %b11 = load i8, ptr %a11, align 1\n  %p11 = zext i8 %b11 to i32\n  %w11 = mul i32 %p11, %fx\n  %top = add i32 %w00, %w01\n  %bot = add i32 %w10, %w11\n  %wt = mul i32 %top, %ify\n  %wb = mul i32 %bot, %fy\n  %sum = add i32 %wt, %wb\n  %rounded = add i32 %sum, 32768\n  %value = lshr i32 %rounded, 16\n  %byte = trunc i32 %value to i8\n  %di = add i64 %dr, %dx\n  %dp = getelementptr i8, ptr %dst, i64 %di\n  store i8 %byte, ptr %dp, align 1\n  %nextX = add i64 %dx, 1\n  %moreX = icmp ult i64 %nextX, %dstW\n  br i1 %moreX, label %col, label %rowEnd",
      "rowEnd:\n  %nextY = add i64 %dy, 1\n  %moreY = icmp ult i64 %nextY, %dstH\n  br i1 %moreY, label %row, label %exit"
    ]
    if !u16 then body else
      (body.replace "i8" "i16")
        |>.replace "%bytes4 = trunc <4 x i32> %res4 to <4 x i16>"
          "%clamped4 = call <4 x i32> @llvm.umin.v4i32(<4 x i32> %res4, <4 x i32> <i32 1023, i32 1023, i32 1023, i32 1023>)\n  %bytes4 = trunc <4 x i32> %clamped4 to <4 x i16>"
        |>.replace "%byte = trunc i32 %value to i16"
          "%over = icmp ugt i32 %value, 1023\n  %clamped = select i1 %over, i32 1023, i32 %value\n  %byte = trunc i32 %clamped to i16"
  let mkLumaStatsFn (u16 : Bool) : String :=
    -- Unsigned reduction is exact: 16 * (65535 >>> 2)^2 < 2^32.
    let suffix := if u16 then "u16le" else "u8"
    let elem := if u16 then "i16" else "i8"
    let vectorValue := if u16 then "%v16 = lshr <16 x i32> %vraw, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>" else "%v16 = add <16 x i32> %vraw, zeroinitializer"
    let loadValue := if u16 then "%raw = zext i16 %b to i64\n  %v = lshr i64 %raw, 2" else "%v = zext i8 %b to i64"
    let sample0 := if u16 then "%sv0 = lshr i32 %sr0, 2" else "%sv0 = add i32 %sr0, 0"
    let sample1 := if u16 then "%sv1 = lshr i32 %sr1, 2" else "%sv1 = add i32 %sr1, 0"
    let sample2 := if u16 then "%sv2 = lshr i32 %sr2, 2" else "%sv2 = add i32 %sr2, 0"
    let sample3 := if u16 then "%sv3 = lshr i32 %sr3, 2" else "%sv3 = add i32 %sr3, 0"
    String.intercalate "\n" [
      s!"define weak_odr dso_local i64 @lean_native_luma_stats_{suffix}(ptr noalias noundef readonly %src, i64 noundef %nPixels, i64 noundef %step) {attr} \{",
      "entry:\n  %has_px = icmp ugt i64 %nPixels, 0\n  %step_pos = icmp ugt i64 %step, 0\n  %ok = and i1 %has_px, %step_pos\n  br i1 %ok, label %dispatch, label %exit.zero",
      "dispatch:\n  %contiguous = icmp eq i64 %step, 1\n  br i1 %contiguous, label %vec16.check, label %stride.check",
      "stride.check:\n  %strided = icmp eq i64 %step, 16\n  br i1 %strided, label %vec4.check, label %scalar.check",
      "vec16.check:\n  %vec16.idx = phi i64 [ 0, %dispatch ], [ %vec16.idx.next, %vec16.body ]\n  %vec16.sum = phi i64 [ 0, %dispatch ], [ %vec16.sum.next, %vec16.body ]\n  %vec16.sumSq = phi i64 [ 0, %dispatch ], [ %vec16.sumSq.next, %vec16.body ]\n  %vec16.cnt = phi i64 [ 0, %dispatch ], [ %vec16.cnt.next, %vec16.body ]\n  %vec16.remaining = sub i64 %nPixels, %vec16.idx\n  %vec16.enough = icmp uge i64 %vec16.remaining, 16\n  br i1 %vec16.enough, label %vec16.body, label %scalar.check",
      s!"vec16.body:\n  %vp = getelementptr {elem}, ptr %src, i64 %vec16.idx\n  %vb = load <16 x {elem}>, ptr %vp, align 1\n  %vraw = zext <16 x {elem}> %vb to <16 x i32>\n  {vectorValue}\n  %vec16.sq = mul nuw <16 x i32> %v16, %v16\n  %vec16.sum.r = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %v16)\n  %vec16.sum.wide = zext i32 %vec16.sum.r to i64\n  %vec16.sum.next = add i64 %vec16.sum, %vec16.sum.wide\n  %vec16.sumSq.r = call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> %vec16.sq)\n  %vec16.sumSq.wide = zext i32 %vec16.sumSq.r to i64\n  %vec16.sumSq.next = add i64 %vec16.sumSq, %vec16.sumSq.wide\n  %vec16.cnt.next = add nuw i64 %vec16.cnt, 16\n  %vec16.idx.next = add nuw i64 %vec16.idx, 16\n  br label %vec16.check",
      "vec4.check:\n  %vec4.idx = phi i64 [ 0, %stride.check ], [ %vec4.idx.next, %vec4.body ]\n  %vec4.sum = phi i64 [ 0, %stride.check ], [ %vec4.sum.next, %vec4.body ]\n  %vec4.sumSq = phi i64 [ 0, %stride.check ], [ %vec4.sumSq.next, %vec4.body ]\n  %vec4.cnt = phi i64 [ 0, %stride.check ], [ %vec4.cnt.next, %vec4.body ]\n  %vec4.remaining = sub i64 %nPixels, %vec4.idx\n  %vec4.enough = icmp uge i64 %vec4.remaining, 49\n  br i1 %vec4.enough, label %vec4.body, label %scalar.check",
      s!"vec4.body:\n  %si0 = add i64 %vec4.idx, 0\n  %sp0 = getelementptr {elem}, ptr %src, i64 %si0\n  %sb0 = load {elem}, ptr %sp0, align 1\n  %sr0 = zext {elem} %sb0 to i32\n  {sample0}\n  %pack0 = insertelement <4 x i32> poison, i32 %sv0, i32 0\n  %si1 = add i64 %vec4.idx, 16\n  %sp1 = getelementptr {elem}, ptr %src, i64 %si1\n  %sb1 = load {elem}, ptr %sp1, align 1\n  %sr1 = zext {elem} %sb1 to i32\n  {sample1}\n  %pack1 = insertelement <4 x i32> %pack0, i32 %sv1, i32 1\n  %si2 = add i64 %vec4.idx, 32\n  %sp2 = getelementptr {elem}, ptr %src, i64 %si2\n  %sb2 = load {elem}, ptr %sp2, align 1\n  %sr2 = zext {elem} %sb2 to i32\n  {sample2}\n  %pack2 = insertelement <4 x i32> %pack1, i32 %sv2, i32 2\n  %si3 = add i64 %vec4.idx, 48\n  %sp3 = getelementptr {elem}, ptr %src, i64 %si3\n  %sb3 = load {elem}, ptr %sp3, align 1\n  %sr3 = zext {elem} %sb3 to i32\n  {sample3}\n  %pack3 = insertelement <4 x i32> %pack2, i32 %sv3, i32 3\n  %vec4.sq = mul nuw <4 x i32> %pack3, %pack3\n  %vec4.sum.r = call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %pack3)\n  %vec4.sum.wide = zext i32 %vec4.sum.r to i64\n  %vec4.sum.next = add i64 %vec4.sum, %vec4.sum.wide\n  %vec4.sumSq.r = call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %vec4.sq)\n  %vec4.sumSq.wide = zext i32 %vec4.sumSq.r to i64\n  %vec4.sumSq.next = add i64 %vec4.sumSq, %vec4.sumSq.wide\n  %vec4.cnt.next = add nuw i64 %vec4.cnt, 4\n  %vec4.advance = add i64 %vec4.idx, 64\n  %vec4.more = icmp ugt i64 %vec4.remaining, 64\n  %vec4.idx.next = select i1 %vec4.more, i64 %vec4.advance, i64 %nPixels\n  br label %vec4.check",
      "scalar.check:\n  %initial.idx = phi i64 [ 0, %stride.check ], [ %vec16.idx, %vec16.check ], [ %vec4.idx, %vec4.check ]\n  %initial.sum = phi i64 [ 0, %stride.check ], [ %vec16.sum, %vec16.check ], [ %vec4.sum, %vec4.check ]\n  %initial.sumSq = phi i64 [ 0, %stride.check ], [ %vec16.sumSq, %vec16.check ], [ %vec4.sumSq, %vec4.check ]\n  %initial.cnt = phi i64 [ 0, %stride.check ], [ %vec16.cnt, %vec16.check ], [ %vec4.cnt, %vec4.check ]\n  %tail = icmp ult i64 %initial.idx, %nPixels\n  br i1 %tail, label %loop.body, label %compute.out",
      s!"loop.body:\n  %idx = phi i64 [ %initial.idx, %scalar.check ], [ %idx_next, %loop.body ]\n  %sum = phi i64 [ %initial.sum, %scalar.check ], [ %sum_next, %loop.body ]\n  %sumSq = phi i64 [ %initial.sumSq, %scalar.check ], [ %sumSq_next, %loop.body ]\n  %cnt = phi i64 [ %initial.cnt, %scalar.check ], [ %cnt_next, %loop.body ]\n  %p = getelementptr {elem}, ptr %src, i64 %idx\n  %b = load {elem}, ptr %p, align 1\n  {loadValue}\n  %v2 = mul nuw i64 %v, %v\n  %sum_next = add i64 %sum, %v\n  %sumSq_next = add i64 %sumSq, %v2\n  %cnt_next = add nuw i64 %cnt, 1\n  %idx_next = add i64 %idx, %step\n  %remaining = sub i64 %nPixels, %idx\n  %more = icmp ult i64 %step, %remaining\n  br i1 %more, label %loop.body, label %compute.out",
      "compute.out:\n  %final.sum = phi i64 [ %initial.sum, %scalar.check ], [ %sum_next, %loop.body ]\n  %final.sumSq = phi i64 [ %initial.sumSq, %scalar.check ], [ %sumSq_next, %loop.body ]\n  %final.cnt = phi i64 [ %initial.cnt, %scalar.check ], [ %cnt_next, %loop.body ]\n  %mean = udiv i64 %final.sum, %final.cnt\n  %meanSq = udiv i64 %final.sumSq, %final.cnt\n  %sq = mul nuw i64 %mean, %mean\n  %gt = icmp ugt i64 %meanSq, %sq\n  %diff = sub i64 %meanSq, %sq\n  %var = select i1 %gt, i64 %diff, i64 0\n  %var_hi = shl i64 %var, 32\n  %mean_lo = and i64 %mean, 4294967295\n  %packed = or i64 %var_hi, %mean_lo\n  ret i64 %packed",
      "exit.zero:\n  ret i64 0\n}"
    ]
  let mkEnsureExclFn (fnName : String) (copyPayload : Bool) (elemShift : Nat := 3) : String :=
    let hdrBytes := sarrayDataByteOffset target
    let copyBytes := if copyPayload then "%total_bytes" else s!"{hdrBytes}"
    let maxWasmElems : UInt64 := (4294967295 - 16) >>> elemShift.toUInt64
    let max64Elems : UInt64 := (((0 : UInt64) - 1) - 24) >>> elemShift.toUInt64
    let bytesLine :=
      if elemShift == 0 then "  %bytes_data = add i64 %sz, 0"
      else s!"  %bytes_data = shl i64 %sz, {elemShift}"
    let loadSzAndStoreCap :=
      if target.isILP32 then
        "  %sz_ptr = getelementptr inbounds i8, ptr %arr, i64 8\n" ++
        "  %sz32 = load i32, ptr %sz_ptr, align 4\n" ++
        "  %sz = zext i32 %sz32 to i64\n" ++
        s!"{bytesLine}\n  %total_bytes = add i64 %bytes_data, {hdrBytes}\n" ++
        s!"  %n_ovf = icmp ugt i64 %sz, {maxWasmElems}\n  %b_ovf = icmp ugt i64 %total_bytes, 4294967295\n  %m_ovf = or i1 %n_ovf, %b_ovf\n  br i1 %m_ovf, label %alloc_trap, label %alloc_ok\n" ++
        "alloc_trap:\n  call void @llvm.trap()\n  unreachable\nalloc_ok:\n" ++
        "  %alloc_sz32 = trunc i64 %total_bytes to i32\n" ++
        s!"  %new_arr = call noalias ptr @malloc(i32 %alloc_sz32)\n  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %new_arr, ptr align 4 %arr, i64 {copyBytes}, i1 false)\n" ++
        "  %cs_ptr = getelementptr inbounds i8, ptr %new_arr, i64 4\n  store i16 0, ptr %cs_ptr, align 2\n" ++
        "  %cap_ptr = getelementptr inbounds i8, ptr %new_arr, i64 12\n  store i32 %sz32, ptr %cap_ptr, align 4\n  store i32 1, ptr %new_arr, align 4"
      else
        "  %sz_ptr = getelementptr inbounds i8, ptr %arr, i64 8\n" ++
        "  %sz = load i64, ptr %sz_ptr, align 8\n" ++
        s!"{bytesLine}\n  %total_bytes = add i64 %bytes_data, {hdrBytes}\n" ++
        s!"  %m_ovf = icmp ugt i64 %sz, {max64Elems}\n  br i1 %m_ovf, label %alloc_trap, label %alloc_ok\n" ++
        "alloc_trap:\n  call void @llvm.trap()\n  unreachable\nalloc_ok:\n" ++
        s!"  %new_arr = call noalias ptr @lean_native_alloc_raw(i64 %total_bytes)\n  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %new_arr, ptr align 8 %arr, i64 {copyBytes}, i1 false)\n" ++
        "  %cs_ptr = getelementptr inbounds i8, ptr %new_arr, i64 4\n  store i16 0, ptr %cs_ptr, align 2\n" ++
        "  %cap_ptr = getelementptr inbounds i8, ptr %new_arr, i64 16\n  store i64 %sz, ptr %cap_ptr, align 8\n  store i32 1, ptr %new_arr, align 4"
    String.intercalate "\n" [
      s!"define weak_odr dso_local ptr @{fnName}(ptr %arr) {attr} \{",
      "entry:\n  %is_null = icmp eq ptr %arr, null\n  br i1 %is_null, label %ret_same, label %chk_rc",
      "chk_rc:\n  %rc = load i32, ptr %arr, align 4\n  %is_excl = icmp eq i32 %rc, 1\n  %exp = call i1 @llvm.expect.i1(i1 %is_excl, i1 true)\n  br i1 %exp, label %ret_same, label %clone",
      "ret_same:\n  ret ptr %arr",
      s!"clone:\n{loadSzAndStoreCap}",
      "  %gt1 = icmp sgt i32 %rc, 1\n  br i1 %gt1, label %dec_old, label %done_clone",
      "dec_old:\n  %rc_prev = atomicrmw sub ptr %arr, i32 1 acq_rel, align 4\n  br label %done_clone\ndone_clone:\n  ret ptr %new_arr\n}"
    ]
  let mkCpuLoopFnWithAttr (fnAttr fnLoopMd sig : String) (bodyLines : List String) : String :=
    String.intercalate "\n" ([
      s!"define weak_odr dso_local void @{sig} {fnAttr} \{",
      "entry:\n  %cmp0 = icmp eq i64 %n, 0\n  br i1 %cmp0, label %exit, label %loop",
      "loop:\n  %i = phi i64 [ 0, %entry ], [ %i_next, %loop ]"
    ] ++ bodyLines ++ [
      s!"  %i_next = add nuw nsw i64 %i, 1\n  %done = icmp eq i64 %i_next, %n\n  br i1 %done, label %exit, label %loop{fnLoopMd}",
      "exit:\n  ret void\n}"
    ])
  let mkCpuLoopFn (sig : String) (bodyLines : List String) : String :=
    mkCpuLoopFnWithAttr attr loopMd sig bodyLines
  let mkU256LimbOpFn (fnName intrOp : String) : String :=
    String.intercalate "\n" [
      s!"define weak_odr dso_local \{ i256, i1 } @{fnName}(i256 %a, i256 %b) {attr} \{",
      "entry:",
      "  %a0 = trunc i256 %a to i64\n  %b0 = trunc i256 %b to i64",
      "  %as1 = lshr i256 %a, 64\n  %a1 = trunc i256 %as1 to i64\n  %bs1 = lshr i256 %b, 64\n  %b1 = trunc i256 %bs1 to i64",
      "  %as2 = lshr i256 %a, 128\n  %a2 = trunc i256 %as2 to i64\n  %bs2 = lshr i256 %b, 128\n  %b2 = trunc i256 %bs2 to i64",
      "  %as3 = lshr i256 %a, 192\n  %a3 = trunc i256 %as3 to i64\n  %bs3 = lshr i256 %b, 192\n  %b3 = trunc i256 %bs3 to i64",
      s!"  %s0 = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %a0, i64 %b0)\n  %r0 = extractvalue \{ i64, i1 } %s0, 0\n  %c0 = extractvalue \{ i64, i1 } %s0, 1",
      s!"  %s1a = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %a1, i64 %b1)\n  %r1a = extractvalue \{ i64, i1 } %s1a, 0\n  %c1a = extractvalue \{ i64, i1 } %s1a, 1\n  %c0z = zext i1 %c0 to i64\n  %s1b = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %r1a, i64 %c0z)\n  %r1 = extractvalue \{ i64, i1 } %s1b, 0\n  %c1b = extractvalue \{ i64, i1 } %s1b, 1\n  %c1 = or i1 %c1a, %c1b",
      s!"  %s2a = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %a2, i64 %b2)\n  %r2a = extractvalue \{ i64, i1 } %s2a, 0\n  %c2a = extractvalue \{ i64, i1 } %s2a, 1\n  %c1z = zext i1 %c1 to i64\n  %s2b = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %r2a, i64 %c1z)\n  %r2 = extractvalue \{ i64, i1 } %s2b, 0\n  %c2b = extractvalue \{ i64, i1 } %s2b, 1\n  %c2 = or i1 %c2a, %c2b",
      s!"  %s3a = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %a3, i64 %b3)\n  %r3a = extractvalue \{ i64, i1 } %s3a, 0\n  %c3a = extractvalue \{ i64, i1 } %s3a, 1\n  %c2z = zext i1 %c2 to i64\n  %s3b = call \{ i64, i1 } @llvm.{intrOp}.with.overflow.i64(i64 %r3a, i64 %c2z)\n  %r3 = extractvalue \{ i64, i1 } %s3b, 0\n  %c3b = extractvalue \{ i64, i1 } %s3b, 1\n  %c3 = or i1 %c3a, %c3b",
      "  %w0 = zext i64 %r0 to i256\n  %w1 = zext i64 %r1 to i256\n  %w1s = shl i256 %w1, 64\n  %w2 = zext i64 %r2 to i256\n  %w2s = shl i256 %w2, 128\n  %w3 = zext i64 %r3 to i256\n  %w3s = shl i256 %w3, 192",
      "  %o01 = or i256 %w0, %w1s\n  %o23 = or i256 %w2s, %w3s\n  %res = or i256 %o01, %o23",
      "  %p0 = insertvalue { i256, i1 } poison, i256 %res, 0\n  %p1 = insertvalue { i256, i1 } %p0, i1 %c3, 1\n  ret { i256, i1 } %p1\n}"
    ]
  let saxpyBody := [
    "  %px = getelementptr inbounds i64, ptr %x, i64 %i\n  %py = getelementptr inbounds i64, ptr %y, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
    "  %vx = load i64, ptr %px, align 8\n  %vy = load i64, ptr %py, align 8\n  %prod = mul i64 %vx, %alpha\n  %res = add i64 %prod, %vy\n  store i64 %res, ptr %po, align 8"
  ]
  let mapScaleAddBody := [
    "  %pi = getelementptr inbounds i64, ptr %in0, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
    "  %vi = load i64, ptr %pi, align 8\n  %prod = mul i64 %vi, %scale\n  %res = add i64 %prod, %bias\n  store i64 %res, ptr %po, align 8"
  ]
  let zipAddBody := [
    "  %p0 = getelementptr inbounds i64, ptr %in0, i64 %i\n  %p1 = getelementptr inbounds i64, ptr %in1, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
    "  %v0 = load i64, ptr %p0, align 8\n  %v1 = load i64, ptr %p1, align 8\n  %res = add i64 %v0, %v1\n  store i64 %res, ptr %po, align 8"
  ]
  let xorAssignBody := [
    "  %pd = getelementptr inbounds i64, ptr %dst, i64 %i\n  %ps = getelementptr inbounds i64, ptr %src, i64 %i",
    "  %vd = load i64, ptr %pd, align 8\n  %vs = load i64, ptr %ps, align 8\n  %vx = xor i64 %vd, %vs\n  store i64 %vx, ptr %pd, align 8"
  ]
  let mkSve2LoopFn (sve2Attr fnLoopMd sig : String) (splatLines vecBodyLines scalarBodyLines : List String) : String :=
    String.intercalate "\n" ([
      s!"define weak_odr dso_local void @{sig} {sve2Attr} \{",
      "entry:\n  %cmp0 = icmp eq i64 %n, 0\n  br i1 %cmp0, label %exit, label %preheader",
      "preheader:\n  %vscale = call i64 @llvm.vscale.i64()\n  %step = shl nuw nsw i64 %vscale, 1\n  %vec_min = icmp uge i64 %n, %step\n  br i1 %vec_min, label %vec.ph, label %scalar.ph",
      "vec.ph:\n  %n_mod = urem i64 %n, %step\n  %n_vec = sub nuw i64 %n, %n_mod"
    ] ++ splatLines ++ [
      "  br label %vec.body",
      "vec.body:\n  %iv = phi i64 [ 0, %vec.ph ], [ %iv_next, %vec.body ]"
    ] ++ vecBodyLines ++ [
      s!"  %iv_next = add nuw i64 %iv, %step\n  %vcond = icmp ult i64 %iv_next, %n_vec\n  br i1 %vcond, label %vec.body, label %vec.exit{fnLoopMd}",
      "vec.exit:\n  %vec_done = icmp eq i64 %n_vec, %n\n  br i1 %vec_done, label %exit, label %scalar.ph",
      "scalar.ph:\n  %s_start = phi i64 [ 0, %preheader ], [ %n_vec, %vec.exit ]\n  br label %loop",
      "loop:\n  %i = phi i64 [ %s_start, %scalar.ph ], [ %i_next, %loop ]"
    ] ++ scalarBodyLines ++ [
      "  %i_next = add nuw nsw i64 %i, 1\n  %done = icmp eq i64 %i_next, %n\n  br i1 %done, label %exit, label %loop, !llvm.loop !3",
      "exit:\n  ret void\n}"
    ])
  let mkDispatchFn (fnName paramSig callArgs : String) : String :=
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @{fnName}_dispatch({paramSig}, i64 %hwcaps) {attr} \{",
      "entry:",
      "  %sel = call i8 @leansys_select_isa(i64 %hwcaps, i64 895, i8 3, i8 3)",
      "  %use_sve2 = icmp eq i8 %sel, 3",
      "  br i1 %use_sve2, label %sve2, label %baseline",
      "sve2:",
      s!"  call void @{fnName}__sve2({callArgs})",
      "  ret void",
      "baseline:",
      s!"  call void @{fnName}__baseline({callArgs})",
      "  ret void",
      "}"
    ]
  let aarch64MultiVariantStr :=
    if target.isAArch64 then
      let sve2Attr := if optimized then "#3" else "#1"
      -- Explicit scalable-vector loops must not request a second vectorization pass.
      let sve2LoopMd := ", !llvm.loop !3"
      [ String.intercalate "\n" [
          s!"define weak_odr dso_local i8 @leansys_select_isa(i64 %detected, i64 %req_mask, i8 %req_var, i8 %max_var) {attr} \{",
          "entry:",
          "  %gt0 = icmp ugt i8 %req_var, 0",
          "  %le_max = icmp ule i8 %req_var, %max_var",
          "  %max_ok = icmp ule i8 %max_var, 4",
          "  %b0 = and i1 %gt0, %le_max",
          "  %b1 = and i1 %b0, %max_ok",
          "  %is1 = icmp eq i8 %req_var, 1",
          "  %is2 = icmp eq i8 %req_var, 2",
          "  %is3 = icmp eq i8 %req_var, 3",
          "  %is4 = icmp eq i8 %req_var, 4",
          "  %m4 = select i1 %is4, i64 927, i64 -1",
          "  %m3 = select i1 %is3, i64 895, i64 %m4",
          "  %m2 = select i1 %is2, i64 799, i64 %m3",
          "  %canon = select i1 %is1, i64 775, i64 %m2",
          "  %mask_eq = icmp eq i64 %req_mask, %canon",
          "  %masked = and i64 %detected, %req_mask",
          "  %caps_ok = icmp eq i64 %masked, %req_mask",
          "  %b2 = and i1 %b1, %mask_eq",
          "  %admit = and i1 %b2, %caps_ok",
          "  %sel = select i1 %admit, i8 %req_var, i8 0",
          "  ret i8 %sel",
          "}"
        ],
        mkCpuLoopFnWithAttr attr loopMd "lean_native_cpu_saxpy_u64__baseline(ptr noalias %out, ptr noalias %x, ptr noalias %y, i64 %alpha, i64 %n)" saxpyBody,
        mkSve2LoopFn sve2Attr sve2LoopMd "lean_native_cpu_saxpy_u64__sve2(ptr noalias %out, ptr noalias %x, ptr noalias %y, i64 %alpha, i64 %n)"
          [ "  %a_ins = insertelement <vscale x 2 x i64> poison, i64 %alpha, i64 0",
            "  %a_splat = shufflevector <vscale x 2 x i64> %a_ins, <vscale x 2 x i64> poison, <vscale x 2 x i32> zeroinitializer" ]
          [ "  %vpx = getelementptr inbounds i64, ptr %x, i64 %iv\n  %vpy = getelementptr inbounds i64, ptr %y, i64 %iv\n  %vpo = getelementptr inbounds i64, ptr %out, i64 %iv",
            "  %svx = load <vscale x 2 x i64>, ptr %vpx, align 8\n  %svy = load <vscale x 2 x i64>, ptr %vpy, align 8",
            "  %svprod = mul <vscale x 2 x i64> %svx, %a_splat\n  %svres = add <vscale x 2 x i64> %svprod, %svy\n  store <vscale x 2 x i64> %svres, ptr %vpo, align 8" ]
          saxpyBody,
        mkDispatchFn "lean_native_cpu_saxpy_u64" "ptr noalias %out, ptr noalias %x, ptr noalias %y, i64 %alpha, i64 %n" "ptr %out, ptr %x, ptr %y, i64 %alpha, i64 %n",
        mkCpuLoopFnWithAttr attr loopMd "lean_native_cpu_map_scale_add_u64__baseline(ptr noalias %out, ptr noalias %in0, i64 %scale, i64 %bias, i64 %n)" mapScaleAddBody,
        mkSve2LoopFn sve2Attr sve2LoopMd "lean_native_cpu_map_scale_add_u64__sve2(ptr noalias %out, ptr noalias %in0, i64 %scale, i64 %bias, i64 %n)"
          [ "  %s_ins = insertelement <vscale x 2 x i64> poison, i64 %scale, i64 0",
            "  %s_splat = shufflevector <vscale x 2 x i64> %s_ins, <vscale x 2 x i64> poison, <vscale x 2 x i32> zeroinitializer",
            "  %b_ins = insertelement <vscale x 2 x i64> poison, i64 %bias, i64 0",
            "  %b_splat = shufflevector <vscale x 2 x i64> %b_ins, <vscale x 2 x i64> poison, <vscale x 2 x i32> zeroinitializer" ]
          [ "  %vpi = getelementptr inbounds i64, ptr %in0, i64 %iv\n  %vpo = getelementptr inbounds i64, ptr %out, i64 %iv",
            "  %svi = load <vscale x 2 x i64>, ptr %vpi, align 8",
            "  %svprod = mul <vscale x 2 x i64> %svi, %s_splat\n  %svres = add <vscale x 2 x i64> %svprod, %b_splat\n  store <vscale x 2 x i64> %svres, ptr %vpo, align 8" ]
          mapScaleAddBody,
        mkDispatchFn "lean_native_cpu_map_scale_add_u64" "ptr noalias %out, ptr noalias %in0, i64 %scale, i64 %bias, i64 %n" "ptr %out, ptr %in0, i64 %scale, i64 %bias, i64 %n",
        mkCpuLoopFnWithAttr attr loopMd "lean_native_cpu_zip_add_u64__baseline(ptr noalias %out, ptr noalias %in0, ptr noalias %in1, i64 %n)" zipAddBody,
        mkSve2LoopFn sve2Attr sve2LoopMd "lean_native_cpu_zip_add_u64__sve2(ptr noalias %out, ptr noalias %in0, ptr noalias %in1, i64 %n)"
          []
          [ "  %vp0 = getelementptr inbounds i64, ptr %in0, i64 %iv\n  %vp1 = getelementptr inbounds i64, ptr %in1, i64 %iv\n  %vpo = getelementptr inbounds i64, ptr %out, i64 %iv",
            "  %sv0 = load <vscale x 2 x i64>, ptr %vp0, align 8\n  %sv1 = load <vscale x 2 x i64>, ptr %vp1, align 8",
            "  %svres = add <vscale x 2 x i64> %sv0, %sv1\n  store <vscale x 2 x i64> %svres, ptr %vpo, align 8" ]
          zipAddBody,
        mkDispatchFn "lean_native_cpu_zip_add_u64" "ptr noalias %out, ptr noalias %in0, ptr noalias %in1, i64 %n" "ptr %out, ptr %in0, ptr %in1, i64 %n",
        mkCpuLoopFnWithAttr attr loopMd "lean_native_cpu_xor_assign_u64__baseline(ptr noalias %dst, ptr noalias %src, i64 %n)" xorAssignBody,
        mkSve2LoopFn sve2Attr sve2LoopMd "lean_native_cpu_xor_assign_u64__sve2(ptr noalias %dst, ptr noalias %src, i64 %n)"
          []
          [ "  %vpd = getelementptr inbounds i64, ptr %dst, i64 %iv\n  %vps = getelementptr inbounds i64, ptr %src, i64 %iv",
            "  %svd = load <vscale x 2 x i64>, ptr %vpd, align 8\n  %svs = load <vscale x 2 x i64>, ptr %vps, align 8",
            "  %svx = xor <vscale x 2 x i64> %svd, %svs\n  store <vscale x 2 x i64> %svx, ptr %vpd, align 8" ]
          xorAssignBody,
        mkDispatchFn "lean_native_cpu_xor_assign_u64" "ptr noalias %dst, ptr noalias %src, i64 %n" "ptr %dst, ptr %src, i64 %n"
      ]
    else []
  String.intercalate "\n\n" ([
    String.intercalate "\n" [
      "; --- LeanNative Runtime Intrinsics & C ABI Entrypoints ---",
      "declare i1 @llvm.expect.i1(i1, i1) #2\n" ++ clmulDecl,
      "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64) #2\ndeclare { i64, i1 } @llvm.usub.with.overflow.i64(i64, i64) #2",
      "declare { i256, i1 } @llvm.uadd.with.overflow.i256(i256, i256) #2\ndeclare { i256, i1 } @llvm.usub.with.overflow.i256(i256, i256) #2\ndeclare { i256, i1 } @llvm.umul.with.overflow.i256(i256, i256) #2",
      "declare i256 @llvm.ctlz.i256(i256, i1 immarg) #2\ndeclare void @llvm.trap()",
      "declare void @lean_native_evm_sload(ptr, ptr, ptr)\ndeclare void @lean_native_evm_sstore(ptr, ptr, ptr)\ndeclare i64 @lean_native_trm_matryoshka_parity_u64(i64)",
      (if target.isILP32 then "declare noalias ptr @malloc(i32 noundef)" else "declare noalias ptr @malloc(i64 noundef)") ++
        "\ndeclare void @free(ptr noundef)\ndeclare void @abort() noreturn nounwind\n" ++ decRefColdDecl ++
        (if target.isILP32 then "" else "\n" ++ incRefHugeNDecl ++ "\n" ++
          String.intercalate "\n" hostedAllocExternDecls ++ "\n" ++
          String.intercalate "\n" hostedLiteralExternDecls) ++
        "\ndeclare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg)"
    ],
    mkU256LimbOpFn "lean_native_u256_uadd_limbs" "uadd",
    mkU256LimbOpFn "lean_native_u256_usub_limbs" "usub",
    String.intercalate "\n" (incFnLines attr target.isILP32),
    String.intercalate "\n" (decFnLines attr target.isILP32)] ++
    (if target.isILP32 then [] else [String.intercalate "\n" (allocRawFnLines attr)]) ++ [
    -- H3.2 Batch 2A (Slice 36): unified 3-priority `lean_alloc_ctor` & symmetric `lean_native_free_obj`.
    String.intercalate "\n" (allocCtorFnLines attr target.isILP32),
    String.intercalate "\n" (freeObjFnLines attr target.isILP32),
    String.intercalate "\n" (decObjFnLines attr target.isILP32),
    s!"define weak_odr dso_local void @lean_native_ctor_set(ptr %o, i64 %i, ptr %v) {attr} \{\nentry:\n" ++
      "  %w = shl i64 %i, 3\n  %off = add i64 %w, 8\n  %a = getelementptr inbounds i8, ptr %o, i64 %off\n  store ptr %v, ptr %a, align 8\n  ret void\n}",
    s!"define weak_odr dso_local void @lean_native_ctor_set_scalar(ptr %o, i64 %i, i64 %v) {attr} \{\nentry:\n" ++
      "  %ota = getelementptr inbounds i8, ptr %o, i64 6\n  %n8 = load i8, ptr %ota, align 1\n  %n = zext i8 %n8 to i64\n" ++
      "  %s = add i64 %n, %i\n  %w = shl i64 %s, 3\n  %off = add i64 %w, 8\n  %a = getelementptr inbounds i8, ptr %o, i64 %off\n" ++
      "  store i64 %v, ptr %a, align 8\n  ret void\n}",
    s!"define weak_odr dso_local void @lean_native_ctor_set_tag(ptr %o, i64 %t) {attr} \{\nentry:\n" ++
      "  %a = getelementptr inbounds i8, ptr %o, i64 7\n  %t8 = trunc i64 %t to i8\n  store i8 %t8, ptr %a, align 1\n  ret void\n}",
    s!"define weak_odr dso_local void @lean_native_del_obj(ptr %o) {attr} \{\nentry:\n  call void @lean_native_free_obj(ptr %o)\n  ret void\n}",
    String.intercalate "\n" (ctorTagFnLines attr),
    s!"define weak_odr dso_local ptr @lean_native_box_u64(i64 %val) {attr} \{\nentry:\n  %sh = shl i64 %val, 1\n  %tagged = or i64 %sh, 1\n  %p = inttoptr i64 %tagged to ptr\n  ret ptr %p\n}",
    s!"define weak_odr dso_local i64 @lean_native_unbox_u64(ptr %boxed) {attr} \{\nentry:\n  %i = ptrtoint ptr %boxed to i64\n  %v = lshr i64 %i, 1\n  ret i64 %v\n}",
    mkEnsureExclFn "lean_native_ensure_exclusive" true 3,
    mkEnsureExclFn "lean_native_ensure_exclusive_uninit" false 3,
    mkEnsureExclFn "lean_native_ensure_exclusive_e1" true 0,
    mkEnsureExclFn "lean_native_ensure_exclusive_uninit_e1" false 0,
    mkEnsureExclFn "lean_native_ensure_exclusive_e2" true 1,
    mkEnsureExclFn "lean_native_ensure_exclusive_uninit_e2" false 1,
    mkEnsureExclFn "lean_native_ensure_exclusive_e4" true 2,
    mkEnsureExclFn "lean_native_ensure_exclusive_uninit_e4" false 2,
    mkCpuLoopFn "lean_native_cpu_saxpy_u64(ptr noalias %out, ptr noalias %x, ptr noalias %y, i64 %alpha, i64 %n)" saxpyBody,
    mkCpuLoopFn "lean_native_cpu_map_scale_add_u64(ptr noalias %out, ptr noalias %in0, i64 %scale, i64 %bias, i64 %n)" [
      "  %pi = getelementptr inbounds i64, ptr %in0, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
      "  %vi = load i64, ptr %pi, align 8\n  %prod = mul i64 %vi, %scale\n  %res = add i64 %prod, %bias\n  store i64 %res, ptr %po, align 8"
    ],
    mkCpuLoopFn "lean_native_cpu_zip_add_u64(ptr noalias %out, ptr noalias %in0, ptr noalias %in1, i64 %n)" [
      "  %p0 = getelementptr inbounds i64, ptr %in0, i64 %i\n  %p1 = getelementptr inbounds i64, ptr %in1, i64 %i\n  %po = getelementptr inbounds i64, ptr %out, i64 %i",
      "  %v0 = load i64, ptr %p0, align 8\n  %v1 = load i64, ptr %p1, align 8\n  %res = add i64 %v0, %v1\n  store i64 %res, ptr %po, align 8"
    ],
    mkCpuLoopFn "lean_native_cpu_xor_assign_u64(ptr noalias %dst, ptr noalias %src, i64 %n)" [
      "  %pd = getelementptr inbounds i64, ptr %dst, i64 %i\n  %ps = getelementptr inbounds i64, ptr %src, i64 %i",
      "  %vd = load i64, ptr %pd, align 8\n  %vs = load i64, ptr %ps, align 8\n  %vx = xor i64 %vd, %vs\n  store i64 %vx, ptr %pd, align 8"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_down2x2_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcStride, i64 noundef %dstW, i64 noundef %dstH) {attr} \{",
      "entry:\n  %cmp_h = icmp eq i64 %dstH, 0\n  %cmp_w = icmp eq i64 %dstW, 0\n  %empty = or i1 %cmp_h, %cmp_w\n  br i1 %empty, label %exit, label %outer.ph",
      "outer.ph:\n  %vec_end = and i64 %dstW, -16\n  %has_vec = icmp uge i64 %dstW, 16\n  br label %outer.body",
      "outer.body:\n  %dy = phi i64 [ 0, %outer.ph ], [ %dy_next, %outer.latch ]\n  %sy0 = shl nuw i64 %dy, 1\n  %sy1 = or i64 %sy0, 1\n  %r0_off = mul nuw i64 %sy0, %srcStride\n  %r1_off = mul nuw i64 %sy1, %srcStride\n  %dst_off = mul nuw i64 %dy, %dstW\n  %r0_ptr = getelementptr inbounds i8, ptr %src, i64 %r0_off\n  %r1_ptr = getelementptr inbounds i8, ptr %src, i64 %r1_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %dst_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %vdx = phi i64 [ 0, %outer.body ], [ %vdx_next, %vec.body ]\n  %vsx0 = shl nuw i64 %vdx, 1\n  %vsx1 = add nuw i64 %vsx0, 16\n  %vp00 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx0\n  %vp01 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx1\n  %vp10 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx0\n  %vp11 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx1\n  %vr0_lo = load <16 x i8>, ptr %vp00, align 1\n  %vr0_hi = load <16 x i8>, ptr %vp01, align 1\n  %vr1_lo = load <16 x i8>, ptr %vp10, align 1\n  %vr1_hi = load <16 x i8>, ptr %vp11, align 1",
      "  %r0_even = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>",
      "  %r0_odd  = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>",
      "  %r1_even = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>",
      "  %r1_odd  = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>",
      "  %z00 = zext <16 x i8> %r0_even to <16 x i16>\n  %z01 = zext <16 x i8> %r0_odd to <16 x i16>\n  %z10 = zext <16 x i8> %r1_even to <16 x i16>\n  %z11 = zext <16 x i8> %r1_odd to <16 x i16>",
      "  %vs0 = add nuw nsw <16 x i16> %z00, %z01\n  %vs1 = add nuw nsw <16 x i16> %z10, %z11\n  %vsum = add nuw nsw <16 x i16> %vs0, %vs1",
      "  %vrnd = add nuw nsw <16 x i16> %vsum, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>",
      "  %vavg = lshr <16 x i16> %vrnd, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>",
      "  %vout = trunc <16 x i16> %vavg to <16 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %vdx\n  store <16 x i8> %vout, ptr %vdst_p, align 1",
      "  %vdx_next = add nuw i64 %vdx, 16\n  %vdone = icmp eq i64 %vdx_next, %vec_end\n  br i1 %vdone, label %scalar.check, label %vec.body, !llvm.loop !6",
      "scalar.check:\n  %dx_start = phi i64 [ 0, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %dstW\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %dx = phi i64 [ %dx_start, %scalar.check ], [ %dx_next, %inner.body ]\n  %sx0 = shl nuw i64 %dx, 1\n  %sx1 = or i64 %sx0, 1\n  %p00_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx0\n  %p01_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx1\n  %p10_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx0\n  %p11_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx1\n  %b00 = load i8, ptr %p00_ptr, align 1\n  %b01 = load i8, ptr %p01_ptr, align 1\n  %b10 = load i8, ptr %p10_ptr, align 1\n  %b11 = load i8, ptr %p11_ptr, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %s0 = add nuw nsw i32 %u00, %u01\n  %s1 = add nuw nsw i32 %u10, %u11\n  %sum = add nuw nsw i32 %s0, %s1\n  %rnd = add nuw nsw i32 %sum, 2\n  %avg = lshr i32 %rnd, 2\n  %out_b = trunc i32 %avg to i8\n  %dst_ptr = getelementptr inbounds i8, ptr %dst_row, i64 %dx\n  store i8 %out_b, ptr %dst_ptr, align 1\n  %dx_next = add nuw i64 %dx, 1\n  %done_x = icmp eq i64 %dx_next, %dstW\n  br i1 %done_x, label %outer.latch, label %inner.body",
      "outer.latch:\n  %dy_next = add nuw i64 %dy, 1\n  %done_y = icmp eq i64 %dy_next, %dstH\n  br i1 %done_y, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_down2x2_fused_eq_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcStride, i64 noundef %dstW, i64 noundef %dstH, i64 noundef %contrastQ8_64, i64 noundef %brightness64) {attr} \{",
      "entry:\n  %is_id_c = icmp eq i64 %contrastQ8_64, 256\n  %is_id_b = icmp eq i64 %brightness64, 0\n  %is_id = and i1 %is_id_c, %is_id_b\n  br i1 %is_id, label %fast_id, label %chk_empty",
      "fast_id:\n  call void @lean_native_swscale_down2x2_u8(ptr %dst, ptr %src, i64 %srcStride, i64 %dstW, i64 %dstH)\n  ret void",
      "chk_empty:\n  %cmp_h = icmp eq i64 %dstH, 0\n  %cmp_w = icmp eq i64 %dstW, 0\n  %empty = or i1 %cmp_h, %cmp_w\n  br i1 %empty, label %exit, label %outer.ph",
      "outer.ph:\n  %cQ8 = trunc i64 %contrastQ8_64 to i32\n  %brt = trunc i64 %brightness64 to i32\n  %vec_end = and i64 %dstW, -16\n  %has_vec = icmp uge i64 %dstW, 16\n  %vcQ8_seed = insertelement <16 x i32> poison, i32 %cQ8, i64 0\n  %vcQ8 = shufflevector <16 x i32> %vcQ8_seed, <16 x i32> poison, <16 x i32> zeroinitializer\n  %vbrt_seed = insertelement <16 x i32> poison, i32 %brt, i64 0\n  %vbrt = shufflevector <16 x i32> %vbrt_seed, <16 x i32> poison, <16 x i32> zeroinitializer\n  br label %outer.body",
      "outer.body:\n  %dy = phi i64 [ 0, %outer.ph ], [ %dy_next, %outer.latch ]\n  %sy0 = shl nuw i64 %dy, 1\n  %sy1 = or i64 %sy0, 1\n  %r0_off = mul nuw i64 %sy0, %srcStride\n  %r1_off = mul nuw i64 %sy1, %srcStride\n  %dst_off = mul nuw i64 %dy, %dstW\n  %r0_ptr = getelementptr inbounds i8, ptr %src, i64 %r0_off\n  %r1_ptr = getelementptr inbounds i8, ptr %src, i64 %r1_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %dst_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %vdx = phi i64 [ 0, %outer.body ], [ %vdx_next, %vec.body ]\n  %vsx0 = shl nuw i64 %vdx, 1\n  %vsx1 = add nuw i64 %vsx0, 16\n  %vp00 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx0\n  %vp01 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx1\n  %vp10 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx0\n  %vp11 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx1\n  %vr0_lo = load <16 x i8>, ptr %vp00, align 1\n  %vr0_hi = load <16 x i8>, ptr %vp01, align 1\n  %vr1_lo = load <16 x i8>, ptr %vp10, align 1\n  %vr1_hi = load <16 x i8>, ptr %vp11, align 1\n  %r0_even = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>\n  %r0_odd  = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>\n  %r1_even = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <16 x i32> <i32 0, i32 2, i32 4, i32 6, i32 8, i32 10, i32 12, i32 14, i32 16, i32 18, i32 20, i32 22, i32 24, i32 26, i32 28, i32 30>\n  %r1_odd  = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <16 x i32> <i32 1, i32 3, i32 5, i32 7, i32 9, i32 11, i32 13, i32 15, i32 17, i32 19, i32 21, i32 23, i32 25, i32 27, i32 29, i32 31>\n  %z00 = zext <16 x i8> %r0_even to <16 x i16>\n  %z01 = zext <16 x i8> %r0_odd to <16 x i16>\n  %z10 = zext <16 x i8> %r1_even to <16 x i16>\n  %z11 = zext <16 x i8> %r1_odd to <16 x i16>\n  %vs0 = add nuw nsw <16 x i16> %z00, %z01\n  %vs1 = add nuw nsw <16 x i16> %z10, %z11\n  %vsum = add nuw nsw <16 x i16> %vs0, %vs1\n  %vrnd = add nuw nsw <16 x i16> %vsum, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>\n  %vavg16 = lshr <16 x i16> %vrnd, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>\n  %vavg32 = zext <16 x i16> %vavg16 to <16 x i32>\n  %vcnt = sub <16 x i32> %vavg32, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>\n  %vmulc = mul <16 x i32> %vcnt, %vcQ8\n  %vrndc = add <16 x i32> %vmulc, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>\n  %vshrc = ashr <16 x i32> %vrndc, <i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8, i32 8>\n  %vadd128 = add <16 x i32> %vshrc, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>\n  %vscaled = add <16 x i32> %vadd128, %vbrt\n  %vlt0 = icmp slt <16 x i32> %vscaled, zeroinitializer\n  %vgt255 = icmp sgt <16 x i32> %vscaled, <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>\n  %vcl0 = select <16 x i1> %vlt0, <16 x i32> zeroinitializer, <16 x i32> %vscaled\n  %vcl = select <16 x i1> %vgt255, <16 x i32> <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>, <16 x i32> %vcl0\n  %vout = trunc <16 x i32> %vcl to <16 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %vdx\n  store <16 x i8> %vout, ptr %vdst_p, align 1\n  %vdx_next = add nuw i64 %vdx, 16\n  %vdone = icmp eq i64 %vdx_next, %vec_end\n  br i1 %vdone, label %scalar.check, label %vec.body, !llvm.loop !6\nscalar.check:\n  %dx_start = phi i64 [ 0, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %dstW\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %dx = phi i64 [ %dx_start, %scalar.check ], [ %dx_next, %inner.body ]\n  %sx0 = shl nuw i64 %dx, 1\n  %sx1 = or i64 %sx0, 1\n  %p00_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx0\n  %p01_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx1\n  %p10_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx0\n  %p11_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx1\n  %b00 = load i8, ptr %p00_ptr, align 1\n  %b01 = load i8, ptr %p01_ptr, align 1\n  %b10 = load i8, ptr %p10_ptr, align 1\n  %b11 = load i8, ptr %p11_ptr, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %s0 = add nuw nsw i32 %u00, %u01\n  %s1 = add nuw nsw i32 %u10, %u11\n  %sum = add nuw nsw i32 %s0, %s1\n  %rnd = add nuw nsw i32 %sum, 2\n  %avg = lshr i32 %rnd, 2\n  %cnt = sub nsw i32 %avg, 128\n  %mulc = mul i32 %cnt, %cQ8\n  %rndc = add i32 %mulc, 128\n  %shrc = ashr i32 %rndc, 8\n  %add128 = add i32 %shrc, 128\n  %scaled = add i32 %add128, %brt\n  %lt0 = icmp slt i32 %scaled, 0\n  %gt255 = icmp sgt i32 %scaled, 255\n  %cl0 = select i1 %lt0, i32 0, i32 %scaled\n  %cl = select i1 %gt255, i32 255, i32 %cl0\n  %out_b = trunc i32 %cl to i8\n  %dst_ptr = getelementptr inbounds i8, ptr %dst_row, i64 %dx\n  store i8 %out_b, ptr %dst_ptr, align 1\n  %dx_next = add nuw i64 %dx, 1\n  %done_x = icmp eq i64 %dx_next, %dstW\n  br i1 %done_x, label %outer.latch, label %inner.body",
      "outer.latch:\n  %dy_next = add nuw i64 %dy, 1\n  %done_y = icmp eq i64 %dy_next, %dstH\n  br i1 %done_y, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_down3x3_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcW, i64 noundef %dstW, i64 noundef %dstH) {attr} \{",
      "entry:\n  %cmp_h = icmp eq i64 %dstH, 0\n  %cmp_w = icmp eq i64 %dstW, 0\n  %empty = or i1 %cmp_h, %cmp_w\n  br i1 %empty, label %exit, label %outer.ph",
      "outer.ph:\n  %vec_end = and i64 %dstW, -8\n  %has_vec = icmp uge i64 %dstW, 8\n  br label %outer.body",
      "outer.body:\n  %dy = phi i64 [ 0, %outer.ph ], [ %dy_next, %outer.latch ]\n  %sy0 = mul nuw i64 %dy, 3\n  %sy1 = add nuw i64 %sy0, 1\n  %sy2 = add nuw i64 %sy0, 2\n  %r0_off = mul nuw i64 %sy0, %srcW\n  %r1_off = mul nuw i64 %sy1, %srcW\n  %r2_off = mul nuw i64 %sy2, %srcW\n  %dst_off = mul nuw i64 %dy, %dstW\n  %r0_ptr = getelementptr inbounds i8, ptr %src, i64 %r0_off\n  %r1_ptr = getelementptr inbounds i8, ptr %src, i64 %r1_off\n  %r2_ptr = getelementptr inbounds i8, ptr %src, i64 %r2_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %dst_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %vdx = phi i64 [ 0, %outer.body ], [ %vdx_next, %vec.body ]\n  %vsx0 = mul nuw i64 %vdx, 3\n  %vsx1 = add nuw i64 %vsx0, 16\n  %vp00 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx0\n  %vp01 = getelementptr inbounds i8, ptr %r0_ptr, i64 %vsx1\n  %vp10 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx0\n  %vp11 = getelementptr inbounds i8, ptr %r1_ptr, i64 %vsx1\n  %vp20 = getelementptr inbounds i8, ptr %r2_ptr, i64 %vsx0\n  %vp21 = getelementptr inbounds i8, ptr %r2_ptr, i64 %vsx1",
      "  %vr0_lo = load <16 x i8>, ptr %vp00, align 1\n  %vr0_hi8 = load <8 x i8>, ptr %vp01, align 1\n  %vr0_hi = shufflevector <8 x i8> %vr0_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %vr1_lo = load <16 x i8>, ptr %vp10, align 1\n  %vr1_hi8 = load <8 x i8>, ptr %vp11, align 1\n  %vr1_hi = shufflevector <8 x i8> %vr1_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %vr2_lo = load <16 x i8>, ptr %vp20, align 1\n  %vr2_hi8 = load <8 x i8>, ptr %vp21, align 1\n  %vr2_hi = shufflevector <8 x i8> %vr2_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %r0_c0 = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <8 x i32> <i32 0, i32 3, i32 6, i32 9, i32 12, i32 15, i32 18, i32 21>\n  %r0_c1 = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <8 x i32> <i32 1, i32 4, i32 7, i32 10, i32 13, i32 16, i32 19, i32 22>\n  %r0_c2 = shufflevector <16 x i8> %vr0_lo, <16 x i8> %vr0_hi, <8 x i32> <i32 2, i32 5, i32 8, i32 11, i32 14, i32 17, i32 20, i32 23>",
      "  %r1_c0 = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <8 x i32> <i32 0, i32 3, i32 6, i32 9, i32 12, i32 15, i32 18, i32 21>\n  %r1_c1 = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <8 x i32> <i32 1, i32 4, i32 7, i32 10, i32 13, i32 16, i32 19, i32 22>\n  %r1_c2 = shufflevector <16 x i8> %vr1_lo, <16 x i8> %vr1_hi, <8 x i32> <i32 2, i32 5, i32 8, i32 11, i32 14, i32 17, i32 20, i32 23>",
      "  %r2_c0 = shufflevector <16 x i8> %vr2_lo, <16 x i8> %vr2_hi, <8 x i32> <i32 0, i32 3, i32 6, i32 9, i32 12, i32 15, i32 18, i32 21>\n  %r2_c1 = shufflevector <16 x i8> %vr2_lo, <16 x i8> %vr2_hi, <8 x i32> <i32 1, i32 4, i32 7, i32 10, i32 13, i32 16, i32 19, i32 22>\n  %r2_c2 = shufflevector <16 x i8> %vr2_lo, <16 x i8> %vr2_hi, <8 x i32> <i32 2, i32 5, i32 8, i32 11, i32 14, i32 17, i32 20, i32 23>",
      "  %z00 = zext <8 x i8> %r0_c0 to <8 x i16>\n  %z01 = zext <8 x i8> %r0_c1 to <8 x i16>\n  %z02 = zext <8 x i8> %r0_c2 to <8 x i16>\n  %z10 = zext <8 x i8> %r1_c0 to <8 x i16>\n  %z11 = zext <8 x i8> %r1_c1 to <8 x i16>\n  %z12 = zext <8 x i8> %r1_c2 to <8 x i16>\n  %z20 = zext <8 x i8> %r2_c0 to <8 x i16>\n  %z21 = zext <8 x i8> %r2_c1 to <8 x i16>\n  %z22 = zext <8 x i8> %r2_c2 to <8 x i16>",
      "  %s0a = add nuw nsw <8 x i16> %z00, %z01\n  %s0 = add nuw nsw <8 x i16> %s0a, %z02\n  %s1a = add nuw nsw <8 x i16> %z10, %z11\n  %s1 = add nuw nsw <8 x i16> %s1a, %z12\n  %s2a = add nuw nsw <8 x i16> %z20, %z21\n  %s2 = add nuw nsw <8 x i16> %s2a, %z22\n  %s01 = add nuw nsw <8 x i16> %s0, %s1\n  %sum9 = add nuw nsw <8 x i16> %s01, %s2\n  %sum32 = zext <8 x i16> %sum9 to <8 x i32>",
      "  %rnd = add nuw nsw <8 x i32> %sum32, <i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4>\n  %prod = mul nuw nsw <8 x i32> %rnd, <i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282>\n  %avg = lshr <8 x i32> %prod, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>",
      "  %vout = trunc <8 x i32> %avg to <8 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %vdx\n  store <8 x i8> %vout, ptr %vdst_p, align 1\n  %vdx_next = add nuw i64 %vdx, 8\n  %vdone = icmp eq i64 %vdx_next, %vec_end\n  br i1 %vdone, label %scalar.check, label %vec.body, !llvm.loop !6",
      "scalar.check:\n  %dx_start = phi i64 [ 0, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %dstW\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %dx = phi i64 [ %dx_start, %scalar.check ], [ %dx_next, %inner.body ]\n  %sx0 = mul nuw i64 %dx, 3\n  %sx1 = add nuw i64 %sx0, 1\n  %sx2 = add nuw i64 %sx0, 2\n  %p00_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx0\n  %p01_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx1\n  %p02_ptr = getelementptr inbounds i8, ptr %r0_ptr, i64 %sx2\n  %p10_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx0\n  %p11_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx1\n  %p12_ptr = getelementptr inbounds i8, ptr %r1_ptr, i64 %sx2\n  %p20_ptr = getelementptr inbounds i8, ptr %r2_ptr, i64 %sx0\n  %p21_ptr = getelementptr inbounds i8, ptr %r2_ptr, i64 %sx1\n  %p22_ptr = getelementptr inbounds i8, ptr %r2_ptr, i64 %sx2\n  %b00 = load i8, ptr %p00_ptr, align 1\n  %b01 = load i8, ptr %p01_ptr, align 1\n  %b02 = load i8, ptr %p02_ptr, align 1\n  %b10 = load i8, ptr %p10_ptr, align 1\n  %b11 = load i8, ptr %p11_ptr, align 1\n  %b12 = load i8, ptr %p12_ptr, align 1\n  %b20 = load i8, ptr %p20_ptr, align 1\n  %b21 = load i8, ptr %p21_ptr, align 1\n  %b22 = load i8, ptr %p22_ptr, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u02 = zext i8 %b02 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %u12 = zext i8 %b12 to i32\n  %u20 = zext i8 %b20 to i32\n  %u21 = zext i8 %b21 to i32\n  %u22 = zext i8 %b22 to i32\n  %sr0a = add nuw nsw i32 %u00, %u01\n  %sr0 = add nuw nsw i32 %sr0a, %u02\n  %sr1a = add nuw nsw i32 %u10, %u11\n  %sr1 = add nuw nsw i32 %sr1a, %u12\n  %sr2a = add nuw nsw i32 %u20, %u21\n  %sr2 = add nuw nsw i32 %sr2a, %u22\n  %sr01 = add nuw nsw i32 %sr0, %sr1\n  %ssum9 = add nuw nsw i32 %sr01, %sr2\n  %srnd = add nuw nsw i32 %ssum9, 4\n  %sprod = mul nuw nsw i32 %srnd, 7282\n  %savg = lshr i32 %sprod, 16\n  %out_b = trunc i32 %savg to i8\n  %dst_ptr = getelementptr inbounds i8, ptr %dst_row, i64 %dx\n  store i8 %out_b, ptr %dst_ptr, align 1\n  %dx_next = add nuw i64 %dx, 1\n  %done_x = icmp eq i64 %dx_next, %dstW\n  br i1 %done_x, label %outer.latch, label %inner.body",
      "outer.latch:\n  %dy_next = add nuw i64 %dy, 1\n  %done_y = icmp eq i64 %dy_next, %dstH\n  br i1 %done_y, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_down3to2_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcW, i64 noundef %dstW, i64 noundef %dstH) {attr} \{",
      "entry:\n  %cmp_h = icmp eq i64 %dstH, 0\n  %cmp_w = icmp eq i64 %dstW, 0\n  %empty = or i1 %cmp_h, %cmp_w\n  br i1 %empty, label %exit, label %outer.ph",
      "outer.ph:\n  %vec_end = and i64 %dstW, -16\n  %has_vec = icmp uge i64 %dstW, 16\n  br label %outer.body",
      "outer.body:\n  %dy = phi i64 [ 0, %outer.ph ], [ %dy_next, %outer.latch ]\n  %dy_half = lshr i64 %dy, 1\n  %sy_base = mul nuw i64 %dy_half, 3\n  %dy_odd = and i64 %dy, 1\n  %is_odd_y = icmp ne i64 %dy_odd, 0\n  %syA = add nuw i64 %sy_base, %dy_odd\n  %syB = add nuw i64 %syA, 1\n  %rA_off = mul nuw i64 %syA, %srcW\n  %rB_off = mul nuw i64 %syB, %srcW\n  %dst_off = mul nuw i64 %dy, %dstW\n  %rA_ptr = getelementptr inbounds i8, ptr %src, i64 %rA_off\n  %rB_ptr = getelementptr inbounds i8, ptr %src, i64 %rB_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %dst_off\n  %vwA = select i1 %is_odd_y, <16 x i16> <i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1>, <16 x i16> <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>\n  %vwB = select i1 %is_odd_y, <16 x i16> <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>, <16 x i16> <i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1, i16 1>\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %vdx = phi i64 [ 0, %outer.body ], [ %vdx_next, %vec.body ]\n  %vdx_half = lshr i64 %vdx, 1\n  %vsx0 = mul nuw i64 %vdx_half, 3\n  %vsx1 = add nuw i64 %vsx0, 16\n  %vpA0 = getelementptr inbounds i8, ptr %rA_ptr, i64 %vsx0\n  %vpA1 = getelementptr inbounds i8, ptr %rA_ptr, i64 %vsx1\n  %vpB0 = getelementptr inbounds i8, ptr %rB_ptr, i64 %vsx0\n  %vpB1 = getelementptr inbounds i8, ptr %rB_ptr, i64 %vsx1",
      "  %vrA_lo = load <16 x i8>, ptr %vpA0, align 1\n  %vrA_hi8 = load <8 x i8>, ptr %vpA1, align 1\n  %vrA_hi = shufflevector <8 x i8> %vrA_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %vrB_lo = load <16 x i8>, ptr %vpB0, align 1\n  %vrB_hi8 = load <8 x i8>, ptr %vpB1, align 1\n  %vrB_hi = shufflevector <8 x i8> %vrB_hi8, <8 x i8> poison, <16 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef, i32 undef>",
      "  %rA_c0 = shufflevector <16 x i8> %vrA_lo, <16 x i8> %vrA_hi, <16 x i32> <i32 0, i32 1, i32 3, i32 4, i32 6, i32 7, i32 9, i32 10, i32 12, i32 13, i32 15, i32 16, i32 18, i32 19, i32 21, i32 22>\n  %rA_c1 = shufflevector <16 x i8> %vrA_lo, <16 x i8> %vrA_hi, <16 x i32> <i32 1, i32 2, i32 4, i32 5, i32 7, i32 8, i32 10, i32 11, i32 13, i32 14, i32 16, i32 17, i32 19, i32 20, i32 22, i32 23>",
      "  %rB_c0 = shufflevector <16 x i8> %vrB_lo, <16 x i8> %vrB_hi, <16 x i32> <i32 0, i32 1, i32 3, i32 4, i32 6, i32 7, i32 9, i32 10, i32 12, i32 13, i32 15, i32 16, i32 18, i32 19, i32 21, i32 22>\n  %rB_c1 = shufflevector <16 x i8> %vrB_lo, <16 x i8> %vrB_hi, <16 x i32> <i32 1, i32 2, i32 4, i32 5, i32 7, i32 8, i32 10, i32 11, i32 13, i32 14, i32 16, i32 17, i32 19, i32 20, i32 22, i32 23>",
      "  %zA0 = zext <16 x i8> %rA_c0 to <16 x i16>\n  %zA1 = zext <16 x i8> %rA_c1 to <16 x i16>\n  %zB0 = zext <16 x i8> %rB_c0 to <16 x i16>\n  %zB1 = zext <16 x i8> %rB_c1 to <16 x i16>",
      "  %mA0 = mul nuw nsw <16 x i16> %zA0, <i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1>\n  %mA1 = mul nuw nsw <16 x i16> %zA1, <i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2>\n  %rowA_h = add nuw nsw <16 x i16> %mA0, %mA1",
      "  %mB0 = mul nuw nsw <16 x i16> %zB0, <i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1>\n  %mB1 = mul nuw nsw <16 x i16> %zB1, <i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2, i16 1, i16 2>\n  %rowB_h = add nuw nsw <16 x i16> %mB0, %mB1",
      "  %wrowA = mul nuw nsw <16 x i16> %rowA_h, %vwA\n  %wrowB = mul nuw nsw <16 x i16> %rowB_h, %vwB\n  %sum9 = add nuw nsw <16 x i16> %wrowA, %wrowB\n  %sum32 = zext <16 x i16> %sum9 to <16 x i32>",
      "  %rnd = add nuw nsw <16 x i32> %sum32, <i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4>\n  %prod = mul nuw nsw <16 x i32> %rnd, <i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282>\n  %avg = lshr <16 x i32> %prod, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>",
      "  %vout = trunc <16 x i32> %avg to <16 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %vdx\n  store <16 x i8> %vout, ptr %vdst_p, align 1\n  %vdx_next = add nuw i64 %vdx, 16\n  %vdone = icmp eq i64 %vdx_next, %vec_end\n  br i1 %vdone, label %scalar.check, label %vec.body, !llvm.loop !6",
      "scalar.check:\n  %dx_start = phi i64 [ 0, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %dstW\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %dx = phi i64 [ %dx_start, %scalar.check ], [ %dx_next, %inner.body ]\n  %dx_half = lshr i64 %dx, 1\n  %sx_base = mul nuw i64 %dx_half, 3\n  %dx_odd = and i64 %dx, 1\n  %is_odd_x = icmp ne i64 %dx_odd, 0\n  %sxA = add nuw i64 %sx_base, %dx_odd\n  %sxB = add nuw i64 %sxA, 1\n  %p00_ptr = getelementptr inbounds i8, ptr %rA_ptr, i64 %sxA\n  %p01_ptr = getelementptr inbounds i8, ptr %rA_ptr, i64 %sxB\n  %p10_ptr = getelementptr inbounds i8, ptr %rB_ptr, i64 %sxA\n  %p11_ptr = getelementptr inbounds i8, ptr %rB_ptr, i64 %sxB\n  %b00 = load i8, ptr %p00_ptr, align 1\n  %b01 = load i8, ptr %p01_ptr, align 1\n  %b10 = load i8, ptr %p10_ptr, align 1\n  %b11 = load i8, ptr %p11_ptr, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %u00_2 = shl nuw nsw i32 %u00, 1\n  %u01_2 = shl nuw nsw i32 %u01, 1\n  %u10_2 = shl nuw nsw i32 %u10, 1\n  %u11_2 = shl nuw nsw i32 %u11, 1\n  %rA_even = add nuw nsw i32 %u00_2, %u01\n  %rA_odd  = add nuw nsw i32 %u00, %u01_2\n  %rB_even = add nuw nsw i32 %u10_2, %u11\n  %rB_odd  = add nuw nsw i32 %u10, %u11_2\n  %rowA_h_s = select i1 %is_odd_x, i32 %rA_odd, i32 %rA_even\n  %rowB_h_s = select i1 %is_odd_x, i32 %rB_odd, i32 %rB_even\n  %rowA_h_2 = shl nuw nsw i32 %rowA_h_s, 1\n  %rowB_h_2 = shl nuw nsw i32 %rowB_h_s, 1\n  %s_even_y = add nuw nsw i32 %rowA_h_2, %rowB_h_s\n  %s_odd_y  = add nuw nsw i32 %rowA_h_s, %rowB_h_2\n  %ssum9 = select i1 %is_odd_y, i32 %s_odd_y, i32 %s_even_y\n  %srnd = add nuw nsw i32 %ssum9, 4\n  %sprod = mul nuw nsw i32 %srnd, 7282\n  %savg = lshr i32 %sprod, 16\n  %out_b = trunc i32 %savg to i8\n  %dst_ptr = getelementptr inbounds i8, ptr %dst_row, i64 %dx\n  store i8 %out_b, ptr %dst_ptr, align 1\n  %dx_next = add nuw i64 %dx, 1\n  %done_x = icmp eq i64 %dx_next, %dstW\n  br i1 %done_x, label %outer.latch, label %inner.body",
      "outer.latch:\n  %dy_next = add nuw i64 %dy, 1\n  %done_y = icmp eq i64 %dy_next, %dstH\n  br i1 %done_y, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_av1_cdef_filter_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %w, i64 noundef %h, i64 noundef %priStr64, i64 noundef %damping64) {attr} \{",
      "entry:\n  %total = mul nuw i64 %w, %h\n  %has_bytes = icmp ugt i64 %total, 0\n  br i1 %has_bytes, label %copy.init, label %exit",
      "copy.init:\n  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %total, i1 false)\n  %w_lt3 = icmp ult i64 %w, 3\n  %h_lt3 = icmp ult i64 %h, 3\n  %pri32 = trunc i64 %priStr64 to i32\n  %pri_le0 = icmp sle i32 %pri32, 0\n  %skip0 = or i1 %w_lt3, %h_lt3\n  %skip = or i1 %skip0, %pri_le0\n  br i1 %skip, label %exit, label %outer.ph",
      "outer.ph:\n  %h_limit = sub nuw i64 %h, 1\n  %w_limit = sub nuw i64 %w, 1\n  %dmp32 = trunc i64 %damping64 to i32\n  %dmp_pos = icmp ugt i32 %dmp32, 0\n  %shift_raw = select i1 %dmp_pos, i32 %dmp32, i32 1\n  %shift = and i32 %shift_raw, 31\n  %interior_w = sub nuw i64 %w, 2\n  %vec_count = and i64 %interior_w, -8\n  %vec_end = add nuw i64 1, %vec_count\n  %has_vec = icmp uge i64 %w, 10\n  %vpri_seed = insertelement <8 x i32> poison, i32 %pri32, i64 0\n  %vpri = shufflevector <8 x i32> %vpri_seed, <8 x i32> poison, <8 x i32> zeroinitializer\n  %vshift_seed = insertelement <8 x i32> poison, i32 %shift, i64 0\n  %vshift = shufflevector <8 x i32> %vshift_seed, <8 x i32> poison, <8 x i32> zeroinitializer\n  br label %outer.body",
      "outer.body:\n  %r = phi i64 [ 1, %outer.ph ], [ %r_next, %outer.latch ]\n  %r_prev = sub nuw i64 %r, 1\n  %r_next_row = add nuw i64 %r, 1\n  %row_off = mul nuw i64 %r, %w\n  %up_off  = mul nuw i64 %r_prev, %w\n  %dn_off  = mul nuw i64 %r_next_row, %w\n  %row_ptr = getelementptr inbounds i8, ptr %src, i64 %row_off\n  %up_ptr  = getelementptr inbounds i8, ptr %src, i64 %up_off\n  %dn_ptr  = getelementptr inbounds i8, ptr %src, i64 %dn_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %row_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %c = phi i64 [ 1, %outer.body ], [ %c_next, %vec.body ]\n  %vc_prev = sub nuw i64 %c, 1\n  %vc_plus = add nuw i64 %c, 1\n  %vp_px = getelementptr inbounds i8, ptr %row_ptr, i64 %c\n  %vp_n0 = getelementptr inbounds i8, ptr %row_ptr, i64 %vc_prev\n  %vp_n1 = getelementptr inbounds i8, ptr %row_ptr, i64 %vc_plus\n  %vp_n2 = getelementptr inbounds i8, ptr %up_ptr, i64 %c\n  %vp_n3 = getelementptr inbounds i8, ptr %dn_ptr, i64 %c\n  %vb_px = load <8 x i8>, ptr %vp_px, align 1\n  %vb_n0 = load <8 x i8>, ptr %vp_n0, align 1\n  %vb_n1 = load <8 x i8>, ptr %vp_n1, align 1\n  %vb_n2 = load <8 x i8>, ptr %vp_n2, align 1\n  %vb_n3 = load <8 x i8>, ptr %vp_n3, align 1\n  %vpx = zext <8 x i8> %vb_px to <8 x i32>\n  %vn_0 = zext <8 x i8> %vb_n0 to <8 x i32>\n  %vn_1 = zext <8 x i8> %vb_n1 to <8 x i32>\n  %vn_2 = zext <8 x i8> %vb_n2 to <8 x i32>\n  %vn_3 = zext <8 x i8> %vb_n3 to <8 x i32>\n  %vd_0 = sub nsw <8 x i32> %vn_0, %vpx\n  %vneg_0 = icmp slt <8 x i32> %vd_0, zeroinitializer\n  %vnd_0 = sub nsw <8 x i32> zeroinitializer, %vd_0\n  %vad_0 = select <8 x i1> %vneg_0, <8 x i32> %vnd_0, <8 x i32> %vd_0\n  %vsh_0 = ashr <8 x i32> %vad_0, %vshift\n  %vtm_0 = sub nsw <8 x i32> %vpri, %vsh_0\n  %vt_lt0_0 = icmp slt <8 x i32> %vtm_0, zeroinitializer\n  %vad_lt_0 = icmp slt <8 x i32> %vad_0, %vtm_0\n  %vmin_0 = select <8 x i1> %vad_lt_0, <8 x i32> %vad_0, <8 x i32> %vtm_0\n  %vmag_0 = select <8 x i1> %vt_lt0_0, <8 x i32> zeroinitializer, <8 x i32> %vmin_0\n  %vnmag_0 = sub nsw <8 x i32> zeroinitializer, %vmag_0\n  %vc_0 = select <8 x i1> %vneg_0, <8 x i32> %vnmag_0, <8 x i32> %vmag_0\n  %vd_1 = sub nsw <8 x i32> %vn_1, %vpx\n  %vneg_1 = icmp slt <8 x i32> %vd_1, zeroinitializer\n  %vnd_1 = sub nsw <8 x i32> zeroinitializer, %vd_1\n  %vad_1 = select <8 x i1> %vneg_1, <8 x i32> %vnd_1, <8 x i32> %vd_1\n  %vsh_1 = ashr <8 x i32> %vad_1, %vshift\n  %vtm_1 = sub nsw <8 x i32> %vpri, %vsh_1\n  %vt_lt0_1 = icmp slt <8 x i32> %vtm_1, zeroinitializer\n  %vad_lt_1 = icmp slt <8 x i32> %vad_1, %vtm_1\n  %vmin_1 = select <8 x i1> %vad_lt_1, <8 x i32> %vad_1, <8 x i32> %vtm_1\n  %vmag_1 = select <8 x i1> %vt_lt0_1, <8 x i32> zeroinitializer, <8 x i32> %vmin_1\n  %vnmag_1 = sub nsw <8 x i32> zeroinitializer, %vmag_1\n  %vc_1 = select <8 x i1> %vneg_1, <8 x i32> %vnmag_1, <8 x i32> %vmag_1\n  %vd_2 = sub nsw <8 x i32> %vn_2, %vpx\n  %vneg_2 = icmp slt <8 x i32> %vd_2, zeroinitializer\n  %vnd_2 = sub nsw <8 x i32> zeroinitializer, %vd_2\n  %vad_2 = select <8 x i1> %vneg_2, <8 x i32> %vnd_2, <8 x i32> %vd_2\n  %vsh_2 = ashr <8 x i32> %vad_2, %vshift\n  %vtm_2 = sub nsw <8 x i32> %vpri, %vsh_2\n  %vt_lt0_2 = icmp slt <8 x i32> %vtm_2, zeroinitializer\n  %vad_lt_2 = icmp slt <8 x i32> %vad_2, %vtm_2\n  %vmin_2 = select <8 x i1> %vad_lt_2, <8 x i32> %vad_2, <8 x i32> %vtm_2\n  %vmag_2 = select <8 x i1> %vt_lt0_2, <8 x i32> zeroinitializer, <8 x i32> %vmin_2\n  %vnmag_2 = sub nsw <8 x i32> zeroinitializer, %vmag_2\n  %vc_2 = select <8 x i1> %vneg_2, <8 x i32> %vnmag_2, <8 x i32> %vmag_2\n  %vd_3 = sub nsw <8 x i32> %vn_3, %vpx\n  %vneg_3 = icmp slt <8 x i32> %vd_3, zeroinitializer\n  %vnd_3 = sub nsw <8 x i32> zeroinitializer, %vd_3\n  %vad_3 = select <8 x i1> %vneg_3, <8 x i32> %vnd_3, <8 x i32> %vd_3\n  %vsh_3 = ashr <8 x i32> %vad_3, %vshift\n  %vtm_3 = sub nsw <8 x i32> %vpri, %vsh_3\n  %vt_lt0_3 = icmp slt <8 x i32> %vtm_3, zeroinitializer\n  %vad_lt_3 = icmp slt <8 x i32> %vad_3, %vtm_3\n  %vmin_3 = select <8 x i1> %vad_lt_3, <8 x i32> %vad_3, <8 x i32> %vtm_3\n  %vmag_3 = select <8 x i1> %vt_lt0_3, <8 x i32> zeroinitializer, <8 x i32> %vmin_3\n  %vnmag_3 = sub nsw <8 x i32> zeroinitializer, %vmag_3\n  %vc_3 = select <8 x i1> %vneg_3, <8 x i32> %vnmag_3, <8 x i32> %vmag_3\n  %vs01 = add nsw <8 x i32> %vc_0, %vc_1\n  %vs23 = add nsw <8 x i32> %vc_2, %vc_3\n  %vsum = add nsw <8 x i32> %vs01, %vs23\n  %vsrnd = add nsw <8 x i32> %vsum, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>\n  %vsdiv = ashr <8 x i32> %vsrnd, <i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2, i32 2>\n  %vout_raw = add nsw <8 x i32> %vpx, %vsdiv\n  %vlt0 = icmp slt <8 x i32> %vout_raw, zeroinitializer\n  %vgt255 = icmp sgt <8 x i32> %vout_raw, <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>\n  %vcl0 = select <8 x i1> %vlt0, <8 x i32> zeroinitializer, <8 x i32> %vout_raw\n  %vcl = select <8 x i1> %vgt255, <8 x i32> <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>, <8 x i32> %vcl0\n  %vout_b = trunc <8 x i32> %vcl to <8 x i8>\n  %vdst_p = getelementptr inbounds i8, ptr %dst_row, i64 %c\n  store <8 x i8> %vout_b, ptr %vdst_p, align 1\n  %c_next = add nuw i64 %c, 8\n  %vec_done = icmp eq i64 %c_next, %vec_end\n  br i1 %vec_done, label %scalar.check, label %vec.body",
      "scalar.check:\n  %dx_start = phi i64 [ 1, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %w_limit\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %sc = phi i64 [ %dx_start, %scalar.check ], [ %sc_next, %inner.body ]\n  %c_prev = sub nuw i64 %sc, 1\n  %c_plus = add nuw i64 %sc, 1\n  %p_px = getelementptr inbounds i8, ptr %row_ptr, i64 %sc\n  %p_n0 = getelementptr inbounds i8, ptr %row_ptr, i64 %c_prev\n  %p_n1 = getelementptr inbounds i8, ptr %row_ptr, i64 %c_plus\n  %p_n2 = getelementptr inbounds i8, ptr %up_ptr, i64 %sc\n  %p_n3 = getelementptr inbounds i8, ptr %dn_ptr, i64 %sc\n  %b_px = load i8, ptr %p_px, align 1\n  %b_n0 = load i8, ptr %p_n0, align 1\n  %b_n1 = load i8, ptr %p_n1, align 1\n  %b_n2 = load i8, ptr %p_n2, align 1\n  %b_n3 = load i8, ptr %p_n3, align 1\n  %px = zext i8 %b_px to i32\n  %n0 = zext i8 %b_n0 to i32\n  %n1 = zext i8 %b_n1 to i32\n  %n2 = zext i8 %b_n2 to i32\n  %n3 = zext i8 %b_n3 to i32\n  %d0 = sub nsw i32 %n0, %px\n  %neg0 = icmp slt i32 %d0, 0\n  %nd0 = sub nsw i32 0, %d0\n  %ad0 = select i1 %neg0, i32 %nd0, i32 %d0\n  %sh0 = ashr i32 %ad0, %shift\n  %tm0 = sub nsw i32 %pri32, %sh0\n  %t0_lt0 = icmp slt i32 %tm0, 0\n  %ad0_lt = icmp slt i32 %ad0, %tm0\n  %min0 = select i1 %ad0_lt, i32 %ad0, i32 %tm0\n  %mag0 = select i1 %t0_lt0, i32 0, i32 %min0\n  %nmag0 = sub nsw i32 0, %mag0\n  %c0 = select i1 %neg0, i32 %nmag0, i32 %mag0\n  %d1 = sub nsw i32 %n1, %px\n  %neg1 = icmp slt i32 %d1, 0\n  %nd1 = sub nsw i32 0, %d1\n  %ad1 = select i1 %neg1, i32 %nd1, i32 %d1\n  %sh1 = ashr i32 %ad1, %shift\n  %tm1 = sub nsw i32 %pri32, %sh1\n  %t1_lt0 = icmp slt i32 %tm1, 0\n  %ad1_lt = icmp slt i32 %ad1, %tm1\n  %min1 = select i1 %ad1_lt, i32 %ad1, i32 %tm1\n  %mag1 = select i1 %t1_lt0, i32 0, i32 %min1\n  %nmag1 = sub nsw i32 0, %mag1\n  %c1 = select i1 %neg1, i32 %nmag1, i32 %mag1\n  %d2 = sub nsw i32 %n2, %px\n  %neg2 = icmp slt i32 %d2, 0\n  %nd2 = sub nsw i32 0, %d2\n  %ad2 = select i1 %neg2, i32 %nd2, i32 %d2\n  %sh2 = ashr i32 %ad2, %shift\n  %tm2 = sub nsw i32 %pri32, %sh2\n  %t2_lt0 = icmp slt i32 %tm2, 0\n  %ad2_lt = icmp slt i32 %ad2, %tm2\n  %min2 = select i1 %ad2_lt, i32 %ad2, i32 %tm2\n  %mag2 = select i1 %t2_lt0, i32 0, i32 %min2\n  %nmag2 = sub nsw i32 0, %mag2\n  %c2 = select i1 %neg2, i32 %nmag2, i32 %mag2\n  %d3 = sub nsw i32 %n3, %px\n  %neg3 = icmp slt i32 %d3, 0\n  %nd3 = sub nsw i32 0, %d3\n  %ad3 = select i1 %neg3, i32 %nd3, i32 %d3\n  %sh3 = ashr i32 %ad3, %shift\n  %tm3 = sub nsw i32 %pri32, %sh3\n  %t3_lt0 = icmp slt i32 %tm3, 0\n  %ad3_lt = icmp slt i32 %ad3, %tm3\n  %min3 = select i1 %ad3_lt, i32 %ad3, i32 %tm3\n  %mag3 = select i1 %t3_lt0, i32 0, i32 %min3\n  %nmag3 = sub nsw i32 0, %mag3\n  %c3 = select i1 %neg3, i32 %nmag3, i32 %mag3\n  %s01 = add nsw i32 %c0, %c1\n  %s23 = add nsw i32 %c2, %c3\n  %sum = add nsw i32 %s01, %s23\n  %srnd = add nsw i32 %sum, 2\n  %sdiv = ashr i32 %srnd, 2\n  %out_raw = add nsw i32 %px, %sdiv\n  %lt0 = icmp slt i32 %out_raw, 0\n  %gt255 = icmp sgt i32 %out_raw, 255\n  %cl0 = select i1 %lt0, i32 0, i32 %out_raw\n  %cl = select i1 %gt255, i32 255, i32 %cl0\n  %out_b = trunc i32 %cl to i8\n  %dst_p = getelementptr inbounds i8, ptr %dst_row, i64 %sc\n  store i8 %out_b, ptr %dst_p, align 1\n  %sc_next = add nuw nsw i64 %sc, 1\n  %done_c = icmp eq i64 %sc_next, %w_limit\n  br i1 %done_c, label %outer.latch, label %inner.body" ++ loopMd,
      "outer.latch:\n  %r_next = add nuw nsw i64 %r, 1\n  %done_r = icmp eq i64 %r_next, %h_limit\n  br i1 %done_r, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_stencil2d_box3x3_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %w, i64 noundef %h) {attr} \{",
      "entry:\n  %total = mul nuw i64 %w, %h\n  %has_bytes = icmp ugt i64 %total, 0\n  br i1 %has_bytes, label %copy.init, label %exit",
      "copy.init:\n  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %total, i1 false)\n  %w_lt3 = icmp ult i64 %w, 3\n  %h_lt3 = icmp ult i64 %h, 3\n  %skip = or i1 %w_lt3, %h_lt3\n  br i1 %skip, label %exit, label %outer.ph",
      "outer.ph:\n  %h_limit = sub nuw i64 %h, 1\n  %w_limit = sub nuw i64 %w, 1\n  %interior_w = sub nuw i64 %w, 2\n  %vec_count = and i64 %interior_w, -8\n  %vec_end = add nuw i64 1, %vec_count\n  %has_vec = icmp uge i64 %w, 10\n  br label %outer.body",
      "outer.body:\n  %r = phi i64 [ 1, %outer.ph ], [ %r_next, %outer.latch ]\n  %r_prev = sub nuw i64 %r, 1\n  %r_next_row = add nuw i64 %r, 1\n  %up_off  = mul nuw i64 %r_prev, %w\n  %row_off = mul nuw i64 %r, %w\n  %dn_off  = mul nuw i64 %r_next_row, %w\n  %up_ptr  = getelementptr inbounds i8, ptr %src, i64 %up_off\n  %row_ptr = getelementptr inbounds i8, ptr %src, i64 %row_off\n  %dn_ptr  = getelementptr inbounds i8, ptr %src, i64 %dn_off\n  %dst_row = getelementptr inbounds i8, ptr %dst, i64 %row_off\n  br i1 %has_vec, label %vec.body, label %scalar.check",
      "vec.body:\n  %c = phi i64 [ 1, %outer.body ], [ %c_next, %vec.body ]\n  %vc_prev = sub nuw i64 %c, 1\n  %vc_plus = add nuw i64 %c, 1\n  %vp00 = getelementptr inbounds i8, ptr %up_ptr, i64 %vc_prev\n  %vb00 = load <8 x i8>, ptr %vp00, align 1\n  %vu00 = zext <8 x i8> %vb00 to <8 x i16>\n  %vp01 = getelementptr inbounds i8, ptr %up_ptr, i64 %c\n  %vb01 = load <8 x i8>, ptr %vp01, align 1\n  %vu01 = zext <8 x i8> %vb01 to <8 x i16>\n  %vp02 = getelementptr inbounds i8, ptr %up_ptr, i64 %vc_plus\n  %vb02 = load <8 x i8>, ptr %vp02, align 1\n  %vu02 = zext <8 x i8> %vb02 to <8 x i16>\n  %vp10 = getelementptr inbounds i8, ptr %row_ptr, i64 %vc_prev\n  %vb10 = load <8 x i8>, ptr %vp10, align 1\n  %vu10 = zext <8 x i8> %vb10 to <8 x i16>\n  %vp11 = getelementptr inbounds i8, ptr %row_ptr, i64 %c\n  %vb11 = load <8 x i8>, ptr %vp11, align 1\n  %vu11 = zext <8 x i8> %vb11 to <8 x i16>\n  %vp12 = getelementptr inbounds i8, ptr %row_ptr, i64 %vc_plus\n  %vb12 = load <8 x i8>, ptr %vp12, align 1\n  %vu12 = zext <8 x i8> %vb12 to <8 x i16>\n  %vp20 = getelementptr inbounds i8, ptr %dn_ptr, i64 %vc_prev\n  %vb20 = load <8 x i8>, ptr %vp20, align 1\n  %vu20 = zext <8 x i8> %vb20 to <8 x i16>\n  %vp21 = getelementptr inbounds i8, ptr %dn_ptr, i64 %c\n  %vb21 = load <8 x i8>, ptr %vp21, align 1\n  %vu21 = zext <8 x i8> %vb21 to <8 x i16>\n  %vp22 = getelementptr inbounds i8, ptr %dn_ptr, i64 %vc_plus\n  %vb22 = load <8 x i8>, ptr %vp22, align 1\n  %vu22 = zext <8 x i8> %vb22 to <8 x i16>\n  %vsum2 = add nuw nsw <8 x i16> %vu00, %vu01\n  %vsum3 = add nuw nsw <8 x i16> %vsum2, %vu02\n  %vsum4 = add nuw nsw <8 x i16> %vsum3, %vu10\n  %vsum5 = add nuw nsw <8 x i16> %vsum4, %vu11\n  %vsum6 = add nuw nsw <8 x i16> %vsum5, %vu12\n  %vsum7 = add nuw nsw <8 x i16> %vsum6, %vu20\n  %vsum8 = add nuw nsw <8 x i16> %vsum7, %vu21\n  %vsum9 = add nuw nsw <8 x i16> %vsum8, %vu22\n  %vsum32 = zext <8 x i16> %vsum9 to <8 x i32>\n  %vrnd = add nuw nsw <8 x i32> %vsum32, <i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4, i32 4>\n  %vprod = mul nuw nsw <8 x i32> %vrnd, <i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282, i32 7282>\n  %vavg = lshr <8 x i32> %vprod, <i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16, i32 16>\n  %vout = trunc <8 x i32> %vavg to <8 x i8>\n  %vdst = getelementptr inbounds i8, ptr %dst_row, i64 %c\n  store <8 x i8> %vout, ptr %vdst, align 1\n  %c_next = add nuw i64 %c, 8\n  %vec_done = icmp eq i64 %c_next, %vec_end\n  br i1 %vec_done, label %scalar.check, label %vec.body",
      "scalar.check:\n  %dx_start = phi i64 [ 1, %outer.body ], [ %vec_end, %vec.body ]\n  %has_rem = icmp ult i64 %dx_start, %w_limit\n  br i1 %has_rem, label %inner.body, label %outer.latch",
      "inner.body:\n  %sc = phi i64 [ %dx_start, %scalar.check ], [ %sc_next, %inner.body ]\n  %c_prev = sub nuw i64 %sc, 1\n  %c_plus = add nuw i64 %sc, 1\n  %p00 = getelementptr inbounds i8, ptr %up_ptr, i64 %c_prev\n  %p01 = getelementptr inbounds i8, ptr %up_ptr, i64 %sc\n  %p02 = getelementptr inbounds i8, ptr %up_ptr, i64 %c_plus\n  %p10 = getelementptr inbounds i8, ptr %row_ptr, i64 %c_prev\n  %p11 = getelementptr inbounds i8, ptr %row_ptr, i64 %sc\n  %p12 = getelementptr inbounds i8, ptr %row_ptr, i64 %c_plus\n  %p20 = getelementptr inbounds i8, ptr %dn_ptr, i64 %c_prev\n  %p21 = getelementptr inbounds i8, ptr %dn_ptr, i64 %sc\n  %p22 = getelementptr inbounds i8, ptr %dn_ptr, i64 %c_plus\n  %b00 = load i8, ptr %p00, align 1\n  %b01 = load i8, ptr %p01, align 1\n  %b02 = load i8, ptr %p02, align 1\n  %b10 = load i8, ptr %p10, align 1\n  %b11 = load i8, ptr %p11, align 1\n  %b12 = load i8, ptr %p12, align 1\n  %b20 = load i8, ptr %p20, align 1\n  %b21 = load i8, ptr %p21, align 1\n  %b22 = load i8, ptr %p22, align 1\n  %u00 = zext i8 %b00 to i32\n  %u01 = zext i8 %b01 to i32\n  %u02 = zext i8 %b02 to i32\n  %u10 = zext i8 %b10 to i32\n  %u11 = zext i8 %b11 to i32\n  %u12 = zext i8 %b12 to i32\n  %u20 = zext i8 %b20 to i32\n  %u21 = zext i8 %b21 to i32\n  %u22 = zext i8 %b22 to i32\n  %s0 = add nuw nsw i32 %u00, %u01\n  %s1 = add nuw nsw i32 %s0, %u02\n  %s2 = add nuw nsw i32 %s1, %u10\n  %s3 = add nuw nsw i32 %s2, %u11\n  %s4 = add nuw nsw i32 %s3, %u12\n  %s5 = add nuw nsw i32 %s4, %u20\n  %s6 = add nuw nsw i32 %s5, %u21\n  %sum9 = add nuw nsw i32 %s6, %u22\n  %rnd = add nuw nsw i32 %sum9, 4\n  %prod = mul nuw nsw i32 %rnd, 7282\n  %avg = lshr i32 %prod, 16\n  %out_b = trunc i32 %avg to i8\n  %dst_p = getelementptr inbounds i8, ptr %dst_row, i64 %sc\n  store i8 %out_b, ptr %dst_p, align 1\n  %sc_next = add nuw nsw i64 %sc, 1\n  %done_c = icmp eq i64 %sc_next, %w_limit\n  br i1 %done_c, label %outer.latch, label %inner.body" ++ loopMd,
      "outer.latch:\n  %r_next = add nuw nsw i64 %r, 1\n  %done_r = icmp eq i64 %r_next, %h_limit\n  br i1 %done_r, label %exit, label %outer.body",
      "exit:\n  ret void\n}"
    ],
    mkLumaStatsFn false,
    String.intercalate "\n" [
      s!"define weak_odr dso_local void @lean_native_swscale_bilinear_q8_u8(ptr noalias noundef %dst, ptr noalias noundef readonly %src, i64 noundef %srcW, i64 noundef %srcH, i64 noundef %srcStride, i64 noundef %dstW, i64 noundef %dstH) {attr} \{",
      "entry:\n  %sx0_tab = alloca [4096 x i64], align 16\n  %sx1_tab = alloca [4096 x i64], align 16\n  %fx_tab = alloca [4096 x i32], align 16\n  %sw0 = icmp eq i64 %srcW, 0\n  %sh0 = icmp eq i64 %srcH, 0\n  %dw0 = icmp eq i64 %dstW, 0\n  %dh0 = icmp eq i64 %dstH, 0\n  %s0 = or i1 %sw0, %sh0\n  %d0 = or i1 %dw0, %dh0\n  %empty = or i1 %s0, %d0\n  %lastX = sub i64 %srcW, 1\n  %lastY = sub i64 %srcH, 1\n  %scaleX = shl i64 %srcW, 8\n  %scaleY = shl i64 %srcH, 8\n  %use_tab = icmp ule i64 %dstW, 4096\n  br i1 %empty, label %exit, label %check.tab",
      mkQ8Body false,
      "exit:\n  ret void\n}"
    ],
    "declare i32 @llvm.vector.reduce.add.v16i32(<16 x i32>)",
    "declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>)",
    mkLumaAcceptance16x16Fn false,
    mkLumaAcceptance16x16Fn true
  ] ++ ["declare <4 x i32> @llvm.umin.v4i32(<4 x i32>, <4 x i32>)", mkLumaStatsFn true, String.intercalate "\n" [
      "define weak_odr dso_local void @lean_native_swscale_bilinear_q8_u16le(ptr %src, ptr %dst, i64 %sw, i64 %sh, i64 %dw, i64 %dh) " ++ attr ++ " {",
      "entry:\n  %sw0 = icmp eq i64 %sw, 0\n  %sh0 = icmp eq i64 %sh, 0\n  %dw0 = icmp eq i64 %dw, 0\n  %dh0 = icmp eq i64 %dh, 0\n  %s0 = or i1 %sw0, %sh0\n  %d0 = or i1 %dw0, %dh0\n  %empty = or i1 %s0, %d0\n  br i1 %empty, label %exit, label %identity",
      "identity:\n  %samew = icmp eq i64 %sw, %dw\n  %sameh = icmp eq i64 %sh, %dh\n  %same = and i1 %samew, %sameh\n  br i1 %same, label %copy, label %dispatch",
      "copy:\n  %pixels = mul i64 %sw, %sh\n  %bytes = shl i64 %pixels, 1\n  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %bytes, i1 false)\n  br label %exit",
      "dispatch:\n  %w2 = mul i64 %dw, 2\n  %h2 = mul i64 %dh, 2\n  %w3 = mul i64 %dw, 3\n  %h3 = mul i64 %dh, 3\n  %eqw2 = icmp eq i64 %sw, %w2\n  %eqh2 = icmp eq i64 %sh, %h2\n  %eq2 = and i1 %eqw2, %eqh2\n  %eqw3 = icmp eq i64 %sw, %w3\n  %eqh3 = icmp eq i64 %sh, %h3\n  %eq3 = and i1 %eqw3, %eqh3\n  %vlim = and i64 %dw, -4\n  br i1 %eq2, label %b2row, label %check3",
      "check3:\n  br i1 %eq3, label %b3row, label %check3to2",
      "b2row:\n  %y2 = phi i64 [ 0, %dispatch ], [ %yn2, %b2end ]\n  %r2a = mul i64 %y2, %sw\n  %r2 = shl i64 %r2a, 1\n  %dr2 = mul i64 %y2, %dw\n  br label %b2veccond",
      "b2veccond:\n  %x2v = phi i64 [ 0, %b2row ], [ %x2vn, %b2vec ]\n  %more2v = icmp ult i64 %x2v, %vlim\n  br i1 %more2v, label %b2vec, label %b2cond",
      "b2vec:\n  %sx2v = shl i64 %x2v, 1\n  %i2v = add i64 %r2, %sx2v\n  %j2v = add i64 %i2v, %sw\n  %p2v = getelementptr i16, ptr %src, i64 %i2v\n  %q2v = getelementptr i16, ptr %src, i64 %j2v\n  %a2v = load <8 x i16>, ptr %p2v, align 1\n  %b2v = load <8 x i16>, ptr %q2v, align 1\n  %a2wide = zext <8 x i16> %a2v to <8 x i32>\n  %b2wide = zext <8 x i16> %b2v to <8 x i32>\n  %a0 = shufflevector <8 x i32> %a2wide, <8 x i32> poison, <4 x i32> <i32 0, i32 2, i32 4, i32 6>\n  %a1 = shufflevector <8 x i32> %a2wide, <8 x i32> poison, <4 x i32> <i32 1, i32 3, i32 5, i32 7>\n  %b0 = shufflevector <8 x i32> %b2wide, <8 x i32> poison, <4 x i32> <i32 0, i32 2, i32 4, i32 6>\n  %b1 = shufflevector <8 x i32> %b2wide, <8 x i32> poison, <4 x i32> <i32 1, i32 3, i32 5, i32 7>\n  %va = add <4 x i32> %a0, %a1\n  %vb = add <4 x i32> %b0, %b1\n  %vs = add <4 x i32> %va, %vb\n  %vr = add <4 x i32> %vs, <i32 2, i32 2, i32 2, i32 2>\n  %vo = lshr <4 x i32> %vr, <i32 2, i32 2, i32 2, i32 2>\n  %vt = trunc <4 x i32> %vo to <4 x i16>\n  %di2v = add i64 %dr2, %x2v\n  %dp2v = getelementptr i16, ptr %dst, i64 %di2v\n  store <4 x i16> %vt, ptr %dp2v, align 1\n  %x2vn = add i64 %x2v, 4\n  br label %b2veccond",
      "b2cond:\n  %x2 = phi i64 [ %x2v, %b2veccond ], [ %xn2, %b2body ]\n  %more2 = icmp ult i64 %x2, %dw\n  br i1 %more2, label %b2body, label %b2end",
      "b2body:\n  %sx2 = shl i64 %x2, 1\n  %base2 = add i64 %r2, %sx2\n%row2_0 = mul i64 %sw, 0\n%base2_0 = add i64 %base2, %row2_0\n%i2_0_0 = add i64 %base2_0, 0\n  %p2_0_0 = getelementptr i16, ptr %src, i64 %i2_0_0\n  %b2_0_0 = load i16, ptr %p2_0_0, align 1\n  %v2_0_0 = zext i16 %b2_0_0 to i32\n%i2_0_1 = add i64 %base2_0, 1\n  %p2_0_1 = getelementptr i16, ptr %src, i64 %i2_0_1\n  %b2_0_1 = load i16, ptr %p2_0_1, align 1\n  %v2_0_1 = zext i16 %b2_0_1 to i32\n%row2_1 = mul i64 %sw, 1\n%base2_1 = add i64 %base2, %row2_1\n%i2_1_0 = add i64 %base2_1, 0\n  %p2_1_0 = getelementptr i16, ptr %src, i64 %i2_1_0\n  %b2_1_0 = load i16, ptr %p2_1_0, align 1\n  %v2_1_0 = zext i16 %b2_1_0 to i32\n%i2_1_1 = add i64 %base2_1, 1\n  %p2_1_1 = getelementptr i16, ptr %src, i64 %i2_1_1\n  %b2_1_1 = load i16, ptr %p2_1_1, align 1\n  %v2_1_1 = zext i16 %b2_1_1 to i32\n%sum2_0 = add i32 %v2_0_0, %v2_0_1\n%sum2_1 = add i32 %sum2_0, %v2_1_0\n%sum2_2 = add i32 %sum2_1, %v2_1_1\n%round2 = add i32 %sum2_2, 2\n%out2 = lshr i32 %round2, 2\n  %tr2 = trunc i32 %out2 to i16\n%di2 = add i64 %dr2, %x2\n  %dp2 = getelementptr i16, ptr %dst, i64 %di2\n  store i16 %tr2, ptr %dp2, align 1\n  %xn2 = add i64 %x2, 1\nbr label %b2cond",
      "b2end:\n  %yn2 = add i64 %y2, 1\n  %ymore2 = icmp ult i64 %yn2, %dh\n  br i1 %ymore2, label %b2row, label %exit",
      "b3row:\n  %y3 = phi i64 [ 0, %check3 ], [ %yn3, %b3end ]\n  %r3a = mul i64 %y3, %sw\n  %r3 = mul i64 %r3a, 3\n  %dr3 = mul i64 %y3, %dw\n  br label %b3veccond",
      "b3veccond:\n  %x3v = phi i64 [ 0, %b3row ], [ %x3vn, %b3vec ]\n  %more3v = icmp ult i64 %x3v, %vlim\n  br i1 %more3v, label %b3vec, label %b3cond",
      "b3vec:\n  %sx3v = mul i64 %x3v, 3\n  %base3v = add i64 %r3, %sx3v\n  %row3v0 = mul i64 %sw, 0\n  %i3v0 = add i64 %base3v, %row3v0\n  %p3v0 = getelementptr i16, ptr %src, i64 %i3v0\n  %q3v0 = getelementptr i16, ptr %p3v0, i64 8\n  %lo3v0 = load <8 x i16>, ptr %p3v0, align 1\n  %hi3v0 = load <4 x i16>, ptr %q3v0, align 1\n  %lw3v0 = zext <8 x i16> %lo3v0 to <8 x i32>\n  %hw3v0 = zext <4 x i16> %hi3v0 to <4 x i32>\n  %hp3v0 = shufflevector <4 x i32> %hw3v0, <4 x i32> poison, <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 poison, i32 poison, i32 poison, i32 poison>\n  %c3v00 = shufflevector <8 x i32> %lw3v0, <8 x i32> %hp3v0, <4 x i32> <i32 0, i32 3, i32 6, i32 9>\n  %c3v01 = shufflevector <8 x i32> %lw3v0, <8 x i32> %hp3v0, <4 x i32> <i32 1, i32 4, i32 7, i32 10>\n  %c3v02 = shufflevector <8 x i32> %lw3v0, <8 x i32> %hp3v0, <4 x i32> <i32 2, i32 5, i32 8, i32 11>\n  %row3v1 = mul i64 %sw, 1\n  %i3v1 = add i64 %base3v, %row3v1\n  %p3v1 = getelementptr i16, ptr %src, i64 %i3v1\n  %q3v1 = getelementptr i16, ptr %p3v1, i64 8\n  %lo3v1 = load <8 x i16>, ptr %p3v1, align 1\n  %hi3v1 = load <4 x i16>, ptr %q3v1, align 1\n  %lw3v1 = zext <8 x i16> %lo3v1 to <8 x i32>\n  %hw3v1 = zext <4 x i16> %hi3v1 to <4 x i32>\n  %hp3v1 = shufflevector <4 x i32> %hw3v1, <4 x i32> poison, <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 poison, i32 poison, i32 poison, i32 poison>\n  %c3v10 = shufflevector <8 x i32> %lw3v1, <8 x i32> %hp3v1, <4 x i32> <i32 0, i32 3, i32 6, i32 9>\n  %c3v11 = shufflevector <8 x i32> %lw3v1, <8 x i32> %hp3v1, <4 x i32> <i32 1, i32 4, i32 7, i32 10>\n  %c3v12 = shufflevector <8 x i32> %lw3v1, <8 x i32> %hp3v1, <4 x i32> <i32 2, i32 5, i32 8, i32 11>\n  %row3v2 = mul i64 %sw, 2\n  %i3v2 = add i64 %base3v, %row3v2\n  %p3v2 = getelementptr i16, ptr %src, i64 %i3v2\n  %q3v2 = getelementptr i16, ptr %p3v2, i64 8\n  %lo3v2 = load <8 x i16>, ptr %p3v2, align 1\n  %hi3v2 = load <4 x i16>, ptr %q3v2, align 1\n  %lw3v2 = zext <8 x i16> %lo3v2 to <8 x i32>\n  %hw3v2 = zext <4 x i16> %hi3v2 to <4 x i32>\n  %hp3v2 = shufflevector <4 x i32> %hw3v2, <4 x i32> poison, <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 poison, i32 poison, i32 poison, i32 poison>\n  %c3v20 = shufflevector <8 x i32> %lw3v2, <8 x i32> %hp3v2, <4 x i32> <i32 0, i32 3, i32 6, i32 9>\n  %c3v21 = shufflevector <8 x i32> %lw3v2, <8 x i32> %hp3v2, <4 x i32> <i32 1, i32 4, i32 7, i32 10>\n  %c3v22 = shufflevector <8 x i32> %lw3v2, <8 x i32> %hp3v2, <4 x i32> <i32 2, i32 5, i32 8, i32 11>\n  %s3v1 = add <4 x i32> %c3v00, %c3v01\n  %s3v2 = add <4 x i32> %s3v1, %c3v02\n  %s3v3 = add <4 x i32> %s3v2, %c3v10\n  %s3v4 = add <4 x i32> %s3v3, %c3v11\n  %s3v5 = add <4 x i32> %s3v4, %c3v12\n  %s3v6 = add <4 x i32> %s3v5, %c3v20\n  %s3v7 = add <4 x i32> %s3v6, %c3v21\n  %s3v8 = add <4 x i32> %s3v7, %c3v22\n  %vr3 = add <4 x i32> %s3v8, <i32 4, i32 4, i32 4, i32 4>\n  %vo3 = udiv <4 x i32> %vr3, <i32 9, i32 9, i32 9, i32 9>\n  %vt3 = trunc <4 x i32> %vo3 to <4 x i16>\n  %di3v = add i64 %dr3, %x3v\n  %dp3v = getelementptr i16, ptr %dst, i64 %di3v\n  store <4 x i16> %vt3, ptr %dp3v, align 1\n  %x3vn = add i64 %x3v, 4\n  br label %b3veccond",
      "b3cond:\n  %x3 = phi i64 [ %x3v, %b3veccond ], [ %xn3, %b3body ]\n  %more3 = icmp ult i64 %x3, %dw\n  br i1 %more3, label %b3body, label %b3end",
      "b3body:\n  %sx3 = mul i64 %x3, 3\n  %base3 = add i64 %r3, %sx3\n%row3_0 = mul i64 %sw, 0\n%base3_0 = add i64 %base3, %row3_0\n%i3_0_0 = add i64 %base3_0, 0\n  %p3_0_0 = getelementptr i16, ptr %src, i64 %i3_0_0\n  %b3_0_0 = load i16, ptr %p3_0_0, align 1\n  %v3_0_0 = zext i16 %b3_0_0 to i32\n%i3_0_1 = add i64 %base3_0, 1\n  %p3_0_1 = getelementptr i16, ptr %src, i64 %i3_0_1\n  %b3_0_1 = load i16, ptr %p3_0_1, align 1\n  %v3_0_1 = zext i16 %b3_0_1 to i32\n%i3_0_2 = add i64 %base3_0, 2\n  %p3_0_2 = getelementptr i16, ptr %src, i64 %i3_0_2\n  %b3_0_2 = load i16, ptr %p3_0_2, align 1\n  %v3_0_2 = zext i16 %b3_0_2 to i32\n%row3_1 = mul i64 %sw, 1\n%base3_1 = add i64 %base3, %row3_1\n%i3_1_0 = add i64 %base3_1, 0\n  %p3_1_0 = getelementptr i16, ptr %src, i64 %i3_1_0\n  %b3_1_0 = load i16, ptr %p3_1_0, align 1\n  %v3_1_0 = zext i16 %b3_1_0 to i32\n%i3_1_1 = add i64 %base3_1, 1\n  %p3_1_1 = getelementptr i16, ptr %src, i64 %i3_1_1\n  %b3_1_1 = load i16, ptr %p3_1_1, align 1\n  %v3_1_1 = zext i16 %b3_1_1 to i32\n%i3_1_2 = add i64 %base3_1, 2\n  %p3_1_2 = getelementptr i16, ptr %src, i64 %i3_1_2\n  %b3_1_2 = load i16, ptr %p3_1_2, align 1\n  %v3_1_2 = zext i16 %b3_1_2 to i32\n%row3_2 = mul i64 %sw, 2\n%base3_2 = add i64 %base3, %row3_2\n%i3_2_0 = add i64 %base3_2, 0\n  %p3_2_0 = getelementptr i16, ptr %src, i64 %i3_2_0\n  %b3_2_0 = load i16, ptr %p3_2_0, align 1\n  %v3_2_0 = zext i16 %b3_2_0 to i32\n%i3_2_1 = add i64 %base3_2, 1\n  %p3_2_1 = getelementptr i16, ptr %src, i64 %i3_2_1\n  %b3_2_1 = load i16, ptr %p3_2_1, align 1\n  %v3_2_1 = zext i16 %b3_2_1 to i32\n%i3_2_2 = add i64 %base3_2, 2\n  %p3_2_2 = getelementptr i16, ptr %src, i64 %i3_2_2\n  %b3_2_2 = load i16, ptr %p3_2_2, align 1\n  %v3_2_2 = zext i16 %b3_2_2 to i32\n%sum3_0 = add i32 %v3_0_0, %v3_0_1\n%sum3_1 = add i32 %sum3_0, %v3_0_2\n%sum3_2 = add i32 %sum3_1, %v3_1_0\n%sum3_3 = add i32 %sum3_2, %v3_1_1\n%sum3_4 = add i32 %sum3_3, %v3_1_2\n%sum3_5 = add i32 %sum3_4, %v3_2_0\n%sum3_6 = add i32 %sum3_5, %v3_2_1\n%sum3_7 = add i32 %sum3_6, %v3_2_2\n%round3 = add i32 %sum3_7, 4\n  %out3 = udiv i32 %round3, 9\n  %tr3 = trunc i32 %out3 to i16\n%di3 = add i64 %dr3, %x3\n  %dp3 = getelementptr i16, ptr %dst, i64 %di3\n  store i16 %tr3, ptr %dp3, align 1\n  %xn3 = add i64 %x3, 1\n  br label %b3cond",
      "b3end:\n  %yn3 = add i64 %y3, 1\n  %ymore3 = icmp ult i64 %yn3, %dh\n  br i1 %ymore3, label %b3row, label %exit",
      "check3to2:\n  %sw_wide = zext i64 %sw to i128\n  %sh_wide = zext i64 %sh to i128\n  %dw_wide = zext i64 %dw to i128\n  %dh_wide = zext i64 %dh to i128\n  %sw2 = shl i128 %sw_wide, 1\n  %sh2 = shl i128 %sh_wide, 1\n  %dw3 = mul i128 %dw_wide, 3\n  %dh3 = mul i128 %dh_wide, 3\n  %ratio_w = icmp eq i128 %sw2, %dw3\n  %ratio_h = icmp eq i128 %sh2, %dh3\n  %min_w = icmp uge i64 %sw, 3\n  %min_h = icmp uge i64 %sh, 3\n  %ratio = and i1 %ratio_w, %ratio_h\n  %min_dims = and i1 %min_w, %min_h\n  %is3to2 = and i1 %ratio, %min_dims\n  br i1 %is3to2, label %b3to2row, label %qsetup\nb3to2row:\n  %bdy = phi i64 [ 0, %check3to2 ], [ %bnextY, %browEnd ]\n  %byhalf = lshr i64 %bdy, 1\n  %bsy0 = add i64 %bdy, %byhalf\n  %byp = and i64 %bdy, 1\n  %bsy1 = add i64 %bsy0, %byp\n  %br0 = mul i64 %bsy0, %sw\n  %br1 = mul i64 %bsy1, %sw\n  %bdr = mul i64 %bdy, %dw\n  br label %bveccond\nbveccond:\n  %bx = phi i64 [ 0, %b3to2row ], [ %bxnext, %bvec ]\n  %bsx = phi i64 [ 0, %b3to2row ], [ %bsxnext, %bvec ]\n  %bmore = icmp ult i64 %bx, %vlim\n  br i1 %bmore, label %bvec, label %btailcheck\nbvec:\n  %bvi0 = add i64 %br0, %bsx\n  %bvp0 = getelementptr i16, ptr %src, i64 %bvi0\n  %bva0 = load <6 x i16>, ptr %bvp0, align 1\n  %bvz0 = zext <6 x i16> %bva0 to <6 x i32>\n  %bvi1 = add i64 %br1, %bsx\n  %bvp1 = getelementptr i16, ptr %src, i64 %bvi1\n  %bva1 = load <6 x i16>, ptr %bvp1, align 1\n  %bvz1 = zext <6 x i16> %bva1 to <6 x i32>\n  %bvs = add <6 x i32> %bvz0, %bvz1\n  %bvc0 = shufflevector <6 x i32> %bvs, <6 x i32> poison, <4 x i32> <i32 0, i32 1, i32 3, i32 4>\n  %bvc1 = shufflevector <6 x i32> %bvs, <6 x i32> poison, <4 x i32> <i32 0, i32 2, i32 3, i32 5>\n  %bvsum = add <4 x i32> %bvc0, %bvc1\n  %bvrnd = add <4 x i32> %bvsum, <i32 2, i32 2, i32 2, i32 2>\n  %bvavg = lshr <4 x i32> %bvrnd, <i32 2, i32 2, i32 2, i32 2>\n  %bvover = icmp ugt <4 x i32> %bvavg, <i32 1023, i32 1023, i32 1023, i32 1023>\n  %bvclip = select <4 x i1> %bvover, <4 x i32> <i32 1023, i32 1023, i32 1023, i32 1023>, <4 x i32> %bvavg\n  %bvout = trunc <4 x i32> %bvclip to <4 x i16>\n  %bvdi = add i64 %bdr, %bx\n  %bvdp = getelementptr i16, ptr %dst, i64 %bvdi\n  store <4 x i16> %bvout, ptr %bvdp, align 1\n  %bxnext = add i64 %bx, 4\n  %bsxnext = add i64 %bsx, 6\n  br label %bveccond\nbtailcheck:\n  %btail = icmp ult i64 %bx, %dw\n  br i1 %btail, label %bpair, label %browEnd\nbpair:\n  %bpi0 = add i64 %br0, %bsx\n  %bpp0 = getelementptr i16, ptr %src, i64 %bpi0\n  %bpa0 = load <3 x i16>, ptr %bpp0, align 1\n  %bpz0 = zext <3 x i16> %bpa0 to <3 x i32>\n  %bpi1 = add i64 %br1, %bsx\n  %bpp1 = getelementptr i16, ptr %src, i64 %bpi1\n  %bpa1 = load <3 x i16>, ptr %bpp1, align 1\n  %bpz1 = zext <3 x i16> %bpa1 to <3 x i32>\n  %bps = add <3 x i32> %bpz0, %bpz1\n  %bpc0 = shufflevector <3 x i32> %bps, <3 x i32> poison, <2 x i32> <i32 0, i32 1>\n  %bpc1 = shufflevector <3 x i32> %bps, <3 x i32> poison, <2 x i32> <i32 0, i32 2>\n  %bpsum = add <2 x i32> %bpc0, %bpc1\n  %bprnd = add <2 x i32> %bpsum, <i32 2, i32 2>\n  %bpavg = lshr <2 x i32> %bprnd, <i32 2, i32 2>\n  %bpover = icmp ugt <2 x i32> %bpavg, <i32 1023, i32 1023>\n  %bpclip = select <2 x i1> %bpover, <2 x i32> <i32 1023, i32 1023>, <2 x i32> %bpavg\n  %bpout = trunc <2 x i32> %bpclip to <2 x i16>\n  %bpdi = add i64 %bdr, %bx\n  %bpdp = getelementptr i16, ptr %dst, i64 %bpdi\n  store <2 x i16> %bpout, ptr %bpdp, align 1\n  br label %browEnd\nbrowEnd:\n  %bnextY = add i64 %bdy, 1\n  %bmoreY = icmp ult i64 %bnextY, %dh\n  br i1 %bmoreY, label %b3to2row, label %exit",
      "qsetup:\n  %srcW = add i64 %sw, 0\n  %srcH = add i64 %sh, 0\n  %srcStride = add i64 %sw, 0\n  %dstW = add i64 %dw, 0\n  %dstH = add i64 %dh, 0\n  %sx0_tab = alloca [4096 x i64], align 16\n  %sx1_tab = alloca [4096 x i64], align 16\n  %fx_tab = alloca [4096 x i32], align 16\n  %lastX = sub i64 %srcW, 1\n  %lastY = sub i64 %srcH, 1\n  %scaleX = shl i64 %srcW, 8\n  %scaleY = shl i64 %srcH, 8\n  %use_tab = icmp ule i64 %dstW, 4096\n  br label %check.tab",
      mkQ8Body true,
      "exit:\n  ret void\n}",
      "define weak_odr dso_local void @lean_native_extract_u16le_msb8(ptr %src, ptr %dst, i64 %n) " ++ attr ++ " {",
      "entry:\n  %lim = and i64 %n, -16\n  br label %vcond",
      "vcond:\n  %vi = phi i64 [ 0, %entry ], [ %vin, %vbody ]\n  %vm = icmp ult i64 %vi, %lim\n  br i1 %vm, label %vbody, label %cond",
      "vbody:\n  %vp = getelementptr i16, ptr %src, i64 %vi\n  %vd = getelementptr i8, ptr %dst, i64 %vi\n  %vb = load <16 x i16>, ptr %vp, align 1\n%vs = lshr <16 x i16> %vb, <i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2, i16 2>\n%vt = trunc <16 x i16> %vs to <16 x i8>\n  store <16 x i8> %vt, ptr %vd, align 1\n  %vin = add i64 %vi, 16\n  br label %vcond",
      "cond:\n  %i = phi i64 [ %vi, %vcond ], [ %in, %body ]\n  %more = icmp ult i64 %i, %n\n  br i1 %more, label %body, label %exit",
      "body:\n  %p = getelementptr i16, ptr %src, i64 %i\n  %d = getelementptr i8, ptr %dst, i64 %i\n  %b = load i16, ptr %p, align 1\n  %s = lshr i16 %b, 2\n  %t = trunc i16 %s to i8\n  store i8 %t, ptr %d, align 1\n  %in = add i64 %i, 1\n  br label %cond",
      "exit:\n  ret void\n}"
    ]] ++ [String.intercalate "\n" [
      "; Packed Y/U/V filter: source and destination may alias exactly.",
      "declare <16 x i8> @llvm.umax.v16i8(<16 x i8>, <16 x i8>)",
      "declare <16 x i8> @llvm.umin.v16i8(<16 x i8>, <16 x i8>)",
      "define weak_odr dso_local void @lean_native_apply_filters_yuv420p_u8(ptr %src, ptr %dst, i64 %y_len, i64 %uv_len, i64 %flags) " ++ attr ++ " {",
      "entry:",
      "  %yf = and i64 %flags, 2",
      "  %cf = and i64 %flags, 1",
      "  %tonemap = icmp ne i64 %yf, 0",
      "  %csc = icmp ne i64 %cf, 0",
      "  %same_ptr = icmp eq ptr %src, %dst",
      "  %yvlen = and i64 %y_len, -16",
      "  %cvlen = and i64 %uv_len, -16",
      "  %su = getelementptr i8, ptr %src, i64 %y_len",
      "  %sv = getelementptr i8, ptr %su, i64 %uv_len",
      "  %du = getelementptr i8, ptr %dst, i64 %y_len",
      "  %dv = getelementptr i8, ptr %du, i64 %uv_len",
      "  br i1 %tonemap, label %yvcheck, label %ypass",
      "ypass:",
      "  br i1 %same_ptr, label %cdispatch, label %ycopycheck",
      "ycopycheck:",
      "  %y_pos = icmp ugt i64 %y_len, 0",
      "  br i1 %y_pos, label %ycopy, label %cdispatch",
      "ycopy:",
      "  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %y_len, i1 false)",
      "  br label %cdispatch",
      "yvcheck:",
      "  %yi = phi i64 [ 0, %entry ], [ %yn, %yvbody ]",
      "  %yvmore = icmp ult i64 %yi, %yvlen",
      "  br i1 %yvmore, label %yvbody, label %yscheck",
      "yvbody:",
      "  %ysp = getelementptr i8, ptr %src, i64 %yi",
      "  %ydp = getelementptr i8, ptr %dst, i64 %yi",
      "  %yb = load <16 x i8>, ptr %ysp, align 1",
      "  %ylo = call <16 x i8> @llvm.umax.v16i8(<16 x i8> %yb, <16 x i8> <i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16, i8 16>)",
      "  %yhi = call <16 x i8> @llvm.umin.v16i8(<16 x i8> %ylo, <16 x i8> <i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235, i8 235>)",
      "  store <16 x i8> %yhi, ptr %ydp, align 1",
      "  %yn = add i64 %yi, 16",
      "  br label %yvcheck",
      "yscheck:",
      "  %ysi = phi i64 [ %yi, %yvcheck ], [ %ysn, %ysbody ]",
      "  %ysmore = icmp ult i64 %ysi, %y_len",
      "  br i1 %ysmore, label %ysbody, label %cdispatch",
      "ysbody:",
      "  %yssp = getelementptr i8, ptr %src, i64 %ysi",
      "  %ysdp = getelementptr i8, ptr %dst, i64 %ysi",
      "  %ysb = load i8, ptr %yssp, align 1",
      "  %yslow = icmp ult i8 %ysb, 16",
      "  %yslo = select i1 %yslow, i8 16, i8 %ysb",
      "  %yshigh = icmp ugt i8 %yslo, 235",
      "  %yshi = select i1 %yshigh, i8 235, i8 %yslo",
      "  store i8 %yshi, ptr %ysdp, align 1",
      "  %ysn = add i64 %ysi, 1",
      "  br label %yscheck",
      "cdispatch:",
      "  br i1 %csc, label %cvcheck, label %cpass",
      "cpass:",
      "  br i1 %same_ptr, label %done, label %ccopycheck",
      "ccopycheck:",
      "  %uv2_len = shl i64 %uv_len, 1",
      "  %uv_pos = icmp ugt i64 %uv2_len, 0",
      "  br i1 %uv_pos, label %ccopy, label %done",
      "ccopy:",
      "  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %du, ptr align 1 %su, i64 %uv2_len, i1 false)",
      "  br label %done",
      "cvcheck:",
      "  %cvi = phi i64 [ 0, %cdispatch ], [ %cvn, %cvbody ]",
      "  %cvmore = icmp ult i64 %cvi, %cvlen",
      "  br i1 %cvmore, label %cvbody, label %cscheck",
      "cvbody:",
      "  %cvusp = getelementptr i8, ptr %su, i64 %cvi",
      "  %cvudp = getelementptr i8, ptr %du, i64 %cvi",
      "  %cvub = load <16 x i8>, ptr %cvusp, align 1",
      "  %cvuz = zext <16 x i8> %cvub to <16 x i32>",
      "  %cvu0 = sub <16 x i32> %cvuz, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>",
      "  %cvvsp = getelementptr i8, ptr %sv, i64 %cvi",
      "  %cvvdp = getelementptr i8, ptr %dv, i64 %cvi",
      "  %cvvb = load <16 x i8>, ptr %cvvsp, align 1",
      "  %cvvz = zext <16 x i8> %cvvb to <16 x i32>",
      "  %cvv0 = sub <16 x i32> %cvvz, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>",
      "  %cvua = mul <16 x i32> %cvu0, <i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004, i32 1004>",
      "  %cvubprod = mul <16 x i32> %cvv0, <i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74, i32 -74>",
      "  %cvusum = add <16 x i32> %cvua, %cvubprod",
      "  %cvuround = add <16 x i32> %cvusum, <i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512>",
      "  %cvushift = ashr <16 x i32> %cvuround, <i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10>",
      "  %cvuoff = add <16 x i32> %cvushift, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>",
      "  %cvulow = icmp slt <16 x i32> %cvuoff, <i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0>",
      "  %cvulo = select <16 x i1> %cvulow, <16 x i32> <i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0>, <16 x i32> %cvuoff",
      "  %cvuhigh = icmp sgt <16 x i32> %cvulo, <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>",
      "  %cvuhi = select <16 x i1> %cvuhigh, <16 x i32> <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>, <16 x i32> %cvulo",
      "  %cvubyte = trunc <16 x i32> %cvuhi to <16 x i8>",
      "  store <16 x i8> %cvubyte, ptr %cvudp, align 1",
      "  %cvva = mul <16 x i32> %cvu0, <i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42, i32 -42>",
      "  %cvvbprod = mul <16 x i32> %cvv0, <i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986, i32 986>",
      "  %cvvsum = add <16 x i32> %cvva, %cvvbprod",
      "  %cvvround = add <16 x i32> %cvvsum, <i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512, i32 512>",
      "  %cvvshift = ashr <16 x i32> %cvvround, <i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10, i32 10>",
      "  %cvvoff = add <16 x i32> %cvvshift, <i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128, i32 128>",
      "  %cvvlow = icmp slt <16 x i32> %cvvoff, <i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0>",
      "  %cvvlo = select <16 x i1> %cvvlow, <16 x i32> <i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0, i32 0>, <16 x i32> %cvvoff",
      "  %cvvhigh = icmp sgt <16 x i32> %cvvlo, <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>",
      "  %cvvhi = select <16 x i1> %cvvhigh, <16 x i32> <i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255, i32 255>, <16 x i32> %cvvlo",
      "  %cvvbyte = trunc <16 x i32> %cvvhi to <16 x i8>",
      "  store <16 x i8> %cvvbyte, ptr %cvvdp, align 1",
      "  %cvn = add i64 %cvi, 16",
      "  br label %cvcheck",
      "cscheck:",
      "  %csi = phi i64 [ %cvi, %cvcheck ], [ %csn, %csbody ]",
      "  %csmore = icmp ult i64 %csi, %uv_len",
      "  br i1 %csmore, label %csbody, label %done",
      "csbody:",
      "  %csusp = getelementptr i8, ptr %su, i64 %csi",
      "  %csudp = getelementptr i8, ptr %du, i64 %csi",
      "  %csub = load i8, ptr %csusp, align 1",
      "  %csuz = zext i8 %csub to i32",
      "  %csu0 = sub i32 %csuz, 128",
      "  %csvsp = getelementptr i8, ptr %sv, i64 %csi",
      "  %csvdp = getelementptr i8, ptr %dv, i64 %csi",
      "  %csvb = load i8, ptr %csvsp, align 1",
      "  %csvz = zext i8 %csvb to i32",
      "  %csv0 = sub i32 %csvz, 128",
      "  %csua = mul i32 %csu0, 1004",
      "  %csubprod = mul i32 %csv0, -74",
      "  %csusum = add i32 %csua, %csubprod",
      "  %csuround = add i32 %csusum, 512",
      "  %csushift = ashr i32 %csuround, 10",
      "  %csuoff = add i32 %csushift, 128",
      "  %csulow = icmp slt i32 %csuoff, 0",
      "  %csulo = select i1 %csulow, i32 0, i32 %csuoff",
      "  %csuhigh = icmp sgt i32 %csulo, 255",
      "  %csuhi = select i1 %csuhigh, i32 255, i32 %csulo",
      "  %csubyte = trunc i32 %csuhi to i8",
      "  store i8 %csubyte, ptr %csudp, align 1",
      "  %csva = mul i32 %csu0, -42",
      "  %csvbprod = mul i32 %csv0, 986",
      "  %csvsum = add i32 %csva, %csvbprod",
      "  %csvround = add i32 %csvsum, 512",
      "  %csvshift = ashr i32 %csvround, 10",
      "  %csvoff = add i32 %csvshift, 128",
      "  %csvlow = icmp slt i32 %csvoff, 0",
      "  %csvlo = select i1 %csvlow, i32 0, i32 %csvoff",
      "  %csvhigh = icmp sgt i32 %csvlo, 255",
      "  %csvhi = select i1 %csvhigh, i32 255, i32 %csvlo",
      "  %csvbyte = trunc i32 %csvhi to i8",
      "  store i8 %csvbyte, ptr %csvdp, align 1",
      "  %csn = add i64 %csi, 1",
      "  br label %cscheck",
      "done:",
      "  ret void",
      "}"
    ]] ++ aarch64MultiVariantStr)

/-- Emit LLVM 18 loop vectorization & attribute metadata footer parameterized by `IsaLevel`.
    Uses 4-way loop interleaving (`!llvm.loop.interleave.count = 4`) and selects scalable SVE2
    vectorization (`!llvm.loop.vectorize.scalable.enable = true`) when `isa.sve2` holds, or
    fixed-width 128-bit NEON vectorization on `arm64Baseline`/`appleA15`/`appleA16_A17`.
    On `wasm32`, emits portable scalar WASM by default unless `wasmSimd128` is explicitly requested (`P0/P3`). -/
def emitMetadataFooter (target : TargetArch) (isaOverride? : Option IsaLevel := none)
    (wasmSimd128 : Bool := false) (freestanding : Bool := target.isFreestandingEmbedded) : String :=
  let isa := isaOverride?.getD target.isaLevel
  let cpuAttr :=
    if target.isWasm then
      if wasmSimd128 then "\"target-features\"=\"+simd128\"" else ""
    else if target == .thumbv6m || target == .thumbv8mMain then
      ""
    else if target == .riscv32imac then
      "\"target-features\"=\"+m,+a,+c\""
    else if target == .x86_64 || target == .hybridCpuGpu then
      "\"target-cpu\"=\"x86-64-v2\""
    else if !target.isAArch64 then
      ""
    else if target.isMacOS then
      let macCpu := if isa == IsaLevel.appleA15 then "apple-m2" else isa.appleCpuName
      s!"\"target-cpu\"=\"{macCpu}\" \"target-features\"=\"{isa.llvmTargetFeatures},+rcpc\""
    else if target.isIOS then
      s!"\"target-cpu\"=\"{isa.appleCpuName}\" \"target-features\"=\"{isa.llvmTargetFeatures},+rcpc\""
    else
      s!"\"target-features\"=\"{isa.llvmTargetFeatures}\""
  let vecModeMeta :=
    if target.isAArch64 then
      if isa.sve2 then "!8 = !{!\"llvm.loop.vectorize.scalable.enable\", i1 true}"
      else "!8 = !{!\"llvm.loop.vectorize.scalable.enable\", i1 false}"
    else "!8 = !{!\"llvm.loop.vectorize.width\", i32 4}"
  let sve2AttrLine :=
    if target.isAArch64 && !freestanding then
      [s!"attributes #3 = \{ nounwind uwtable \"target-features\"=\"{IsaLevel.tensorG3.llvmTargetFeatures}\" }"]
    else []
  let sve2MetaLines :=
    if target.isAArch64 && !freestanding then
      [ "!9 = distinct !{!9, !1, !7, !10}",
        "!10 = !{!\"llvm.loop.vectorize.scalable.enable\", i1 true}" ]
    else []
  let baseFnAttrs :=
    if freestanding then
      if target.isFreestandingEmbedded then "nounwind minsize optsize" else "nounwind"
    else "nounwind uwtable"
  let attr0Body := if cpuAttr.isEmpty then baseFnAttrs else s!"{baseFnAttrs} {cpuAttr}"
  let attr1Body := if freestanding then "noinline nounwind optnone" else "noinline nounwind optnone uwtable"
  String.intercalate "\n" ([
    s!"attributes #0 = \{ {attr0Body} }",
    s!"attributes #1 = \{ {attr1Body} }",
    "attributes #2 = { nocallback nofree nosync nounwind willreturn memory(none) }"
  ] ++ sve2AttrLine ++ [
    "",
    "!llvm.ident = !{!4}",
    "!0 = distinct !{!0, !1, !7, !8}",
    "!1 = !{!\"llvm.loop.vectorize.enable\", i1 true}",
    "!2 = !{!\"llvm.loop.unroll.count\", i32 4}",
    "!3 = distinct !{!3, !5}",
    "!4 = !{!\"lean-native LLVM 18 verified backend\"}",
    "!5 = !{!\"llvm.loop.vectorize.enable\", i1 false}",
    "!6 = distinct !{!6, !2}",
    "!7 = !{!\"llvm.loop.interleave.count\", i32 4}",
    vecModeMeta
  ] ++ sve2MetaLines)

def isABIScalarIntType : LNIRType → Bool | .i64 | .usize | .i32 | .i16 | .i8 | .i1 | .unit => true | _ => false
def isABIPtrType : LNIRType → Bool | .sarray _ | .objPtr | .taggedPtr => true | _ => false
def isABIThunkableType (ty : LNIRType) : Bool := isABIScalarIntType ty || isABIPtrType ty
def isExternDecl (d : LNIRDecl) : Bool :=
  match d.body with
  | .letBind dst _ (.call fn _ _ true) (.ret retVar) => dst == retVar && fn == d.name
  | _ => false

def emitLLVMABIWrapperDecl (d : LNIRDecl) (target : TargetArch := .x86_64) : String :=
  if isExternDecl d || closureWrapperUsesArgArray d ||
      !(d.params.all (fun p => isABIThunkableType p.ty)) || !(isABIThunkableType d.retTy) then ""
  else
    let fnSym := sanitizeSymbol d.name
    let indexedParams := (List.range d.params.length).zip d.params
    let abiParamSig := String.intercalate ", " (indexedParams.map fun (idx, _) => s!"ptr %abi_arg{idx}")
    let (unboxLines, callArgs) := indexedParams.foldl (fun (lines, args) (idx, p) =>
      if p.ty == .unit then
        (lines, args ++ ["ptr null"])
      else if isABIScalarIntType p.ty then
        let pTy := sigLLVMType target p.ty
        let pAttr := sigLLVMAttr target p.ty
        let baseLines := [s!"  %raw_{idx} = ptrtoint ptr %abi_arg{idx} to i64", s!"  %unboxed_{idx} = lshr i64 %raw_{idx}, 1"]
        if pTy == "i64" then
          (lines ++ baseLines, args ++ [s!"i64 %unboxed_{idx}"])
        else
          (lines ++ baseLines ++ [s!"  %arg_tr_{idx} = trunc i64 %unboxed_{idx} to {pTy}"], args ++ [s!"{pTy} {pAttr}%arg_tr_{idx}"])
      else (lines, args ++ [s!"ptr %abi_arg{idx}"])
    ) ([], [])
    let callArgsStr := String.intercalate ", " callArgs
    let callAndRetLines :=
      if d.retTy == .unit then
        [s!"  call void @{fnSym}({callArgsStr})", "  %boxptr = inttoptr i64 1 to ptr\n  ret ptr %boxptr"]
      else if isABIScalarIntType d.retTy then
        let rTy := sigLLVMType target d.retTy
        let rAttr := sigLLVMAttr target d.retTy
        let callLines :=
          if rTy == "i64" then [s!"  %ret64 = call i64 @{fnSym}({callArgsStr})"]
          else [s!"  %ret_raw = call {rAttr}{rTy} @{fnSym}({callArgsStr})", s!"  %ret64 = zext {rTy} %ret_raw to i64"]
        callLines ++ ["  %shl = shl i64 %ret64, 1\n  %tagged = or i64 %shl, 1\n  %boxptr = inttoptr i64 %tagged to ptr\n  ret ptr %boxptr"]
      else [ s!"  %ret = call ptr @{fnSym}({callArgsStr})\n  ret ptr %ret" ]
    String.intercalate "\n" ([
      s!"; Lean 4 C-ABI Wrapper Thunk for {d.name}",
      s!"define dso_local ptr @lean_native_abi_{fnSym}({abiParamSig}) #0 \{\nentry:"
    ] ++ unboxLines ++ callAndRetLines ++ ["}"])

def localScalarSigsOfModule (m : LNIRModule) : List (String × List LNIRType × LNIRType) :=
  -- H3.1: ctor-object (`objPtr`/`taggedPtr`) params and returns are `ptr` words; the default C5
  -- gate still refuses every decl that touches them (`containsRcAdt`).
  let isLocalParamTy (ty : LNIRType) : Bool :=
    isABIScalarIntType ty || ty == .f64 || isCtorObjType ty || (match ty with | .sarray _ => true | _ => false)
  m.decls.filterMap fun d =>
    if !isExternDecl d && (isABIScalarIntType d.retTy || d.retTy == .f64 || isCtorObjType d.retTy) &&
        d.params.all (fun p => isLocalParamTy p.ty) then
      some (d.name, d.params.map (·.ty), d.retTy)
    else none

def findUnsupportedLLVMCallInCodeAux (localSigs : List (String × List LNIRType × LNIRType)) : LNIRCode → Option String
  | .letBind _ ty (.call callee args _ isExt) k =>
    let ok := !isExt && (
      (callee == "lean_native_box_u64" && args.length == 1 && slotLLVMType ty == "ptr") ||
      (callee == "lean_native_unbox_u64" && args.length == 1 && slotLLVMType ty == "i64") ||
      (callee == "lean_native_ensure_exclusive" && args.length == 1 && slotLLVMType ty == "ptr") ||
      (callee == "lean_native_sarray_len" && args.length == 1 && slotLLVMType ty == "i64") ||
      (slotLLVMType ty == "i64" && localSigs.any (fun (nm, pTys, _) => nm == callee && pTys.length == args.length)))
    if !ok then some callee else findUnsupportedLLVMCallInCodeAux localSigs k
  | .letBind _ _ (.ctorGetScalar _ _ _) _ => some "ctorGetScalar"
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    findUnsupportedLLVMCallInCodeAux localSigs k
  | .ite _ t e => findUnsupportedLLVMCallInCodeAux localSigs t <|> findUnsupportedLLVMCallInCodeAux localSigs e
  | .seqFor _ _ _ _ _ _ body k => findUnsupportedLLVMCallInCodeAux localSigs body <|> findUnsupportedLLVMCallInCodeAux localSigs k
  | .ret _ | .unreachable => none

/-- P-cert C5 (fail closed): the LLVM backend accepts no RC-ADT (Stage 1D heap) code — any heap-typed binder,
    ctor op, heap box, `isExclusive`, or heap runtime call is `some`. The heap lowering above is
    guarded (C2.3); only the H3.1 opt-in leaf (`findUnsupportedLLVMCallWith? true`) admits it. -/
def findUnsupportedLLVMCallInCode (localSigs : List (String × List LNIRType × LNIRType)) (c : LNIRCode) : Option String :=
  findUnsupportedLLVMCallInCodeAux localSigs c <|> (if c.containsRcAdt [] then some "rc_adt" else none)

/-- Decl-level C5 + element-type gate: rejects heap-typed params/return, `incRef`/`decRef` on heap params,
    and mismatched `.sarray`/`.rawPtr` element widths. -/
def findUnsupportedLLVMCallInDecl (localSigs : List (String × List LNIRType × LNIRType)) (d : LNIRDecl)
    (_target : TargetArch := .x86_64) : Option String :=
  findUnsupportedLLVMCallInCode localSigs d.body <|>
    (if d.containsRcAdt then some "rc_adt" else none) <|>
    d.checkElemTypes localSigs

def findUnsupportedLLVMCall? (m : LNIRModule) (target : TargetArch := .x86_64) : Option (String × String) :=
  let sigs := localScalarSigsOfModule m
  m.decls.findSome? fun d => (findUnsupportedLLVMCallInDecl sigs d target).map (d.name, ·)

/-- H3.2 Batch 2B (Slice 38, C3 + C7): valid `.boxScalar` / `.unboxScalar` scalar class for
    `target` in the LLVM RC-ADT gate:
    * narrow tagged classes: `.i1`/`.i8`/`.i16` always; `.i32` only on non-ILP32 targets;
    * heap-width classes: `.i64`/`.usize`/`.f64`/`.f32` only on hosted non-ILP32 CPU targets. -/
def rcAdtBoxClassOk (target : TargetArch) : LNIRType → Bool
  | .i1 | .i8 | .i16 => true
  | .i32 => !target.isILP32
  | .i64 | .usize | .f64 | .f32 =>
    !target.isILP32 && !target.isFreestandingEmbedded && target != .nvptx64 && target != .hybridCpuGpu
  | _ => false

/-- H3.1 / H3.2 Batch 2B (Slice 38, C7) opt-in (`--allow-rc-adt-llvm`) leaf:
    * `allocCtor` within the `lean_alloc_ctor` header limits (`tag ≤ 243`, `objs ≤ 255`,
      `8 * scalars < 1024`, `slotLLVMType ty == "ptr"`),
    * `ctorGetObj` into a `ptr` slot, `ctorGetScalar` into an `i64` slot, `isExclusive` into `i64`,
    * `boxScalar` ONLY when dst slot is `ptr` and `rcAdtBoxClassOk target bty` (C3 + C7),
    * `unboxScalar` ONLY when src slot in `vars` is `ptr`, dst slot is `i64`, and
      `rcAdtBoxClassOk target bty` (C5 + C7).
    Direct `lean_native_box_u64`/`unbox_u64` calls stay rejected in `findUnsupportedRcAdtLLVMInCode`. -/
def rcAdtLLVMLeafExpr? (ty : LNIRType) (e : LNIRExpr)
    (vars : List (VarId × LNIRType) := []) (target : TargetArch := .x86_64) : Option String :=
  match e with
  | .allocCtor tag objs scalars =>
    let fits := tag ≤ 243 && objs.length ≤ 255 && 8 * scalars.length < 1024
    if fits && slotLLVMType ty == "ptr" then none else some "allocCtor"
  | .ctorGetObj _ _ => if slotLLVMType ty == "ptr" then none else some "ctorGetObj"
  | .ctorGetScalar _ _ sty =>
    if slotLLVMType sty == "i64" && slotLLVMType ty == "i64" then none else some "ctorGetScalar"
  | .isExclusive _ => if slotLLVMType ty == "i64" then none else some "isExclusive"
  | .boxScalar _ bty =>
    if slotLLVMType ty == "ptr" && rcAdtBoxClassOk target bty then none else some "boxScalar"
  | .unboxScalar srcVar bty =>
    let srcIsPtr := match vars.lookup srcVar with
      | some svTy => slotLLVMType svTy == "ptr"
      | none => false
    if srcIsPtr && slotLLVMType ty == "i64" && rcAdtBoxClassOk target bty then none else some "unboxScalar"
  | _ => if ty.containsHeapObject && slotLLVMType ty != "ptr" then some "rc_adt" else none

/-- Syntactic check whether an `LNIRCode` block calls any `lean_native_rt_*` shim. -/
def codeHasRuntimeShimCalls : LNIRCode → Bool
  | .letBind _ _ (.call callee _ _ isExt) k =>
    (!isExt && strHasPrefix callee "lean_native_rt_") || codeHasRuntimeShimCalls k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    codeHasRuntimeShimCalls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    codeHasRuntimeShimCalls t || codeHasRuntimeShimCalls e
  | .ret _ | .unreachable => false

/-- H3.1 / H3.4 (Slice 41, C1/C4/C5) opt-in body gate:
    * RC-ADT leaf expressions plus `incRef`/`decRef`;
    * C1: `lean_native_rt_alloc_closure` requires hosted 64-bit target, 3 args, `ptr` dst,
      a statically known `constU64 funId`, and `closureBoxedSymLLVM funId ∈ closureBoxedDecls`;
    * C4: `allocCtor 249` (string literal) and `allocCtor 250` (big-Nat literal) require hosted
      64-bit target, empty `objs`, `ptr` dst, and statically extractable constant bytes/limbs
      (rejecting arbitrary tag-249/250 raw ctors fail-closed);
    * C5: every other `lean_native_rt_*` call is admitted strictly by `lookupRuntimeShimAbi?`
      with exact arity and compatible return slot. -/
def findUnsupportedRcAdtLLVMInCodeAux (sigs : List (String × List LNIRType × LNIRType))
    (vars : List (VarId × LNIRType)) (target : TargetArch := .x86_64)
    (closureBoxedDecls : List String := [])
    (constU64s : List (VarId × UInt64) := [])
    (constTuples : List (VarId × List VarId) := []) : LNIRCode → Option String
  | .letBind dst ty e k =>
    let isSarray (v : VarId) : Bool :=
      match vars.lookup v with
      | some (.sarray _) => true
      | _ => false
    let c64' :=
      match e with
      | .scalar (.constU64 c) => (dst, c) :: constU64s.filter (·.1 != dst)
      | _ => constU64s.filter (·.1 != dst)
    let cTup' :=
      match e with
      | .mkTuple fs => (dst, fs) :: constTuples.filter (·.1 != dst)
      | _ => constTuples.filter (·.1 != dst)
    let here := match e with
      | .allocCtor 249 objs scalars =>
        if targetSupportsHostedRuntimeTable target && objs.isEmpty &&
            (extractConstStrBytes? constU64s constTuples scalars).isSome &&
            slotLLVMType ty == "ptr" then none
        else some "allocCtor_str_tag249"
      | .allocCtor 250 objs scalars =>
        if targetSupportsHostedRuntimeTable target && objs.isEmpty &&
            (extractConstBigNat? constU64s scalars).isSome &&
            slotLLVMType ty == "ptr" then none
        else some "allocCtor_bignat_tag250"
      | .call fn args _ isExt =>
        if fn == "lean_native_box_u64" || fn == "lean_native_unbox_u64" then some fn
        else if fn == "lean_native_ensure_exclusive" && !args.all isSarray then some fn
        -- H3.1 (C4.2): stock-layout `oset`/`sset`/`setTag`/`del`/ctor-tag helpers
        else if !isExt && (rcAdtCtorCallSig? fn).any (·.length == args.length) then none
        -- H3.4 (Slice 41, C1): closure allocation requires a real boxed wrapper function pointer
        else if !isExt && fn == "lean_native_rt_alloc_closure" then
          match args with
          | [funVar, _, _] =>
            if targetSupportsHostedRuntimeTable target && slotLLVMType ty == "ptr" &&
                ((constU64s.lookup funVar).any fun fid =>
                  closureBoxedDecls.contains (closureBoxedSymLLVM fid.toNat)) then none
            else some "closure_mfun_not_fnptr"
          | _ => some "closure_mfun_not_fnptr"
        -- H3.4 (Slice 41, C5): closed `RuntimeTable` shim gate (exact symbol, arity, return slot)
        else if !isExt && strHasPrefix fn "lean_native_rt_" then
          match lookupRuntimeShimAbi? target fn with
          | some rtAbi =>
            if rtAbi.sig.args.length == args.length && runtimeShimRetSlotOk ty rtAbi.sig.ret then none
            else some fn
          | none => some fn
        -- H3.1: a module-local call returning a ctor object (recursive heap ADTs)
        else if !isExt && isCtorObjType ty && sigs.any (fun (nm, pTys, r) =>
            nm == fn && pTys.length == args.length && isCtorObjType r) then none
        else findUnsupportedLLVMCallInCodeAux sigs (.letBind dst ty e .unreachable)
      | _ => rcAdtLLVMLeafExpr? ty e vars target
    here <|> findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls c64' cTup' k
  | .rawStore _ _ _ ety k =>
    if ety.containsHeapObject then some "rc_adt"
    else findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples k
  | .incRef _ _ k | .decRef _ _ k =>
    findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples k
  | .ite _ t e =>
    findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples t <|>
      findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples e
  | .seqFor idxVar _ _ accVar _ aty body k =>
    let c64' := constU64s.filter (fun p => p.1 != accVar && p.1 != idxVar)
    let cTup' := constTuples.filter (fun p => p.1 != accVar && p.1 != idxVar)
    if aty.containsHeapObject then some "rc_adt" else
      findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls c64' cTup' body <|>
        findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls c64' cTup' k
  | .parFor _ _ _ ety _ k =>
    if ety.containsHeapObject then some "rc_adt"
    else findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls constU64s constTuples k
  | .ret _ | .unreachable => none

/-- Backwards-compatible wrapper for `findUnsupportedRcAdtLLVMInCodeAux`. -/
def findUnsupportedRcAdtLLVMInCode (sigs : List (String × List LNIRType × LNIRType))
    (vars : List (VarId × LNIRType)) (target : TargetArch := .x86_64) (code : LNIRCode)
    (closureBoxedDecls : List String := []) : Option String :=
  findUnsupportedRcAdtLLVMInCodeAux sigs vars target closureBoxedDecls [] [] code

/-- H3.1 / H3.4 (Slice 41, C1/C2/C4/C5) opt-in decl gate. A non-RC-ADT decl without runtime shims
    takes the default gate unchanged. An RC-ADT decl must target a 64-bit CPU; its params and
    return may be ctor objects (`objPtr`/`taggedPtr`, passed as `ptr`); boxed closure wrappers with
    `arity > 16` must have all `isCtorObjType` params and return (`lean_object**` ABI, C2). -/
def findUnsupportedRcAdtLLVMInDecl (localSigs : List (String × List LNIRType × LNIRType))
    (d : LNIRDecl) (target : TargetArch := .x86_64)
    (closureBoxedDecls : List String := []) : Option String :=
  let sigOk (ty : LNIRType) : Bool := !ty.containsHeapObject || isCtorObjType ty
  if !d.containsRcAdt && !codeHasRuntimeShimCalls d.body then findUnsupportedLLVMCallInDecl localSigs d target
  else if target.isILP32 || target == .nvptx64 || target == .hybridCpuGpu then some "rc_adt_target"
  else if closureWrapperUsesArgArray d && !(d.params.all (isCtorObjType ·.ty) && isCtorObjType d.retTy) then
    some "closure_wrapper_gt16_nonptr"
  else if !(d.params.all (sigOk ·.ty) && sigOk d.retTy) then
    some "rc_adt_signature"
  else
    findUnsupportedRcAdtLLVMInCode localSigs (declSlotVars d) target d.body closureBoxedDecls <|>
      d.checkElemTypes localSigs

/-- H3.1 CLI opt-in flag (`--allow-rc-adt-llvm`); without it LLVM paths refuse RC-ADT (C5). -/
def rcAdtLLVMOptIn (args : List String) : Bool := args.contains "--allow-rc-adt-llvm"

/-- Fail-closed misuse of the opt-in: only LLVM-emitting commands, never C-ABI/PTX/Metal modes. -/
def rcAdtLLVMMisuse? (args : List String) : Option String :=
  let cmds := ["compile", "compile-llvm", "emit-llvm", "build-exe"]
  let nonLLVM := ["--c-abi", "--emit-c-abi", "--emit-ptx", "--ptx", "--emit-metal", "--metal"]
  let llvmOnly := cmds.contains (args.headD "") && !nonLLVM.any args.contains
  if !rcAdtLLVMOptIn args || llvmOnly then none
  else some s!"[lean-native] --allow-rc-adt-llvm is only supported by LLVM emission via {cmds}"

/-- Collect all defined `closureBoxedSym` wrapper names in `m`. -/
def closureBoxedDeclsOfModule (m : LNIRModule) : List String :=
  m.decls.filterMap fun d =>
    if isClosureBoxedWrapperName d.name then some (sanitizeSymbol d.name) else none

/-- LLVM emission gate: the default C5 refusal, or the H3.1/H3.4 RC-ADT leaf when `allowRcAdt`. -/
def findUnsupportedLLVMCallWith? (allowRcAdt : Bool) (m : LNIRModule)
    (target : TargetArch := .x86_64) : Option (String × String) :=
  if !allowRcAdt then findUnsupportedLLVMCall? m target else
    let sigs := localScalarSigsOfModule m
    let cDecls := closureBoxedDeclsOfModule m
    m.decls.findSome? fun d => (findUnsupportedRcAdtLLVMInDecl sigs d target cDecls).map (d.name, ·)

/-- Syntactic check whether an `LNIRCode` block calls any heap/runtime helper (`malloc`, boxing, CoW, or `extern`). -/
def codeHasHeapRuntimeCalls : LNIRCode → Bool
  | .letBind _ _ (.call callee _ _ isExt) k =>
    isExt ||
    callee == "lean_native_box_u64" ||
    callee == "lean_native_unbox_u64" ||
    callee == "lean_native_ensure_exclusive" ||
    callee == "lean_alloc_ctor" ||
    callee == "lean_mark_mt" ||
    callee == "malloc" ||
    callee == "free" ||
    codeHasHeapRuntimeCalls k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    codeHasHeapRuntimeCalls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    codeHasHeapRuntimeCalls t || codeHasHeapRuntimeCalls e
  | .ret _ | .unreachable => false

/-- Fail-closed freestanding verification gate for a single `LNIRDecl` (zero `libleanrt.a`, zero `malloc`/`lean_alloc_*`). -/
def checkFreestandingDecl (localSigs : List (String × List LNIRType × LNIRType)) (d : LNIRDecl)
    (target : TargetArch := .x86_64) : Option String :=
  if codeHasHeapOps d.body then some "heap_ops_forbidden_in_freestanding"
  else if selectDeclRcMode d != .freestanding then some "non_freestanding_rc_mode"
  else if codeHasStorageOps d.body then some "evm_storage_ops_forbidden_in_freestanding"
  else if codeHasHeapRuntimeCalls d.body then some "heap_runtime_call_forbidden_in_freestanding"
  else findUnsupportedLLVMCallInDecl localSigs d target

/-- Fail-closed freestanding verification gate across all declarations in `m`. -/
def checkFreestandingModule (m : LNIRModule) (target : TargetArch := .x86_64) : Option (String × String) :=
  let sigs := localScalarSigsOfModule m
  m.decls.findSome? fun d => (checkFreestandingDecl sigs d target).map (d.name, ·)

/-- Minimal pure LLVM intrinsic declarations for freestanding embedded emission (zero `@malloc`, zero `@free`,
    zero `@lean_alloc_ctor`, zero `@lean_native_inc`/`dec`, zero hosted runtime helpers). -/
def emitFreestandingIntrinsicLines : List String := [
  "; --- LeanNative Freestanding Intrinsics (zero heap / zero runtime) ---",
  "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64) #2",
  "declare { i64, i1 } @llvm.usub.with.overflow.i64(i64, i64) #2",
  "declare { i256, i1 } @llvm.uadd.with.overflow.i256(i256, i256) #2",
  "declare { i256, i1 } @llvm.usub.with.overflow.i256(i256, i256) #2",
  "declare { i256, i1 } @llvm.umul.with.overflow.i256(i256, i256) #2",
  "declare i256 @llvm.ctlz.i256(i256, i1 immarg) #2",
  "declare void @llvm.trap()"
]

def emitFreestandingIntrinsics : String :=
  String.intercalate "\n" emitFreestandingIntrinsicLines

def emitLLVMModule (optimized : Bool) (m : LNIRModule) (target : TargetArch := .x86_64)
    (isaOverride? : Option IsaLevel := none) (wasmSimd128 : Bool := false)
    (freestanding : Bool := target.isFreestandingEmbedded) : String :=
  let modeStr := if freestanding then (if optimized then "freestanding.optimized" else "freestanding.baseline")
                 else (if optimized then "optimized" else "baseline")
  let header := String.intercalate "\n" [
    s!"; ModuleID = '{m.moduleName}.{modeStr}'",
    s!"source_filename = \"{m.moduleName}.lean\"",
    s!"target datalayout = \"{targetDataLayout target}\"",
    s!"target triple = \"{cpuTriple target}\""
  ]
  let localScalarSigs := localScalarSigsOfModule m
  let cDecls := closureBoxedDeclsOfModule m
  let emitted := m.decls.zipIdx.map fun (d, idx) =>
    emitDeclLLVMWithMeta optimized d target localScalarSigs isaOverride? cDecls s!"ln_d{idx}"
  let declStrs := emitted.map (·.1)
  let globalLines := emitted.foldl (fun acc (_, gs, _) => acc ++ gs) []
  let shimDecls := emitted.foldl (fun (acc : List RuntimeShimAbi) (_, _, shims) =>
    shims.foldl (fun a s =>
      if runtimeShimAlreadyDeclared s || a.any (·.llvmCallee == s.llvmCallee) then a
      else a ++ [s]) acc) []
  let extraSections :=
    if freestanding then []
    else
      (if shimDecls.isEmpty then [] else [String.intercalate "\n" (shimDecls.map runtimeShimLLVMDecl)]) ++
      (if globalLines.isEmpty then [] else [String.intercalate "\n" globalLines])
  let abiWrapperStrs :=
    if optimized && !freestanding then (m.decls.map (emitLLVMABIWrapperDecl · target)).filter (!·.isEmpty)
    else []
  let runtimeStr := if freestanding then emitFreestandingIntrinsics else emitRuntimeAndCAbiHelpers optimized target
  let footer := emitMetadataFooter target isaOverride? wasmSimd128 freestanding
  String.intercalate "\n\n" ([header, runtimeStr] ++ extraSections ++ declStrs ++ abiWrapperStrs ++ [footer]) ++ "\n"

def emitLLVMBaseline (m : LNIRModule) (target : TargetArch := .x86_64)
    (isaOverride? : Option IsaLevel := none) (wasmSimd128 : Bool := false)
    (freestanding : Bool := target.isFreestandingEmbedded) : String :=
  emitLLVMModule false m target isaOverride? wasmSimd128 freestanding

def emitLLVMOptimized (m : LNIRModule) (target : TargetArch := .x86_64)
    (isaOverride? : Option IsaLevel := none) (wasmSimd128 : Bool := false)
    (freestanding : Bool := target.isFreestandingEmbedded) : String :=
  emitLLVMModule true m target isaOverride? wasmSimd128 freestanding

/-- Fail-closed freestanding LLVM IR emitter: rejects any module whose declarations have
    `codeHasHeapOps d.body == true`, `selectDeclRcMode d != .freestanding`, EVM storage ops,
    heap runtime calls, or unsupported external/RC-ADT constructs before emitting pure freestanding IR. -/
def emitLLVMFreestanding? (m : LNIRModule) (target : TargetArch) (optimized : Bool := true)
    (isaOverride? : Option IsaLevel := none) (wasmSimd128 : Bool := false) : Except String String :=
  match checkFreestandingModule m target with
  | some (dName, reason) =>
    .error s!"Freestanding verification gate rejected '{dName}': {reason}"
  | none =>
    .ok (emitLLVMModule optimized m target isaOverride? wasmSimd128 true)

/-- C5 decl-level: a heap param that is only `incRef`/`decRef`'d (no heap expr in the body) is still rejected. -/
private def rcParamOnlyDecl : LNIRDecl where
  name := "rc_param"
  params := [{ id := 0, name := "p", ty := .objPtr }]
  retTy := .i64
  body := .incRef 0 1 (.decRef 0 1 (.letBind 1 .i64 (.scalar (.constU64 0)) (.ret 1)))

def scalarIdDecl : LNIRDecl where
  name := "scalar"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .i64
  body := .ret 0

#guard findUnsupportedLLVMCallInDecl [] rcParamOnlyDecl == some "rc_adt"
#guard findUnsupportedLLVMCallInDecl [] scalarIdDecl == none

/-- Slot-type regression: a 3-field tuple parameter with an `i256` field, a projection that
    precedes the tuple's own binding, and a `ptr`-returning `.call` with an `i64` argument. -/
def slotTypeRegressionModule : LNIRModule where
  moduleName := "slot_type_regression"
  decls := [{
    name := "slot_type_regression"
    params := [{ id := 0, name := "t", ty := .tuple [.i64, .u256, .i64] }, { id := 1, name := "n", ty := .i64 }]
    retTy := .i64
    body :=
      .letBind 2 .u256 (.projTuple 0 1)
        (.letBind 3 .i64 (.projTuple 4 2)
          (.letBind 4 (.tuple [.i64, .u256, .i64]) (.mkTuple [1, 2, 1])
            (.letBind 5 .objPtr (.call "lean_native_box_u64" [1] .objPtr)
              (.letBind 6 .objPtr (.call "lean_native_ensure_exclusive" [5] .objPtr)
                (.ret 3)))))
  }]

def slotTypeRegressionOk : Bool :=
  let d := slotTypeRegressionModule.decls.head!
  let vars := declSlotVars d
  let tup3 := "{ i64, i256, i64 }"
  let ir := emitLLVMOptimized slotTypeRegressionModule
  let has (s : String) := (ir.splitOn s).length > 1
  vars.lookup 0 == some (.tuple [.i64, .u256, .i64]) && vars.lookup 4 == some (.tuple [.i64, .u256, .i64]) &&
    vars.lookup 2 == some .u256 && vars.lookup 5 == some .objPtr && vars.lookup 6 == some .objPtr &&
    has s!"%slot_v4 = alloca {tup3}" && has "%slot_v5 = alloca ptr" && has "%slot_v6 = alloca ptr" && has "%slot_v2 = alloca i256" &&
    has s!"extractvalue {tup3}" && has s!"insertvalue {tup3}" && !has "{ i64, i64 }"

/-- C5: every RC-ADT decl is rejected — ctor ops (even though `allocCtor`/`ctorGetObj` have a guarded lowering),
    `ctorGetScalar`, heap calls, and a decl whose only heap use is `isExclusive`/`incRef`/`decRef` on a param. -/
def ctorOpsLLVMRegDecls : List (LNIRDecl × Option String) := [
  ({ name := "reg_alloc_ctor", params := [{ id := 0, name := "x", ty := .i64 }], retTy := .objPtr,
     body := .letBind 1 .objPtr (.allocCtor 0 [] [0]) (.ret 1) }, some "rc_adt"),
  ({ name := "reg_ctor_get_obj", params := [{ id := 0, name := "p", ty := .objPtr }], retTy := .objPtr,
     body := .letBind 1 .objPtr (.ctorGetObj 0 0) (.ret 1) }, some "rc_adt"),
  ({ name := "reg_isx_rc_only", params := [{ id := 0, name := "p", ty := .objPtr }], retTy := .i64,
     body := .incRef 0 1 (.letBind 1 .i1 (.isExclusive 0) (.decRef 0 1 (.ret 1))) }, some "rc_adt"),
  ({ name := "reg_ctor_get_scalar", params := [{ id := 0, name := "p", ty := .objPtr }], retTy := .i64,
     body := .letBind 1 .i64 (.ctorGetScalar 0 0 .i64) (.ret 1) }, some "ctorGetScalar"),
  ({ name := "reg_ctor_set", params := [{ id := 0, name := "p", ty := .objPtr }], retTy := .unit,
     body := .letBind 1 .unit (.call "lean_native_ctor_set" [0, 0, 0] .unit) (.ret 1) }, some "lean_native_ctor_set")
]

#guard ctorOpsLLVMRegDecls.all fun (d, expected) =>
  findUnsupportedLLVMCallInDecl [] d == expected &&
  findUnsupportedLLVMCall? { moduleName := "ctor_reg", decls := [d] } == expected.map (d.name, ·)

end LeanNative.Backend.LLVM

namespace LeanNative.Backend

export LeanNative.Backend.LLVM (
  emitLLVMBaseline emitLLVMOptimized emitLLVMABIWrapperDecl findUnsupportedLLVMCall?
  findUnsupportedLLVMCallWith?
  checkFreestandingDecl checkFreestandingModule emitLLVMFreestanding?
)

end LeanNative.Backend
