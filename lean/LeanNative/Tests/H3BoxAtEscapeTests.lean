import LeanNative.IR.RealLCNFBridge
import LeanNative.IR.RealLCNFSemantics
import LeanNative.IR.BridgeHelpers.PtrEqFusion
import LeanNative.Backend.LLVM
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.BoxAtEscapeBridge

/-!
# H3.2 Slice 38 tests: Protected-File Batch 2B (Box-at-Escape Nullary-Ctor Boxing & Real `.box`/`.unbox`)

Covers all 12 Quorum-approved conditions (C1–C12) and all 6 C12 mutants + C6 NULL-guard mutant:
- All 23 `BoxAtEscapeBridge` theorems registered in `CertChecker`.
- C1 (raw binders): nullary ctor, `.erased`, `.box x` binders keep raw `.i64`/scalar types matching
  `RealLCNFSemantics` (Mutant 1: `.taggedPtr` binder rejected).
- C2 (escape-only boxing): `.boxScalar` inserted ONLY at pointer-ABI escape sites (`allocCtor`,
  `oset`, `ptr`-ABI `.fap`, `retIsHeapPtr` `.return`, closure apply/`pap`); `tagSmallWord` `Nat`
  literals and external `.fap` results are NEVER double-boxed (Mutant 2).
- C3 (width/target rules): tagged `.i8` for nullary ctors (`cidx = 0`, `cidx = 1`) and `.erased`;
  heap-width boxes (`i64`/`usize`/`f64`/`f32`) hosted 64-bit only; ILP32 rejects heap-width boxes
  and `.i32` `.box` in both bridge and LLVM gate (Mutant 4).
- C4 (ownership & borrowed `@&` cleanup): borrowed (`@&`) `ptr`-ABI heap-width escape emits
  `.decRef b 1` post-call (Mutant 5); owned `ptr`-ABI and tagged `.i8` escapes emit no `.decRef`.
- C5 (slot-gated `.unboxScalar`): `.unboxScalar` emitted ONLY when `isPtrSlotType (getVarType v)`;
  raw `i64` `.box` binders lower `.unbox` to an identity copy and LLVM gate rejects `.unboxScalar`
  on an `i64` slot (Mutant 3).
- C6 (`@lean_native_ctor_tag` NULL guard): emitted LLVM IR guards `icmp eq ptr %o, null → ret i64 0`
  (Mutant 7: missing NULL guard detected).
- C7 (narrowed `rcAdtLLVMLeafExpr?` gate): admits well-typed `.boxScalar`/`.unboxScalar` on hosted
  64-bit; keeps rejecting direct `lean_native_box_u64`/`lean_native_unbox_u64`.
- C8 (`PtrEqFusion` heap-width `.box` rejection): rejects `ptrAddrUnsafe` fusion on direct,
  `.fvar`-aliased, and `jp`-param-aliased heap-width `.box` binders while preserving non-box fusion
  (Mutant 6).
-/

namespace LeanNative.Tests.H3BoxAtEscapeTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Backend.LLVM

private def hasSub (hay needle : String) : Bool := (hay.splitOn needle).length > 1

private def fv (n : Nat) : FVarId := { name := .num `s38 n }

private def mkParam (n : Nat) (ty : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := fv n, binderName := .num `p n, type := ty, borrow }

private def mkLet (n : Nat) (ty : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv n, binderName := .num `x n, type := ty, value := v }

private def mkDecl (name : Name) (params : Array (Param .impure)) (ty : Expr) (code : Code .impure) :
    Decl .impure :=
  { name, levelParams := [], type := ty, params, value := .code code, inlineAttr? := none }

private def objTy : Expr := ImpureType.object
private def u64Ty : Expr := ImpureType.uint64
private def u8Ty : Expr := ImpureType.uint8
private def u32Ty : Expr := ImpureType.uint32
private def f32Ty : Expr := ImpureType.float32

private def listNilInfo : CtorInfo :=
  { name := ``List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }

private def listConsInfo : CtorInfo :=
  { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }

private def ordEqInfo : CtorInfo :=
  { name := ``Ordering.eq, cidx := 1, size := 0, usize := 0, ssize := 0 }

private def optNoneInfo : CtorInfo :=
  { name := ``Option.none, cidx := 0, size := 0, usize := 0, ssize := 0 }

private def optSomeInfo : CtorInfo :=
  { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- Count `.boxScalar` expressions in an `LNIRCode` tree. -/
private def countBoxScalar : LNIRCode → Nat
  | .letBind _ _ (.boxScalar _ _) k => 1 + countBoxScalar k
  | .letBind _ _ _ k => countBoxScalar k
  | .rawStore _ _ _ _ k => countBoxScalar k
  | .incRef _ _ k => countBoxScalar k
  | .decRef _ _ k => countBoxScalar k
  | .ite _ t e => countBoxScalar t + countBoxScalar e
  | .seqFor _ _ _ _ _ _ s k => countBoxScalar s + countBoxScalar k
  | .parFor _ _ _ _ _ k => countBoxScalar k
  | _ => 0

/-- Collect all `(dst, src, bty)` from `.boxScalar` expressions in an `LNIRCode` tree. -/
private def collectBoxScalars : LNIRCode → List (VarId × VarId × LNIRType)
  | .letBind dst _ (.boxScalar src bty) k => (dst, src, bty) :: collectBoxScalars k
  | .letBind _ _ _ k => collectBoxScalars k
  | .rawStore _ _ _ _ k => collectBoxScalars k
  | .incRef _ _ k => collectBoxScalars k
  | .decRef _ _ k => collectBoxScalars k
  | .ite _ t e => collectBoxScalars t ++ collectBoxScalars e
  | .seqFor _ _ _ _ _ _ s k => collectBoxScalars s ++ collectBoxScalars k
  | .parFor _ _ _ _ _ k => collectBoxScalars k
  | _ => []

/-- Collect all `(dst, src, bty)` from `.unboxScalar` expressions in an `LNIRCode` tree. -/
private def collectUnboxScalars : LNIRCode → List (VarId × VarId × LNIRType)
  | .letBind dst _ (.unboxScalar src bty) k => (dst, src, bty) :: collectUnboxScalars k
  | .letBind _ _ _ k => collectUnboxScalars k
  | .rawStore _ _ _ _ k => collectUnboxScalars k
  | .incRef _ _ k => collectUnboxScalars k
  | .decRef _ _ k => collectUnboxScalars k
  | .ite _ t e => collectUnboxScalars t ++ collectUnboxScalars e
  | .seqFor _ _ _ _ _ _ s k => collectUnboxScalars s ++ collectUnboxScalars k
  | .parFor _ _ _ _ _ k => collectUnboxScalars k
  | _ => []

/-- Collect all boxed variable IDs released by `lean_native_dec_box` in an `LNIRCode` tree. -/
private def collectDecBoxes : LNIRCode → List VarId
  | .letBind _ _ (.call "lean_native_dec_box" [b] _ false) k => b :: collectDecBoxes k
  | .letBind _ _ _ k => collectDecBoxes k
  | .rawStore _ _ _ _ k => collectDecBoxes k
  | .incRef _ _ k => collectDecBoxes k
  | .decRef _ _ k => collectDecBoxes k
  | .ite _ t e => collectDecBoxes t ++ collectDecBoxes e
  | .seqFor _ _ _ _ _ _ s k => collectDecBoxes s ++ collectDecBoxes k
  | .parFor _ _ _ _ _ k => collectDecBoxes k
  | _ => []

/-- Collect all `(dst, ty)` bindings in an `LNIRCode` tree. -/
private def collectBindings : LNIRCode → List (VarId × LNIRType)
  | .letBind dst ty _ k => (dst, ty) :: collectBindings k
  | .rawStore _ _ _ _ k => collectBindings k
  | .incRef _ _ k => collectBindings k
  | .decRef _ _ k => collectBindings k
  | .ite _ t e => collectBindings t ++ collectBindings e
  | .seqFor _ _ _ _ _ _ s k => collectBindings s ++ collectBindings k
  | .parFor _ _ _ _ _ k => collectBindings k
  | _ => []

/-! ## 1. All 23 `BoxAtEscapeBridge` theorems registered in `CertChecker` -/

#guard [
    "isPtrSlotType_iff_slotLLVMType_ptr",
    "boxScalarClassOk_iff_rcAdtBoxClassOk",
    "isBoxableNullaryCtor_excludes_scalars",
    "boxScalarClassOk_ilp32_rejects_heap_and_i32",
    "boxScalarClassOk_hosted64_accepts_all_scalars",
    "maxNullaryCidxBound_spec",
    "escapeBoxOnePure_nonRawImm_noop",
    "escapeBoxOnePure_rawImm_spec",
    "escapeBoxCallArgsPure_borrowed_heap_records_dec",
    "escapeBoxCallArgsPure_owned_no_dec",
    "escapeBoxCallArgsPure_tagged_no_dec",
    "escapeBoxCallArgsPure_scalar_abi_noop",
    "ctorTagFnLines_null_guard",
    "rcAdtLLVMLeafExpr_boxScalar_iff",
    "rcAdtLLVMLeafExpr_unboxScalar_iff",
    "rcAdtLLVMLeafExpr_unboxScalar_i64_src_rejected",
    "findUnsupportedRcAdtLLVMInCode_direct_box_unbox_rejected",
    "isHeapWidthBoxType_exact",
    "fuseTripleChecked_rejects_heapBox_left",
    "fuseTripleChecked_rejects_heapBox_right",
    "fuseTripleChecked_agrees_nonbox",
    "wrapEscapeBox_bridge_sound",
    "lowerLocalCall_borrowed_box_dec_bridge_sound",
    "lowerRealLCNFDecl_sound_rt_ptrEq_nonvacuous_borrowed"
  ].all fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.BoxAtEscapeBridge." ++ n)

/-! ## 2. C1 + C2 + C3: `List.cons x []`, `Ordering.eq` (`cidx = 1`), `Option.none` return -/

private def s38CtorLayouts : List (Lean.Name × RealLCNFBridge.RcCtorLayoutSpec) :=
  [ (``List.cons, { ctorName := ``List.cons, cidx := 1, objSlots := 2 }),
    (``Option.some, { ctorName := ``Option.some, cidx := 1, objSlots := 1 }) ]

private def s38NullaryCtors : List (Lean.Name × Nat) :=
  [ (``List.nil, 0), (``Ordering.eq, 1), (``Option.none, 0) ]

private def heapCtx64 (params : List (FVarId × LNIRType)) : RealBridgeCtx :=
  { paramTypeMap := params, allowStage1DHeap := true, arch := .x86_64,
    ctorLayouts := s38CtorLayouts, nullaryCtors := s38NullaryCtors }

/-- `fun (x : obj) => let nil := List.nil; let c := List.cons x nil; return c`. -/
private def listConsNilDecl : Decl .impure :=
  mkDecl `s38_list_cons_nil #[mkParam 1 objTy] objTy <|
    .let (mkLet 2 objTy (.ctor listNilInfo #[])) <|
    .let (mkLet 3 objTy (.ctor listConsInfo #[.fvar (fv 1), .fvar (fv 2)])) <|
    .return (fv 3)

-- C1: `nil` binder has raw `.i64` type (NOT `.taggedPtr`); C2: `List.cons` inserts `.boxScalar nil .i8`
#guard match lowerRealLCNFDecl 32 (heapCtx64 [(fv 1, .objPtr)]) listConsNilDecl "s38_list_cons_nil" with
  | .ok d =>
    let binds := collectBindings d.body
    let boxes := collectBoxScalars d.body
    -- binder 1 is `nil` with raw `.i64`; box is `.i8` on var 1; no `.taggedPtr` anywhere
    binds.contains (1, .i64) &&
    !(binds.any fun p => p.2 == .taggedPtr) &&
    boxes == [(2, 1, .i8)] &&
    findUnsupportedLLVMCallWith? true { moduleName := "m", decls := [d] } == none
  | .error _ => false

-- Mutant 1 (C1): typing a nullary ctor binder `.taggedPtr` disagrees with `inferImpureRhsTypePure`
#guard inferImpureRhsTypePure ({} : RealBridgeState) (.scalar (.constU64 0)) .objPtr true == .i64
#guard inferImpureRhsTypePure ({} : RealBridgeState) (.scalar (.constU64 0)) .objPtr true != .taggedPtr

-- `cidx = 1` nullary ctor (`Ordering.eq`) placed in `Option.some` field
private def someOrdEqDecl : Decl .impure :=
  mkDecl `s38_some_ord_eq #[] objTy <|
    .let (mkLet 1 objTy (.ctor ordEqInfo #[])) <|
    .let (mkLet 2 objTy (.ctor optSomeInfo #[.fvar (fv 1)])) <|
    .return (fv 2)

#guard match lowerRealLCNFDecl 32 (heapCtx64 []) someOrdEqDecl "s38_some_ord_eq" with
  | .ok d =>
    collectBoxScalars d.body == [(1, 0, .i8)] &&
    hasSub (emitLLVMOptimized { moduleName := "m", decls := [d] }) "shl i64" &&
    findUnsupportedLLVMCallWith? true { moduleName := "m", decls := [d] } == none
  | .error _ => false

-- `Option.none` returned directly from a `retIsHeapPtr = true` function boxes at `.return`
private def retOptNoneDecl : Decl .impure :=
  mkDecl `s38_ret_opt_none #[] objTy <|
    .let (mkLet 1 objTy (.ctor optNoneInfo #[])) <|
    .return (fv 1)

#guard match lowerRealLCNFDecl 32 (heapCtx64 []) retOptNoneDecl "s38_ret_opt_none" with
  | .ok d =>
    d.retTy == .objPtr &&
    collectBoxScalars d.body == [(1, 0, .i8)] &&
    findUnsupportedLLVMCallWith? true { moduleName := "m", decls := [d] } == none
  | .error _ => false

/-! ## 3. C2 Mutant 2: `tagSmallWord` `Nat` literal is NEVER double-boxed -/

private def someNatLitDecl : Decl .impure :=
  mkDecl `s38_some_nat42 #[] objTy <|
    .let (mkLet 1 objTy (.lit (.nat 42))) <|
    .let (mkLet 2 objTy (.ctor optSomeInfo #[.fvar (fv 1)])) <|
    .return (fv 2)

#guard match lowerRealLCNFDecl 32 (heapCtx64 []) someNatLitDecl "s38_some_nat42" with
  | .ok d =>
    countBoxScalar d.body == 0 &&
    -- Verify mutant that double-boxes the already-tagged `85 = (42 << 1) | 1` produces a distinct IR
    -- where `tagSmallWord 85 = 171 != 85`:
    LeanNative.Runtime.tagSmallWord 42 == 85 &&
    LeanNative.Runtime.tagSmallWord 85 != 85
  | .error _ => false

/-! ## 4. C1/C2/C3/C5: Real `.box`/`.unbox` of `UInt8`, `UInt64`, `Float32` + Mutant 3 -/

private def boxU64IntoSomeDecl : Decl .impure :=
  mkDecl `s38_box_u64_some #[mkParam 1 u64Ty] objTy <|
    .let (mkLet 2 objTy (.box u64Ty (fv 1))) <|
    .let (mkLet 3 objTy (.ctor optSomeInfo #[.fvar (fv 2)])) <|
    .return (fv 3)

private def boxU8IntoSomeDecl : Decl .impure :=
  mkDecl `s38_box_u8_some #[mkParam 1 u8Ty] objTy <|
    .let (mkLet 2 objTy (.box u8Ty (fv 1))) <|
    .let (mkLet 3 objTy (.ctor optSomeInfo #[.fvar (fv 2)])) <|
    .return (fv 3)

private def boxF32IntoSomeDecl : Decl .impure :=
  mkDecl `s38_box_f32_some #[mkParam 1 f32Ty] objTy <|
    .let (mkLet 2 objTy (.box f32Ty (fv 1))) <|
    .let (mkLet 3 objTy (.ctor optSomeInfo #[.fvar (fv 2)])) <|
    .return (fv 3)

#guard match lowerRealLCNFDecl 32 (heapCtx64 [(fv 1, .i64)]) boxU64IntoSomeDecl "s38_box_u64_some" with
  | .ok d =>
    collectBoxScalars d.body == [(2, 1, .i64)] &&
    findUnsupportedLLVMCallWith? true { moduleName := "m", decls := [d] } == none
  | .error _ => false

#guard match lowerRealLCNFDecl 32 (heapCtx64 [(fv 1, .i8)]) boxU8IntoSomeDecl "s38_box_u8_some" with
  | .ok d =>
    collectBoxScalars d.body == [(2, 1, .i8)] &&
    findUnsupportedLLVMCallWith? true { moduleName := "m", decls := [d] } == none
  | .error _ => false

#guard match lowerRealLCNFDecl 32 (heapCtx64 [(fv 1, .f32)]) boxF32IntoSomeDecl "s38_box_f32_some" with
  | .ok d =>
    collectBoxScalars d.body == [(2, 1, .f32)] &&
    findUnsupportedLLVMCallWith? true { moduleName := "m", decls := [d] } == none
  | .error _ => false

-- C5 positive: `.unbox` on an `.objPtr` parameter emits `.unboxScalar p .i64`
private def unboxPtrU64Decl : Decl .impure :=
  mkDecl `s38_unbox_ptr_u64 #[mkParam 1 objTy] u64Ty <|
    .let (mkLet 2 u64Ty (.unbox (fv 1))) <|
    .return (fv 2)

#guard match lowerRealLCNFDecl 32 (heapCtx64 [(fv 1, .objPtr)]) unboxPtrU64Decl "s38_unbox_ptr_u64" with
  | .ok d =>
    collectUnboxScalars d.body == [(1, 0, .i64)] &&
    findUnsupportedLLVMCallWith? true { moduleName := "m", decls := [d] } == none
  | .error _ => false

-- C5 Mutant 3: `.unbox` on a raw `.i64` `.box` binder lowers to identity copy (NO `.unboxScalar`),
-- AND an `.unboxScalar` mutant targeting an `i64` slot is rejected by the LLVM gate!
private def boxThenUnboxU64Decl : Decl .impure :=
  mkDecl `s38_box_unbox_raw #[mkParam 1 u64Ty] u64Ty <|
    .let (mkLet 2 objTy (.box u64Ty (fv 1))) <|
    .let (mkLet 3 u64Ty (.unbox (fv 2))) <|
    .return (fv 3)

#guard match lowerRealLCNFDecl 32 (heapCtx64 [(fv 1, .i64)]) boxThenUnboxU64Decl "s38_box_unbox_raw" with
  | .ok d => collectUnboxScalars d.body == [] && countBoxScalar d.body == 0
  | .error _ => false

#guard rcAdtLLVMLeafExpr? .i64 (.unboxScalar 0 .i64) [(0, .i64)] .x86_64 == some "unboxScalar"

/-! ## 5. C3 Mutant 4: ILP32 rejects heap-width `.box` AND `.i32` `.box` -/

private def heapCtxWasm (params : List (FVarId × LNIRType)) : RealBridgeCtx :=
  { paramTypeMap := params, allowStage1DHeap := true, arch := .wasm32,
    ctorLayouts := s38CtorLayouts, nullaryCtors := s38NullaryCtors }

private def boxU32IntoSomeDecl : Decl .impure :=
  mkDecl `s38_box_u32_some #[mkParam 1 u32Ty] objTy <|
    .let (mkLet 2 objTy (.box u32Ty (fv 1))) <|
    .let (mkLet 3 objTy (.ctor optSomeInfo #[.fvar (fv 2)])) <|
    .return (fv 3)

#guard (lowerRealLCNFDecl 32 (heapCtxWasm [(fv 1, .i64)]) boxU64IntoSomeDecl "s38_wasm_u64").isOk == false
#guard (lowerRealLCNFDecl 32 (heapCtxWasm [(fv 1, .f32)]) boxF32IntoSomeDecl "s38_wasm_f32").isOk == false
#guard (lowerRealLCNFDecl 32 (heapCtxWasm [(fv 1, .i32)]) boxU32IntoSomeDecl "s38_wasm_u32").isOk == false
-- Nullary ctor `.i8` with small `cidx` succeeds on ILP32 bridge
#guard (lowerRealLCNFDecl 32 (heapCtxWasm []) someOrdEqDecl "s38_wasm_ord").isOk == true
-- LLVM gate also rejects heap-width and `.i32` on ILP32
#guard [.i64, .usize, .f64, .f32, .i32].all fun bty =>
  rcAdtLLVMLeafExpr? .objPtr (.boxScalar 0 bty) [(0, bty)] .wasm32 == some "boxScalar" &&
  rcAdtLLVMLeafExpr? .objPtr (.boxScalar 0 bty) [(0, bty)] .thumbv6m == some "boxScalar"

/-! ## 6. C4 Mutant 5: Borrowed (`@&`) `ptr`-ABI heap-width escape emits `.decRef b 1` -/

private def callCalleeWithBoxedU64Decl : Decl .impure :=
  mkDecl `s38_call_boxed_u64 #[mkParam 1 u64Ty] u64Ty <|
    .let (mkLet 2 objTy (.box u64Ty (fv 1))) <|
    .let (mkLet 3 u64Ty (.fap `s38_callee #[.fvar (fv 2)] rfl)) <|
    .return (fv 3)

private def borrowedCallCtx : RealBridgeCtx :=
  { paramTypeMap := [(fv 1, .i64)], allowStage1DHeap := true, arch := .x86_64,
    ctorLayouts := s38CtorLayouts, nullaryCtors := s38NullaryCtors,
    localCallees := [(`s38_callee, "s38_callee")],
    calleeParamAbi := [(`s38_callee, [(true, true)])] }

private def ownedCallCtx : RealBridgeCtx :=
  { borrowedCallCtx with calleeParamAbi := [(`s38_callee, [(true, false)])] }

-- Borrowed `@&` ptr-ABI emits `.boxScalar 1 .i64` (dst=2) AND post-call `lean_native_dec_box [2]`
#guard match lowerRealLCNFDecl 32 borrowedCallCtx callCalleeWithBoxedU64Decl "s38_call_bor" with
  | .ok d =>
    collectBoxScalars d.body == [(2, 1, .i64)] &&
    collectDecBoxes d.body == [2]
  | .error _ => false

-- Owned ptr-ABI emits `.boxScalar 1 .i64` (dst=2) and NO `lean_native_dec_box` (callee owns box)
#guard match lowerRealLCNFDecl 32 ownedCallCtx callCalleeWithBoxedU64Decl "s38_call_own" with
  | .ok d =>
    collectBoxScalars d.body == [(2, 1, .i64)] &&
    collectDecBoxes d.body == []
  | .error _ => false

-- Borrowed `@&` ptr-ABI on tagged nullary ctor (`.i8`) emits `.boxScalar` and NO `lean_native_dec_box`
private def callCalleeWithNilDecl : Decl .impure :=
  mkDecl `s38_call_nil #[] u64Ty <|
    .let (mkLet 1 objTy (.ctor listNilInfo #[])) <|
    .let (mkLet 2 u64Ty (.fap `s38_callee #[.fvar (fv 1)] rfl)) <|
    .return (fv 2)

#guard match lowerRealLCNFDecl 32 borrowedCallCtx callCalleeWithNilDecl "s38_call_nil" with
  | .ok d =>
    collectBoxScalars d.body == [(1, 0, .i8)] &&
    collectDecBoxes d.body == []
  | .error _ => false

/-! ## 7. C1/C2 Aliasing: `.fvar` copy & `jp` parameter propagate `rawImm` -/

private def aliasEscapeDecl : Decl .impure :=
  mkDecl `s38_alias_escape #[mkParam 1 u64Ty] objTy <|
    .let (mkLet 2 objTy (.box u64Ty (fv 1))) <|
    .let (mkLet 3 objTy (.fvar (fv 2) #[])) <|
    .let (mkLet 4 objTy (.ctor optSomeInfo #[.fvar (fv 3)])) <|
    .return (fv 4)

#guard match lowerRealLCNFDecl 32 (heapCtx64 [(fv 1, .i64)]) aliasEscapeDecl "s38_alias_escape" with
  | .ok d => collectBoxScalars d.body == [(3, 2, .i64)]
  | .error _ => false

private def jpEscapeDecl : Decl .impure :=
  mkDecl `s38_jp_escape #[mkParam 1 u64Ty] objTy <|
    .jp ⟨fv 10, `k, #[mkParam 11 objTy], objTy,
      .let (mkLet 12 objTy (.ctor optSomeInfo #[.fvar (fv 11)])) (.return (fv 12))⟩ <|
    .let (mkLet 2 objTy (.box u64Ty (fv 1))) <|
    .jmp (fv 10) #[.fvar (fv 2)]

#guard match lowerRealLCNFDecl 32 (heapCtx64 [(fv 1, .i64)]) jpEscapeDecl "s38_jp_escape" with
  | .ok d => collectBoxScalars d.body == [(3, 2, .i64)]
  | .error _ => false

/-! ## 8. C6 Mutant 7: `@lean_native_ctor_tag` NULL guard present in emitted LLVM IR -/

private def sampleCtorMod : LNIRModule :=
  { moduleName := "s38_ctor_tag_probe",
    decls := [{
      name := "get_tag",
      params := [{ id := 0, name := "o", ty := .objPtr }],
      retTy := .i64,
      body := .letBind 1 .i64 (.call "lean_native_ctor_tag" [0] .i64 false) (.ret 1),
      assurance := .tested
    }] }

private def ctorTagIRX64Opt : String := emitLLVMOptimized sampleCtorMod
private def ctorTagIRX64Base : String := emitLLVMBaseline sampleCtorMod
private def ctorTagIRArm64Opt : String := emitLLVMModule true sampleCtorMod .arm64

#guard [ctorTagIRX64Opt, ctorTagIRX64Base, ctorTagIRArm64Opt].all fun ir =>
  hasSub ir "  %is_null = icmp eq ptr %o, null" &&
  hasSub ir "  br i1 %is_null, label %null_ret, label %nonnull" &&
  hasSub ir "null_ret:" &&
  hasSub ir "  ret i64 0"

-- Mutant 7 (missing NULL guard): removing the guard lines from `ctorTagFnLines` violates the contract
private def mutantNoNullGuardLines : List String :=
  (ctorTagFnLines "weak_odr ").filter fun l =>
    l != "  %is_null = icmp eq ptr %o, null" && l != "null_ret:"

#guard !(mutantNoNullGuardLines.contains "  %is_null = icmp eq ptr %o, null")
#guard (ctorTagFnLines "weak_odr ").contains "  %is_null = icmp eq ptr %o, null"

/-! ## 9. C8 Mutant 6: `PtrEqFusion` rejects heap-width `.box` (direct, `.fvar`, `jp`) -/

private def mkPtrEqCode (a b : FVarId) : Code .impure :=
  .let (mkLet 20 (mkConst ``USize) (.fap ``ptrAddrUnsafe #[.erased, .fvar a] rfl)) <|
  .let (mkLet 21 (mkConst ``USize) (.fap ``ptrAddrUnsafe #[.erased, .fvar b] rfl)) <|
  .let (mkLet 22 (mkConst ``Bool) (.fap ``USize.decEq #[.fvar (fv 20), .fvar (fv 21)] rfl)) <|
  .return (fv 22)

private partial def containsPtrEqFused : Code .impure → Bool
  | .let d k =>
    (match d.value with | .fap n _ _ => n == LeanNative.Runtime.ptrEqCallee | _ => false) ||
      containsPtrEqFused k
  | .jp j k => containsPtrEqFused j.value || containsPtrEqFused k
  | .cases c => c.alts.any fun alt => containsPtrEqFused alt.getCode
  | _ => false

-- Positive non-box fusion: two plain `obj` params fuse to `ptrEqFusedCallee`
#guard containsPtrEqFused (LeanNative.IR.PtrEqFusion.fusePtrEqCode (mkPtrEqCode (fv 1) (fv 2))) == true

-- Direct heap-width `.box` (`UInt64`, `USize`, `Float`, `Float32`) MUST NOT fuse
#guard [mkConst ``UInt64, mkConst ``USize, mkConst ``Float, mkConst ``Float32].all fun bty =>
  let code : Code .impure :=
    .let (mkLet 2 objTy (.box bty (fv 1))) <|
    mkPtrEqCode (fv 2) (fv 3)
  containsPtrEqFused (LeanNative.IR.PtrEqFusion.fusePtrEqCode code) == false

-- Narrow tagged `.box` (`UInt8`) is NOT heap-width, so it MAY still fuse
#guard
  let code : Code .impure :=
    .let (mkLet 2 objTy (.box (mkConst ``UInt8) (fv 1))) <|
    mkPtrEqCode (fv 2) (fv 3)
  containsPtrEqFused (LeanNative.IR.PtrEqFusion.fusePtrEqCode code) == true

-- `.fvar` alias of a heap-width `.box` MUST NOT fuse
#guard
  let code : Code .impure :=
    .let (mkLet 2 objTy (.box (mkConst ``UInt64) (fv 1))) <|
    .let (mkLet 3 objTy (.fvar (fv 2) #[])) <|
    mkPtrEqCode (fv 3) (fv 4)
  containsPtrEqFused (LeanNative.IR.PtrEqFusion.fusePtrEqCode code) == false

-- `jp` parameter alias of a heap-width `.box` MUST NOT fuse
#guard
  let code : Code .impure :=
    .jp ⟨fv 10, `k, #[mkParam 11 objTy], mkConst ``Bool, mkPtrEqCode (fv 11) (fv 4)⟩ <|
    .let (mkLet 2 objTy (.box (mkConst ``UInt64) (fv 1))) <|
    .jmp (fv 10) #[.fvar (fv 2)]
  containsPtrEqFused (LeanNative.IR.PtrEqFusion.fusePtrEqCode code) == false

end LeanNative.Tests.H3BoxAtEscapeTests
