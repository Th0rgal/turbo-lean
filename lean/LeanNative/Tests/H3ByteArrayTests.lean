import Lean.Compiler.LCNF.Main
import LeanNative.Backend.LLVM
import LeanNative.IR.RealLCNFBridge
import LeanNative.IR.RealLCNFSemantics
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.ByteArrayBridge
import LeanNative.IR.Bridge

/-!
# H3.2-BA (Slice 18) bridge tests: `ByteArray` read shims

Covers `ByteArray.size`, `.get` (`lean_byte_array_fget`), `.uget` and `.usize` through
`baLCNFTable` + `erasedDropCallees`, and kills the quorum mutants:
- M1: `size` returns the raw `m_size` instead of `lean_box(m_size)`.
- M2: an out-of-bounds `get` returns `0` (`get!`), or `get` reads at `idx + 1`.
- M3: `get` forwards `lean_byte_array_get` (`get!`), or an argument is owned instead of borrowed.
- M4: `byteBufWF` is removed (a `FloatArray` word buffer is read as bytes).
- M5: a big `Nat` index (heap object) is accepted.
- M6: a `ByteArray` shim shadows the `.sarrayLen`/`.sarrayGet` slice intrinsics.
The `Stage 1B` external-call rejection of non-admitted calls stays fail-closed.
-/

namespace LeanNative.Tests.H3ByteArrayTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics LeanNative.Runtime LeanNative.Proofs.H3.ArrayBridge
open LeanNative.Proofs.H3.ByteArrayBridge

private def fv (n : Nat) : FVarId := { name := .num `_ba n }

private def mkParam (id : Nat) (ty : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := fv id, binderName := .num `p id, type := ty, borrow := borrow }

private def mkLet (id : Nat) (ty : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv id, binderName := .num `x id, type := ty, value := v }

private def mkDecl (name : Name) (params : Array (Param .impure)) (ty : Expr)
    (body : Code .impure) : Decl .impure :=
  { name := name, levelParams := [], type := ty, params := params, value := .code body,
    inlineAttr? := none }

private def baNames : List Name := baLCNFTable.map Prod.fst

private def baCtx : RealBridgeCtx :=
  { arch := .x86_64
    allowStage1DHeap := true
    localCallees := baNames.filterMap fun n => (baRuntimeCalleeShim? n).map (n, ·)
    erasedDropCallees := baNames
    calleeParamAbi := baNames.filterMap fun n =>
      (baSymOfLCNFName? n).map fun r =>
        (n, r.sig.args.map fun m => (match m with | .scalar _ => false | _ => true, m == .borrowed)) }

private def baCtxNoDrop : RealBridgeCtx := { baCtx with erasedDropCallees := [] }

private def checkBaParity (ctx : RealBridgeCtx) (decl : Decl .impure) (args : List Val)
    (st0 : HeapState) (ok : Val → HeapState → Bool) : Bool :=
  let funcsS := natArrBaCalleeSem? ctx.arch
  let funcsT := natArrBaBridgeFuncTable ctx.arch
  match lowerRealLCNFDecl 64 ctx decl, evalRealLCNFDecl 64 ctx decl args st0 funcsS with
  | .ok d, .ok (vs, stS) =>
    match evalDeclWith 64 funcsT d args st0 with
    | .ok (vt, stT) => vs == vt && stS == stT && ok vt stT
    | .error _ => false
  | _, _ => false

/-- The source evaluation fails (fail-closed) and the lowering succeeds. -/
private def srcErrors (ctx : RealBridgeCtx) (decl : Decl .impure) (args : List Val) (st0 : HeapState) : Bool :=
  match lowerRealLCNFDecl 64 ctx decl, evalRealLCNFDecl 64 ctx decl args st0 (natArrBaCalleeSem? ctx.arch) with
  | .ok _, .error _ => true
  | _, _ => false

-- Theorem registration checks
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ByteArrayBridge.funcsRel_ba"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ByteArrayBridge.lowerRealLCNFDecl_sound_nat_arr_ba"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ByteArrayBridge.lowerRealLCNFDecl_sound_lib_rt_ba"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ByteArrayBridge.baSize_spec"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ByteArrayBridge.baGet_spec"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ByteArrayBridge.ba_pure"

-- Table & prototype checks (M3)
#guard baRuntimeCalleeShim? ``ByteArray.size == some "lean_native_rt_byte_array_size"
#guard baRuntimeCalleeShim? ``ByteArray.get == some "lean_native_rt_byte_array_fget"
#guard baRuntimeCalleeShim? ``ByteArray.uget == some "lean_native_rt_byte_array_uget"
#guard baRuntimeCalleeShim? ``ByteArray.usize == some "lean_native_rt_sarray_size"
#guard baRuntimeCalleeShim? ``ByteArray.get! == none
#guard baRuntimeCalleeShim? ``ByteArray.set! == none
#guard baRuntimeCalleeShim? ``FloatArray.usize == none
#guard BaSym.fget.sym == "lean_byte_array_fget"
#guard BaSym.all.all fun r => r.sym != "lean_byte_array_get"
#guard BaSym.all.all fun r => !r.sig.args.contains .owned
#guard BaSym.fget.cDef ==
  "LEAN_EXPORT uint8_t lean_native_rt_byte_array_fget(b_lean_obj_arg a0, b_lean_obj_arg a1) " ++
    "{ return lean_byte_array_fget(a0, a1); }"
#guard BaSym.all.all fun r => !LeanNative.Semantics.builtinCallNames.contains r.shim
#guard BaSym.all.all fun r => (arrRuntimeCalleeShim? ``ByteArray.size).isNone && (ArrSym.ofSym? r.sym).isNone
#guard BaSym.all.all fun r => (natArrBridgeFuncTable .x86_64 r.shim).isNone
#guard (byteArrayRuntimeTable .x86_64 "lean_byte_array_fget").isSome
#guard (byteArrayRuntimeTable .x86_64 "lean_byte_array_get").isNone
#guard inInitRuntimeTable "lean_byte_array_size" && inInitRuntimeTable "lean_sarray_size"
#guard (BaSym.ofSym? "lean_byte_array_get").isNone && (BaSym.ofSym? "lean_byte_array_data").isNone

-- Concrete heaps: buffer 1 holds bytes, buffer 2 holds one `FloatArray` word (`1.0`).
private def tw (n : Nat) : Val := .u64 (tagSmallWord n)

private def byteHeap : HeapState :=
  { buffers := [ { id := 1, exclusive := true, data := #[7, 200, 255] }
               , { id := 2, exclusive := true, data := #[0x3FF0000000000000] } ]
    nextId := 3 }

-- Synthetic LCNF declarations over a borrowed boxed `ByteArray` (`lean_object *`).
private def obj : Expr := ImpureType.object

private def sizeDecl : Decl .impure :=
  mkDecl `test_ba_size #[mkParam 1 obj true] obj <|
    .let (mkLet 2 obj (.fap ``ByteArray.size #[.fvar (fv 1)] rfl)) <| .return (fv 2)

private def getDecl : Decl .impure :=
  mkDecl `test_ba_get #[mkParam 1 obj true, mkParam 2 obj true] ImpureType.uint8 <|
    .let (mkLet 3 ImpureType.uint8 (.fap ``ByteArray.get #[.fvar (fv 1), .fvar (fv 2), .erased] rfl)) <|
    .return (fv 3)

private def ugetDecl : Decl .impure :=
  mkDecl `test_ba_uget #[mkParam 1 obj true, mkParam 2 ImpureType.usize] ImpureType.uint8 <|
    .let (mkLet 3 ImpureType.uint8 (.fap ``ByteArray.uget #[.fvar (fv 1), .fvar (fv 2), .erased] rfl)) <|
    .return (fv 3)

private def usizeDecl : Decl .impure :=
  mkDecl `test_ba_usize #[mkParam 1 obj true] ImpureType.usize <|
    .let (mkLet 2 ImpureType.usize (.fap ``ByteArray.usize #[.fvar (fv 1)] rfl)) <| .return (fv 2)

-- Bridge parity: every read is reproduced by its lowered call and leaves the heap unchanged (I3).
#guard checkBaParity baCtx sizeDecl [.sarrayId 1] byteHeap fun v st => v == tw 3 && st == byteHeap
#guard checkBaParity baCtx getDecl [.sarrayId 1, tw 1] byteHeap fun v st => v == .u64 200 && st == byteHeap
#guard checkBaParity baCtx getDecl [.sarrayId 1, tw 2] byteHeap fun v st => v == .u64 255 && st == byteHeap
#guard checkBaParity baCtx ugetDecl [.sarrayId 1, .u64 0] byteHeap fun v st => v == .u64 7 && st == byteHeap
#guard checkBaParity baCtx usizeDecl [.sarrayId 1] byteHeap fun v st => v == .u64 3 && st == byteHeap

-- M1: `size` is boxed; a raw-size mutant gives `3`, not `lean_box(3)`.
private def mutSizeRaw (args : List Val) (st : HeapState) : Except UBError (Val × HeapState) :=
  match args with
  | [a] => (readBytes st a).map fun d => (.u64 d.size.toUInt64, st)
  | _ => .error (.typeError "bad")
#guard match BaSym.size.sem .x86_64 [.sarrayId 1] byteHeap with | .ok (v, _) => v == tw 3 | _ => false
#guard match mutSizeRaw [.sarrayId 1] byteHeap with | .ok (v, _) => v != tw 3 | _ => false

-- M2: out of bounds is an error (never `get!`'s `0`); the index is not shifted.
#guard srcErrors baCtx getDecl [.sarrayId 1, tw 3] byteHeap
#guard srcErrors baCtx ugetDecl [.sarrayId 1, .u64 3] byteHeap
#guard match BaSym.fget.sem .x86_64 [.sarrayId 1, tw 3] byteHeap with
  | .error (.outOfBounds 3 3) => true | _ => false
private def mutGetShift (args : List Val) (st : HeapState) : Except UBError (Val × HeapState) :=
  match args with
  | [a, i] => (readBytes st a).bind fun d =>
    match idxOf .x86_64 i with
    | some n => .ok (.u64 (d.getD (n + 1) 0), st)
    | none => .error (.typeError "bad")
  | _ => .error (.typeError "bad")
#guard match mutGetShift [.sarrayId 1, tw 0] byteHeap with | .ok (v, _) => v != .u64 7 | _ => false
#guard match mutGetShift [.sarrayId 1, tw 3] byteHeap with | .ok _ => true | _ => false

-- M4: a `FloatArray` word buffer is not a byte buffer.
#guard srcErrors baCtx sizeDecl [.sarrayId 2] byteHeap
#guard srcErrors baCtx getDecl [.sarrayId 2, tw 0] byteHeap
#guard match readBytes byteHeap (.sarrayId 2) with | .error (.typeError _) => true | _ => false
-- A freed buffer is a use after free; a non-array value is a type error.
#guard match readBytes byteHeap (.sarrayId 9) with | .error (.useAfterFree 9) => true | _ => false
#guard match readBytes byteHeap (.objPtr 1) with | .error (.typeError _) => true | _ => false

-- M5: a big `Nat` index (heap object) or an untagged word is rejected.
#guard srcErrors baCtx getDecl [.sarrayId 1, .objPtr 5] byteHeap
#guard match BaSym.fget.sem .x86_64 [.sarrayId 1, .u64 2] byteHeap with | .error _ => true | _ => false

-- Arity gate: un-dropped erased proof arguments fail closed.
#guard !baCallArityOk ``ByteArray.get 3 && baCallArityOk ``ByteArray.get 2
#guard !baCallArityOk ``ByteArray.uget 3 && baCallArityOk ``ByteArray.uget 2
#guard !baCallArityOk ``ByteArray.size 2 && baCallArityOk ``ByteArray.size 1
#guard !checkBaParity baCtxNoDrop getDecl [.sarrayId 1, tw 1] byteHeap fun _ _ => true

-- M6: with a `.sarray .i8` slice parameter and no `ByteArray` local callee (the context builder
-- registers none when a slice type is in scope), `usize`/`uget` lower to the zero-copy intrinsics.
private def sliceTy : Expr := mkConst ``ByteArray
private def sliceCtx : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true, paramTypeMap := [(fv 1, .sarray .i8)] }
private def sliceUsizeDecl : Decl .impure :=
  mkDecl `test_ba_slice_usize #[mkParam 1 sliceTy true] ImpureType.usize <|
    .let (mkLet 2 ImpureType.usize (.fap ``ByteArray.usize #[.fvar (fv 1)] rfl)) <| .return (fv 2)
private def lowersToSliceLen (ctx : RealBridgeCtx) : Bool :=
  match lowerRealLCNFDecl 64 ctx sliceUsizeDecl with
  | .ok d => (toString (repr d)).contains "sarrayLen"
  | .error _ => false
#guard lowersToSliceLen sliceCtx
#guard !lowersToSliceLen { sliceCtx with localCallees := baCtx.localCallees }
#guard BaSym.all.all fun r => r.shim != "sarrayLen" && r.shim != "sarrayGet"

-- Fail-closed regression: a non-admitted `ByteArray` call (`get!`) stays a Stage 1B rejection.
private def getBangDecl : Decl .impure :=
  mkDecl `test_ba_get_bang #[mkParam 1 obj true, mkParam 2 obj true] ImpureType.uint8 <|
    .let (mkLet 3 ImpureType.uint8 (.fap ``ByteArray.get! #[.fvar (fv 1), .fvar (fv 2)] rfl)) <|
    .return (fv 3)
#guard match lowerRealLCNFDecl 64 baCtx getBangDecl with
  | .error e => e.contains "[lean-native] Unsupported" | .ok _ => false
-- A non-admitted call on scalar arguments reaches the Stage 1B external-call throw itself.
private def extDecl : Decl .impure :=
  mkDecl `test_ba_ext #[mkParam 1 ImpureType.usize] ImpureType.uint8 <|
    .let (mkLet 2 ImpureType.uint8 (.fap ``ByteArray.get! #[.fvar (fv 1)] rfl)) <| .return (fv 2)
#guard match lowerRealLCNFDecl 64 baCtx extDecl with
  | .error e => e.contains "Unsupported external or non-scalar call `ByteArray.get!` in Stage 1B" | .ok _ => false

-- The LLVM backend stays fail-closed on the new shims (forwarders are C-only).
#guard [sizeDecl, getDecl, ugetDecl, usizeDecl].all fun decl =>
  match lowerRealLCNFDecl 64 baCtx decl with
  | .ok d => (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] d).isSome
  | .error _ => false

/-! ## End to end: compiled declarations through `buildRealBridgeCtxM` -/

/-- A boxed `ByteArray` (inside an `Option`, never a slice parameter): `size` calls its shim. -/
def optSize (o : Option ByteArray) : Nat := match o with
  | some b => b.size
  | none => 0

/-- `get` (with its erased proof dropped) calls the `fget` shim. -/
def optGet (o : Option ByteArray) : UInt8 := match o with
  | some b => if h : 0 < b.size then b.get 0 h else 0
  | none => 0

/-- `usize` on a boxed `ByteArray` calls the `lean_sarray_size` shim. -/
def optUsize (o : Option ByteArray) : USize := match o with
  | some b => b.usize
  | none => 0

/-- I2: a `ByteArray` slice parameter keeps the zero-copy `.sarrayLen` intrinsic. -/
def sliceLen (b : ByteArray) : USize := b.usize

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3ByteArrayTests: {msg}"

private def lowerReal (n : Name) : CoreM String := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  pure (toString (repr (← ingestImpureDeclViaReal d #[n, n ++ `_redArg] .x86_64 true false)))

#eval show CoreM Unit from do
  let r ← lowerReal ``optSize
  expect (r.contains "lean_native_rt_byte_array_size") "optSize calls the size shim"
  let r ← lowerReal ``optGet
  expect (r.contains "lean_native_rt_byte_array_fget" && r.contains "lean_native_rt_byte_array_size")
    "optGet calls the fget and size shims"
  let r ← lowerReal ``optUsize
  expect (r.contains "lean_native_rt_sarray_size") "optUsize calls the usize shim"
  let r ← lowerReal ``sliceLen
  expect (r.contains "sarrayLen" && !r.contains "lean_native_rt_") "sliceLen keeps the slice intrinsic"

end LeanNative.Tests.H3ByteArrayTests
