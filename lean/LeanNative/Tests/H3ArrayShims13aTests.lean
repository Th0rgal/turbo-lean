import Lean.Compiler.LCNF.Main
import LeanNative.Backend.LLVM
import LeanNative.IR.RealLCNFBridge
import LeanNative.IR.RealLCNFSemantics
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.ArrayBridge

/-!
# H3.2-A3 (Slice 13a) bridge tests: remaining Array shims & `isExclusiveUnsafe`

Covers `Array.propagateMark`, `Array.markLinear`, `Array.toList`, `Array.mk`, and
`isExclusiveUnsafe` through `arrLCNFTable` + `erasedDropCallees`, killing mutants M1–M6:
- M1: `propagateMark` consumes `src` (owned instead of borrowed) → RC parity fails.
- M2: `markLinear` as plain identity on shared array → missing copy observed.
- M3: `toList` / `mk` round-trip & empty/non-empty element order & length parity.
- M4: `isExclusiveUnsafe` exclusive vs shared object parity.
- M5: `arrCallArityOk` rejects wrong arity (e.g. un-dropped erased arguments).
- M6: LLVM backend stays fail-closed on all five new shims.
-/

namespace LeanNative.Tests.H3ArrayShims13aTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics LeanNative.Runtime LeanNative.Proofs.H3.ArrayBridge

private def fv (n : Nat) : FVarId := { name := .num `_a3 n }

private def mkParam (id : Nat) (ty : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := fv id, binderName := .num `p id, type := ty, borrow := borrow }

private def mkLet (id : Nat) (ty : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv id, binderName := .num `x id, type := ty, value := v }

private def mkDecl (name : Name) (params : Array (Param .impure)) (ty : Expr)
    (body : Code .impure) : Decl .impure :=
  { name := name, levelParams := [], type := ty, params := params, value := .code body,
    inlineAttr? := none }

private def a3Names : List Name :=
  [``Array.propagateMark, ``Array.markLinear, ``Array.toList, ``Array.mk, ``isExclusiveUnsafe]

private def a3Ctx : RealBridgeCtx :=
  { arch := .x86_64
    allowStage1DHeap := true
    localCallees := a3Names.filterMap fun n => (arrRuntimeCalleeShim? n).map (n, ·)
    erasedDropCallees := a3Names
    calleeParamAbi := a3Names.filterMap fun n =>
      (arrSymOfLCNFName? n).map fun r =>
        (n, r.sig.args.map fun m => (match m with | .scalar _ => false | _ => true, m == .borrowed)) }

private def a3CtxNoDrop : RealBridgeCtx := { a3Ctx with erasedDropCallees := [] }

private def checkA3Parity (ctx : RealBridgeCtx) (decl : Decl .impure) (args : List Val)
    (st0 : HeapState) (ok : Val → HeapState → Bool) : Bool :=
  let funcsS := natArrCalleeSem? ctx.arch
  let funcsT := natArrBridgeFuncTable ctx.arch
  match lowerRealLCNFDecl 64 ctx decl, evalRealLCNFDecl 64 ctx decl args st0 funcsS with
  | .ok d, .ok (vs, stS) =>
    match evalDeclWith 64 funcsT d args st0 with
    | .ok (vt, stT) => vs == vt && stS == stT && ok vt stT
    | .error _ => false
  | _, _ => false

-- Theorem registration checks
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_nat_arr_a3"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.arrA3_lcnf"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.arrA3_shim"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.arrA3_sigs"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.arrA3_arity"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.arrA3_erased_arity_rejected"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.rt_propagateMark_shared_preserves"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.mutantPropagateMarkConsumeSrc_killed"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.mutantMarkLinearIdentity_killed"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.arrA3_toList_arrayMk_roundtrip"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.arrA3_isExclusiveObj_witness"

-- Table & prototype checks
#guard arrRuntimeCalleeShim? ``Array.propagateMark == some "lean_native_rt_array_propagate_mark"
#guard arrRuntimeCalleeShim? ``Array.markLinear == some "lean_native_rt_array_mark_linear"
#guard arrRuntimeCalleeShim? ``Array.toList == some "lean_native_rt_array_to_list"
#guard arrRuntimeCalleeShim? ``Array.mk == some "lean_native_rt_array_mk"
#guard arrRuntimeCalleeShim? ``isExclusiveUnsafe == some "lean_native_rt_is_exclusive_obj"
#guard ArrSym.propagateMark.sig == ⟨[.borrowed, .owned], .owned⟩
#guard ArrSym.markLinear.sig == ⟨[.owned], .owned⟩
#guard ArrSym.toList.sig == ⟨[.owned], .owned⟩
#guard ArrSym.arrayMk.sig == ⟨[.owned], .owned⟩
#guard ArrSym.isExclusiveObj.sig == ⟨[.borrowed], .scalar .u8⟩
#guard ArrSym.all.length == 21
#guard arrLCNFTable.length == 20

-- Synthetic LCNF declarations (with erased type arguments matching Lean 4 impure LCNF)
private def propMarkDecl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_a3_propagate_mark #[mkParam 1 obj true, mkParam 2 obj] obj <|
    .let (mkLet 3 obj (.fap ``Array.propagateMark #[.erased, .erased, .fvar (fv 1), .fvar (fv 2)] rfl)) <|
    .return (fv 3)

private def markLinDecl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_a3_mark_linear #[mkParam 1 obj] obj <|
    .let (mkLet 2 obj (.fap ``Array.markLinear #[.erased, .fvar (fv 1)] rfl)) <|
    .return (fv 2)

private def toListDecl : Decl .impure :=
  let obj := ImpureType.object
  let tobj := ImpureType.tobject
  mkDecl `test_a3_to_list #[mkParam 1 obj] tobj <|
    .let (mkLet 2 tobj (.fap ``Array.toList #[.erased, .fvar (fv 1)] rfl)) <|
    .return (fv 2)

private def arrayMkDecl : Decl .impure :=
  let obj := ImpureType.object
  let tobj := ImpureType.tobject
  mkDecl `test_a3_array_mk #[mkParam 1 tobj] obj <|
    .let (mkLet 2 obj (.fap ``Array.mk #[.erased, .fvar (fv 1)] rfl)) <|
    .return (fv 2)

private def roundTripDecl : Decl .impure :=
  let obj := ImpureType.object
  let tobj := ImpureType.tobject
  mkDecl `test_a3_roundtrip #[mkParam 1 obj] obj <|
    .let (mkLet 2 tobj (.fap ``Array.toList #[.erased, .fvar (fv 1)] rfl)) <|
    .let (mkLet 3 obj (.fap ``Array.mk #[.erased, .fvar (fv 2)] rfl)) <|
    .return (fv 3)

private def isExclDecl : Decl .impure :=
  let obj := ImpureType.object
  let u8 := ImpureType.uint8
  mkDecl `test_a3_is_excl #[mkParam 1 obj true] u8 <|
    .let (mkLet 2 u8 (.fap ``isExclusiveUnsafe #[.erased, .fvar (fv 1)] rfl)) <|
    .return (fv 2)

private def propMarkThenIsExclDecl : Decl .impure :=
  let obj := ImpureType.object
  let u8 := ImpureType.uint8
  mkDecl `test_a3_prop_mark_is_excl #[mkParam 1 obj true, mkParam 2 obj] u8 <|
    .let (mkLet 3 obj (.fap ``Array.propagateMark #[.erased, .erased, .fvar (fv 1), .fvar (fv 2)] rfl)) <|
    .let (mkLet 4 u8 (.fap ``isExclusiveUnsafe #[.erased, .fvar (fv 3)] rfl)) <|
    .return (fv 4)

-- Concrete heaps
private def tw (n : Nat) : Val := .u64 (tagSmallWord n)

private def pairHeap : HeapState :=
  let (_, st1) := HeapState.empty.allocArr [tw 10] 2
  let (_, st2) := st1.allocArr [tw 20, tw 30, tw 40] 4
  st2

private def emptyArrHeap : Nat × HeapState :=
  HeapState.empty.allocArr [] 0

private def sharedArrHeap : Nat × HeapState :=
  let (leaf, st1) := HeapState.empty.allocHeapCtor 0 [] []
  let (arrId, st2) := st1.allocArr [.objPtr leaf, tw 99] 4
  (arrId, st2.setObjRc arrId 2)

-- M1: `propagateMark` borrows `src` (never consumes it) and returns `dst` untouched
-- (`lean.h:1136-1139`), so shared `dst` stays shared (`isExclusiveUnsafe` still returns `0`).
private def pairSharedDstHeap : HeapState := pairHeap.setObjRc 2 2
#guard checkA3Parity a3Ctx propMarkDecl [.objPtr 1, .objPtr 2] pairHeap fun v st =>
  v == .objPtr 2 && st.getObjRefCount 1 == 1 && st.getObjRefCount 2 == 1
#guard checkA3Parity a3Ctx propMarkDecl [.objPtr 1, .objPtr 2] pairSharedDstHeap fun v st =>
  v == .objPtr 2 && st.getObjRefCount 1 == 1 && st.getObjRefCount 2 == 2 && st == pairSharedDstHeap
#guard checkA3Parity a3Ctx propMarkThenIsExclDecl [.objPtr 1, .objPtr 2] pairSharedDstHeap fun v st =>
  v == .u64 0 && st.getObjRefCount 1 == 1 && st.getObjRefCount 2 == 2
#guard rcAfter (ArrSym.propagateMark.sem .x86_64 [.objPtr 1, .objPtr 2] pairHeap) 1 == some 1
#guard rcAfter (mutantPropagateMarkConsumeSrc .x86_64 [.objPtr 1, .objPtr 2] pairHeap) 1 == some 0
#guard match ArrSym.propagateMark.sem .x86_64 [.objPtr 1, .objPtr 2] (pairHeap.setObjRc 1 0) with
  | .error (.useAfterFree 1) => true | _ => false
#guard match ArrSym.propagateMark.sem .x86_64 [.objPtr 1, .objPtr 2] (pairHeap.setObjRc 2 0) with
  | .error (.useAfterFree 2) => true | _ => false

-- M2: `markLinear` copies shared arrays (`lean_ensure_exclusive_array`); plain identity fails.
#guard checkA3Parity a3Ctx markLinDecl [.objPtr 2] pairHeap fun v st =>
  v == .objPtr 2 && st.getObjRefCount 2 == 1
#guard checkA3Parity a3Ctx markLinDecl [.objPtr sharedArrHeap.1] sharedArrHeap.2 fun v st =>
  match v with
  | .objPtr r =>
    r != sharedArrHeap.1 &&
      st.getObjRefCount r == 1 &&
      st.getObjRefCount sharedArrHeap.1 == 1 &&
      st.getObjRefCount 1 == 2 &&
      (st.readArr r).toOption == some ([.objPtr 1, tw 99], 4)
  | _ => false
#guard match mutantMarkLinearIdentity [.objPtr sharedArrHeap.1] sharedArrHeap.2 with
  | .ok (.objPtr r, _) => r == sharedArrHeap.1
  | _ => false

-- M3: `toList` / `mk` round-trip & empty/non-empty element order & length parity.
#guard checkA3Parity a3Ctx toListDecl [.objPtr emptyArrHeap.1] emptyArrHeap.2 fun v st =>
  v == listNilVal && st.getObjRefCount emptyArrHeap.1 == 0
#guard checkA3Parity a3Ctx arrayMkDecl [listNilVal] HeapState.empty fun v st =>
  match v with
  | .objPtr r => (st.readArr r).toOption == some ([], 0)
  | _ => false
#guard checkA3Parity a3Ctx roundTripDecl [.objPtr emptyArrHeap.1] emptyArrHeap.2 fun v st =>
  match v with
  | .objPtr r => (st.readArr r).toOption == some ([], 0) && st.getObjRefCount emptyArrHeap.1 == 0
  | _ => false
#guard checkA3Parity a3Ctx roundTripDecl [.objPtr 2] pairHeap fun v st =>
  match v with
  | .objPtr r =>
    (st.readArr r).toOption == some ([tw 20, tw 30, tw 40], 3) &&
      st.getObjRefCount 2 == 0 && st.getObjRefCount r == 1
  | _ => false
-- Shared array round-trip preserves the original array and increments element refcounts.
#guard checkA3Parity a3Ctx roundTripDecl [.objPtr sharedArrHeap.1] sharedArrHeap.2 fun v st =>
  match v with
  | .objPtr r =>
    r != sharedArrHeap.1 &&
      (st.readArr r).toOption == some ([.objPtr 1, tw 99], 2) &&
      (st.readArr sharedArrHeap.1).toOption == some ([.objPtr 1, tw 99], 4) &&
      st.getObjRefCount sharedArrHeap.1 == 1 &&
      st.getObjRefCount 1 == 2
  | _ => false

-- M4: `isExclusiveUnsafe` distinguishes exclusive (`1`) vs shared (`0`) without mutating heap.
#guard checkA3Parity a3Ctx isExclDecl [.objPtr 1] sharedArrHeap.2 fun v st =>
  v == .u64 1 && st == sharedArrHeap.2
#guard checkA3Parity a3Ctx isExclDecl [.objPtr sharedArrHeap.1] sharedArrHeap.2 fun v st =>
  v == .u64 0 && st == sharedArrHeap.2

-- M5: `arrCallArityOk` rejects un-dropped erased arguments & parity fails without drop.
#guard !arrCallArityOk ``Array.propagateMark 4
#guard !arrCallArityOk ``Array.propagateMark 1
#guard arrCallArityOk ``Array.propagateMark 2
#guard !arrCallArityOk ``Array.markLinear 2
#guard arrCallArityOk ``Array.markLinear 1
#guard !arrCallArityOk ``Array.toList 2
#guard arrCallArityOk ``Array.toList 1
#guard !arrCallArityOk ``Array.mk 2
#guard arrCallArityOk ``Array.mk 1
#guard !arrCallArityOk ``isExclusiveUnsafe 2
#guard arrCallArityOk ``isExclusiveUnsafe 1
#guard !checkA3Parity a3CtxNoDrop propMarkDecl [.objPtr 1, .objPtr 2] pairHeap fun _ _ => true
#guard !checkA3Parity a3CtxNoDrop isExclDecl [.objPtr 1] sharedArrHeap.2 fun _ _ => true

-- M6: LLVM emission stays fail-closed on all five new shims.
#guard [propMarkDecl, markLinDecl, toListDecl, arrayMkDecl, isExclDecl].all fun decl =>
  match lowerRealLCNFDecl 64 a3Ctx decl with
  | .ok d => (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] d).isSome
  | .error _ => false

end LeanNative.Tests.H3ArrayShims13aTests
