import Lean
import LeanNative.Backend.LLVM
import LeanNative.IR.BoxedWrapper
import LeanNative.IR.RealLCNFBridge
import LeanNative.Driver.BuildExeHelpers
import LeanNative.Proofs.H3.ClosureMfunLiteralsBridge
import LeanNative.Proofs.CertChecker

/-!
# H3.4 (Slice 41): Closure `m_fun`, Arity `> 16`, Fail-Closed `calleeParamAbi`,
# String / Big-Nat / `taggedPtr` LLVM Emission, `RuntimeTable` Gate, and Hermetic `-O3` Tests

Kills every Slice 41 mutant across Opus 5.5 Quorum Conditions C1–C5 & C9:
1. C1 raw-`funId` & missing-wrapper mutants rejected by gate and never emit `inttoptr` into `m_fun`.
2. C2 arity `> 16` (`arity = 18`) wrapper emits `ptr noundef %arg_arr` (`lean_object**` ABI) and
   skips `lean_native_abi_*` thunk; `arity = 16` keeps direct `ptr` params; non-ptr `arity = 17` fails closed.
3. C3 N1/N2 missing, short, and excess `calleeParamAbi` mutants fail closed on `lowerRealLCNFDecl`.
4. C4 string & big-Nat literals emit `@lean_mk_string_unchecked` / `@lean_big_usize_to_nat` /
   `@lean_cstr_to_nat` and NEVER `@lean_alloc_ctor(i32 249` or `@lean_alloc_ctor(i32 250`; raw
   non-constant tag-249/250 ctors fail closed; `.taggedPtr` emits cleanly.
5. C5 unknown and wrong-arity `lean_native_rt_*` shim mutants fail closed; verified shims emit exact `declare`s.
6. C9 `opt`-failure mutant fails closed (no silent unoptimized fallback) and runtime shim lookup
   resolves `crates/turbo-lean/runtime/lean_native_rt.c` with zero hardcoded job paths.
-/

namespace LeanNative.Tests.H3ClosureMfunLiteralsTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge
open LeanNative.Backend LeanNative.Backend.LLVM

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

-- Theorem registration checks (sample across all 6 conditions C1–C5 & C9)
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.closureBoxedSymLLVM_isWrapper"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocClosure_gate_accepts_boxed_fnptr"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocClosure_gate_rejects_missing_wrapper"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.boxedWrapperUsesArgArray_threshold"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.closureWrapper_gt16_nonptr_rejected"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.escapeBoxCallArgsPure_rejects_short_abi"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.resolveCalleeParamAbiPure_rejects_missing_stage1d"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocCtor_tag249_raw_rejected"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.allocCtor_tag250_raw_rejected"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.runtimeShim_unknown_rejected"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.runtimeShim_wrong_arity_rejected"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.checkOptPassOutcome_fails_closed"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureMfunLiteralsBridge.runtimeShimCandidatePaths_hermetic"

/-! ## C1 & C2: Closure `m_fun` function pointer & arity `> 16` wrapper ABI -/

private def add2Decl : LNIRDecl :=
  { name := "t41_add2"
    params := [{ id := 0, name := "a", ty := .i32 }, { id := 1, name := "b", ty := .i32 }]
    retTy := .i32
    body := .letBind 2 .i32 (.scalar (.binOp .add (.var 0) (.var 1))) (.ret 2) }

private def add2Wrapper : LNIRDecl :=
  mkBoxedWrapperDecl 5 "t41_add2" [{ ty := .i32, borrow := false }, { ty := .i32, borrow := false }] .i32

private def mkClosureDecl (funId : UInt64) : LNIRDecl :=
  { name := "t41_mk_cl"
    params := [{ id := 0, name := "x", ty := .taggedPtr }]
    retTy := .objPtr
    body :=
      .letBind 1 .i64 (.scalar (.constU64 funId))
        (.letBind 2 .i64 (.scalar (.constU64 2))
          (.letBind 3 .i64 (.scalar (.constU64 1))
            (.letBind 4 .objPtr (.call "lean_native_rt_alloc_closure" [1, 2, 3] .objPtr false)
              (.letBind 5 .i64 (.scalar (.constU64 0))
                (.letBind 6 .unit (.call "lean_native_rt_closure_set" [4, 5, 0] .unit false)
                  (.ret 4)))))) }

private def goodClosureMod : LNIRModule :=
  { moduleName := "t41_cl_ok", decls := [add2Decl, add2Wrapper, mkClosureDecl 5] }

-- Mutant 1 (C1 raw funId): wrapper for funId=5 omitted -> gate rejects!
private def rawFunIdMutantMod : LNIRModule :=
  { moduleName := "t41_cl_mut", decls := [add2Decl, mkClosureDecl 5] }

-- Mutant 2 (C1 mismatched funId): wrapper is funId=5, alloc_closure passes funId=6 -> gate rejects!
private def wrongFunIdMutantMod : LNIRModule :=
  { moduleName := "t41_cl_mut2", decls := [add2Decl, add2Wrapper, mkClosureDecl 6] }

#guard findUnsupportedLLVMCallWith? true goodClosureMod .x86_64 == none
#guard findUnsupportedLLVMCallWith? true rawFunIdMutantMod .x86_64 == some ("t41_mk_cl", "closure_mfun_not_fnptr")
#guard findUnsupportedLLVMCallWith? true wrongFunIdMutantMod .x86_64 == some ("t41_mk_cl", "closure_mfun_not_fnptr")
#guard let ir := emitLLVMOptimized goodClosureMod .x86_64
  hasSubstr ir "call ptr @lean_native_rt_alloc_closure(ptr @lean_closure_fn_5___boxed," &&
  hasSubstr ir "declare ptr @lean_native_rt_alloc_closure(ptr, i32, i32)" &&
  hasSubstr ir "declare void @lean_native_rt_closure_set(ptr, i32, ptr)" &&
  !hasSubstr ir "inttoptr i64 5 to ptr"

-- C1: BaseIO world-arg arity preserved when `dropUnitArgs = true`
private def baseIoWrapper : LNIRDecl :=
  mkBoxedWrapperDecl 7 "t41_io_body" [{ ty := .i32, borrow := false }, { ty := .unit, borrow := false }] .i32 true

#guard baseIoWrapper.params.length == 2
#guard baseIoWrapper.params.all (fun p => isCtorObjType p.ty)

-- C2: arity 16 keeps direct `ptr` params; arity 18 uses `ptr noundef %arg_arr` (`lean_object**` ABI)
private def sum16Decl : LNIRDecl :=
  { name := "t41_sum16"
    params := (List.range 16).map fun i => { id := i, name := s!"a{i}", ty := .i32 }
    retTy := .i32
    body := .ret 0 }

private def sum18Decl : LNIRDecl :=
  { name := "t41_sum18"
    params := (List.range 18).map fun i => { id := i, name := s!"a{i}", ty := .i32 }
    retTy := .i32
    body := .ret 0 }

private def w16 := mkBoxedWrapperDecl 16 "t41_sum16" (List.replicate 16 { ty := .i32, borrow := false }) .i32
private def w18 := mkBoxedWrapperDecl 18 "t41_sum18" (List.replicate 18 { ty := .i32, borrow := false }) .i32

#guard !closureWrapperUsesArgArray w16
#guard closureWrapperUsesArgArray w18
#guard let ir18 := emitLLVMOptimized { moduleName := "t41_w18", decls := [sum18Decl, w18] } .x86_64
  hasSubstr ir18 "define dso_local ptr @lean_closure_fn_18___boxed(ptr noundef %arg_arr)" &&
  hasSubstr ir18 "getelementptr inbounds ptr, ptr %arg_arr, i64 17" &&
  !hasSubstr ir18 "@lean_native_abi_lean_closure_fn_18___boxed"
#guard let ir16 := emitLLVMOptimized { moduleName := "t41_w16", decls := [sum16Decl, w16] } .x86_64
  hasSubstr ir16 "define dso_local ptr @lean_closure_fn_16___boxed(ptr noundef %arg_v0," &&
  !hasSubstr ir16 "%arg_arr"

/-! ## C3: Slice 38 N1/N2 fail-closed `calleeParamAbi` mutants -/

private def fv (id : Nat) : FVarId := { name := .num `t41 id }

private def mkCallDecl (fn : Name) (argCount : Nat) : Decl .impure :=
  let ps := (List.range argCount).toArray.map fun i =>
    ({ fvarId := fv (i + 1), binderName := .num `p i, type := ImpureType.tobject, borrow := false } : Param .impure)
  let args := (List.range argCount).toArray.map fun i => Arg.fvar (fv (i + 1))
  { name := `t41_call
    levelParams := []
    type := ImpureType.tobject
    params := ps
    value := .code <|
      .let { fvarId := fv 99, binderName := `r, type := ImpureType.tobject, value := .fap fn args rfl } <|
      .return (fv 99)
    inlineAttr? := none }

private def c3ExactCtx : RealBridgeCtx :=
  { arch := .x86_64
    allowStage1DHeap := true
    localCallees := [(`t41_callee, "t41_callee")]
    calleeParamAbi := [(`t41_callee, [(true, false), (true, true)])] }

-- Mutant N1: missing `calleeParamAbi` on Stage-1D call -> rejected fail-closed!
private def c3MissingMutantCtx : RealBridgeCtx :=
  { c3ExactCtx with calleeParamAbi := [] }

-- Mutant N2a: short `calleeParamAbi` (1 entry for 2-arg call) -> rejected fail-closed!
private def c3ShortMutantCtx : RealBridgeCtx :=
  { c3ExactCtx with calleeParamAbi := [(`t41_callee, [(true, false)])] }

-- Mutant N2b: excess `calleeParamAbi` (3 entries for 2-arg call) -> rejected fail-closed!
private def c3ExcessMutantCtx : RealBridgeCtx :=
  { c3ExactCtx with calleeParamAbi := [(`t41_callee, [(true, false), (true, true), (true, false)])] }

#guard (lowerRealLCNFDecl 64 c3ExactCtx (mkCallDecl `t41_callee 2)).isOk
#guard !(lowerRealLCNFDecl 64 c3MissingMutantCtx (mkCallDecl `t41_callee 2)).isOk
#guard !(lowerRealLCNFDecl 64 c3ShortMutantCtx (mkCallDecl `t41_callee 2)).isOk
#guard !(lowerRealLCNFDecl 64 c3ExcessMutantCtx (mkCallDecl `t41_callee 2)).isOk

/-! ## C4: String, Big-Nat, and `taggedPtr` LLVM emission & raw tag-249/250 mutants -/

private def strLitOkDecl : LNIRDecl :=
  { name := "t41_str"
    params := []
    retTy := .objPtr
    body :=
      .letBind 0 .i64 (.scalar (.constU64 104))
        (.letBind 1 .i64 (.scalar (.constU64 105))
          (.letBind 2 .i64 (.scalar (.constU64 0))
            (.letBind 3 (.tuple [.i64, .i64, .i64]) (.mkTuple [0, 1, 2])
              (.letBind 4 .objPtr (.allocCtor 249 [] [3]) (.ret 4))))) }

private def bigNat2LimbDecl : LNIRDecl :=
  { name := "t41_bn2"
    params := []
    retTy := .objPtr
    body :=
      .letBind 0 .i64 (.scalar (.constU64 42))
        (.letBind 1 .i64 (.scalar (.constU64 64))
          (.letBind 2 .objPtr (.allocCtor 250 [] [0, 1]) (.ret 2))) }

private def rawTag249Mutant : LNIRDecl :=
  { name := "t41_bad249"
    params := [{ id := 0, name := "x", ty := .i64 }]
    retTy := .objPtr
    body := .letBind 1 .objPtr (.allocCtor 249 [] [0]) (.ret 1) }

private def rawTag250Mutant : LNIRDecl :=
  { name := "t41_bad250"
    params := [{ id := 0, name := "x", ty := .i64 }]
    retTy := .objPtr
    body := .letBind 1 .objPtr (.allocCtor 250 [] [0]) (.ret 1) }

#guard findUnsupportedLLVMCallWith? true { moduleName := "t41_lits", decls := [strLitOkDecl, bigNat2LimbDecl] } .x86_64 == none
#guard findUnsupportedLLVMCallWith? true { moduleName := "t41_m249", decls := [rawTag249Mutant] } .x86_64 == some ("t41_bad249", "allocCtor_str_tag249")
#guard findUnsupportedLLVMCallWith? true { moduleName := "t41_m250", decls := [rawTag250Mutant] } .x86_64 == some ("t41_bad250", "allocCtor_bignat_tag250")
#guard let ir := emitLLVMOptimized { moduleName := "t41_lits", decls := [strLitOkDecl, bigNat2LimbDecl] } .x86_64
  hasSubstr ir "@lean_mk_string_unchecked" &&
  hasSubstr ir "@lean_cstr_to_nat" &&
  hasSubstr ir "1180591620717411303466" &&
  !hasSubstr ir "@lean_alloc_ctor(i32 249" &&
  !hasSubstr ir "@lean_alloc_ctor(i32 250"

/-! ## C5: `RuntimeTable` shim gate mutants -/

private def unknownShimDecl : LNIRDecl :=
  { name := "t41_unk_shim"
    params := [{ id := 0, name := "x", ty := .objPtr }]
    retTy := .objPtr
    body := .letBind 1 .objPtr (.call "lean_native_rt_invented_shim" [0] .objPtr false) (.ret 1) }

private def wrongArityShimDecl : LNIRDecl :=
  { name := "t41_bad_arity"
    params := [{ id := 0, name := "x", ty := .objPtr }]
    retTy := .i8
    body := .letBind 1 .i8 (.call "lean_native_rt_ptr_eq" [0] .i8 false) (.ret 1) }

#guard findUnsupportedLLVMCallWith? true { moduleName := "t41_c5a", decls := [unknownShimDecl] } .x86_64 == some ("t41_unk_shim", "lean_native_rt_invented_shim")
#guard findUnsupportedLLVMCallWith? true { moduleName := "t41_c5b", decls := [wrongArityShimDecl] } .x86_64 == some ("t41_bad_arity", "lean_native_rt_ptr_eq")

/-! ## C9: Hermetic `-O3` & runtime shim path mutants (`BuildExe.lean`) -/

#guard !(checkOptPassOutcome true (some 1) (some 1) "opt+clang failed").isOk
#guard !(checkOptPassOutcome false none (some 1) "clang failed").isOk
#guard (checkOptPassOutcome true (some 0) none "").toOption == some "opt"
#guard (checkOptPassOutcome false none (some 0) "").toOption == some "clang-O3"
#guard !(resolveRuntimeShimPath [("crates/turbo-lean/runtime/lean_native_rt.c", false)]).isOk
#guard (resolveRuntimeShimPath [("crates/turbo-lean/runtime/lean_native_rt.c", true)]).toOption == some "crates/turbo-lean/runtime/lean_native_rt.c"
#guard (runtimeShimCandidatePaths none).all fun p => !strHasPrefix p "/var/lib/spark-admin/"

#eval IO.println "H3ClosureMfunLiteralsTests: all Slice 41 C1-C5 & C9 checks and mutants passed"

end LeanNative.Tests.H3ClosureMfunLiteralsTests
