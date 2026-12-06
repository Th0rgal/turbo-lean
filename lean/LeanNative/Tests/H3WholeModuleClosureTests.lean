import LeanNative.Proofs.H3.WholeModuleClosure

/-!
# H3.6 Executable Self-Tests for Whole-Module `FuncsRel` Closure (`H3WholeModuleClosureTests.lean`)

Runs compile-time `#guard` checks over the real `ConLeche.Kernel.Core` lifted witness
(`ConLeche.Expr.getAppFn` + `ConLeche.Expr.headIsProj`) and negative mutants M1–M5.
-/

namespace LeanNative.Tests.H3WholeModuleClosure

open LeanNative.IR.WholeModuleClosure
open LeanNative.Proofs.H3.WholeModuleClosure
open LeanNative.Semantics

-- Positive real con-leche witness: distinct per-entry RealBridgeCtx and recorded fuels (93 vs 97)
#guard checkHetModuleCallees conLecheCoreWitness == true
#guard checkHetClosedOver (fun _ => false) conLecheCoreWitness == true
#guard conLecheGetAppFnEntry.ctx.retIsHeapPtr != conLecheHeadIsProjEntry.ctx.retIsHeapPtr
#guard conLecheGetAppFnEntry.fuel != conLecheHeadIsProjEntry.fuel
#guard (lowerHetModule conLecheCoreWitness).isOk == true

-- Mutant M1: symbol mismatch rejected
#guard checkHetModuleCallees mutantM1Entries == false

-- Mutant M2: callee outside module rejected
#guard checkHetClosedOver (fun _ => false) mutantM2Entries == false

-- Mutant M3: builtin / runtime-shim / closure-shim namespace collisions rejected
#guard isSafeLocalSym "lean_native_ctor_tag" == false
#guard isSafeLocalSym "lean_native_rt_nat_add" == false
#guard isSafeLocalSym "lean_native_rt_apply_1" == false
#guard isSafeLocalSym "l_ConLeche_Expr_getAppFn" == true
#guard isSafeLocalSym "_lean_main" == true
#guard isSafeLocalSym "_lean_native_lib_foo" == true

-- Mutant M4: trusted pre-pass smuggling rejected
#guard checkHetModuleCallees mutantM4Entries == false
#guard (lowerHetModule mutantM4Entries).isOk == false

-- Mutant M5: fuel mismatch rejected
#guard match lowerHetModule conLecheCoreWitness with
  | .ok [d0, d1] =>
    checkHetLoweredMatchesFuels conLecheCoreWitness [d0, d1] == true &&
    checkHetLoweredMatchesFuels conLecheCoreWitness [{ d0 with fuel := 0 }, d1] == false
  | _ => false

end LeanNative.Tests.H3WholeModuleClosure
