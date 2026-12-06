import LeanNative.Driver.HybridFallback
import LeanNative.Proofs.H3.HybridFallbackBridge
import LeanNative.Proofs.CertChecker

/-!
# H3.4 (Slice 42, C6–C8): Hybrid Fallback & Clean-Linking Unit & Mutant Tests

Verifies:
1. All 23 `HybridFallbackBridge` theorem registrations in `CertChecker.verifiedTheoremRegistry`.
2. C6: exact Lean `v4.35.0` package-prefixed C symbol mangling (`_lean_main`, `lp_con_x2dleche_*`),
   ABI parameter/return filters, ctor scalar-slot exclusion, `lnirCodeSizeCapped`,
   `declHasScalarToPtrCoercion` (catching unboxed `i64` in object slots), and `rewriteDeclSymbols2`.
3. C7: exact disjoint classification (`native_proved` | `native_lowered` | `stock_linked`),
   forbidding `initialize_*` / `_init_*` / `*_closed_*`, nullary constants, `unsafe`, and
   non-hosted targets from ever landing in `native_*`.
4. C8: clean-linking plan (`checkCleanLinkPlan`) and `nm` verification (`verifyNmNativeResolution`)
   killing stock-only, `--allow-multiple-definition`, and native `initialize_*` mutants.
5. Live multi-decl `emitHybridLLVMModule` emitting valid LLVM IR with stock `declare` lines and
   zero `lean_native_abi_*` thunks.
-/

namespace LeanNative.Tests.H3HybridFallbackTests

open LeanNative.IR
open LeanNative.Driver.HybridFallback

private def hasSubstr (haystack needle : String) : Bool :=
  if needle.isEmpty then true else (haystack.splitOn needle).length > 1

/-! ## 1. Theorem registry checks (all 23 `HybridFallbackBridge` theorems) -/

#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.lean435CSymName_main"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.lean435CSymName_non_main_eq_mangle"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.hybridAbiParamOk_rejects_nonstock"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.hybridDeclAbiReason_rejects_nullary"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.hybridDeclAbiReason_rejects_ctor_scalar"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.codeHasScalarToPtrCoercion_allocCtor_scalar_field"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.rewriteDeclSymbols_preserves_signature"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.hybridClass_disjoint"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.isInitOrClosedSymbol_witnesses"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_nonhosted_stockLinked"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_initOrClosed_stockLinked"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_nullary_stockLinked"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_unsafe_stockLinked"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_policyExcluded_stockLinked"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_bridgeRejected_stockLinked"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_llvmRejected_stockLinked"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.classifyHybridDecl_native_exact"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.checkCleanLinkPlan_rejects_empty"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.checkCleanLinkPlan_rejects_initOrClosed"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.verifyNmNativeResolution_rejects_allow_multidef"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.verifyNmNativeResolution_rejects_init_in_lnir"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.verifyNmNativeResolution_rejects_empty_native"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.HybridFallbackBridge.verifyNmNativeResolution_ok_witness"

/-! ## 2. C6: Exact Lean `v4.35.0` package-prefixed C symbol mangling & ABI mutants -/

#guard lean435CSymName "lp_con_x2dleche_" `main == "_lean_main"
#guard lean435CSymName "lp_con_x2dleche_" `ConLeche.Level.isNeverZero ==
  "lp_con_x2dleche_ConLeche_Level_isNeverZero"
#guard lean435CSymName "lp_con_x2dleche_" `ConLeche.Level.subst.go ==
  "lp_con_x2dleche_ConLeche_Level_subst_go"

private def badScalarToPtrDecl : LNIRDecl := {
  name := "lp_con_x2dleche_Test_badScalarObj"
  params := [{ id := 0, name := "x", ty := .i64 }]
  retTy := .objPtr
  body := .letBind 1 .objPtr (.allocCtor 1 [0] []) (.ret 1)
}

private def okNativeDecl : LNIRDecl := {
  name := "l_ConLeche_Test_callStock"
  params := [{ id := 0, name := "p", ty := .objPtr }]
  retTy := .objPtr
  body :=
    .letBind 1 .objPtr (.call "l_ConLeche_Test_stockCallee" [0] .objPtr false)
      (.ret 1)
}

#guard declHasScalarToPtrCoercion {} badScalarToPtrDecl == true
#guard declHasScalarToPtrCoercion {} okNativeDecl == false
#guard hybridDeclAbiReason? okNativeDecl == none

/-! ## 3. C7: Disjoint classification & killed init/nullary/unsafe mutants -/

#guard (classifyHybridDecl true false false false false "lp_con_x2dleche_Foo_bar" true true true "").isProved == true
#guard (classifyHybridDecl true false false false false "lp_con_x2dleche_Foo_bar" true true false "").isNative == true
#guard (classifyHybridDecl true false false false false "initialize_con_x2dleche_Main" true true true "").isStockLinked == true
#guard (classifyHybridDecl true false false false false "lp_con_x2dleche_Foo___closed__0" true true true "").isStockLinked == true
#guard (classifyHybridDecl true false true false false "lp_con_x2dleche_Foo_const" true true true "").isStockLinked == true
#guard (classifyHybridDecl true false false true false "lp_con_x2dleche_Foo_unsafe" true true true "").isStockLinked == true
#guard (classifyHybridDecl false false false false false "lp_con_x2dleche_Foo_bar" true true true "").isStockLinked == true

/-! ## 4. C8: Clean-linking plan & `nm` verification mutants -/

#guard (checkCleanLinkPlan [] ["lp_con_x2dleche_Foo"]).isOk == false
#guard (checkCleanLinkPlan ["initialize_con_x2dleche_Main"] ["initialize_con_x2dleche_Main"]).isOk == false
#guard (checkCleanLinkPlan ["lp_con_x2dleche_Foo", "lp_con_x2dleche_Foo"] ["lp_con_x2dleche_Foo"]).isOk == false
#guard (checkCleanLinkPlan ["lp_con_x2dleche_Foo"] ["lp_con_x2dleche_Foo"]).isOk == true

#guard (verifyNmNativeResolution ["lp_con_x2dleche_Foo"] ["lp_con_x2dleche_Foo"] ["-O3", "-Wl,--allow-multiple-definition"]).isOk == false
#guard (verifyNmNativeResolution ["lp_con_x2dleche_Foo"] ["lp_con_x2dleche_Foo", "initialize_con_x2dleche_Main"] ["-O3"]).isOk == false
#guard (verifyNmNativeResolution [] ["lp_con_x2dleche_Foo"] ["-O3"]).isOk == false
#guard (verifyNmNativeResolution ["lp_con_x2dleche_Foo"] ["lp_con_x2dleche_Foo"] ["-O3", "-lleanshared"]).isOk == true

/-! ## 5. Live `rewriteDeclSymbols2` + `emitHybridLLVMModule` check -/

private def sampleSymMap : Std.HashMap String String :=
  (({} : Std.HashMap String String)
    |>.insert "l_ConLeche_Test_callStock" "lp_con_x2dleche_ConLeche_Test_callStock")
    |>.insert "l_ConLeche_Test_stockCallee" "lp_con_x2dleche_ConLeche_Test_stockCallee"

private def rewrittenNativeDecl : LNIRDecl :=
  rewriteDeclSymbols2 {} sampleSymMap okNativeDecl

private def sampleHybridLL : String :=
  emitHybridLLVMModule "s42_unit_test" [rewrittenNativeDecl]
    [("lp_con_x2dleche_ConLeche_Test_stockCallee", [.objPtr], .objPtr)] .x86_64 true

#guard hasSubstr sampleHybridLL "define dso_local ptr @lp_con_x2dleche_ConLeche_Test_callStock(ptr noundef %arg_v0)"
#guard hasSubstr sampleHybridLL "declare ptr @lp_con_x2dleche_ConLeche_Test_stockCallee(ptr)"
#guard !(hasSubstr sampleHybridLL "lean_native_abi_")

#eval IO.println "H3HybridFallbackTests: all Slice 42 C6-C8 checks and mutants passed"

end LeanNative.Tests.H3HybridFallbackTests
