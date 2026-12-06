import LeanNative.Driver.HybridFallback

/-!
# H3.4 (Slice 42, C6–C8): Hybrid Native/Stock Classification, v4.35.0 Symbol Mangling,
# and Clean Linking Verification Proofs

Mechanized proofs for Opus 5.5 Conditions C6–C8:
1. **C6**: Exact `v4.35.0` package-prefixed C symbol mangling (`_lean_main`, `lp_con_x2dleche_*`),
   exact parameter/return C ABI compatibility filter (rejecting omitted `.unit`, `.f32`, `.tuple`),
   ctor scalar-slot exclusion across the native↔stock boundary, and signature preservation under
   `rewriteDeclSymbols`.
2. **C7**: Exact disjoint 3-way partition (`native_proved` | `native_lowered` | `stock_linked`),
   hosted-only admission, fail-closed `stock_linked` accounting for `initialize_*`/`_init_*`/
   `*_closed_*`, nullary constants, `unsafe` declarations, policy exclusions, bridge rejections,
   and LLVM gate rejections (`stock_linked` is NEVER counted as native or proved).
3. **C8**: Clean-linking plan and `nm` symbol-resolution receipt reject empty native symbol sets
   (stock-only mutant), any `--allow-multiple-definition` linker flag, and any native
   `initialize_*` / `_init_*` / `*_closed_*` definition.
-/

namespace LeanNative.Proofs.H3.HybridFallbackBridge

open LeanNative.IR
open LeanNative.Driver.HybridFallback

/-! ## C6: Symbol mangling & native↔stock ABI parity -/

/-- C6: `main` always mangles to `_lean_main` regardless of package prefix. -/
theorem lean435CSymName_main (pkgPrefix : String) :
    lean435CSymName pkgPrefix `main = "_lean_main" := by
  rfl

/-- C6: any non-`main` declaration mangles via `Lean.Name.mangle` with the exact package prefix. -/
theorem lean435CSymName_non_main_eq_mangle (pkgPrefix : String) (n : Lean.Name)
    (hne : n ≠ `main) :
    lean435CSymName pkgPrefix n = n.mangle pkgPrefix := by
  unfold lean435CSymName
  simp [hne]

/-- C6: `hybridAbiParamOk` rejects omitted `.unit` (`lcErased`/`lcVoid`), `.f32`, and `.tuple`. -/
theorem hybridAbiParamOk_rejects_nonstock :
    hybridAbiParamOk .unit = false ∧
    hybridAbiParamOk .f32 = false ∧
    hybridAbiParamOk (.tuple [.i64]) = false ∧
    hybridAbiParamOk .objPtr = true ∧
    hybridAbiParamOk .taggedPtr = true ∧
    hybridAbiParamOk .i8 = true := by
  decide

/-- C6: nullary declarations (`params = []`) are rejected by `hybridDeclAbiReason?`. -/
theorem hybridDeclAbiReason_rejects_nullary (d : LNIRDecl) (h : d.params = []) :
    hybridDeclAbiReason? d = some "nullary_constant" := by
  unfold hybridDeclAbiReason?
  simp [h]

/-- C6: constructors with scalar fields (`tag ≤ 243`) and `ctorGetScalar` are excluded from
    hybrid native replacement (`some "ctor_scalar_layout_abi"`). -/
theorem hybridDeclAbiReason_rejects_ctor_scalar :
    let dAlloc : LNIRDecl := {
      name := "d_alloc_sc"
      params := [{ id := 0, name := "x", ty := .i64 }]
      retTy := .objPtr
      body := .letBind 1 .objPtr (.allocCtor 0 [] [0]) (.ret 1)
    }
    let dGet : LNIRDecl := {
      name := "d_get_sc"
      params := [{ id := 0, name := "p", ty := .objPtr }]
      retTy := .i64
      body := .letBind 1 .i64 (.ctorGetScalar 0 0 .i8) (.ret 1)
    }
    hybridDeclAbiReason? dAlloc = some "ctor_scalar_layout_abi" ∧
    hybridDeclAbiReason? dGet = some "ctor_scalar_layout_abi" := by
  decide

/-- C6: `codeHasScalarToPtrCoercion` catches any `allocCtor` storing a raw scalar `i64` variable
    in an object field (preventing unboxed nullary `0` from turning into `NULL` across the
    native↔stock boundary). -/
theorem codeHasScalarToPtrCoercion_allocCtor_scalar_field
    (varTys : Std.HashMap VarId LNIRType)
    (sigMap : Std.HashMap String (List LNIRType × LNIRType))
    (retIsPtr : Bool) (dst : VarId) (dstTy : LNIRType) (tag : Nat)
    (v : VarId) (k : LNIRCode) (hv : varTys.getD v .i64 = .i64) :
    codeHasScalarToPtrCoercion varTys sigMap retIsPtr
      (.letBind dst dstTy (.allocCtor tag [v] []) k) = true := by
  simp [codeHasScalarToPtrCoercion, hv, isRealObjPtrType]

/-- C6: `rewriteDeclSymbols` preserves parameter types, parameter count, and return type. -/
theorem rewriteDeclSymbols_preserves_signature (m : Std.HashMap String String) (d : LNIRDecl) :
    (rewriteDeclSymbols m d).params = d.params ∧
    (rewriteDeclSymbols m d).retTy = d.retTy := by
  simp [rewriteDeclSymbols]

/-! ## C7: Disjoint 3-way classification & fail-closed `stock_linked` accounting -/

/-- C7: exact disjointness of `native_proved`, `native_lowered`, and `stock_linked`:
    `stock_linked` is NEVER counted as native or proved, and `isNative ↔ !isStockLinked`. -/
theorem hybridClass_disjoint (c : HybridClass) :
    (c.isProved = true → c.isNative = true ∧ c.isStockLinked = false) ∧
    (c.isStockLinked = true → c.isNative = false ∧ c.isProved = false) ∧
    (c.isNative = true ↔ c.isStockLinked = false) := by
  cases c with
  | nativeProved =>
    simp [HybridClass.isProved, HybridClass.isNative, HybridClass.isStockLinked]
  | nativeLowered =>
    simp [HybridClass.isProved, HybridClass.isNative, HybridClass.isStockLinked]
  | stockLinked r =>
    simp [HybridClass.isProved, HybridClass.isNative, HybridClass.isStockLinked]

/-- C7 & C8: `isInitOrClosedSymbol` catches `initialize_*`, `runtime_initialize_*`,
    `meta_initialize_*`, `_init_l_*`, `_init_lp_*`, and `*_closed_*`, while admitting ordinary
    `lp_con_x2dleche_*` functions. -/
theorem isInitOrClosedSymbol_witnesses :
    isInitOrClosedSymbol "initialize_con_x2dleche_Main" = true ∧
    isInitOrClosedSymbol "runtime_initialize_con_x2dleche_Main" = true ∧
    isInitOrClosedSymbol "meta_initialize_con_x2dleche_Main" = true ∧
    isInitOrClosedSymbol "_init_l_foo" = true ∧
    isInitOrClosedSymbol "_init_lp_con_x2dleche_bar" = true ∧
    isInitOrClosedSymbol "lp_con_x2dleche_ConLeche_Level_rest___closed__0" = true ∧
    isInitOrClosedSymbol "lp_con_x2dleche_ConLeche_Level_isNeverZero" = false := by
  decide

/-- C7: non-hosted targets always classify every declaration as `stock_linked`. -/
theorem classifyHybridDecl_nonhosted_stockLinked (isAux isNullary isUnsafe isPol : Bool)
    (cSym : String) (lOk gOk pTier : Bool) (r : String) :
    classifyHybridDecl false isAux isNullary isUnsafe isPol cSym lOk gOk pTier r =
      .stockLinked "non_hosted_target" := by
  simp [classifyHybridDecl, stockOnlyReason?]

/-- C7 & C8: any `initialize_*` / `_init_*` / `*_closed_*` symbol ALWAYS classifies as
    `stock_linked` (never native, never proved). -/
theorem classifyHybridDecl_initOrClosed_stockLinked (hosted isAux isNullary isUnsafe isPol : Bool)
    (cSym : String) (lOk gOk pTier : Bool) (r : String)
    (hInit : isInitOrClosedSymbol cSym = true) :
    (classifyHybridDecl hosted isAux isNullary isUnsafe isPol cSym lOk gOk pTier r).isStockLinked = true ∧
    (classifyHybridDecl hosted isAux isNullary isUnsafe isPol cSym lOk gOk pTier r).isNative = false := by
  unfold classifyHybridDecl stockOnlyReason?
  cases hosted <;> cases isAux <;> simp [hInit, HybridClass.isStockLinked, HybridClass.isNative]

/-- C7: nullary constants ALWAYS classify as `stock_linked`. -/
theorem classifyHybridDecl_nullary_stockLinked (hosted isAux isUnsafe isPol : Bool)
    (cSym : String) (lOk gOk pTier : Bool) (r : String) :
    (classifyHybridDecl hosted isAux true isUnsafe isPol cSym lOk gOk pTier r).isStockLinked = true := by
  unfold classifyHybridDecl stockOnlyReason?
  cases hosted
  · simp [HybridClass.isStockLinked]
  · cases isAux
    · cases isInitOrClosedSymbol cSym
      · simp [HybridClass.isStockLinked]
      · simp [HybridClass.isStockLinked]
    · simp [HybridClass.isStockLinked]

/-- C7: `unsafe` declarations ALWAYS classify as `stock_linked`. -/
theorem classifyHybridDecl_unsafe_stockLinked (hosted isAux isNullary isPol : Bool)
    (cSym : String) (lOk gOk pTier : Bool) (r : String) :
    (classifyHybridDecl hosted isAux isNullary true isPol cSym lOk gOk pTier r).isStockLinked = true := by
  unfold classifyHybridDecl stockOnlyReason?
  cases hosted
  · simp [HybridClass.isStockLinked]
  · cases isAux
    · cases isInitOrClosedSymbol cSym
      · cases isNullary
        · simp [HybridClass.isStockLinked]
        · simp [HybridClass.isStockLinked]
      · simp [HybridClass.isStockLinked]
    · simp [HybridClass.isStockLinked]

/-- C7: policy-excluded declarations ALWAYS classify as `stock_linked`. -/
theorem classifyHybridDecl_policyExcluded_stockLinked (hosted isAux isNullary isUnsafe : Bool)
    (cSym : String) (lOk gOk pTier : Bool) (r : String) :
    (classifyHybridDecl hosted isAux isNullary isUnsafe true cSym lOk gOk pTier r).isStockLinked = true := by
  unfold classifyHybridDecl stockOnlyReason?
  cases hosted
  · simp [HybridClass.isStockLinked]
  · cases isAux
    · cases isInitOrClosedSymbol cSym
      · cases isNullary
        · cases isUnsafe
          · simp [HybridClass.isStockLinked]
          · simp [HybridClass.isStockLinked]
        · simp [HybridClass.isStockLinked]
      · simp [HybridClass.isStockLinked]
    · simp [HybridClass.isStockLinked]

/-- C7: bridge-rejected declarations ALWAYS classify as `stock_linked`. -/
theorem classifyHybridDecl_bridgeRejected_stockLinked (hosted isAux isNullary isUnsafe isPol : Bool)
    (cSym : String) (gOk pTier : Bool) (r : String) :
    (classifyHybridDecl hosted isAux isNullary isUnsafe isPol cSym false gOk pTier r).isStockLinked = true := by
  unfold classifyHybridDecl
  cases h : stockOnlyReason? hosted isAux isNullary isUnsafe isPol cSym with
  | some _ => rfl
  | none => rfl

/-- C7: LLVM-gate-rejected declarations ALWAYS classify as `stock_linked`. -/
theorem classifyHybridDecl_llvmRejected_stockLinked (hosted isAux isNullary isUnsafe isPol : Bool)
    (cSym : String) (lOk pTier : Bool) (r : String) :
    (classifyHybridDecl hosted isAux isNullary isUnsafe isPol cSym lOk false pTier r).isStockLinked = true := by
  unfold classifyHybridDecl
  cases h : stockOnlyReason? hosted isAux isNullary isUnsafe isPol cSym with
  | some _ => rfl
  | none =>
    cases lOk <;> rfl

/-- C7: eligible declarations with `isProvedTier = true` classify as `.nativeProved`, and with
    `isProvedTier = false` classify as `.nativeLowered`. -/
theorem classifyHybridDecl_native_exact (cSym r : String)
    (hNotInit : isInitOrClosedSymbol cSym = false) :
    classifyHybridDecl true false false false false cSym true true true r = .nativeProved ∧
    classifyHybridDecl true false false false false cSym true true false r = .nativeLowered := by
  simp [classifyHybridDecl, stockOnlyReason?, hNotInit]

/-! ## C8: Clean linking plan & `nm` symbol-resolution receipt -/

/-- C8 (killed stock-only mutant): `checkCleanLinkPlan` rejects an empty native symbol list. -/
theorem checkCleanLinkPlan_rejects_empty (stockSyms : List String) :
    (checkCleanLinkPlan [] stockSyms).isOk = false := by
  rfl

/-- C8: `checkCleanLinkPlan` rejects any native symbol list containing an `initialize_*` /
    `_init_*` / `*_closed_*` symbol. -/
theorem checkCleanLinkPlan_rejects_initOrClosed (nativeSyms stockSyms : List String) (s : String)
    (hmem : s ∈ nativeSyms) (hinit : isInitOrClosedSymbol s = true) :
    (checkCleanLinkPlan nativeSyms stockSyms).isOk = false := by
  unfold checkCleanLinkPlan
  have hne : nativeSyms.isEmpty = false := by
    cases nativeSyms with
    | nil => cases hmem
    | cons _ _ => rfl
  have hany : nativeSyms.any isInitOrClosedSymbol = true :=
    List.any_eq_true.mpr ⟨s, hmem, hinit⟩
  simp [hne, hany, Except.isOk, Except.toBool]

/-- C8 (killed `--allow-multiple-definition` mutant): `verifyNmNativeResolution` rejects any link
    invocation passing `-Wl,--allow-multiple-definition`. -/
theorem verifyNmNativeResolution_rejects_allow_multidef (nativeSyms lnirSyms : List String) :
    (verifyNmNativeResolution nativeSyms lnirSyms ["-O3", "-Wl,--allow-multiple-definition"]).isOk = false := by
  unfold verifyNmNativeResolution
  have hflag :
      (["-O3", "-Wl,--allow-multiple-definition"].any fun f =>
        strHasSubstr f "allow-multiple-definition") = true := by
    decide
  simp [hflag, Except.isOk, Except.toBool]

/-- C8 (killed native-init mutant): `verifyNmNativeResolution` fails closed whenever the LNIR
    object defines any `initialize_*` / `_init_*` / `*_closed_*` text symbol. -/
theorem verifyNmNativeResolution_rejects_init_in_lnir (nativeSyms lnirSyms flags : List String)
    (s : String) (hmem : s ∈ lnirSyms) (hinit : isInitOrClosedSymbol s = true) :
    (verifyNmNativeResolution nativeSyms lnirSyms flags).isOk = false := by
  unfold verifyNmNativeResolution
  have hany : lnirSyms.any isInitOrClosedSymbol = true :=
    List.any_eq_true.mpr ⟨s, hmem, hinit⟩
  cases hfl : flags.any (fun f => strHasSubstr f "allow-multiple-definition") with
  | true =>
    simp [Except.isOk, Except.toBool]
  | false =>
    simp [hany, Except.isOk, Except.toBool]

/-- C8 (killed stock-only binary mutant): `verifyNmNativeResolution` fails closed when `nativeSyms`
    is empty. -/
theorem verifyNmNativeResolution_rejects_empty_native (lnirSyms flags : List String) :
    (verifyNmNativeResolution [] lnirSyms flags).isOk = false := by
  unfold verifyNmNativeResolution
  cases hfl : flags.any (fun f => strHasSubstr f "allow-multiple-definition") with
  | true =>
    simp [Except.isOk, Except.toBool]
  | false =>
    cases hi : lnirSyms.any isInitOrClosedSymbol with
    | true =>
      simp [Except.isOk, Except.toBool]
    | false =>
      simp [Except.isOk, Except.toBool]

/-- C8: non-vacuous accepting `nm` symbol-resolution witness for clean `-O3` linking. -/
theorem verifyNmNativeResolution_ok_witness :
    verifyNmNativeResolution
      ["lp_con_x2dleche_ConLeche_Level_isNeverZero"]
      ["lp_con_x2dleche_ConLeche_Level_isNeverZero"]
      ["-O3", "-lleanshared"] = .ok () := by
  rfl

end LeanNative.Proofs.H3.HybridFallbackBridge
