import LeanNative.Proofs.H3.PropSigBridge
import LeanNative.IR.BridgeHelpers.HeapAndConstructors

/-!
# H3.2-SIG-C12 (Slice 34): Signature Classification under Loose BVars & Single-Ctor C1.2 Propagation

Proves the kernel-checked invariants of both Slice 34 components (zero protected files touched):

1. **Part 1 (`TypesAndSigs.lean`)**:
   - Runtime builtin `Array` is never a hidden closure (`hiddenClosure_array_false`), so `Array #k`
     is a boxed signature slot (`isBoxedSigSlot_array_loose`), while `FloatArray` stays fail-closed
     (`isBoxedSigSlot_floatArray_false`).
   - Generic-constructor erasedness (`isDefinitelyErasedGenericField`) drops `Prop`-parameter fields
     (`genericErased_propParam_true`) and NEVER drops fields typed by a `Sort u` parameter
     (`isPropTypeFormer_prop_vs_sortParam`, `genericErased_sortParam_false`).
   - Earlier-field dependency detection (`exprMentionsBVarInRange_earlier_field`) rejects a field
     referencing an earlier field binder (e.g. dependent `Dyn` structs).
   - Single-relevant-field unwrapping under binders rejects bare `.bvar _` (`Subtype`/`Id` stay
     fail-closed: `hiddenClosure_singleField_bvar_rejected`) and otherwise recurses within `fuel`
     (`hiddenClosure_singleField_unwrap_recurses`, so `Jobs #0` unwraps while `BEq #0` is caught as
     a closure).
   - Bare scalar slots exclude `.unit` and `.tuple _` (`bareScalarSlot_unit_false`,
     `bareScalarSlot_tuple_false`), `.i1` (`Decidable p` / `Bool`) is never boxed and is a bare
     scalar (`decidable_i1_not_boxed_and_bareScalar`), `stage1DLooseScalarSlot` admits `Decidable p`
     and bare scalars under `allowBoxed` (`slot_loose_decidable_admit`,
     `slot_loose_bareScalar_admit`), and `allowBoxed = false` / `declQualifiesForStage1DHeap` stay
     unchanged bit-for-bit (`looseScalarSlot_boxed_off`, `slot_boxed_off_unchanged_s34`,
     `declQualifies_unchanged_s34`).

2. **Part 2 (`HeapAndConstructors.lean` + `RealBridgeCtxAndSlices.lean`)**:
   - `singleCtorBoxedAdmit` admits iff safe, single-ctor, non-builtin, non-trivial, and having at
     least one real heap slot (`singleCtorBoxedAdmit_iff`); rejects zero-field `lean_box(0)` structs
     (`singleCtorBoxedAdmit_zeroField_rejected`), multi-ctor inductives
     (`singleCtorBoxedAdmit_multiCtor_rejected`), builtins, trivial wrappers, and unsafe inductives
     (`singleCtorBoxedAdmit_guards_rejected`).
   - `layoutOprojFieldIndex?` locates the layout position `j` of `.object objIdx _` even when
     preceding/interleaved scalar fields shift indices (`layoutOprojFieldIndex_shifted`,
     `layoutOprojFieldIndex_empty_none`).
   - `arrayReadArgIndex?` and `arrayPreserveArgIndex?` map only the exact admitted `Array` ops
     (`arrayReadArgIndex_exact`).
-/

namespace LeanNative.Proofs.H3.SigC12Bridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR

/-! ### Part 1a: `Array` builtin & 1-relevant-field unwrapping under loose bvars -/

/-- Runtime builtin `Array` is never classified as a hidden closure (including `Array #k`). -/
theorem hiddenClosure_array_false (env : Environment) (fuel : Nat) (e : Expr) (us : List Level)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const ``Array us) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = false := by
  simp [isHiddenClosureTypeExprAux, hNotClos, hFn]

/-- `Array #k` (a polymorphic `Array` under a type binder) is a valid boxed signature slot
    whenever its impure type is boxed (`.objPtr`/`.taggedPtr`) and not signed. -/
theorem isBoxedSigSlot_array_loose (env : Environment) (u : Level) (k : Nat)
    (hNotSigned : isSignedScalarTypeExpr (Expr.app (Expr.const ``Array [u]) (Expr.bvar k)) = false)
    (hImpure : [LNIRType.objPtr, .taggedPtr].contains
      (lowerImpureType (Expr.app (Expr.const ``Array [u]) (Expr.bvar k)) (some env)) = true) :
    isBoxedSigSlotExpr env (Expr.app (Expr.const ``Array [u]) (Expr.bvar k)) = true := by
  have hClos : isClosureTypeExpr (Expr.app (Expr.const ``Array [u]) (Expr.bvar k)) = false := by
    simp [isClosureTypeExpr, Expr.consumeMData, Expr.getAppFn]
  have hBeta : (Expr.app (Expr.const ``Array [u]) (Expr.bvar k)).consumeMData.headBeta =
      Expr.app (Expr.const ``Array [u]) (Expr.bvar k) := by
    simp [Expr.consumeMData, Expr.headBeta, Expr.isHeadBetaTargetFn, Expr.getAppFn]
  have hHidden : isHiddenClosureTypeExpr env (Expr.app (Expr.const ``Array [u]) (Expr.bvar k)) = false := by
    unfold isHiddenClosureTypeExpr
    exact hiddenClosure_array_false env 7 (Expr.app (Expr.const ``Array [u]) (Expr.bvar k)) [u]
      (by rw [hBeta]; exact hClos) (by rw [hBeta]; simp [Expr.getAppFn])
  simp [isBoxedSigSlotExpr, Expr.consumeMData, hClos, hHidden, hNotSigned, hImpure]

/-- `FloatArray` (whose impure lowering `.sarray .f64` is not boxed) is never a boxed signature slot. -/
theorem isBoxedSigSlot_floatArray_false (env : Environment)
    (hNotBoxed : [LNIRType.objPtr, .taggedPtr].contains (lowerImpureType (Expr.const ``FloatArray []) (some env)) = false) :
    isBoxedSigSlotExpr env (Expr.const ``FloatArray []) = false := by
  simp [isBoxedSigSlotExpr, Expr.consumeMData, hNotBoxed]

/-- `Prop` (`Sort 0`) is a `Prop` type former, while polymorphic `Sort u` (`Level.param u`) is NOT. -/
theorem isPropTypeFormer_prop_vs_sortParam (u : Name) :
    isPropTypeFormer (.sort .zero) = true ∧ isPropTypeFormer (.sort (.param u)) = false := by
  simp [isPropTypeFormer, Expr.consumeMData, Expr.headBeta, Expr.isHeadBetaTargetFn,
    Expr.getAppFn, Expr.getForallBody, Level.isZero]

/-- Opus Condition 1: a field typed by a `Sort u` parameter (`paramIsProp[outerIdx] = false`) is
    NEVER dropped by `isDefinitelyErasedGenericField`, even if instantiated with a `Prop`. -/
theorem genericErased_sortParam_false (env : Environment) (paramIsProp : List Bool)
    (fieldIdx outerIdx : Nat)
    (hNonProp : paramIsProp[outerIdx]? = some false) :
    isDefinitelyErasedGenericField env paramIsProp fieldIdx (.bvar (fieldIdx + outerIdx)) = false := by
  simp [isDefinitelyErasedGenericField, stripForallCount, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.isSort, exprCodomainIsProp, Expr.getAppFn, hNonProp]

/-- A field typed by a `Prop` parameter (`paramIsProp[outerIdx] = true`) IS dropped by
    `isDefinitelyErasedGenericField`. -/
theorem genericErased_propParam_true (env : Environment) (paramIsProp : List Bool)
    (fieldIdx outerIdx : Nat)
    (hProp : paramIsProp[outerIdx]? = some true) :
    isDefinitelyErasedGenericField env paramIsProp fieldIdx (.bvar (fieldIdx + outerIdx)) = true := by
  simp [isDefinitelyErasedGenericField, stripForallCount, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.isSort, exprCodomainIsProp, Expr.getAppFn, hProp]

/-- Earlier-field dependency detection: `.bvar i` with `i < fieldIdx` is flagged (`true`), while
    a parameter reference `i ≥ fieldIdx` is not (`false`). -/
theorem exprMentionsBVarInRange_earlier_field (fieldIdx i : Nat) :
    exprMentionsBVarInRange 0 fieldIdx (.bvar i) = decide (i < fieldIdx) := by
  simp [exprMentionsBVarInRange]

/-- Single-relevant-field unwrapping under binders rejects a bare `.bvar _` (keeping `Subtype`/`Id`
    fail-closed as hidden closures). -/
theorem hiddenClosure_singleField_bvar_rejected (env : Environment) (fuel : Nat) (e : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal) (k : Nat)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hNonRec : ival.isRec = false) (hIdx : ival.numIndices = 0) (hLen : ival.ctors.length = 1)
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hNone : relevantCtorFieldTypes? env us e.consumeMData.headBeta.getAppArgs.toList cval = none)
    (hLoose : e.consumeMData.headBeta.hasLooseBVars = true)
    (hArity : e.consumeMData.headBeta.getAppNumArgs = ival.numParams)
    (hNotMulti : isMultiFieldBoxedStruct env ival cval = false)
    (hSingle : singleRelevantCtorFieldUnderBinder? env us e.consumeMData.headBeta.getAppArgs.toList ival cval =
      some (.bvar k)) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = true := by
  simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hNotArr, hInd, hLen, hNonRec, hIdx, hCtor,
    hNone, hLoose, hArity, hNotMulti, hSingle, Expr.consumeMData, Expr.isBVar]

/-- When single-relevant-field unwrapping produces a non-`bvar` field type `dom'`,
    `isHiddenClosureTypeExprAux` recurses on `dom'` with decremented `fuel` (so `Jobs #0` recurses
    to `StreamIndex → false` while `BEq #0` recurses to `#0 → #0 → Bool → true`). -/
theorem hiddenClosure_singleField_unwrap_recurses (env : Environment) (fuel : Nat) (e dom' : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hNonRec : ival.isRec = false) (hIdx : ival.numIndices = 0) (hLen : ival.ctors.length = 1)
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hNone : relevantCtorFieldTypes? env us e.consumeMData.headBeta.getAppArgs.toList cval = none)
    (hLoose : e.consumeMData.headBeta.hasLooseBVars = true)
    (hArity : e.consumeMData.headBeta.getAppNumArgs = ival.numParams)
    (hNotMulti : isMultiFieldBoxedStruct env ival cval = false)
    (hSingle : singleRelevantCtorFieldUnderBinder? env us e.consumeMData.headBeta.getAppArgs.toList ival cval =
      some dom')
    (hNotBVar : dom'.consumeMData.isBVar = false) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = isHiddenClosureTypeExprAux env fuel dom' := by
  simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hNotArr, hInd, hLen, hNonRec, hIdx, hCtor,
    hNone, hLoose, hArity, hNotMulti, hSingle, hNotBVar]

/-! ### Part 1b: `Decidable p` & bare scalar slots under loose bvars (Opus Conditions 2 & 3) -/

/-- A slot lowering to `.i1` (such as `Decidable p` or `Bool`) is never a boxed signature slot and
    (when not a closure/Nat/signed type) is admitted by `isStage1DBareScalarSlotExpr`. -/
theorem decidable_i1_not_boxed_and_bareScalar (env : Environment) (arch : TargetArch) (e : Expr)
    (hNotBoxed : [LNIRType.objPtr, .taggedPtr].contains (lowerImpureType e.consumeMData (some env)) = false)
    (hLowerRaw : lowerImpureType e (some env) = .i1)
    (hNotClosNat : isClosureOrRuntimeNatExpr e = false)
    (hNotSigned : isSignedScalarTypeExpr e = false)
    (hNoUSize : tyContainsUSize .i1 = false) :
    isBoxedSigSlotExpr env e = false ∧ isStage1DBareScalarSlotExpr env arch e = true := by
  constructor
  · simp [isBoxedSigSlotExpr, hNotBoxed]
  · simp [isStage1DBareScalarSlotExpr, hNotClosNat, hNotSigned, hLowerRaw, hNoUSize,
      RealLCNFBridge.isSupportedStage1BScalarType]

/-- `isStage1DBareScalarSlotExpr` rejects `.unit` (preventing dependent `Prop` return admission). -/
theorem bareScalarSlot_unit_false (env : Environment) (arch : TargetArch) (e : Expr)
    (hUnit : lowerImpureType e (some env) = .unit) :
    isStage1DBareScalarSlotExpr env arch e = false := by
  simp [isStage1DBareScalarSlotExpr, hUnit]

/-- `isStage1DBareScalarSlotExpr` rejects `.tuple _` (excluding parameter-dependent tuples under
    binders; Opus Condition 3). -/
theorem bareScalarSlot_tuple_false (env : Environment) (arch : TargetArch) (e : Expr)
    (fs : List LNIRType) (hTup : lowerImpureType e (some env) = .tuple fs) :
    isStage1DBareScalarSlotExpr env arch e = false := by
  simp [isStage1DBareScalarSlotExpr, hTup, RealLCNFBridge.isSupportedStage1BScalarType]

/-- Without `allowBoxed`, `stage1DLooseScalarSlot` never fires. -/
theorem looseScalarSlot_boxed_off (env : Environment) (arch : TargetArch) (dom : Expr) :
    stage1DLooseScalarSlot env arch dom false = false := by
  simp [stage1DLooseScalarSlot]

/-- With `allowBoxed`, a dependent `Decidable p` slot (neither a `Prop`, nor boxed, nor closure)
    is admitted as `some false`. -/
theorem slot_loose_decidable_admit (env : Environment) (arch : TargetArch) (dom : Expr) (c isRet : Bool)
    (hLoose : dom.hasLooseBVars = true)
    (hDec : dom.consumeMData.isAppOfArity ``Decidable 1 = true)
    (hNotProp : stage1DPropParamSlot env dom true isRet = false)
    (hNotBoxed : isBoxedSigSlotExpr env dom = false)
    (hNotClos : isKnownClosureSigSlotExpr env dom = false) :
    stage1DSigSlotClass env arch dom c true isRet = some false := by
  simp [stage1DSigSlotClass, stage1DLooseScalarSlot, hLoose, hDec, hNotProp, hNotBoxed, hNotClos]

/-- With `allowBoxed`, a dependent bare scalar slot (such as indexed nullary enum `Sel #0`) is
    admitted as `some false`. -/
theorem slot_loose_bareScalar_admit (env : Environment) (arch : TargetArch) (dom : Expr) (c isRet : Bool)
    (hLoose : dom.hasLooseBVars = true)
    (hBare : isStage1DBareScalarSlotExpr env arch dom = true)
    (hNotProp : stage1DPropParamSlot env dom true isRet = false)
    (hNotBoxed : isBoxedSigSlotExpr env dom = false)
    (hNotClos : isKnownClosureSigSlotExpr env dom = false) :
    stage1DSigSlotClass env arch dom c true isRet = some false := by
  simp [stage1DSigSlotClass, stage1DLooseScalarSlot, hLoose, hBare, hNotProp, hNotBoxed, hNotClos]

/-- Non-interference (Opus Condition 3): with `allowBoxed = false`, `stage1DSigSlotClass` equals
    the Slice 21 classifier unconditionally (no Slice 34 branch fires). -/
theorem slot_boxed_off_unchanged_s34 (env : Environment) (arch : TargetArch) (dom : Expr)
    (c isRet : Bool) :
    stage1DSigSlotClass env arch dom c false isRet =
      ClosureSig.stage1DSigSlotClassS21 env arch dom c false :=
  ClosureSig.slot_class_boxed_off env arch dom c isRet

/-- Non-interference (Opus Condition 3): `declQualifiesForStage1DHeap` (`allowBoxed = false`) is
    unchanged from Slice 21/28. -/
theorem declQualifies_unchanged_s34 (env : Environment) (declName : Name) (arch : TargetArch)
    (c : Bool) :
    declQualifiesForStage1DHeap env declName arch c =
      (if (Lean.getExportNameFor? env declName).isSome || LeanNative.Runtime.hasForeignImpl env declName then false
       else match env.find? declName with
         | none => false
         | some cinfo => ClosureSig.stage1DSignatureClassS21 env arch cinfo.type c false == some true) := by
  unfold declQualifiesForStage1DHeap
  cases h : (Lean.getExportNameFor? env declName).isSome || LeanNative.Runtime.hasForeignImpl env declName
  · cases env.find? declName with
    | none => rfl
    | some cinfo => simp [ClosureSig.signature_class_eq_s21]
  · rfl

/-! ### Part 2: `singleCtorBoxedAdmit`, shifted `.oproj` layout lookup, `Array` reads -/

/-- Exact biconditional specification of `singleCtorBoxedAdmit` (Opus Condition 4). -/
theorem singleCtorBoxedAdmit_iff (isUnsafe : Bool) (numCtors : Nat) (isRuntimeBuiltin trivial : Bool)
    (objSlots usizeSlots scalarSlots : Nat) :
    singleCtorBoxedAdmit isUnsafe numCtors isRuntimeBuiltin trivial objSlots usizeSlots scalarSlots = true ↔
      isUnsafe = false ∧ numCtors = 1 ∧ isRuntimeBuiltin = false ∧ trivial = false ∧
        (objSlots > 0 ∨ usizeSlots > 0 ∨ scalarSlots > 0) := by
  unfold singleCtorBoxedAdmit
  simp [and_assoc, or_assoc]

/-- Zero-field single-constructor structs (`lean_box(0)`, zero object/usize/scalar slots) are
    NEVER admitted into `knownFVarCtors` (Opus Condition 4). -/
theorem singleCtorBoxedAdmit_zeroField_rejected (isUnsafe : Bool) (numCtors : Nat)
    (isRuntimeBuiltin trivial : Bool) :
    singleCtorBoxedAdmit isUnsafe numCtors isRuntimeBuiltin trivial 0 0 0 = false := by
  simp [singleCtorBoxedAdmit]

/-- Multi-constructor inductives (`numCtors ≠ 1`, e.g. `Option`, `List`) are NEVER admitted. -/
theorem singleCtorBoxedAdmit_multiCtor_rejected (isUnsafe : Bool) (numCtors : Nat)
    (hNe : numCtors ≠ 1) (isRuntimeBuiltin trivial : Bool)
    (objSlots usizeSlots scalarSlots : Nat) :
    singleCtorBoxedAdmit isUnsafe numCtors isRuntimeBuiltin trivial objSlots usizeSlots scalarSlots = false := by
  simp [singleCtorBoxedAdmit, hNe]

/-- Runtime builtins (`Array`, `ByteArray`, `String`, …), trivial unboxed wrappers (`Subtype`,
    `Fin`, `Char`, `BEq`), and unsafe inductives are NEVER admitted. -/
theorem singleCtorBoxedAdmit_guards_rejected (numCtors objSlots usizeSlots scalarSlots : Nat) :
    singleCtorBoxedAdmit false numCtors true false objSlots usizeSlots scalarSlots = false ∧
      singleCtorBoxedAdmit false numCtors false true objSlots usizeSlots scalarSlots = false ∧
      singleCtorBoxedAdmit true numCtors false false objSlots usizeSlots scalarSlots = false := by
  simp [singleCtorBoxedAdmit]

/-- Opus Condition 5: `layoutOprojFieldIndex?` finds the exact layout field index `j` of
    `.object i _`, even when preceding/interleaved scalar fields shift the index. -/
theorem layoutOprojFieldIndex_shifted :
    let fields : Array CtorFieldInfo :=
      #[.scalar 1 8 ImpureType.uint8, .object 0 ImpureType.object,
        .scalar 8 0 ImpureType.uint64, .object 1 ImpureType.object, .usize 2]
    layoutOprojFieldIndex? fields 0 = some 1 ∧
      layoutOprojFieldIndex? fields 1 = some 3 ∧
      layoutOprojFieldIndex? fields 2 = none := by
  decide

/-- Out-of-range object index returns `none` on an empty layout. -/
theorem layoutOprojFieldIndex_empty_none (i : Nat) :
    layoutOprojFieldIndex? #[] i = none := by
  simp [layoutOprojFieldIndex?, layoutOprojFieldIndexAux]

/-- Exact `Array` read & preserve argument-index tables (and rejection of non-read ops like `size`). -/
theorem arrayReadArgIndex_exact :
    arrayReadArgIndex? ``Array.getInternal = some 1 ∧
      arrayReadArgIndex? ``Array.getInternalBorrowed = some 1 ∧
      arrayReadArgIndex? ``Array.uget = some 1 ∧
      arrayReadArgIndex? ``Array.ugetBorrowed = some 1 ∧
      arrayReadArgIndex? ``Array.get!InternalBorrowed = some 2 ∧
      arrayReadArgIndex? ``Array.size = none ∧
      arrayReadArgIndex? ``Array.push = none ∧
      arrayPreserveArgIndex? ``Array.push = some 1 ∧
      arrayPreserveArgIndex? ``Array.set = some 1 ∧
      arrayPreserveArgIndex? ``Array.size = none := by
  decide

end LeanNative.Proofs.H3.SigC12Bridge
