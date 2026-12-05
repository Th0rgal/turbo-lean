import LeanNative.IR.BridgeHelpers.TypesAndSigs

/-!
# H3.2-S1b (Slice 21): multi-field polymorphic record boxed rule

In `IR/BridgeHelpers/TypesAndSigs.lean`, `isMultiFieldBoxedStruct` identifies non-recursive,
index-free, single-constructor, non-builtin `Type`-valued structures whose constructor has at
least two definitely-relevant fields (`countRelevantCtorFields env cval ≥ 2`). Lean's compiler
(`hasTrivialStructure?` / `hasTrivialImpureStructure?`) never unboxes such a structure: its runtime
representation is always a boxed constructor object (`.objPtr`), even when applied to loose bound
variables (e.g. `CheckerOps #1`, `CoreFns #1`, `Pages #1`, `IdTable #1`).

This module proves:
- **Structural soundness (`boxed_not_trivial`, `boxed_struct_*`)**: every structure accepted by
  `isMultiFieldBoxedStruct` is safe, non-recursive, index-free, single-constructor, non-builtin,
  and has at least two relevant fields (never a trivial single-field wrapper).
- **Admission under loose binders (`loose_bvar_not_hidden_closure`, `loose_bvar_boxed`)**: such a
  structure applied to loose bound variables is not classified as a hidden closure and satisfies
  `isBoxedSigSlotExpr` whenever its lowered impure type is boxed and not a signed scalar.
- **Fail-closed edge cases (`one_field_still_closure`, `one_field_loose_still_closure`,
  `prop_field_leaves_one_still_closure`, `recursive_or_indexed_stays_closure`,
  `zero_ctor_stays_closure`, `zero_field_stays_closure`, `closed_unreadable_stays_closure`)**:
  single-field closure wrappers, two-field structures with one `Prop`/erased field, recursive or
  indexed single-constructor inductives, zero-constructor or zero-field inductives, and closed
  unreadable structures all stay classified as closures (`isHiddenClosureTypeExprAux = true`).
-/

namespace LeanNative.Proofs.H3.BoxedStruct

open Lean LeanNative.IR

/-- A multi-field boxed structure has at least two definitely-relevant fields, so it is never a
    trivial single-field structure unboxed by Lean. -/
theorem boxed_not_trivial (env : Environment) (ival : InductiveVal) (cval : ConstructorVal)
    (h : isMultiFieldBoxedStruct env ival cval = true) :
    countRelevantCtorFields env cval ≥ 2 := by
  unfold isMultiFieldBoxedStruct at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- A multi-field boxed structure is safe (`!ival.isUnsafe`). -/
theorem boxed_struct_safe (env : Environment) (ival : InductiveVal) (cval : ConstructorVal)
    (h : isMultiFieldBoxedStruct env ival cval = true) : ival.isUnsafe = false := by
  unfold isMultiFieldBoxedStruct at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1.1.1

/-- A multi-field boxed structure is non-recursive (`!ival.isRec`). -/
theorem boxed_struct_nonrec (env : Environment) (ival : InductiveVal) (cval : ConstructorVal)
    (h : isMultiFieldBoxedStruct env ival cval = true) : ival.isRec = false := by
  unfold isMultiFieldBoxedStruct at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1.1.2

/-- A multi-field boxed structure has no indices (`ival.numIndices = 0`). -/
theorem boxed_struct_index_free (env : Environment) (ival : InductiveVal) (cval : ConstructorVal)
    (h : isMultiFieldBoxedStruct env ival cval = true) : ival.numIndices = 0 := by
  unfold isMultiFieldBoxedStruct at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

/-- A multi-field boxed structure has exactly one constructor (`ival.ctors.length = 1`). -/
theorem boxed_struct_single_ctor (env : Environment) (ival : InductiveVal) (cval : ConstructorVal)
    (h : isMultiFieldBoxedStruct env ival cval = true) : ival.ctors.length = 1 := by
  unfold isMultiFieldBoxedStruct at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

/-- A multi-field boxed structure is not a runtime builtin type. -/
theorem boxed_struct_nonbuiltin (env : Environment) (ival : InductiveVal) (cval : ConstructorVal)
    (h : isMultiFieldBoxedStruct env ival cval = true) :
    Lean.Compiler.LCNF.isRuntimeBuiltinType ival.name = false := by
  unfold isMultiFieldBoxedStruct at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.2

/-- A multi-field boxed structure applied to loose bound variables is not a hidden closure even
    though `relevantCtorFieldTypes?` returns `none`. -/
theorem loose_bvar_not_hidden_closure (env : Environment) (fuel : Nat) (e : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hNone : relevantCtorFieldTypes? env us e.consumeMData.headBeta.getAppArgs.toList cval = none)
    (hLoose : e.consumeMData.headBeta.hasLooseBVars = true)
    (hArity : e.consumeMData.headBeta.getAppNumArgs = ival.numParams)
    (hBoxed : isMultiFieldBoxedStruct env ival cval = true) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = false := by
  have hNonRec := boxed_struct_nonrec env ival cval hBoxed
  have hIdx := boxed_struct_index_free env ival cval hBoxed
  have hLen := boxed_struct_single_ctor env ival cval hBoxed
  simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hInd, hLen, hNonRec, hIdx, hCtor, hNone,
    hLoose, hArity, hBoxed]

private theorem consumeMData_idem (e : Expr) : e.consumeMData.consumeMData = e.consumeMData := by
  induction e with
  | mdata _ inner ih => simpa [Expr.consumeMData] using ih
  | _ => rfl

/-- A multi-field boxed structure applied to loose bound variables satisfies `isBoxedSigSlotExpr`
    when its lowered impure type is boxed (`objPtr` or `taggedPtr`) and not a signed scalar. -/
theorem loose_bvar_boxed (env : Environment) (dom : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal)
    (hNotClosDom : isClosureTypeExpr dom.consumeMData = false)
    (hNotClos : isClosureTypeExpr dom.consumeMData.headBeta = false)
    (hFn : dom.consumeMData.headBeta.getAppFn = .const declName us)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hNone : relevantCtorFieldTypes? env us dom.consumeMData.headBeta.getAppArgs.toList cval = none)
    (hLoose : dom.consumeMData.headBeta.hasLooseBVars = true)
    (hArity : dom.consumeMData.headBeta.getAppNumArgs = ival.numParams)
    (hBoxed : isMultiFieldBoxedStruct env ival cval = true)
    (hNotSigned : isSignedScalarTypeExpr dom.consumeMData = false)
    (hImpure : [LNIRType.objPtr, .taggedPtr].contains (lowerImpureType dom.consumeMData (some env)) = true) :
    isBoxedSigSlotExpr env dom = true := by
  have hNotHidden : isHiddenClosureTypeExpr env dom.consumeMData = false := by
    unfold isHiddenClosureTypeExpr
    have hEq := consumeMData_idem dom
    have h1 : isClosureTypeExpr dom.consumeMData.consumeMData.headBeta = false := by
      rw [hEq]
      exact hNotClos
    have h2 : dom.consumeMData.consumeMData.headBeta.getAppFn = .const declName us := by
      rw [hEq]
      exact hFn
    have h3 : relevantCtorFieldTypes? env us
        dom.consumeMData.consumeMData.headBeta.getAppArgs.toList cval = none := by
      rw [hEq]
      exact hNone
    have h4 : dom.consumeMData.consumeMData.headBeta.hasLooseBVars = true := by
      rw [hEq]
      exact hLoose
    have h5 : dom.consumeMData.consumeMData.headBeta.getAppNumArgs = ival.numParams := by
      rw [hEq]
      exact hArity
    exact loose_bvar_not_hidden_closure env 7 dom.consumeMData declName us ival cval
      h1 h2 hInd hCtor h3 h4 h5 hBoxed
  unfold isBoxedSigSlotExpr
  simp [hNotClosDom, hNotHidden, hNotSigned, hImpure]

/-- A single-field wrapper whose sole relevant field is a closure stays classified as a closure. -/
theorem one_field_still_closure (env : Environment) (fuel : Nat) (e fieldDom : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hNonRec : ival.isRec = false) (hIdx : ival.numIndices = 0) (hLen : ival.ctors.length = 1)
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hOne : relevantCtorFieldTypes? env us e.consumeMData.headBeta.getAppArgs.toList cval = some [fieldDom])
    (hFieldClos : isClosureTypeExpr fieldDom.consumeMData.headBeta = true) :
    isHiddenClosureTypeExprAux env (fuel + 2) e = true := by
  simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hNotArr, hInd, hLen, hNonRec, hIdx, hCtor, hOne,
    hFieldClos]

/-- A single-constructor inductive with fewer than two relevant fields stays a hidden closure when
    `relevantCtorFieldTypes?` returns `none` and `singleRelevantCtorFieldUnderBinder?` does not
    unwrap a non-`bvar` field. -/
theorem one_field_loose_still_closure (env : Environment) (fuel : Nat) (e : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hNonRec : ival.isRec = false) (hIdx : ival.numIndices = 0) (hLen : ival.ctors.length = 1)
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hNone : relevantCtorFieldTypes? env us e.consumeMData.headBeta.getAppArgs.toList cval = none)
    (hLt : countRelevantCtorFields env cval < 2)
    (hNoUnwrap : singleRelevantCtorFieldUnderBinder? env us e.consumeMData.headBeta.getAppArgs.toList ival cval = none) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = true := by
  have hNotBoxed : isMultiFieldBoxedStruct env ival cval = false := by
    unfold isMultiFieldBoxedStruct
    have hGe : (countRelevantCtorFields env cval ≥ 2) = False := propext ⟨fun h => Nat.not_le.mpr hLt h, False.elim⟩
    simp [hGe]
  simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hNotArr, hInd, hLen, hNonRec, hIdx, hCtor, hNone,
    hNotBoxed, hNoUnwrap]

/-- A two-field structure where one field is `Prop`/erased (`isErasedFieldExpr env propDom = true`)
    has at most one definitely-relevant field, so `isMultiFieldBoxedStruct` rejects it and it stays
    classified as a closure when `relevantCtorFieldTypes?` and `singleRelevantCtorFieldUnderBinder?`
    both return `none`. -/
theorem prop_field_leaves_one_still_closure (env : Environment) (fuel : Nat) (e : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal)
    (paramNonProp : List Bool) (n1 n2 : Name) (f1 propDom ret : Expr) (bi1 bi2 : BinderInfo)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hNonRec : ival.isRec = false) (hIdx : ival.numIndices = 0) (hLen : ival.ctors.length = 1)
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hNone : relevantCtorFieldTypes? env us e.consumeMData.headBeta.getAppArgs.toList cval = none)
    (hTwo : cval.numFields = 2)
    (hParams : collectParamNonProp cval.numParams [] cval.type =
      some (paramNonProp, .forallE n1 f1 (.forallE n2 propDom ret bi2) bi1))
    (hErased : isErasedFieldExpr env propDom.consumeMData.headBeta = true)
    (hNoUnwrap : singleRelevantCtorFieldUnderBinder? env us e.consumeMData.headBeta.getAppArgs.toList ival cval = none) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = true := by
  have hErasedRel : isDefinitelyRelevantField env paramNonProp 1 propDom = false := by
    simp [isDefinitelyRelevantField, isDefinitelyRelevantFieldAux, hErased]
  have hLt : countRelevantCtorFields env cval < 2 := by
    unfold countRelevantCtorFields
    rw [hParams, hTwo]
    simp only [countRelevantFieldsAux, hErasedRel, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases isDefinitelyRelevantField env paramNonProp 0 f1 <;> decide
  exact one_field_loose_still_closure env fuel e declName us ival cval hNotClos hFn hNotArr hInd
    hNonRec hIdx hLen hCtor hNone hLt hNoUnwrap

/-- A single-constructor recursive or indexed inductive stays classified as a closure. -/
theorem recursive_or_indexed_stays_closure (env : Environment) (fuel : Nat) (e : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hLen : ival.ctors.length = 1)
    (hRecOrIdx : ival.isRec = true ∨ ival.numIndices ≠ 0) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = true := by
  rcases hRecOrIdx with hRec | hIdx
  · simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hNotArr, hInd, hLen, hRec]
  · have hNe : (ival.numIndices != 0) = true := by simp [hIdx]
    simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hNotArr, hInd, hLen, hNe]

/-- A zero-constructor inductive (e.g. `Empty`) stays fail-closed as a hidden closure. -/
theorem zero_ctor_stays_closure (env : Environment) (fuel : Nat) (e : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hZero : ival.ctors.length = 0) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = true := by
  simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hNotArr, hInd, hZero]

/-- A single-constructor structure with zero relevant fields (e.g. `PUnit`) stays fail-closed. -/
theorem zero_field_stays_closure (env : Environment) (fuel : Nat) (e : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hNonRec : ival.isRec = false) (hIdx : ival.numIndices = 0) (hLen : ival.ctors.length = 1)
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hEmpty : relevantCtorFieldTypes? env us e.consumeMData.headBeta.getAppArgs.toList cval = some []) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = true := by
  simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hNotArr, hInd, hLen, hNonRec, hIdx, hCtor, hEmpty]

/-- A closed structure (`!hasLooseBVars`) whose fields are unreadable (`relevantCtorFieldTypes? = none`)
    stays fail-closed even if `isMultiFieldBoxedStruct` holds. -/
theorem closed_unreadable_stays_closure (env : Environment) (fuel : Nat) (e : Expr)
    (declName : Name) (us : List Level) (ival : InductiveVal) (cval : ConstructorVal)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hNonRec : ival.isRec = false) (hIdx : ival.numIndices = 0) (hLen : ival.ctors.length = 1)
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hNone : relevantCtorFieldTypes? env us e.consumeMData.headBeta.getAppArgs.toList cval = none)
    (hClosed : e.consumeMData.headBeta.hasLooseBVars = false) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = true := by
  simp [isHiddenClosureTypeExprAux, hNotClos, hFn, hNotArr, hInd, hLen, hNonRec, hIdx, hCtor, hNone, hClosed]

/-- Fuel exhaustion in `isDefinitelyRelevantFieldAux` fails closed (`false`). -/
theorem relevant_field_fuel_zero_false (env : Environment) (paramNonProp : List Bool)
    (fieldIdx : Nat) (dom : Expr) :
    isDefinitelyRelevantFieldAux env paramNonProp fieldIdx 0 dom = false := rfl

/-- An `opaqueInfo`-headed field type is never counted as relevant (fail-closed). -/
theorem opaque_field_not_relevant (env : Environment) (paramNonProp : List Bool)
    (fieldIdx fuel : Nat) (dom : Expr) (declName : Name) (us : List Level) (oinfo : OpaqueVal)
    (hFn : (stripForallCount 0 dom.consumeMData.headBeta).2.consumeMData.headBeta.getAppFn =
      .const declName us)
    (hOpaque : env.find? declName = some (.opaqueInfo oinfo)) :
    isDefinitelyRelevantFieldAux env paramNonProp fieldIdx (fuel + 1) dom = false := by
  dsimp only [isDefinitelyRelevantFieldAux]
  split
  · rfl
  · split
    · rfl
    · simp [hFn, hOpaque]

/-- An `axiomInfo`-headed field type is never counted as relevant (fail-closed). -/
theorem axiom_field_not_relevant (env : Environment) (paramNonProp : List Bool)
    (fieldIdx fuel : Nat) (dom : Expr) (declName : Name) (us : List Level) (ainfo : AxiomVal)
    (hFn : (stripForallCount 0 dom.consumeMData.headBeta).2.consumeMData.headBeta.getAppFn =
      .const declName us)
    (hAxiom : env.find? declName = some (.axiomInfo ainfo)) :
    isDefinitelyRelevantFieldAux env paramNonProp fieldIdx (fuel + 1) dom = false := by
  dsimp only [isDefinitelyRelevantFieldAux]
  split
  · rfl
  · split
    · rfl
    · simp [hFn, hAxiom]

/-- A `defnInfo`-headed field type that unfolds to an erased field expression (e.g. `abbrev Tag := Type`,
    `abbrev MyProp := Prop`, a `Prop`-valued predicate, or `Unit`/`PUnit`) is never counted as relevant. -/
theorem defn_to_sort_not_relevant (env : Environment) (paramNonProp : List Bool)
    (fieldIdx fuel : Nat) (dom : Expr) (declName : Name) (us : List Level) (dval : DefinitionVal)
    (hFn : (stripForallCount 0 dom.consumeMData.headBeta).2.consumeMData.headBeta.getAppFn =
      .const declName us)
    (hDefn : env.find? declName = some (.defnInfo dval))
    (hErased : isErasedFieldExpr env ((dval.value.instantiateLevelParams dval.levelParams us).beta
      (stripForallCount 0 dom.consumeMData.headBeta).2.consumeMData.headBeta.getAppArgs).consumeMData.headBeta = true) :
    isDefinitelyRelevantFieldAux env paramNonProp fieldIdx (fuel + 2) dom = false := by
  dsimp only [isDefinitelyRelevantFieldAux]
  split
  · rfl
  · split
    · rfl
    · simp [hFn, hDefn, hErased]

/-- A two-field structure whose field 0 is a `defnInfo` unfolding to an erased field (such as
    `abbrev Tag := Type`, `abbrev MyProp := Prop`, or `abbrev MyPropPred α := α = α`) has at most
    one relevant field, so it stays classified as a hidden closure when `relevantCtorFieldTypes?`
    returns `none`. -/
theorem sort_alias_field_leaves_one_still_closure (env : Environment) (fuel : Nat) (e : Expr)
    (declName fieldDecl : Name) (us fieldUs : List Level)
    (ival : InductiveVal) (cval : ConstructorVal) (dval : DefinitionVal)
    (paramNonProp : List Bool) (n1 n2 : Name) (aliasDom f2 ret : Expr) (bi1 bi2 : BinderInfo)
    (hNotClos : isClosureTypeExpr e.consumeMData.headBeta = false)
    (hFn : e.consumeMData.headBeta.getAppFn = .const declName us)
    (hNotArr : declName ≠ ``Array)
    (hInd : env.find? declName = some (.inductInfo ival))
    (hNonRec : ival.isRec = false) (hIdx : ival.numIndices = 0) (hLen : ival.ctors.length = 1)
    (hCtor : ival.ctors.head?.bind env.find? = some (.ctorInfo cval))
    (hNone : relevantCtorFieldTypes? env us e.consumeMData.headBeta.getAppArgs.toList cval = none)
    (hNoUnwrap : singleRelevantCtorFieldUnderBinder? env us e.consumeMData.headBeta.getAppArgs.toList ival cval = none)
    (hTwo : cval.numFields = 2)
    (hParams : collectParamNonProp cval.numParams [] cval.type =
      some (paramNonProp, .forallE n1 aliasDom (.forallE n2 f2 ret bi2) bi1))
    (hFieldFn : (stripForallCount 0 aliasDom.consumeMData.headBeta).2.consumeMData.headBeta.getAppFn =
      .const fieldDecl fieldUs)
    (hFieldDefn : env.find? fieldDecl = some (.defnInfo dval))
    (hErased : isErasedFieldExpr env ((dval.value.instantiateLevelParams dval.levelParams fieldUs).beta
      (stripForallCount 0 aliasDom.consumeMData.headBeta).2.consumeMData.headBeta.getAppArgs).consumeMData.headBeta = true) :
    isHiddenClosureTypeExprAux env (fuel + 1) e = true := by
  have hAliasNotRel : isDefinitelyRelevantField env paramNonProp 0 aliasDom = false :=
    defn_to_sort_not_relevant env paramNonProp 0 2 aliasDom fieldDecl fieldUs dval
      hFieldFn hFieldDefn hErased
  have hLt : countRelevantCtorFields env cval < 2 := by
    unfold countRelevantCtorFields
    rw [hParams, hTwo]
    simp only [countRelevantFieldsAux, hAliasNotRel, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Nat.add_zero]
    cases isDefinitelyRelevantField env paramNonProp 1 f2 <;> decide
  exact one_field_loose_still_closure env fuel e declName us ival cval hNotClos hFn hNotArr hInd
    hNonRec hIdx hLen hCtor hNone hLt hNoUnwrap

end LeanNative.Proofs.H3.BoxedStruct
