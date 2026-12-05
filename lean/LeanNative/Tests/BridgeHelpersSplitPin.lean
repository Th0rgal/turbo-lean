import Lean
import LeanNative.IR.BridgeHelpers

namespace LeanNative.Tests.BridgeHelpersSplitPin

open Lean

/-!
Pinned inventory of `lean/LeanNative/IR/BridgeHelpers/` (S3a split; updated by L1 and its
fix rounds; made falsifiable in a later revision).

Why this shape: the first pin checked privates with `!env.contains n`, which holds for a
correctly private declaration and equally for a deleted one, and its public check could
not see leftover public declarations. This version derives the ACTUAL inventory from the
environment and compares both directions:

- Public side: every constant declared in the six helper modules whose name is not
  private, not `Name.isInternalDetail` and not `isToolchainGeneratedName` must equal
  `expectedPublicDecls` AS A SET — a deletion or rename fails the "missing" check, a new
  or leftover declaration fails the "not in the pin" check. The set keeps the STABLE
  structure machinery (`mk`, the projections, the `deriving`-declared instance names):
  deleting a `BridgeState` field (the r1 slim) is exactly the class of change this pin
  must notice, and the field's projection is what notices it. The TOOLCHAIN-GENERATED
  machinery (`casesOn`/`rec`/`recOn`/`noConfusion*`/`ctorIdx`, the
  `inj`/`injEq`/`sizeOf_spec` lemmas, the deriving sub-definitions under `inst*` names) is
  filtered out: those names come from Lean's elaborators, so a toolchain bump can rename
  or re-shape them with no change to the helpers, and pinning them coupled the pin to the
  compiler (review part-8 F7 — which also found four hand-merge duplicates the set
  comparison hid; the list is regenerated, not hand-merged).
- Private side: each name in `expectedPrivateDecls` must RESOLVE from the modules'
  constants through `privateToUserName?` (existence — a deleted private fails) and must
  not be visible as a public name (the leak check).

Red-first evidence: a scratch copy of this checker with a planted deleted name
(`compressScalarCode` / `initialSeenVarsForCode`) fails the missing checks, and a copy
with `BridgeM` omitted from the list fails the leftover check, on the same build that
passes the true lists. Re-run those two plants after any checker edit; the durable gate is
this file's own `#eval`, which fails the build on any drift.

Regenerate `expectedPublicDecls` after an intentional inventory change with the same
derivation this file runs: iterate `env.constants`, keep names whose module index is one
of `helperModules`, drop private names, `isInternalDetail` names and
`isToolchainGeneratedName` names, sort by `quickCmp`.
-/

def helperModules : List Name := [
  `LeanNative.IR.BridgeHelpers,
  `LeanNative.IR.BridgeHelpers.TypesAndSigs,
  `LeanNative.IR.BridgeHelpers.StateAndIntrinsics,
  `LeanNative.IR.BridgeHelpers.HeapAndConstructors,
  `LeanNative.IR.BridgeHelpers.RealBridgeCtxAndSlices,
  `LeanNative.IR.BridgeHelpers.DeclIngestAndValidation ]

/-- Toolchain-generated structure/recursor/deriving machinery, by name shape. These names
    come from Lean's `structure` and `deriving` elaborators, so a toolchain bump can rename
    or re-shape them with no change to the helpers. Field DELETIONS are still caught: every
    projection (`BridgeState.nextVarId`, …) is a plain name this filter keeps, as are the
    constructors (`.mk`) and the instance names themselves (`instReprLCNFDeclMetadata`, …),
    so a removed field or `deriving` clause still fails the pin. The deriving
    sub-definitions (`.repr`/`.default`/`.decEq`/`.beq`) are filtered only under an `inst*`
    parent, so a hand-written `Foo.default` stays pinned. -/
def isToolchainGeneratedName : Name → Bool
  | .str p s =>
    s == "casesOn" || s == "rec" || s == "recOn" || s == "brecOn" || s == "binductionOn" ||
    s == "noConfusion" || s == "noConfusionType" || s == "ctorIdx" ||
    s == "sizeOf_spec" || s == "injEq" || s == "inj" ||
    ((s == "repr" || s == "default" || s == "decEq" || s == "beq") &&
      (match p with | .str _ ps => ps.startsWith "inst" | _ => false))
  | _ => false

def expectedPublicDecls : List Name := [
  `LeanNative.IR.BridgeM,
  `LeanNative.IR.isSupportedParamOrRetType,
  `LeanNative.IR.BridgeState.selfDeclName,
  `LeanNative.IR.LCNFDeclMetadata.initReason,
  `LeanNative.IR.lowerImpureType,
  `LeanNative.IR.getLCNFDeclMetadata,
  `LeanNative.IR.instantiateInductExprParams,
  `LeanNative.IR.isPayloadSumType,
  `LeanNative.IR.letValueCallsTarget,
  `LeanNative.IR.nullaryEnumScalarType?,
  `LeanNative.IR.hasSimpleGroundDecl,
  `LeanNative.IR.collectJmpArgCtors,
  `LeanNative.IR.recordParamSeedable,
  `LeanNative.IR.LCNFDeclMetadata.hasForeignImpl,
  `LeanNative.IR.codeHasResidualHeapOrTupleAbiOp,
  `LeanNative.IR.declQualifiesForStage1DHeap,
  `LeanNative.IR.stage1DSignatureClass.go,
  `LeanNative.IR.instReprLCNFDeclMetadata,
  `LeanNative.IR.isStage1DHeapObjectFieldExpr,
  `LeanNative.IR.isErasedFieldExpr,
  `LeanNative.IR.BridgeState.nextVarId,
  `LeanNative.IR.ingestImpureDeclViaReal,
  `LeanNative.IR.relevantCtorFieldTypes?,
  `LeanNative.IR.BridgeState.mk,
  `LeanNative.IR.collectRecordParamCtorsM,
  `LeanNative.IR.LCNFDeclMetadata.mk,
  `LeanNative.IR.jpExpansionBudget,
  `LeanNative.IR.attachBaseDeclFactsM,
  `LeanNative.IR.BridgeState.allowStage1DHeap,
  `LeanNative.IR.validateSupportedTypeM,
  `LeanNative.IR.canonClmul64HiRepr,
  `LeanNative.IR.stage1DMaxCtorFields,
  `LeanNative.IR.canonEor3Repr,
  `LeanNative.IR.getRcCtorLayoutSpecM,
  `LeanNative.IR.auxDeclStage1DSigClassM,
  `LeanNative.IR.auxDeclSlotClass,
  `LeanNative.IR.auxDeclStage1DSigClass,
  `LeanNative.IR.peelForallN,
  `LeanNative.IR.isImpureClosureObjType,
  `LeanNative.IR.BridgeState.arch,
  `LeanNative.IR.collectCodeLocalCallees,
  `LeanNative.IR.freshBridgeVar,
  `LeanNative.IR.instInhabitedLCNFDeclMetadata,
  `LeanNative.IR.instDecidableEqLCNFDeclMetadata,
  `LeanNative.IR.nameHasCompilerAuxComponent,
  `LeanNative.IR.LCNFDeclMetadata.mangledSymbol,
  `LeanNative.IR.collectFVarCtors,
  `LeanNative.IR.tyContainsUSize,
  `LeanNative.IR.declsHaveMutualCycle,
  `LeanNative.IR.mangleDeclName,
  `LeanNative.IR.codeHasHeapAdtOp,
  `LeanNative.IR.tryLowerGfSimdIntrinsic,
  `LeanNative.IR.eraseBinderNamesAndPrefix,
  `LeanNative.IR.isCompilerGeneratedAuxDecl,
  `LeanNative.IR.isClosureOrRuntimeNatExpr,
  `LeanNative.IR.jpExpandedSize,
  `LeanNative.IR.LCNFDeclMetadata.isExtern,
  `LeanNative.IR.collectLetValueFVarsImpure,
  `LeanNative.IR.canonGf2AffineGoRepr,
  `LeanNative.IR.stage1DSigSlotClass,
  `LeanNative.IR.collectDeclExplicitParamTypesM,
  `LeanNative.IR.checkEnvConstSignatureM,
  `LeanNative.IR.isWordFactTy,
  `LeanNative.IR.substScalarExprVars,
  `LeanNative.IR.buildRealBridgeCtxM,
  `LeanNative.IR.declsHaveMutualCycle.reaches,
  `LeanNative.IR.stage1DRecordBoxed,
  `LeanNative.IR.LCNFDeclMetadata.declName,
  `LeanNative.IR.validateIngestedModule,
  `LeanNative.IR.filterNonInternalHelperDecls,
  `LeanNative.IR.instInhabitedBridgeState,
  `LeanNative.IR.normalizeIntrinsicDecl,
  `LeanNative.IR.normalizeEmbeddedSliceGetBangAux,
  `LeanNative.IR.«termCanon_decl_repr%_:_»,
  `LeanNative.IR.lowerBridgeType,
  `LeanNative.IR.checkEnvConstSignatureM.go,
  `LeanNative.IR.relevantCtorFieldTypes?.go,
  `LeanNative.IR.collectDeclVarTys,
  `LeanNative.IR.BridgeState.fvarToVar,
  `LeanNative.IR.isSupportedStage1DHeapAdtExprAux,
  `LeanNative.IR.codeAstFuel,
  `LeanNative.IR.collectEnvExplicitParamTypes,
  `LeanNative.IR.LCNFDeclMetadata,
  `LeanNative.IR.canonClmul64Repr,
  `LeanNative.IR.checkBridgeType,
  `LeanNative.IR.expandCompilerAuxDecls,
  `LeanNative.IR.LCNFDeclMetadata.isSimpleGround,
  `LeanNative.IR.lowerImpureType.dropParams,
  `LeanNative.IR.trustedGfSimdIntrinsicOp,
  `LeanNative.IR.BridgeState.varTypes,
  `LeanNative.IR.ingestModuleDeclsWith,
  `LeanNative.IR.getVarType,
  `LeanNative.IR.canonGf2AffineRepr,
  `LeanNative.IR.exprCodomainIsProp,
  `LeanNative.IR.isClosureTypeExpr,
  `LeanNative.IR.isHiddenClosureTypeExprAux,
  `LeanNative.IR.isHiddenClosureTypeExpr,
  `LeanNative.IR.isBoxedSigSlotExpr,
  `LeanNative.IR.instBEqLCNFDeclMetadata,
  `LeanNative.IR.RcCtorLayoutSpec,
  `LeanNative.IR.stage1DSignatureClass,
  `LeanNative.IR.BridgeState.localDeclNames,
  `LeanNative.IR.isSupportedStage1DHeapAdtExprAux.checkCtorFields,
  `LeanNative.IR.factVarsInScope,
  `LeanNative.IR.BridgeState,
  `LeanNative.IR.isClosedConstHelperName,
  `LeanNative.IR.canonClmul64GoRepr,
  `LeanNative.IR.isExclFactTy,
  `LeanNative.IR.lowerImpureType.collectFields,
  `LeanNative.IR.canonClmul64HiGoRepr,
  `LeanNative.IR.isStage1DOpaqueObjFieldExprAux,
  `LeanNative.IR.checkImpureLetTypesM,
  `LeanNative.IR.isSupportedScalarOrFloat,
  `LeanNative.IR.isStage1DOpaqueObjFieldExpr,
  `LeanNative.IR.exprCodomainIsProp.returnsProp,
  `LeanNative.IR.mangleDeclNameInEnv,
  `LeanNative.IR.codeHasSelfTailCall,
  `LeanNative.IR.isSignedScalarTypeExpr,
  `LeanNative.IR.recoverParamType,
  `LeanNative.IR.collectLetCtors,
  `LeanNative.IR.normalizeEmbeddedSliceGetBang,
  `LeanNative.IR.isRuntimeNatTypeExpr,
  `LeanNative.IR.declQualifiesForStage1DHeapM,
  `LeanNative.IR.isStage1DHeapFieldExpr,
  `LeanNative.IR.stage1DQualifies,
  `LeanNative.IR.isSupportedStage1DHeapAdtExpr,
  `LeanNative.IR.internFVar,
  `LeanNative.IR.pureCodeAstFuel,
  `LeanNative.IR.exprUsesSignedScalarType,
  `LeanNative.IR.declUsesSignedScalarLocally,
  `LeanNative.IR.BridgeState.allowClosures,
  `LeanNative.IR.groundConstLeaves?,
  `LeanNative.IR.collectEnvExplicitParamTypes.go,
  `LeanNative.IR.isRawPtrFactTy,
  -- H3.2-X / H3.2-M1 / H3.2-C2 (merged from main): the library-closure, erased-motive and
  -- splitter-signature helper surface.
  `LeanNative.IR.BridgeState.libDeclNames,
  `LeanNative.IR.boxedWrapperDeclsM,
  `LeanNative.IR.collectPapTargets,
  `LeanNative.IR.isErasedMotiveDomain,
  `LeanNative.IR.libCopyMetadata,
  `LeanNative.IR.isMotiveAltDomain,
  `LeanNative.IR.isMotiveAltDomain.go,
  `LeanNative.IR.isMotiveApp,
  -- H3.2-INT-LOCAL (merged from main): the local signed-scalar gate helper surface
  -- (the local-signedness predicates, the callee readers, and their generated
  -- equation and congruence lemmas).
  `LeanNative.IR.argSignedLocal,
  `LeanNative.IR.altParamsSignedLocal,
  `LeanNative.IR.calleeSigSigned,
  `LeanNative.IR.codeCalleesLocal,
  `LeanNative.IR.codeCalleesLocal.eq_def,
  `LeanNative.IR.codeSignedLocal,
  `LeanNative.IR.codeSignedLocal.eq_def,
  `LeanNative.IR.letDeclSignedLocal,
  `LeanNative.IR.letValueCallee?,
  `LeanNative.IR.letValueSignedLocal,
  `LeanNative.IR.paramsSignedLocal,
  `LeanNative.IR.sizeOf_alt_getCode_lt,
  -- H3.2-INT (merged from main): the plain-Int admitted-operations gate helper
  -- surface (the fixed-signed/runtime-Int type readers and the Int-callee filter).
  `LeanNative.IR.isFixedSignedTypeName,
  `LeanNative.IR.isRuntimeIntTypeExpr,
  `LeanNative.IR.isGateSignedTypeExpr,
  `LeanNative.IR.intCalleeRejected,
  `Lean.Compiler.LCNF.Alt.alt.congr_simp,
  `Lean.Compiler.LCNF.Alt.ctorAlt.congr_simp,
  -- H3 BoxedStruct / ClosureSig (merged from main): the multi-field boxed-struct and
  -- closure-signature classifier helper surface (the ClosureSigClass inductive with its
  -- generated ofNat/ctorIdx/elim machinery, the relevant-field counters, and the
  -- closure-codomain and sig-slot readers).
  `LeanNative.IR.stripForallCount,
  `LeanNative.IR.closureSigClassAux,
  `LeanNative.IR.isDefinitelyRelevantFieldAux,
  `LeanNative.IR.ClosureSigClass.notClosure,
  `LeanNative.IR.isKnownClosureSigSlotExpr,
  `LeanNative.IR.ClosureSigClass.knownClosure,
  `LeanNative.IR.isNonPropTypeFormer,
  `LeanNative.IR.instDecidableEqClosureSigClass,
  `LeanNative.IR.instInhabitedClosureSigClass,
  `LeanNative.IR.ClosureSigClass.ofNat_ctorIdx,
  `LeanNative.IR.ClosureSigClass.unknown,
  `LeanNative.IR.ClosureSigClass.unknown.elim,
  `LeanNative.IR.ClosureSigClass.ofNat,
  `LeanNative.IR.countRelevantCtorFields,
  `LeanNative.IR.isRelevantClosureCodomain,
  `LeanNative.IR.ClosureSigClass,
  `LeanNative.IR.ClosureSigClass.ctorElimType,
  `LeanNative.IR.countRelevantFieldsAux,
  `LeanNative.IR.ClosureSigClass.ctorElim,
  `LeanNative.IR.ClosureSigClass.knownClosure.elim,
  `LeanNative.IR.collectParamNonProp,
  `LeanNative.IR.isMultiFieldBoxedStruct,
  `LeanNative.IR.isDefinitelyRelevantField,
  `LeanNative.IR.instReprClosureSigClass,
  `LeanNative.IR.ClosureSigClass.notClosure.elim,
  -- ByteArray signature-admission and panic-default helper surface (Slices 26-27:
  -- the Stage 1D ByteArray parameter and return trackers, the borrow-only checkers,
  -- and the panic-default check entry point).
  `LeanNative.IR.isStage1DBaParam,
  `LeanNative.IR.baGroundTypeNames,
  `LeanNative.IR.baLetValueEscapes,
  `LeanNative.IR.baTrackLet,
  `LeanNative.IR.baTypeFuel,
  `LeanNative.IR.baParamAdmit,
  `LeanNative.IR.stage1DByteArrayParamSlot,
  `LeanNative.IR.baArgHits,
  `LeanNative.IR.calleeMayReturnBaM,
  `LeanNative.IR.checkPanicDefaultsM,
  `LeanNative.IR.baBorrowOnly,
  `LeanNative.IR.exprMayContainBa,
  `LeanNative.IR.checkBaBorrowOnlyM,
  `LeanNative.IR.baCtorFieldDoms,
  `LeanNative.IR.baParamMaskM,
  `LeanNative.IR.codeUnboxes,
  `LeanNative.IR.calleeRetMayContainBa,
  -- Proposition-parameter signature-admission helper surface (Slice 28: the Stage 1D
  -- proposition parameter slot classifier).
  `LeanNative.IR.stage1DPropParamSlot,
  -- Partial-application library-target and panic-default helper surface (Slices 30-31:
  -- the 3-tier `pap` funId gates, the zero-erased shim table and its admit, the
  -- ByteArray-parameter `pap` exclusion, and the `obj` panic-default gate; the two
  -- `BridgeState` entries are new structure-field projections, which this pin keeps).
  `LeanNative.IR.BridgeState.papLibNames?,
  `LeanNative.IR.BridgeState.papLocalBase,
  `LeanNative.IR.forallParamDomains,
  `LeanNative.IR.isByteArrayParamExpr,
  `LeanNative.IR.panicObjDefaultOk,
  `LeanNative.IR.papShimParamTysOk,
  `LeanNative.IR.papTargetLibWrapperOkM,
  `LeanNative.IR.papTargetNoBaParam,
  `LeanNative.IR.papTargetNoBaParamM,
  `LeanNative.IR.papTargetShimSymM,
  `LeanNative.IR.papZeroErasedShimAdmit?,
  `LeanNative.IR.papZeroErasedShimTable,
  -- Hosted ByteArray/String shim helper surface (Slice 33: the target-split
  -- `ByteArray.isEmpty` slice normalizer and its recursion worker).
  `LeanNative.IR.normalizeSliceByteArrayIsEmpty,
  `LeanNative.IR.normalizeSliceByteArrayIsEmptyAux,
  -- Signature-classification and single-ctor seeding surface (Slices 34-35: loose-bvar
  -- signature gates, `.oproj` layout indexing, mono-type unfolding, ctor field typing and
  -- seeded known-constructor propagation; the `.go`/`.walk`/`.dropGenParams` entries are
  -- the lifted `let rec` workers of their parent definitions, not Lean-generated names).
  `LeanNative.IR.arrayPreserveArgIndex?,
  `LeanNative.IR.arrayReadArgIndex?,
  `LeanNative.IR.collectKnownFVarCtorsM,
  `LeanNative.IR.collectParamIsPropFormer,
  `LeanNative.IR.ctorFieldTypeAt?,
  `LeanNative.IR.ctorFieldTypeAt?.dropGenParams,
  `LeanNative.IR.ctorFieldTypeAt?.walk,
  `LeanNative.IR.exprMentionsBVarInRange,
  `LeanNative.IR.isDefinitelyErasedGenericField,
  `LeanNative.IR.isPropTypeFormer,
  `LeanNative.IR.isStage1DBareScalarSlotExpr,
  `LeanNative.IR.layoutOprojFieldIndex?,
  `LeanNative.IR.layoutOprojFieldIndexAux,
  `LeanNative.IR.propagateSingleCtorCodeM,
  `LeanNative.IR.singleCtorBoxedAdmit,
  `LeanNative.IR.singleCtorBoxedCtorM,
  `LeanNative.IR.singleRelevantCtorFieldUnderBinder?,
  `LeanNative.IR.singleRelevantCtorFieldUnderBinder?.go,
  `LeanNative.IR.stage1DLooseScalarSlot,
  `LeanNative.IR.unfoldMonoType
]

def expectedPrivateDecls : List Name := [
  `LeanNative.IR.isBuiltinLNIRRuntimeCall,
  `LeanNative.IR.collectDirectCallees,
  `LeanNative.IR.collectArgFVarsImpure,
  `LeanNative.IR.collectCodeTypeExprs,
  `LeanNative.IR.collectLetValueCtorAndCalleeNames,
  `LeanNative.IR.collectCodeCtorAndCalleeNames,
  `LeanNative.IR.mkFreshEmbFVarId,
  `LeanNative.IR.collectGetBangIdxUsage,
  `LeanNative.IR.u64Param,
  `LeanNative.IR.recCallGraphRegMod,
  `LeanNative.IR.gateRejects
]

def checkBridgeHelpersSplitPin : CoreM Unit := do
  let env ← getEnv
  let some idxs := helperModules.mapM env.getModuleIdx?
    | throwError "[BridgeHelpersSplitPin] a BridgeHelpers module is missing from the environment"
  let mut actualPub : Array Name := #[]
  let mut privUser : Std.HashSet Name := {}
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if idxs.contains i then
        match privateToUserName? n with
        | some u => privUser := privUser.insert u
        | none =>
          if !n.isInternalDetail && !isToolchainGeneratedName n then
            actualPub := actualPub.push n
  let expectedSet : Std.HashSet Name := expectedPublicDecls.foldl (fun s n => s.insert n) {}
  let actualSet : Std.HashSet Name := actualPub.foldl (fun s n => s.insert n) {}
  let missingPublic := expectedPublicDecls.filter (fun n => !actualSet.contains n)
  unless missingPublic.isEmpty do
    throwError s!"[BridgeHelpersSplitPin] pinned public declarations missing from the helper modules (deleted or renamed): {missingPublic}"
  let extraPublic := (actualPub.filter (fun n => !expectedSet.contains n)).qsort
    (fun a b => a.quickCmp b == .lt)
  unless extraPublic.isEmpty do
    throwError s!"[BridgeHelpersSplitPin] helper-module public declarations not in the pin (new or leftover): {extraPublic.toList}"
  let missingPrivate := expectedPrivateDecls.filter (fun n => !privUser.contains n)
  unless missingPrivate.isEmpty do
    throwError s!"[BridgeHelpersSplitPin] pinned private declarations missing (deleted or renamed): {missingPrivate}"
  let leakedPrivate := expectedPrivateDecls.filter (fun n => env.contains n)
  unless leakedPrivate.isEmpty do
    throwError s!"[BridgeHelpersSplitPin] private declarations leaked into the public namespace: {leakedPrivate}"

#eval checkBridgeHelpersSplitPin

end LeanNative.Tests.BridgeHelpersSplitPin
