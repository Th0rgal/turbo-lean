import Lean
import TurboLean.ZygoteWorker

namespace TurboLean.Tests.ZygoteWorkerSplitPin

open Lean

/-- Toolchain-generated structure/recursor/deriving machinery, by name shape (ported
from the `BridgeHelpersSplitPin` checker). These names come from Lean's `structure` and
`deriving` elaborators, so a toolchain bump can rename or re-shape them with no change to
the worker modules; the deriving sub-definitions (`.repr`/`.default`/`.decEq`/`.beq`) are
filtered only under an `inst*` parent, so a hand-written `Foo.default` stays pinned. -/
def isToolchainGeneratedName : Name → Bool
  | .str p s =>
    s == "casesOn" || s == "rec" || s == "recOn" || s == "brecOn" || s == "binductionOn" ||
    s == "noConfusion" || s == "noConfusionType" || s == "ctorIdx" ||
    s == "sizeOf_spec" || s == "injEq" || s == "inj" ||
    ((s == "repr" || s == "default" || s == "decEq" || s == "beq") &&
      (match p with | .str _ ps => ps.startsWith "inst" | _ => false))
  | _ => false

/-- The instance is the first baseline declaration (its `Env`-resident position); the six shim publics follow the shim invocation. The walk below pins baseline source order by owning-module index. -/
def expectedPublicDecls : List Name := [
  `TurboLean.ZygoteWorker.instMonadEnvReaderTEnvironmentId_turboLean,
  `TurboLean.ZygoteWorker.replayKernelConstants,
  `TurboLean.ZygoteWorker.checkKernelDecl,
  `TurboLean.ZygoteWorker.publicImportArtifacts,
  `TurboLean.ZygoteWorker.monoTypeModuleEntries,
  `TurboLean.ZygoteWorker.hasMonoTypeModuleEntries,
  `TurboLean.ZygoteWorker.originatingMessage?,
  `TurboLean.ZygoteWorker.hexDigitVal,
  `TurboLean.ZygoteWorker.decodeHexToString,
  `TurboLean.ZygoteWorker.encodeStringToHex,
  `TurboLean.ZygoteWorker.encodeHexList,
  `TurboLean.ZygoteWorker.decodeHexList,
  `TurboLean.ZygoteWorker.encodeHexPairs,
  `TurboLean.ZygoteWorker.decodeHexPairs,
  `TurboLean.ZygoteWorker.parseModuleName,
  `TurboLean.ZygoteWorker.parseImportsCsvSpec,
  `TurboLean.ZygoteWorker.parseImportsCsv,
  `TurboLean.ZygoteWorker.coalesceImportsCsv,
  `TurboLean.ZygoteWorker.deriveEvalMainModule,
  `TurboLean.ZygoteWorker.jsonEscape,
  `TurboLean.ZygoteWorker.jsonStrList,
  `TurboLean.ZygoteWorker.jsonKvObj,
  `TurboLean.ZygoteWorker.stderrReplyMark,
  `TurboLean.ZygoteWorker.emitZygoteReply,
  `TurboLean.ZygoteWorker.satSolverRef,
  `TurboLean.ZygoteWorker.withToolchainSatSolver,
  `TurboLean.ZygoteWorker.isAllowedLeanOption,
  `TurboLean.ZygoteWorker.stripWeakPrefixes,
  `TurboLean.ZygoteWorker.applyEncodedLeanArgs,
  `TurboLean.ZygoteWorker.runtimePanicErr,
  `TurboLean.ZygoteWorker.isRuntimePanicText,
  `TurboLean.ZygoteWorker.isAllowedStandardAxiom,
  `TurboLean.ZygoteWorker.globMatch,
  `TurboLean.ZygoteWorker.isAllowedAxiom,
  `TurboLean.ZygoteWorker.exprEqModLetNondep,
  `TurboLean.ZygoteWorker.isExplicitSorryBody,
  `TurboLean.ZygoteWorker.isExplicitSorryStub,
  `TurboLean.ZygoteWorker.canonicalComponent,
  `TurboLean.ZygoteWorker.canonicalName,
  `TurboLean.ZygoteWorker.collectDeclAxioms,
  `TurboLean.ZygoteWorker.hydrateOnePersistentExt,
  `TurboLean.ZygoteWorker.hydrateMetaAuditEnv,
  `TurboLean.ZygoteWorker.hydrateRecAuditEnv,
  `TurboLean.ZygoteWorker.isCoreRecCombinator,
  `TurboLean.ZygoteWorker.checkRecAuditThmDecl,
  `TurboLean.ZygoteWorker.checkRecAuditDefEqKernel,
  `TurboLean.ZygoteWorker.unfoldCliqueAuxThms,
  `TurboLean.ZygoteWorker.reconstructStructuralClique,
  `TurboLean.ZygoteWorker.checkStructuralClique,
  `TurboLean.ZygoteWorker.auditIsForallMotive,
  `TurboLean.ZygoteWorker.auditSplitMatchOrCasesOn,
  `TurboLean.ZygoteWorker.existingAuditMatchArgPusher?,
  `TurboLean.ZygoteWorker.mkAuditMatchArgPusher,
  `TurboLean.ZygoteWorker.auditPushMatcherArgProc,
  `TurboLean.ZygoteWorker.declMatchesAuditScope,
  `TurboLean.ZygoteWorker.checkWFClique,
  `TurboLean.ZygoteWorker.checkPFClique,
  `TurboLean.ZygoteWorker.checkRecursionCliqueMeta,
  `TurboLean.ZygoteWorker.isCompilerPartialRecDefn,
  `TurboLean.ZygoteWorker.hostNameComponents,
  `TurboLean.ZygoteWorker.userNameComponents,
  `TurboLean.ZygoteWorker.parseHostTarget,
  `TurboLean.ZygoteWorker.parseExactRootName,
  `TurboLean.ZygoteWorker.hasFastVerifyComp,
  `TurboLean.ZygoteWorker.kernelThmTypesAlphaEq,
  `TurboLean.ZygoteWorker.parseFastVerifyMapEntries,
  `TurboLean.ZygoteWorker.validateFastVerifyKernelMap,
  `TurboLean.ZygoteWorker.nameMatchesHostTargetPrefix,
  `TurboLean.ZygoteWorker.nameMatchesHostTargetExact,
  `TurboLean.ZygoteWorker.ownedByTarget,
  `TurboLean.ZygoteWorker.stubNameHits,
  `TurboLean.ZygoteWorker.resolveStubNames,
  `TurboLean.ZygoteWorker.stubExemptSet,
  `TurboLean.ZygoteWorker.unexemptPrefixStub,
  `TurboLean.ZygoteWorker.declaresHostName,
  `TurboLean.ZygoteWorker.kernelPolicyHint,
  `TurboLean.ZygoteWorker.auditNewKernelDecls,
  `TurboLean.ZygoteWorker.countExprDagNodes,
  `TurboLean.ZygoteWorker.stripForallConcl,
  `TurboLean.ZygoteWorker.extractNewDeclGoalHead,
  `TurboLean.ZygoteWorker.countNewDeclExprNodes,
  `TurboLean.ZygoteWorker.collectNewDeclUsedConstants,
  `TurboLean.ZygoteWorker.eqConstantInfo,
  `TurboLean.ZygoteWorker.kernelReplayNewDecls,
  `TurboLean.ZygoteWorker.hashBytesBlake3Hex,
  `TurboLean.ZygoteWorker.kernelStatementHash,
  `TurboLean.ZygoteWorker.collectNewTheoremTypeHashes,
  `TurboLean.ZygoteWorker.runCommandsFromState,
  `TurboLean.ZygoteWorker.writeAuditedModuleOlean,
  `TurboLean.ZygoteWorker.writeVerifiedModuleOlean,
  `TurboLean.ZygoteWorker.writeVerifiedOutlineOlean,
  `TurboLean.ZygoteWorker.environmentOnlyPrefix,
  `TurboLean.ZygoteWorker.compactPrefix?,
  `TurboLean.ZygoteWorker.checkShardWithEnv,
  `TurboLean.ZygoteWorker.serializeForkCandResult,
  `TurboLean.ZygoteWorker.deserializeForkCandResult,
  `TurboLean.ZygoteWorker.checkShardWithEnvForked,
  `TurboLean.ZygoteWorker.runBatchFissionSubs,
  `TurboLean.ZygoteWorker.runRaceCandidatesSubsSequential,
  `TurboLean.ZygoteWorker.runRaceCandidatesSubs,
  `TurboLean.ZygoteWorker.isWhitelistedInitExecUnsafe,
  `TurboLean.ZygoteWorker.isWhitelistedInitExecBridge,
  `TurboLean.ZygoteWorker.collectForbiddenAxiomsByDeclWithMemo,
  `TurboLean.ZygoteWorker.nestedContainerAllowlist,
  `TurboLean.ZygoteWorker.plainContainerSort,
  `TurboLean.ZygoteWorker.plainContainerParamsOk,
  `TurboLean.ZygoteWorker.nonLiftingPolySum,
  `TurboLean.ZygoteWorker.plainNestedContainer,
  `TurboLean.ZygoteWorker.plainCtorFieldsOk,
  `TurboLean.ZygoteWorker.plainFieldOk,
  `TurboLean.ZygoteWorker.nestedOccurrencesAllowed,
  `TurboLean.ZygoteWorker.nestedInductiveAllowed,
  `TurboLean.ZygoteWorker.isKernelConstantReachable,
  `TurboLean.ZygoteWorker.csimpCandidatePair?,
  `TurboLean.ZygoteWorker.csimpReplacementPair?,
  `TurboLean.ZygoteWorker.compilerAuditCodeViolations,
  `TurboLean.ZygoteWorker.hydrateCompilerAuditEnv,
  `TurboLean.ZygoteWorker.compilerAuditEligible,
  `TurboLean.ZygoteWorker.runPureLcnfPass,
  `TurboLean.ZygoteWorker.compileSingleBaseLcnfDecl,
  `TurboLean.ZygoteWorker.compileSingleToLcnfDecl,
  `TurboLean.ZygoteWorker.lcnfDeclAlphaEqv,
  `TurboLean.ZygoteWorker.isSpecGeneratedConstPair,
  `TurboLean.ZygoteWorker.lcnfPureAlphaEqvModuloSpec,
  `TurboLean.ZygoteWorker.lcnfDeclAlphaEqvModuloSpec,
  `TurboLean.ZygoteWorker.isOpaqueBaseStub,
  `TurboLean.ZygoteWorker.collectModuleStoredBaseDecls,
  `TurboLean.ZygoteWorker.collectLcnfPureConsts,
  `TurboLean.ZygoteWorker.collectIrFnBodyCalls,
  `TurboLean.ZygoteWorker.collectCompiledCodeConsts,
  `TurboLean.ZygoteWorker.safeUnsafeCallWrapperParent?,
  `TurboLean.ZygoteWorker.safeUnsafeCallWrapperBridgeParent?,
  `TurboLean.ZygoteWorker.isPinnedFfiOpaque,
  `TurboLean.ZygoteWorker.collectStubDecls,
  `TurboLean.ZygoteWorker.readAuditedModulePartsAt,
  `TurboLean.ZygoteWorker.readAuditedModuleParts,
  `TurboLean.ZygoteWorker.dupTheoremMatch,
  `TurboLean.ZygoteWorker.verifyProofIrrelevantOleanUpdate,
  `TurboLean.ZygoteWorker.replayFullModulesOnto,
  `TurboLean.ZygoteWorker.validatedDeclNames,
  `TurboLean.ZygoteWorker.kernelRefsOf,
  `TurboLean.ZygoteWorker.sliceImportClosure,
  `TurboLean.ZygoteWorker.replayValidatedModules,
  `TurboLean.ZygoteWorker.replayValidatedModulesOrThrow,
  `TurboLean.ZygoteWorker.replayAuditedModule,
  `TurboLean.ZygoteWorker.replayAuditedModuleClosure,
  `TurboLean.ZygoteWorker.replaySliceAgainstSpine,
  `TurboLean.ZygoteWorker.spineReplayChild,
  `TurboLean.ZygoteWorker.kernelReplaySpineServer,
  `TurboLean.ZygoteWorker.evalKernelReplayChildOutput,
  `TurboLean.ZygoteWorker.auditImportedModulesInEnv,
  `TurboLean.ZygoteWorker.auditShardModule,
  `TurboLean.ZygoteWorker.evalAuditSubSliceChildOutput,
  `TurboLean.ZygoteWorker.auditModuleSlice,
  `TurboLean.ZygoteWorker.auditCompiledModules,
  `TurboLean.ZygoteWorker.dumpPublicSignatureJson,
  `TurboLean.ZygoteWorker.TimeoutHotspotEntry,
  `TurboLean.ZygoteWorker.SimpHotspotEntry,
  `TurboLean.ZygoteWorker.diagnoseShardHotspots,
  `main
]

/-- Worker-module public declarations outside the ordered baseline list above: structure
machinery (`mk`, projections, instance names) and nested helper definitions. Regenerated,
not hand-merged: derive with the same walk `checkZygoteWorkerSplitPin` runs (constants
owned by the worker modules, minus private names, `Name.isInternalDetail` names and
`isToolchainGeneratedName` names), then subtract `expectedPublicDecls`. Kept separate so
the order walk below stays over the baseline list. -/
def expectedPublicMachineryDecls : List Name := [
  `TurboLean.ZygoteWorker.extractGoalCountAndTarget,
  `TurboLean.ZygoteWorker.runDiagnoseBatchSubs,
  `TurboLean.ZygoteWorker.buildCandidateFailuresSuffix,
  `TurboLean.ZygoteWorker.TimeoutHotspotEntry.mk,
  `TurboLean.ZygoteWorker.formatCandidateFailureJson,
  `TurboLean.ZygoteWorker.truncateCompactChars,
  `TurboLean.ZygoteWorker.targetAxiomsJsonSuffix,
  `TurboLean.ZygoteWorker.checkShardWithEnvForkedAndAudit,
  `TurboLean.ZygoteWorker.collectDeclAxiomsWithState,
  `TurboLean.ZygoteWorker.hasNearMissTrigger,
  `TurboLean.ZygoteWorker.formatBatchDiagJson,
  `TurboLean.ZygoteWorker.SimpHotspotEntry.mk,
  `TurboLean.ZygoteWorker.collectTargetTransitiveAxioms,
  `TurboLean.ZygoteWorker.TimeoutHotspotEntry.elapsedMs,
  `TurboLean.ZygoteWorker.isDerivedCtorIdxImplDecl,
  `TurboLean.ZygoteWorker.TimeoutHotspotEntry.heartbeats,
  `TurboLean.ZygoteWorker.collectEnvModuleCSimp,
  `TurboLean.ZygoteWorker.collectAxiomsTarjan,
  `TurboLean.ZygoteWorker.extractFirstErrorLine,
  `TurboLean.ZygoteWorker.isDerivedCtorIdxImplPair,
  `TurboLean.ZygoteWorker.checkShardWithEnvAndAudit,
  `TurboLean.ZygoteWorker.constAxiomEdges,
  `TurboLean.ZygoteWorker.readAllowedAxiomPatterns,
  `TurboLean.ZygoteWorker.boundedEditDistance,
  `TurboLean.ZygoteWorker.mergeModuleCSimpMaps,
  `TurboLean.ZygoteWorker.ImportedAxiomMemo,
  `TurboLean.ZygoteWorker.extractNearMissQueries,
  `TurboLean.ZygoteWorker.checkShardWithEnvAndNearMiss,
  `TurboLean.ZygoteWorker.isDerivedCtorIdxCore,
  `TurboLean.ZygoteWorker.collectImportedAxiomsTarjan,
  `TurboLean.ZygoteWorker.decodeTargetAxiomsField,
  `TurboLean.ZygoteWorker.ppConstantTypeCompact,
  `TurboLean.ZygoteWorker.scanEnvNearMisses,
  `TurboLean.ZygoteWorker.parseRaceForkCapHex?,
  `TurboLean.ZygoteWorker.deserializeForkCandResultExt,
  `TurboLean.ZygoteWorker.computeNearMissLemmas,
  `TurboLean.ZygoteWorker.nearMissJsonSuffix,
  `TurboLean.ZygoteWorker.TimeoutHotspotEntry.kind,
  `TurboLean.ZygoteWorker.TimeoutHotspotEntry.line,
  `TurboLean.ZygoteWorker.SimpHotspotEntry.attempts,
  `TurboLean.ZygoteWorker.SimpHotspotEntry.succeeded,
  `TurboLean.ZygoteWorker.containsSubstr,
  `TurboLean.ZygoteWorker.nearMissJsonArrayBody,
  `TurboLean.ZygoteWorker.deserializeForkCandResultWithAudit,
  `TurboLean.ZygoteWorker.dumpModuleCSimpJson,
  `TurboLean.ZygoteWorker.jsonStrListMap,
  `TurboLean.ZygoteWorker.collectDeclAxiomsIO,
  `TurboLean.ZygoteWorker.TimeoutHotspotEntry.label,
  `TurboLean.ZygoteWorker.ImportedAxiomMemo.mk,
  `TurboLean.ZygoteWorker.SimpHotspotEntry.lemmaName,
  `TurboLean.ZygoteWorker.auditImportedModulesInEnv.findKernelOwner,
  `TurboLean.ZygoteWorker.checkShardWithEnvForkedAndNearMiss,
  `TurboLean.ZygoteWorker.buildBatchDiagnosticsSuffix,
  `TurboLean.ZygoteWorker.collectAxiomsTarjanWithDirect,
  `TurboLean.ZygoteWorker.QuotedParseVerdict.violation.elim,
  `TurboLean.ZygoteWorker.stxContainsGrammarDeclKind,
  `TurboLean.ZygoteWorker.verifyQuotedMacroCmdFile,
  `TurboLean.ZygoteWorker.loopVerifyQuotedParse,
  `TurboLean.ZygoteWorker.QuotedParseVerdict.ctorElimType,
  `TurboLean.ZygoteWorker.QuotedParseVerdict.ctorElim,
  `TurboLean.ZygoteWorker.QuotedParseVerdict.ok,
  `TurboLean.ZygoteWorker.processCommandsChecked,
  `TurboLean.ZygoteWorker.processCommandChecked,
  `TurboLean.ZygoteWorker.QuotedParseVerdict,
  `TurboLean.ZygoteWorker.stxHasDynamicGrammarPayload,
  `TurboLean.ZygoteWorker.stxMentionsAnyCheckingWeakeningToken,
  `TurboLean.ZygoteWorker.constAxiomEdgesInEnv,
  `TurboLean.ZygoteWorker.stxIdentContainsSyntaxHookAttr,
  `TurboLean.ZygoteWorker.QuotedParseVerdict.importMissing.elim,
  `TurboLean.ZygoteWorker.mkPoisonGateElab,
  `TurboLean.ZygoteWorker.QuotedParseVerdict.importMissing,
  `TurboLean.ZygoteWorker.stxHasLowLevelSyntaxHookAttr,
  `TurboLean.ZygoteWorker.stxHasUnquotedExecOrWeakeningCmd,
  `TurboLean.ZygoteWorker.isDynamicParserApiIdent,
  `TurboLean.ZygoteWorker.isQuotedGrammarKeywordAtom,
  `TurboLean.ZygoteWorker.isLowLevelSyntaxHookAttrName,
  `TurboLean.ZygoteWorker.loopCommandsChecked,
  `TurboLean.ZygoteWorker.QuotedParseVerdict.ok.elim,
  `TurboLean.ZygoteWorker.resolveExportSnapshotImportArts,
  `TurboLean.ZygoteWorker.isStaticTopLevelGrammarDecl,
  `TurboLean.ZygoteWorker.isGrammarDeclKindName,
  `TurboLean.ZygoteWorker.stxHasUnquotedCheckingWeakeningCmd,
  `TurboLean.ZygoteWorker.installPoisonGateElabs,
  `TurboLean.ZygoteWorker.QuotedParseVerdict.violation,
  `TurboLean.ZygoteWorker.ProvedRunsCertContext,
  `TurboLean.ZygoteWorker.ProvedRunsCertContext.manifestParseOk,
  `TurboLean.ZygoteWorker.ProvedRunsCertContext.mk,
  `TurboLean.ZygoteWorker.ProvedRunsCertContext.modFiles,
  `TurboLean.ZygoteWorker.ProvedRunsCertContext.pins,
  `TurboLean.ZygoteWorker.ProvedRunsCertContext.slices,
  `TurboLean.ZygoteWorker.ProvedRunsCertContext.twinPairs,
  `TurboLean.ZygoteWorker.ProvedRunsTrustBypass,
  `TurboLean.ZygoteWorker.ProvedRunsTrustBypass.declName,
  `TurboLean.ZygoteWorker.ProvedRunsTrustBypass.detail,
  `TurboLean.ZygoteWorker.ProvedRunsTrustBypass.kind,
  `TurboLean.ZygoteWorker.ProvedRunsTrustBypass.line,
  `TurboLean.ZygoteWorker.ProvedRunsTrustBypass.mk,
  `TurboLean.ZygoteWorker.ProvedRunsTrustBypass.modName,
  `TurboLean.ZygoteWorker.ProvedRunsTrustBypass.userDecl,
  `TurboLean.ZygoteWorker.hydrateProvedRunsEnv,
  `TurboLean.ZygoteWorker.provedRunsAuditCliMain,
  `TurboLean.ZygoteWorker.provedRunsCleanExpr,
  `TurboLean.ZygoteWorker.provedRunsCollectIrCalls,
  `TurboLean.ZygoteWorker.provedRunsCollectLcnfConsts,
  `TurboLean.ZygoteWorker.provedRunsComputeTransitiveTwinBridges,
  `TurboLean.ZygoteWorker.provedRunsDeclLine,
  `TurboLean.ZygoteWorker.provedRunsDecodeHexUtf8?,
  `TurboLean.ZygoteWorker.provedRunsEquivHeads?,
  `TurboLean.ZygoteWorker.provedRunsHasValidPrivateAncestor,
  `TurboLean.ZygoteWorker.provedRunsHexNibble?,
  `TurboLean.ZygoteWorker.provedRunsIsCertModuleName,
  `TurboLean.ZygoteWorker.provedRunsIsForbiddenUnwaiverableAxiom,
  `TurboLean.ZygoteWorker.provedRunsIsMainEntry,
  `TurboLean.ZygoteWorker.provedRunsIsOwnModulePrivate,
  `TurboLean.ZygoteWorker.provedRunsNodeId,
  `TurboLean.ZygoteWorker.provedRunsParseCertContextHex,
  `TurboLean.ZygoteWorker.provedRunsParseTrustBoundaryKind?,
  `TurboLean.ZygoteWorker.provedRunsPeelForall,
  `TurboLean.ZygoteWorker.provedRunsReplayModule,
  `TurboLean.ZygoteWorker.provedRunsSplitTwinStem,
  `TurboLean.ZygoteWorker.provedRunsTrustBypassToJson,
  `TurboLean.ZygoteWorker.provedRunsTwinSuffixes,
  `TurboLean.ZygoteWorker.ImportedAxiomMemo.memo
]

def expectedPrivateDecls : List Name := [
  `TurboLean.ZygoteWorker.auditTicks,
  `TurboLean.ZygoteWorker.auditSample,
  `TurboLean.ZygoteWorker.formatReducibilityStatus,
  `TurboLean.ZygoteWorker.formatInlineAttr,
  `TurboLean.ZygoteWorker.formatHintsStr,
  `TurboLean.ZygoteWorker.formatQuotStr,
  `TurboLean.ZygoteWorker.formatConstantExportPayload,
  `TurboLean.ZygoteWorker.formatAttrKind,
  `TurboLean.ZygoteWorker.formatDiscrKey,
  `TurboLean.ZygoteWorker.formatInstanceEntry,
  `TurboLean.ZygoteWorker.formatSimpEntry,
  `TurboLean.ZygoteWorker.formatExternEntry,
  `TurboLean.ZygoteWorker.formatConstKind,
  `TurboLean.ZygoteWorker.formatCoeFnType,
  `TurboLean.ZygoteWorker.formatHeadIndex,
  `TurboLean.ZygoteWorker.formatGrindEntry,
  `TurboLean.ZygoteWorker.formatLcnfSignature,
  `TurboLean.ZygoteWorker.formatLcnfDeclIO,
  `TurboLean.ZygoteWorker.formatNoConfusionInfo,
  `TurboLean.ZygoteWorker.formatTrivialStructOpt,
  `TurboLean.ZygoteWorker.formatCtorFieldInfo,
  `TurboLean.ZygoteWorker.isWhitelistedPublicSigExtName,
  `TurboLean.ZygoteWorker.walkHotspotMessageData,
  `TurboLean.ZygoteWorker.isLeanIdentChar,
  `TurboLean.ZygoteWorker.extractIdentAfterTrigger,
  `TurboLean.ZygoteWorker.extractSynthHeadAfterTrigger,
  `TurboLean.ZygoteWorker.isAutoGeneratedSuffix,
  `TurboLean.ZygoteWorker.isSkipConstantName,
  `TurboLean.ZygoteWorker.lastNameSeg,
  `TurboLean.ZygoteWorker.parentNameSeg,
  `TurboLean.ZygoteWorker.splitQueryParts,
  `TurboLean.ZygoteWorker.scoreCandidate,
  `TurboLean.ZygoteWorker.insertTopCandidate
]


/-- Exact compiled private names of the shipped revised-decomposition tree, including `NearMiss`: all
baseline names keep their monolith mangling except the documented inherent drift:
(a) the `initialize satSolverRef` module initializer now elaborates in `Wire` (its only
consumer, `Wire.lean`, reads the ref; hoisting it into the root would cycle the import
graph), so `initFn._@` carries the `Wire` module component with identical stable digits;
(b) `walkHotspotMessageData`'s matcher-aux set renumbers because the earlier ranges are
imported modules, changing delta-reduction paths during equation compilation. -/
def expectedPrivateMangledStrings : List String := [
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.auditTicks",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.auditSample",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatAttrKind",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatAttrKind.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatCoeFnType",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatCoeFnType.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatConstKind",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatConstKind.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatConstantExportPayload",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatConstantExportPayload.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatCtorFieldInfo",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatCtorFieldInfo.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatDiscrKey",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatDiscrKey.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatExternEntry",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatExternEntry.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatGrindEntry",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatGrindEntry.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatHeadIndex",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatHeadIndex.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatHintsStr",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatHintsStr.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatInlineAttr",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatInlineAttr.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatInstanceEntry",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatLcnfDeclIO",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatLcnfDeclIO.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatLcnfDeclIO.match_3",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatLcnfSignature",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatNoConfusionInfo",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatNoConfusionInfo.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatQuotStr",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatQuotStr.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatReducibilityStatus",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatReducibilityStatus.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatSimpEntry",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatSimpEntry.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatSimpEntry.match_3",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatTrivialStructOpt",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatTrivialStructOpt.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.isWhitelistedPublicSigExtName",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData._sparseCasesOn_10",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData._sparseCasesOn_3",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData._unsafe_rec",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData.match_10",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData.match_3",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData.match_6",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData.match_8",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.«command#emit_zygote_toolchain_shims»",
  "_private.TurboLean.ZygoteWorker.Wire.0.TurboLean.ZygoteWorker.initFn._@.TurboLean.ZygoteWorker.Wire.1241512177._hygCtx._hyg.2",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.extractIdentAfterTrigger",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.extractIdentAfterTrigger._sparseCasesOn_1",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.extractIdentAfterTrigger.match_1",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.extractSynthHeadAfterTrigger",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.insertTopCandidate",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.insertTopCandidate.match_1",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.isAutoGeneratedSuffix",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.isLeanIdentChar",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.isSkipConstantName",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.isSkipConstantName._sparseCasesOn_1",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.isSkipConstantName.match_1",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.lastNameSeg",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.parentNameSeg",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.parentNameSeg.match_1",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.scoreCandidate",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.scoreCandidate.match_1",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.splitQueryParts",
  "_private.TurboLean.ZygoteWorker.NearMiss.0.TurboLean.ZygoteWorker.splitQueryParts.match_1"
]

/-- The 45 baseline private names that must remain verbatim regardless of decomposition. -/
def baselineStablePrivateStrings : List String := [
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatAttrKind",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatAttrKind.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatCoeFnType",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatCoeFnType.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatConstKind",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatConstKind.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatConstantExportPayload",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatConstantExportPayload.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatCtorFieldInfo",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatCtorFieldInfo.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatDiscrKey",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatDiscrKey.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatExternEntry",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatExternEntry.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatGrindEntry",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatGrindEntry.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatHeadIndex",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatHeadIndex.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatHintsStr",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatHintsStr.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatInlineAttr",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatInlineAttr.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatInstanceEntry",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatLcnfDeclIO",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatLcnfDeclIO.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatLcnfDeclIO.match_3",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatLcnfSignature",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatNoConfusionInfo",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatNoConfusionInfo.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatQuotStr",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatQuotStr.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatReducibilityStatus",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatReducibilityStatus.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatSimpEntry",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatSimpEntry.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatSimpEntry.match_3",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatTrivialStructOpt",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.formatTrivialStructOpt.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.isWhitelistedPublicSigExtName",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData._unsafe_rec",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData.match_1",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData.match_6",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.walkHotspotMessageData.match_8",
  "_private.TurboLean.ZygoteWorker.0.TurboLean.ZygoteWorker.«command#emit_zygote_toolchain_shims»"
]

/-- Shim-generated public declarations: the `#emit_zygote_toolchain_shims` invocation is
root-resident (its private `formatReducibilityStatus` is consumed by the root signature-audit
code), so these six publics necessarily elaborate in the root module after all imported
submodules, unlike their baseline position between the instance and `Wire`. -/
def rootResidentShimPublics : List Name := [
  `TurboLean.ZygoteWorker.replayKernelConstants,
  `TurboLean.ZygoteWorker.checkKernelDecl,
  `TurboLean.ZygoteWorker.publicImportArtifacts,
  `TurboLean.ZygoteWorker.monoTypeModuleEntries,
  `TurboLean.ZygoteWorker.hasMonoTypeModuleEntries,
  `TurboLean.ZygoteWorker.originatingMessage?
]

/-- The only ZygoteWorker-family submodules permitted by the revised decomposition. -/
def expectedSplitModules : List Name := [
  `TurboLean.ZygoteWorker.Env,
  `TurboLean.ZygoteWorker.Wire,
  `TurboLean.ZygoteWorker.KernelAudit,
  `TurboLean.ZygoteWorker.NearMiss,
  `TurboLean.ZygoteWorker.ProvedRuns
]

/-- Submodules that must not exist (folded back into the root module). -/
def removedSplitModules : List Name := [
  `TurboLean.ZygoteWorker.StatementHashing,
  `TurboLean.ZygoteWorker.Signature,
  `TurboLean.ZygoteWorker.Replay,
  `TurboLean.ZygoteWorker.Compiler,
  `TurboLean.ZygoteWorker.Hotspots
]

def checkZygoteWorkerSplitPin : CoreM Unit := do
  let env ← getEnv
  let missingPublic := expectedPublicDecls.filter fun n => !env.contains n
  if !missingPublic.isEmpty then
    throwError s!"[ZygoteWorkerSplitPin] missing public declarations: {missingPublic}"
  let leakedPrivate := expectedPrivateDecls.filter fun n => env.contains n
  if !leakedPrivate.isEmpty then
    throwError s!"[ZygoteWorkerSplitPin] private declarations leaked into public environment: {leakedPrivate}"
  for m in expectedSplitModules do
    if (env.getModuleIdx? m).isNone then
      throwError s!"[ZygoteWorkerSplitPin] expected split module missing: {m}"
  for m in removedSplitModules do
    if (env.getModuleIdx? m).isSome then
      throwError s!"[ZygoteWorkerSplitPin] removed split module still present: {m}"
  -- Two-way inventory comparison (ported from the BridgeHelpersSplitPin checker): derive
  -- the ACTUAL public and private inventory of the worker modules and compare both
  -- directions, so a new or leftover public declaration fails the pin (not only a deleted
  -- listed one) and a deleted private fails it (not only a leaked one).
  let workerModules := `TurboLean.ZygoteWorker :: expectedSplitModules
  let workerIdxs ← workerModules.mapM fun m => do
    let some idx := env.getModuleIdx? m
      | throwError s!"[ZygoteWorkerSplitPin] worker module missing from the environment: {m}"
    pure idx.toNat
  let mut actualPub : Array Name := #[]
  let mut privUser : Std.HashSet Name := {}
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if workerIdxs.contains i.toNat then
        match privateToUserName? n with
        | some u => privUser := privUser.insert u
        | none =>
          if !n.isInternalDetail && !isToolchainGeneratedName n then
            actualPub := actualPub.push n
  let expectedSet : Std.HashSet Name :=
    (expectedPublicDecls ++ expectedPublicMachineryDecls).foldl (fun s n => s.insert n) {}
  let actualSet : Std.HashSet Name := actualPub.foldl (fun s n => s.insert n) {}
  let missingFromModules := (expectedPublicDecls ++ expectedPublicMachineryDecls).filter
    fun n => !actualSet.contains n
  unless missingFromModules.isEmpty do
    throwError s!"[ZygoteWorkerSplitPin] pinned public declarations missing from the worker modules (deleted or renamed): {missingFromModules}"
  let extraPublic := (actualPub.filter fun n => !expectedSet.contains n).qsort
    fun a b => a.quickCmp b == .lt
  unless extraPublic.isEmpty do
    throwError s!"[ZygoteWorkerSplitPin] worker-module public declarations not in the pin (new or leftover): {extraPublic.toList}"
  let missingPrivate := expectedPrivateDecls.filter fun n => !privUser.contains n
  unless missingPrivate.isEmpty do
    throwError s!"[ZygoteWorkerSplitPin] pinned private declarations missing (deleted or renamed): {missingPrivate}"
  let mut lastIdx : Option ModuleIdx := none
  for n in expectedPublicDecls do
    let some idx := env.getModuleIdxFor? n |
      throwError s!"[ZygoteWorkerSplitPin] public declaration has no module: {n}"
    if rootResidentShimPublics.contains n then
      continue
    if let some prev := lastIdx then
      if idx.toNat < prev.toNat then
        throwError s!"[ZygoteWorkerSplitPin] declaration order drift: {n} (module idx {idx.toNat}) after module idx {prev.toNat}"
    lastIdx := some idx
  let actualMangled := ((env.constants.toList.map (·.1)).filter
    (fun n => (`_private.TurboLean.ZygoteWorker).isPrefixOf n)) |>.map (·.toString)
  let actualSorted := actualMangled.toArray.qsort (· < ·)
  let expectedSorted := expectedPrivateMangledStrings.toArray.qsort (· < ·)
  if actualSorted != expectedSorted then
    let missing := expectedPrivateMangledStrings.filter fun n => !actualMangled.contains n
    let extra := actualMangled.filter fun n => !expectedPrivateMangledStrings.contains n
    throwError s!"[ZygoteWorkerSplitPin] compiled private names diverge from pin ({expectedSorted.size} names): missing={missing.take 5} extra={extra.take 5}"
  for n in baselineStablePrivateStrings do
    if !actualMangled.contains n then
      throwError s!"[ZygoteWorkerSplitPin] baseline-stable private name lost: {n}"

  let doubledNamespace := (env.constants.toList.map (·.1)).filter
    fun n => (`TurboLean.ZygoteWorker.TurboLean).isPrefixOf n
  if !doubledNamespace.isEmpty then
    throwError s!"[ZygoteWorkerSplitPin] doubled-namespace drift (baseline instance must keep single prefix): {doubledNamespace}"
  IO.println s!"[ZygoteWorkerSplitPin] two-way inventory: {actualPub.size} public declarations and {privUser.size} resolved private names; extraPublic=0 missingPrivate=0"

#eval checkZygoteWorkerSplitPin

end TurboLean.Tests.ZygoteWorkerSplitPin
