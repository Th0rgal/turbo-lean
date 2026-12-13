/-
  TurboLean.PolicyGates: Canonical Pure Unboxed Scalar C-ABI Policy Gates (`0 import Lean`, `0 sorryAx`)
  Contains all `@[inline, export]` functions (`turbo_spec_*`) over `Bool`, `UInt8`, `UInt32`, `UInt64`
  with zero `Nat`, zero `String`, and zero `Repr` structures so `lean TurboLean/PolicyGates.lean -c ...`
  + `ld -r --gc-sections` produces a self-contained static archive (`libturbo_spec_cabi.a`) with 0
  undefined symbols and zero hand-written C fallbacks.
  Separates the build/DAG/cache policy gate surface (`TurboLean.PolicyGates`) from the dependent
  CIC typechecker kernel (`ConLeche` in `TurboLean/ConLeche.lean`).
-/

namespace TurboLean.PolicyGates

/-- Wire tags match Rust MaterializeMode. Unknown tags fail closed. -/
@[inline, export turbo_spec_materialize_mode_allowed]
def materializeModeAllowed (mode : UInt8) (detached linkOk verified : Bool) : Bool :=
  (mode == 0 && !detached && linkOk) || mode == 1 || (mode == 2 && verified)

@[inline, export turbo_spec_validate_materialize_plan]
def validateMaterializePlanC (safe unique covered declared : Bool) : Bool :=
  safe && unique && covered && declared

@[inline]
def canSafelyFissionHavePrologue (prologueContainsIntro : Bool) : Bool := !prologueContainsIntro

@[inline]
def riscvDivU64Spec (lhs rhs : UInt64) : UInt64 := if rhs == 0 then 0xffffffffffffffff else lhs / rhs

@[inline]
def riscvRemU64Spec (lhs rhs : UInt64) : UInt64 := if rhs == 0 then lhs else lhs % rhs

@[inline]
def specAuditWitnessGate (posOk negRefuted : Bool) : Bool :=
  posOk && negRefuted

@[inline]
def isScopeIsolatedForFastOlean (openSectionDepth hasSectionLocalVar : Bool) : Bool :=
  !openSectionDepth && !hasSectionLocalVar

@[inline]
def verifyDagScheduleStep (inDegree completedDeps totalDeps visitedNodes totalNodes : UInt64) : Bool :=
  inDegree == 0 && completedDeps == totalDeps && visitedNodes < totalNodes

@[inline]
def verifyModuleCacheKey (toolchainMatch argsMatch srcMatch depOleansMatch configMatch : Bool) : Bool :=
  toolchainMatch && argsMatch && srcMatch && depOleansMatch && configMatch

@[inline]
def verifyModuleArtifactSet (hasOlean hasIlean isModule hasServerOlean hasPrivateOlean needsC hasC : Bool) : Bool :=
  hasOlean && hasIlean && (!isModule || (hasServerOlean && hasPrivateOlean)) && (!needsC || hasC)

@[inline]
def verifyStaticLakeConfig (hasConfig hasDynamicScript hasUnbuiltExternDep hasUnsupportedFacet : Bool) : Bool :=
  hasConfig && !hasDynamicScript && !hasUnbuiltExternDep && !hasUnsupportedFacet

@[inline]
def verifySlicePassGate (sliceLen minGrain simdWidth : UInt64) (nonAliasing lazyReductionHomomorphic : Bool) : Bool :=
  sliceLen > 0 && simdWidth > 0 && (sliceLen % simdWidth == 0 || minGrain <= sliceLen) &&
  nonAliasing && lazyReductionHomomorphic

@[inline]
def verifyTlz1TokenBounds (isMatch : Bool) (offset tokenLen outLen uncompressedCap : UInt64) : Bool :=
  outLen <= uncompressedCap && tokenLen <= uncompressedCap - outLen &&
    (!isMatch || (0 < offset && offset <= outLen))

@[inline]
def verifyLexerCommentGuard (inString isEscaped twoBytesAvail : Bool) (blockDepth maxDepth : UInt64) : Bool :=
  !inString && !isEscaped && twoBytesAvail && blockDepth < maxDepth

@[inline]
def verifyFarkasBoundedStep (objCoeff colSum accCost weightCost bound : UInt64) : Bool :=
  objCoeff <= colSum && accCost <= bound && weightCost <= bound - accCost

@[inline]
def verifyIdentBloomMatch (isExcludedCore : Bool) (candMask contextMask : UInt64) : Bool :=
  !isExcludedCore && candMask != 0 && (contextMask == 0 || (candMask &&& contextMask) != 0)

@[inline]
def verifyAuditMaterializeGate
    (skeletonClean : Bool)
    (stubbedPlaceholderCount certifiedShardCount distinctCoveredShardCount totalShardCount : UInt64)
    (expectedInterfaceDigest actualInterfaceDigest : UInt64)
    (expectedOleanDigest actualOleanDigest : UInt64)
    (expectedIleanDigest actualIleanDigest : UInt64)
    (needsC : Bool)
    (expectedCDigest actualCDigest : UInt64)
    (depTraceDigest : UInt64)
    (auditedArtifactDigest : UInt64)
    (kernelAuditClean : Bool) : Bool :=
  skeletonClean &&
  stubbedPlaceholderCount == 0 &&
  certifiedShardCount == totalShardCount &&
  distinctCoveredShardCount == totalShardCount &&
  expectedInterfaceDigest == actualInterfaceDigest &&
  actualInterfaceDigest != 0 &&
  expectedOleanDigest == actualOleanDigest &&
  actualOleanDigest != 0 &&
  expectedIleanDigest == actualIleanDigest &&
  actualIleanDigest != 0 &&
  (!needsC || (expectedCDigest == actualCDigest && actualCDigest != 0)) &&
  depTraceDigest != 0 &&
  auditedArtifactDigest == actualOleanDigest &&
  kernelAuditClean

@[inline]
def verifyPackTrustAdmission
    (requestedUntrusted hasTrustedPubkey hasAttestationFields sigValid allowUnattestedTrusted : Bool) :
    Bool :=
  !requestedUntrusted &&
    (if hasTrustedPubkey then hasAttestationFields && sigValid else allowUnattestedTrusted)

@[inline]
def verifyHygieneItemAdmitted
    (itemKind : UInt8) (admitsNativeDecide admitsBvDecide allowInteractiveSorry : Bool) : Bool :=
  (itemKind == 1 && admitsNativeDecide) ||
    (itemKind == 2 && admitsBvDecide) ||
    (itemKind == 4 && allowInteractiveSorry)

/-- Pluggable kernel engine router (`requestedEngine`: `0 = auto`, `1 = standard`,
    `2 = con-leche`, `3 = both`, `4 = alien`, `5 = both-alien`; returns
    `0 = rejected_fail_closed`, `1 = standard`, `2 = con-leche`, `3 = both`,
    `4 = alien`, `5 = both-alien`). Standalone `alien` (`4`) is fail-closed on
    trusted paths (`trustedPath = true`); `auto` (`0`) stays strictly
    `standard | con-leche`. -/
@[inline]
def routeKernelEngine (requestedEngine : UInt8) (conLecheSupported alienSupported trustedPath : Bool) : UInt8 :=
  if requestedEngine == 0 then (if conLecheSupported then 2 else 1)
  else if requestedEngine == 1 then 1
  else if requestedEngine == 2 then (if conLecheSupported then 2 else 0)
  else if requestedEngine == 3 then (if conLecheSupported then 3 else 0)
  else if requestedEngine == 4 then (if !trustedPath && alienSupported then 4 else 0)
  else if requestedEngine == 5 then (if alienSupported then 5 else 0)
  else 0

@[inline]
def verifyKernelEngineRoute
    (requestedEngine resolvedEngine : UInt8) (conLecheSupported alienSupported trustedPath : Bool) : Bool :=
  resolvedEngine != 0 &&
    routeKernelEngine requestedEngine conLecheSupported alienSupported trustedPath == resolvedEngine

/-- Receipt schema & kernel-provenance admission gate (`schemaVersion`: `1` or `2`;
    `engineKind`: `0 = invalid`, `1 = standard`, `2 = con-leche`, `3 = both`, `4 = alien`, `5 = both-alien`;
    `toolchainState` / `conLecheRevState`: `0 = none`, `1 = some_blank`, `2 = some_nonempty`). -/
@[inline]
def verifyReceiptProvenanceAdmission
    (schemaVersion : UInt32) (hasKernelEngine : Bool)
    (engineKind toolchainState conLecheRevState : UInt8) (blake3Matches : Bool) : Bool :=
  blake3Matches &&
    if schemaVersion == 1 then
      !hasKernelEngine && toolchainState == 0 && conLecheRevState == 0
    else if schemaVersion == 2 then
      hasKernelEngine && toolchainState == 2 &&
        (((engineKind == 1 || engineKind == 4 || engineKind == 5) && conLecheRevState == 0) ||
          ((engineKind == 2 || engineKind == 3) && conLecheRevState == 2))
    else false

/-- Kernel-backed `audit-spec` witness admission gate (A2). `oleanState`:
    `0 = missing`, `1 = stale` (source/trace hash mismatch), `2 = tampered`
    (`.olean`/`.olean.hash`/trace artifact mismatch), `3 = fresh`. A file is admitted only when
    its compiled `.olean` is fresh, the kernel reader ran to completion, it audited exactly the
    expected (nonzero) number of modules, and it reported zero violations. -/
@[inline]
def verifyKernelAuditAdmission
    (oleanState : UInt8) (readerOk : Bool)
    (expectedModules auditedModules violationCount : UInt32) : Bool :=
  oleanState == 3 && readerOk && expectedModules != 0 &&
    auditedModules == expectedModules && violationCount == 0

/-- Tier-aware Matryoshka cascade router (`0 = pass`, `1 = prune_stop`, `2 = abstain_escalate`). -/
@[inline]
def matryoshkaTierRouterSpec (survPermille pruneFloorPermille escalateBandPermille epsTierPermille : UInt64)
    (counterexampleFound burnedAtEqualOrHigherBudget : Bool) : UInt8 :=
  if counterexampleFound then 1
  else if burnedAtEqualOrHigherBudget then 2
  else if survPermille + epsTierPermille < pruneFloorPermille then 1
  else if survPermille < escalateBandPermille + epsTierPermille then 2
  else 0

@[inline, export turbo_spec_is_closed_section_needed]
def isClosedSectionNeededC (minNeededIdx targetIdx : UInt64) : Bool := decide (minNeededIdx ≤ targetIdx)
abbrev cAbiIsClosedSectionNeeded := isClosedSectionNeededC

@[inline, export turbo_spec_precompute_min_needed_idx]
def precomputeSectionMinNeededIdxC (secClose firstRefIdx totalSpans : UInt64) : UInt64 :=
  if secClose < firstRefIdx then firstRefIdx else totalSpans

@[inline, export turbo_spec_can_fission_have]
def canSafelyFissionHavePrologueC (prologueContainsIntro : Bool) : Bool :=
  canSafelyFissionHavePrologue prologueContainsIntro
abbrev cAbiCanFissionHave := canSafelyFissionHavePrologueC

@[inline, export turbo_spec_sanitize_phase_options]
def sanitizePhaseOptionsC (allowStub warningAsError forbidSorryAx : Bool) : UInt8 :=
  let _ := forbidSorryAx
  let w := if allowStub then false else warningAsError
  let f := if allowStub then false else true
  (if w then 1 else 0) ||| (if f then 2 else 0)

@[inline, export turbo_spec_sanitize_warning_as_error]
def cAbiSanitizeWarningAsError (allowStub warningAsError : Bool) : Bool :=
  if allowStub then false else warningAsError

@[inline, export turbo_spec_sanitize_forbid_sorry_ax]
def cAbiSanitizeForbidSorryAx (allowStub forbidSorryAx : Bool) : Bool :=
  let _ := forbidSorryAx
  if allowStub then false else true

@[inline, export turbo_spec_is_sound_decl_summary]
def isSoundDeclSummaryC (isAxiom isUnsafe isExternOrImplementedBy hasForbidden : Bool) : Bool :=
  !isAxiom && !isUnsafe && !isExternOrImplementedBy && !hasForbidden
abbrev cAbiIsSoundDeclSummary := isSoundDeclSummaryC

@[inline, export turbo_spec_check_statement_pinned]
def cAbiCheckStatementPinned (expectedTypeHash actualTypeHash : UInt64) (isNestedInductive : Bool) : Bool :=
  (expectedTypeHash == actualTypeHash) && !isNestedInductive

@[inline, export turbo_spec_node_effective_cost]
def nodeEffectiveCostC (rttUs queueDepth ewmaExecUs concurrency : UInt64) : UInt64 :=
  let conc := if concurrency == 0 then 1 else concurrency
  rttUs + ((queueDepth + 1) * ewmaExecUs) / conc

@[inline, export turbo_spec_is_remote_eligible]
def isRemoteEligibleC (ttl : UInt64) (isHealthy supportsTarget : Bool) : Bool :=
  decide (ttl > 0) && isHealthy && supportsTarget

@[inline, export turbo_spec_should_switch_route]
def shouldSwitchRouteC (bestCost candCost : UInt64) (candEligible : Bool) : Bool :=
  candEligible && decide (candCost < bestCost)

@[inline, export turbo_spec_classify_compute_target]
def classifyComputeTargetC (tripCount : UInt64) (is256Bit isMatrixOp hasTpu hasGpu : Bool) : UInt8 :=
  if tripCount < 4096 then 0 else if isMatrixOp && hasTpu then 2 else if is256Bit && hasGpu then 1
  else if hasTpu then 2 else if hasGpu then 1 else 0

@[inline, export turbo_spec_splitmix64]
def splitMix64C (x : UInt64) : UInt64 :=
  let s := x + 0x9e3779b97f4a7c15
  let z1 := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  z2 ^^^ (z2 >>> 31)

@[inline, export turbo_spec_boundary_u256_limb]
def boundaryU256LimbC (slot limbIdx : UInt64) : UInt64 :=
  let s := slot &&& 15; let l := limbIdx &&& 3
  if s == 0 then 0 else if s == 1 then (if l == 0 then 1 else 0)
  else if s == 2 then 0xffffffffffffffff
  else if s == 3 then (if l == 0 then 0xfffffffffffffffe else 0xffffffffffffffff)
  else if s == 4 then 0x5555555555555555 else if s == 5 then 0xaaaaaaaaaaaaaaaa
  else if s == 6 then (if l < 2 then 0xffffffffffffffff else 0)
  else if s == 7 then (if l == 1 then 1 else 0) else if s == 8 then (if l == 2 then 1 else 0)
  else if s == 9 then (if l == 3 then 1 else 0)
  else if s == 10 then (if l == 3 then 0x8000000000000000 else 0)
  else if s == 11 then (if l == 0 then 0xffffffffffffffff else 0)
  else if s == 12 then (if l == 0 then 2 else 0)
  else if s == 13 then (if l == 0 then 3 else if l == 1 then 5 else if l == 2 then 7 else 11)
  else if s == 14 then
    (if l == 0 then 0x123456789abcdef0 else if l == 1 then 0xfedcba9876543210
     else if l == 2 then 0x0f0f0f0f0f0f0f0f else 0xf0f0f0f0f0f0f0f0)
  else 0x8000000000000000

@[inline, export turbo_spec_gen_u256_limb]
def genU256LimbC (idx seed paramId limbIdx : UInt64) : UInt64 :=
  if idx < 4096 then boundaryU256LimbC ((idx >>> ((4 * paramId) &&& 63)) &&& 15) limbIdx
  else splitMix64C ((idx * 1315423911) ^^^ (seed * 2654435761) ^^^ (paramId * 0x9e3779b97f4a7c15) + (limbIdx &&& 3))

@[inline, export turbo_spec_u256_lt]
def u256LtC (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) : Bool :=
  if a3 = b3 then
    if a2 = b2 then
      if a1 = b1 then decide (a0 < b0) else decide (a1 < b1)
    else decide (a2 < b2)
  else decide (a3 < b3)

@[inline, export turbo_spec_eval_u64_binop]
def evalU64BinOpC (op : UInt8) (lhs rhs : UInt64) : UInt64 :=
  if op == 0 then lhs + rhs else if op == 1 then (if lhs >= rhs then lhs - rhs else 0)
  else if op == 2 then lhs * rhs else if op == 3 then (if rhs == 0 then 0 else lhs / rhs)
  else if op == 4 then (if rhs == 0 then 0 else lhs % rhs) else if op == 5 then lhs &&& rhs
  else if op == 6 then lhs ||| rhs else if op == 7 then lhs ^^^ rhs
  else if op == 8 then lhs <<< (rhs &&& 63) else if op == 9 then lhs >>> (rhs &&& 63)
  else if op == 10 then (if lhs == rhs then 1 else 0) else if op == 11 then (if lhs != rhs then 1 else 0)
  else if op == 12 then (if lhs < rhs then 1 else 0) else if op == 13 then (if lhs <= rhs then 1 else 0)
  else if op == 14 then (if lhs > rhs then 1 else 0) else if op == 15 then (if lhs >= rhs then 1 else 0)
  else lhs - rhs

@[inline, export turbo_spec_step_verdict_consistent]
def stepVerdictConsistentC (fullOk compactOk : Bool) : Bool := fullOk == compactOk

@[inline, export turbo_spec_affine_step_budget]
def affineStepBudgetC (scale offset steps : UInt64) : UInt64 := scale * steps + offset

@[inline, export turbo_spec_loop_step_budget]
def loopStepBudgetC (initSteps fuel scale offset iterSteps : UInt64) : UInt64 :=
  initSteps + fuel * (scale * iterSteps + offset)

@[inline, export turbo_spec_check_step_budget_le]
def checkStepBudgetLeC (actualSteps candidateK : UInt64) : Bool := decide (actualSteps ≤ candidateK)

@[inline, export turbo_spec_riscv_div_u64]
def riscvDivU64C (lhs rhs : UInt64) : UInt64 := riscvDivU64Spec lhs rhs

@[inline, export turbo_spec_riscv_rem_u64]
def riscvRemU64C (lhs rhs : UInt64) : UInt64 := riscvRemU64Spec lhs rhs

@[inline, export turbo_spec_zygote_lca_reuse_safe]
def zygoteLcaReuseSafeC (ancestorLen prefixLen : UInt64) : Bool :=
  0 < ancestorLen && ancestorLen <= prefixLen

@[inline, export turbo_spec_audit_witness_gate]
def specAuditWitnessGateC (posOk negRefuted : Bool) : Bool :=
  specAuditWitnessGate posOk negRefuted

@[inline, export turbo_spec_effective_cone_job_cap]
def effectiveConeJobCapC (totalUncached requestedMax : UInt64) : UInt64 :=
  if requestedMax == 0 || totalUncached <= requestedMax then totalUncached else requestedMax

@[inline, export turbo_spec_is_scope_isolated_for_fast_olean]
def isScopeIsolatedForFastOleanC (openSectionDepth hasSectionLocalVar : Bool) : Bool :=
  isScopeIsolatedForFastOlean openSectionDepth hasSectionLocalVar

@[inline, export turbo_spec_matryoshka_tier_router]
def matryoshkaTierRouterC (survPermille pruneFloorPermille escalateBandPermille epsTierPermille : UInt64)
    (counterexampleFound burnedAtEqualOrHigherBudget : Bool) : UInt8 :=
  matryoshkaTierRouterSpec survPermille pruneFloorPermille escalateBandPermille epsTierPermille
    counterexampleFound burnedAtEqualOrHigherBudget

@[inline, export turbo_spec_verify_dag_schedule_step]
def verifyDagScheduleStepC (inDegree completedDeps totalDeps visitedNodes totalNodes : UInt64) : Bool :=
  verifyDagScheduleStep inDegree completedDeps totalDeps visitedNodes totalNodes

@[inline, export turbo_spec_verify_module_cache_key]
def verifyModuleCacheKeyC (toolchainMatch argsMatch srcMatch depOleansMatch configMatch : Bool) : Bool :=
  verifyModuleCacheKey toolchainMatch argsMatch srcMatch depOleansMatch configMatch

@[inline, export turbo_spec_verify_module_artifact_set]
def verifyModuleArtifactSetC (hasOlean hasIlean isModule hasServerOlean hasPrivateOlean needsC hasC : Bool) : Bool :=
  verifyModuleArtifactSet hasOlean hasIlean isModule hasServerOlean hasPrivateOlean needsC hasC

@[inline, export turbo_spec_verify_static_lake_config]
def verifyStaticLakeConfigC (hasConfig hasDynamicScript hasUnbuiltExternDep hasUnsupportedFacet : Bool) : Bool :=
  verifyStaticLakeConfig hasConfig hasDynamicScript hasUnbuiltExternDep hasUnsupportedFacet

@[inline, export turbo_spec_verify_slice_pass_gate]
def verifySlicePassGateC (sliceLen minGrain simdWidth : UInt64) (nonAliasing lazyReductionHomomorphic : Bool) : Bool :=
  verifySlicePassGate sliceLen minGrain simdWidth nonAliasing lazyReductionHomomorphic

@[inline, export turbo_spec_verify_tlz1_token]
def verifyTlz1TokenBoundsC (isMatch : Bool) (offset tokenLen outLen uncompressedCap : UInt64) : Bool :=
  verifyTlz1TokenBounds isMatch offset tokenLen outLen uncompressedCap

@[inline, export turbo_spec_verify_lexer_comment_guard]
def verifyLexerCommentGuardC (inString isEscaped twoBytesAvail : Bool) (blockDepth maxDepth : UInt64) : Bool :=
  verifyLexerCommentGuard inString isEscaped twoBytesAvail blockDepth maxDepth

@[inline, export turbo_spec_verify_farkas_step]
def verifyFarkasBoundedStepC (objCoeff colSum accCost weightCost bound : UInt64) : Bool :=
  verifyFarkasBoundedStep objCoeff colSum accCost weightCost bound

@[inline, export turbo_spec_verify_ident_bloom]
def verifyIdentBloomMatchC (isExcludedCore : Bool) (candMask contextMask : UInt64) : Bool :=
  verifyIdentBloomMatch isExcludedCore candMask contextMask

@[inline, export turbo_spec_verify_audit_materialize_gate]
def verifyAuditMaterializeGateC
    (skeletonClean : Bool)
    (stubbedPlaceholderCount certifiedShardCount distinctCoveredShardCount totalShardCount : UInt64)
    (expectedInterfaceDigest actualInterfaceDigest : UInt64)
    (expectedOleanDigest actualOleanDigest : UInt64)
    (expectedIleanDigest actualIleanDigest : UInt64)
    (needsC : Bool)
    (expectedCDigest actualCDigest : UInt64)
    (depTraceDigest : UInt64)
    (auditedArtifactDigest : UInt64)
    (kernelAuditClean : Bool) : Bool :=
  verifyAuditMaterializeGate
    skeletonClean
    stubbedPlaceholderCount certifiedShardCount distinctCoveredShardCount totalShardCount
    expectedInterfaceDigest actualInterfaceDigest
    expectedOleanDigest actualOleanDigest
    expectedIleanDigest actualIleanDigest
    needsC expectedCDigest actualCDigest
    depTraceDigest auditedArtifactDigest kernelAuditClean

@[inline, export turbo_spec_verify_pack_trust_admission]
def verifyPackTrustAdmissionC
    (requestedUntrusted hasTrustedPubkey hasAttestationFields sigValid allowUnattestedTrusted : Bool) :
    Bool :=
  verifyPackTrustAdmission
    requestedUntrusted hasTrustedPubkey hasAttestationFields sigValid allowUnattestedTrusted

@[inline, export turbo_spec_verify_hygiene_item_admitted]
def verifyHygieneItemAdmittedC
    (itemKind : UInt8) (admitsNativeDecide admitsBvDecide allowInteractiveSorry : Bool) : Bool :=
  verifyHygieneItemAdmitted itemKind admitsNativeDecide admitsBvDecide allowInteractiveSorry

@[inline, export turbo_spec_verify_kernel_audit_admission]
def verifyKernelAuditAdmissionC
    (oleanState : UInt8) (readerOk : Bool)
    (expectedModules auditedModules violationCount : UInt32) : Bool :=
  verifyKernelAuditAdmission oleanState readerOk expectedModules auditedModules violationCount

@[inline, export turbo_spec_route_kernel_engine]
def routeKernelEngineC (requestedEngine : UInt8) (conLecheSupported alienSupported trustedPath : Bool) : UInt8 :=
  routeKernelEngine requestedEngine conLecheSupported alienSupported trustedPath

@[inline, export turbo_spec_verify_receipt_provenance]
def verifyReceiptProvenanceAdmissionC
    (schemaVersion : UInt32) (hasKernelEngine : Bool)
    (engineKind toolchainState conLecheRevState : UInt8) (blake3Matches : Bool) : Bool :=
  verifyReceiptProvenanceAdmission
    schemaVersion hasKernelEngine engineKind toolchainState conLecheRevState blake3Matches

@[export turbo_spec_combined_step]
def combinedStepC (i : UInt64) : UInt64 :=
  let needed := isClosedSectionNeededC (i &&& 63) 32
  let isForbidden := decide ((i &&& 7) = 7)
  let isSound := isSoundDeclSummaryC isForbidden false false false
  let h := i ^^^ 0xA5A55A5A
  let pinned := cAbiCheckStatementPinned h h false
  let sm := splitMix64C i
  let unhealthyMask := 0 - (decide ((i &&& 15) = 0)).toUInt64
  let cost := unhealthyMask ||| nodeEffectiveCostC ((i &&& 1023) / 1000) (i &&& 7) 2 4
  let lt := u256LtC sm i (sm ^^^ i) (i &&& 3) i sm (i ^^^ 1) ((i + 1) &&& 3)
  needed.toUInt64 ^^^ isSound.toUInt64 ^^^ pinned.toUInt64 ^^^ sm ^^^
  (cost &&& 0xFFFF) ^^^ lt.toUInt64 ^^^ isForbidden.toUInt64

/- Stage B: two-sided `MetaGateSpec` kernel gate surface for compiled-import
   Verification Entries (`CveSubspec`). Mirrors the external `MetaGateSpec` bundle
   (`LeanSys.Contracts.MetaGate`) as a pure unboxed record with `rfl` two-sided
   witnesses, so the C-ABI gate surface can attest acceptance (attested, digest-bound,
   non-vacuous, tight) and rejection (unlisted, digest mismatch, unbound receipt)
   without importing `Lean`. No new `turbo_spec_*` exports: these gates stay
   elaboration-time only. -/

/-- Kernel gate bundle shape: a decidable gate over `D` with soundness/completeness
    against the admission predicate `P`, plus one positive and one negative witness
    attesting non-vacuity and tightness. -/
structure MetaGateSpec (D : Type) (P : D → Prop) where
  gate : D → Bool
  sound : ∀ d, gate d = true → P d
  complete : ∀ d, P d → gate d = true
  posWitness : D
  negWitness : D
  nonVacuous : gate posWitness = true
  tight : gate negWitness = false

/-- A compiled-import Verification Entry: an attested digest pair bound to a nonzero
    receipt digest, or an unlisted digest observed without attestation. -/
inductive CveEntry where
  | attested : UInt64 → UInt64 → UInt64 → CveEntry
  | unlisted : UInt64 → CveEntry

/-- Two-sided compiled-import gate: admit an entry only when it is attested, the
    recorded digest matches the expected import digest, and the receipt digest is
    bound (nonzero). -/
@[inline]
def cveGate (e : CveEntry) : Bool :=
  match e with
  | .attested expected actual receipt => expected == actual && receipt != 0
  | .unlisted _ => false

/-- Admission predicate mirrored by `cveGate`. -/
def CveSafe (e : CveEntry) : Prop := cveGate e = true

/-- `CveSubspec`: the `MetaGateSpec` bundle for compiled-import Verification Entries
    with concrete two-sided witnesses. -/
def cveSubspec : MetaGateSpec CveEntry CveSafe where
  gate := cveGate
  sound := fun _ h => h
  complete := fun _ h => h
  posWitness := CveEntry.attested 0x1F2E3D4C5B6A7988 0x1F2E3D4C5B6A7988 0x5A5A5A5A5A5A5A5A
  negWitness := CveEntry.unlisted 0x1F2E3D4C5B6A7988
  nonVacuous := rfl
  tight := rfl

theorem cve_subspec_accepts_attested :
    cveSubspec.gate
        (CveEntry.attested 0x1F2E3D4C5B6A7988 0x1F2E3D4C5B6A7988 0x5A5A5A5A5A5A5A5A) = true :=
  rfl

theorem cve_subspec_rejects_unlisted (digest : UInt64) :
    cveSubspec.gate (CveEntry.unlisted digest) = false := rfl

theorem cve_subspec_rejects_digest_mismatch (expected actual receipt : UInt64)
    (h : (expected == actual) = false) :
    cveSubspec.gate (CveEntry.attested expected actual receipt) = false := by
  simp [cveSubspec, cveGate, h]

theorem cve_subspec_rejects_unbound_receipt (expected receipt : UInt64)
    (h : (receipt != 0) = false) :
    cveSubspec.gate (CveEntry.attested expected expected receipt) = false := by
  simp [cveSubspec, cveGate, h]

theorem cve_subspec_pos_ne_neg : cveSubspec.posWitness ≠ cveSubspec.negWitness := by
  intro h
  exact CveEntry.noConfusion h

end TurboLean.PolicyGates
