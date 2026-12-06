import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.Proofs.SymbolicTVRefinesSoundness
import LeanNative.Transform.Pass
import LeanNative.Transform.EqSat
import LeanNative.Transform.LoopSchedule
import LeanNative.Transform.OwnershipRC
import LeanNative.Transform.AlgebraicOpt
import LeanNative.Transform.UnboxTupleSROA
import LeanNative.Transform.HoistExclusivity
import LeanNative.Transform.AsyncStateMachine
import LeanNative.Frontend.ProofRetention
import LeanNative.Proofs.ProofRetentionProofs
import LeanNative.Transform.StochasticCert
import LeanNative.Proofs.StochasticCertSoundness
import LeanNative.Transform.CostAutotune
import LeanNative.Proofs.CostAutotuneSoundness

namespace LeanNative.Transform

open LeanNative.IR

def contractFmaScalar : ScalarExpr → ScalarExpr
  | .constU64 v => .constU64 v
  | .constBool b => .constBool b
  | .var id => .var id
  | .binOp .add lhs rhs =>
    let l' := contractFmaScalar lhs; let r' := contractFmaScalar rhs
    match l', r' with
    | .binOp .mul a b, c | c, .binOp .mul a b => .fma a b c
    | _, _ => .binOp .add l' r'
  | .binOp op lhs rhs => .binOp op (contractFmaScalar lhs) (contractFmaScalar rhs)
  | .unaryOp op arg => .unaryOp op (contractFmaScalar arg)
  | .select c t f => .select (contractFmaScalar c) (contractFmaScalar t) (contractFmaScalar f)
  | .fma a b c => .fma (contractFmaScalar a) (contractFmaScalar b) (contractFmaScalar c)

def isSimdVectorizableBody : LNIRCode → Bool
  | .letBind _ ty (.scalar _) k | .letBind _ ty (.constU256 _) k
  | .letBind _ ty (.mulDivDown _ _ _) k | .letBind _ ty (.mulDivUp _ _ _) k =>
    ty.isUnboxedScalar && isSimdVectorizableBody k
  | .letBind _ ty (.rawLoad _ _ elemTy) k =>
    ty.isUnboxedScalar && elemTy.isUnboxedScalar && isSimdVectorizableBody k
  | .rawStore _ _ _ elemTy k => elemTy.isUnboxedScalar && isSimdVectorizableBody k
  | .ite _ t e => isSimdVectorizableBody t && isSimdVectorizableBody e
  | .ret _ => true
  | _ => false

/-- Check whether `code` contains at least one `rawLoad` or `rawStore`. -/
def hasRawMemoryAccess : LNIRCode → Bool
  | .letBind _ _ (.rawLoad _ _ _) _ => true
  | .letBind _ _ _ k => hasRawMemoryAccess k
  | .rawStore _ _ _ _ _ => true
  | .incRef _ _ k => hasRawMemoryAccess k
  | .decRef _ _ k => hasRawMemoryAccess k
  | .ite _ t e => hasRawMemoryAccess t || hasRawMemoryAccess e
  | .seqFor _ _ _ _ _ _ s k => hasRawMemoryAccess s || hasRawMemoryAccess k
  | .parFor _ _ _ _ _ k => hasRawMemoryAccess k
  | .ret _ | .unreachable => false

/-- Check whether `objVar` is only read (borrowed) and never mutated or returned in `code`. -/
def isBorrowedReadOnlyIn (objVar : VarId) : LNIRCode → Bool
  | .letBind _ _ (.sarrayEnsureExclusive a _) k
  | .letBind _ _ (.ctorGetObj a _) k
  | .letBind _ _ (.isExclusive a) k
  | .letBind _ _ (.boxScalar a _) k
  | .letBind _ _ (.unboxScalar a _) k
  | .letBind _ _ (.projTuple a _) k
  | .letBind _ _ (.sarrayDataPtr a _) k =>
    a != objVar && isBorrowedReadOnlyIn objVar k
  | .letBind _ _ (.sarraySet a _ v _) k
  | .letBind _ _ (.storageStore a _ v) k =>
    a != objVar && v != objVar && isBorrowedReadOnlyIn objVar k
  | .letBind _ _ (.allocCtor _ os ss) k =>
    !(os.contains objVar) && !(ss.contains objVar) && isBorrowedReadOnlyIn objVar k
  | .letBind _ _ (.mkTuple fs) k
  | .letBind _ _ (.call _ fs _ _) k =>
    !(fs.contains objVar) && isBorrowedReadOnlyIn objVar k
  | .letBind _ _ (.scalar e) k =>
    !(scalarExprUsesVar objVar e) && isBorrowedReadOnlyIn objVar k
  | .letBind _ _ _ k => isBorrowedReadOnlyIn objVar k
  | .rawStore _ _ val _ k => val != objVar && isBorrowedReadOnlyIn objVar k
  | .incRef v _ k => v != objVar && isBorrowedReadOnlyIn objVar k
  | .decRef _ _ k => isBorrowedReadOnlyIn objVar k
  | .ite _ t e => isBorrowedReadOnlyIn objVar t && isBorrowedReadOnlyIn objVar e
  | .seqFor _ lo hi _ init _ s k =>
    lo != objVar && hi != objVar && init != objVar && isBorrowedReadOnlyIn objVar s && isBorrowedReadOnlyIn objVar k
  | .parFor outVar _ inputs _ _ k =>
    outVar != objVar && !(inputs.contains objVar) && isBorrowedReadOnlyIn objVar k
  | .ret v => v != objVar
  | .unreachable => true

/-- Alias-insensitive RC neutrality: `code` contains no operation that can observe or change a reference count
    of an object other than through `objVar`'s own matching `decRef`. Variables are not alias-tracked (a field
    loaded from another object, a call argument or a tuple projection may be the same heap object as `objVar`),
    so any `isExclusive`, ensure-exclusive/in-place update, call, or `decRef` of a different variable blocks
    eliding an `incRef objVar`/`decRef objVar` pair (P-cert C2: the elided pair changes an observed
    `isExclusive` from `false` to `true`). -/
def isRcNeutralExcept (objVar : VarId) : LNIRCode → Bool
  | .letBind _ _ (.isExclusive _) _ | .letBind _ _ (.sarrayEnsureExclusive _ _) _
  | .letBind _ _ (.sarraySet _ _ _ _) _ | .letBind _ _ (.storageStore _ _ _) _
  | .letBind _ _ (.call _ _ _ _) _ => false
  | .letBind _ _ _ k => isRcNeutralExcept objVar k
  | .rawStore _ _ _ _ k => isRcNeutralExcept objVar k
  | .incRef _ _ k => isRcNeutralExcept objVar k
  | .decRef v _ k => v == objVar && isRcNeutralExcept objVar k
  | .ite _ t e => isRcNeutralExcept objVar t && isRcNeutralExcept objVar e
  | .seqFor _ _ _ _ _ _ s k => isRcNeutralExcept objVar s && isRcNeutralExcept objVar k
  | .parFor _ _ _ _ _ k => isRcNeutralExcept objVar k
  | .ret _ | .unreachable => true

/-- Remove matching `decRef objVar count` from `code` if present along the continuation spine. -/
def removeMatchingDecRef (objVar : VarId) (count : Nat) : LNIRCode → Option LNIRCode
  | .decRef v c k =>
    if v == objVar && c == count then some k
    else (removeMatchingDecRef objVar count k).map (.decRef v c)
  | .letBind dst ty val k => (removeMatchingDecRef objVar count k).map (.letBind dst ty val)
  | .rawStore p i v elemTy k => (removeMatchingDecRef objVar count k).map (.rawStore p i v elemTy)
  | .seqFor idx lo hi acc init accTy s k =>
    (removeMatchingDecRef objVar count k).map (.seqFor idx lo hi acc init accTy s)
  | .parFor out len ins elemTy kernel k =>
    (removeMatchingDecRef objVar count k).map (.parFor out len ins elemTy kernel)
  | _ => none

/-- Check whether a scalar expression is an ASCII delimiter byte equality test (`b == '\n'`, `b == '|'`, `b == '<'`, `b == ':'`). -/
def isAsciiDelimByteMatch : ScalarExpr → Bool
  | .binOp .eq (.var _) (.constU64 c) | .binOp .eq (.constU64 c) (.var _) => c < 128
  | .binOp .bitOr l r | .select l r (.constBool false) => isAsciiDelimByteMatch l && isAsciiDelimByteMatch r
  | _ => false

/-- Check whether `code` contains an unboxed byte load + ASCII delimiter comparison
    eligible for 64-bit SWAR / ARM64 NEON (`vceqq_u8` + `vmaxvq_u8`) lowering. -/
def isSwarNeonByteScanBody : LNIRCode → Bool
  | .letBind _ _ (.rawLoad _ _ .i8) k => isSwarNeonByteScanBody k
  | .letBind _ _ (.scalar e) k => isAsciiDelimByteMatch e || isSwarNeonByteScanBody k
  | .ite _ t e => isSwarNeonByteScanBody t || isSwarNeonByteScanBody e
  | _ => false

/-- Verify that an `LNIRCode` block has zero Lean runtime allocations, reference-counting ops,
    or boxed scalar conversions (`NoRuntimeCheck`, `nm -u == 0`). -/
def checkNoRuntimeCode : LNIRCode → Bool
  | .letBind _ _ (.allocCtor _ _ _) _ | .letBind _ _ (.boxScalar _ _) _
  | .letBind _ _ (.unboxScalar _ _) _ | .letBind _ _ (.sarrayEnsureExclusive _ _) _ => false
  | .letBind _ _ _ k => checkNoRuntimeCode k
  | .rawStore _ _ _ _ k => checkNoRuntimeCode k
  | .incRef _ _ _ | .decRef _ _ _ => false
  | .ite _ t e => checkNoRuntimeCode t && checkNoRuntimeCode e
  | .seqFor _ _ _ _ _ _ s k => checkNoRuntimeCode s && checkNoRuntimeCode k
  | .parFor _ _ _ _ _ k => checkNoRuntimeCode k
  | .ret _ | .unreachable => true

def checkNoRuntimeDecl (d : LNIRDecl) : Bool :=
  d.params.all (fun p => p.ty.isUnboxedScalar || p.borrow) && checkNoRuntimeCode d.body

/-- Attempt to recognize an in-place `rawLoad` + `fma` + `rawStore` `seqFor` step body
    (`out[i] = in[i] * scale + bias`) for SIMD/GPU parallel kernel promotion. -/
def tryMatchMapScaleBiasStep (idxVar accVar : VarId) (stepBody : LNIRCode) :
    Option (VarId × LNIRType × VarId × VarId) :=
  match stepBody with
  | .letBind loadVar elemTy (.rawLoad ptr1 idx1 _)
      (.letBind resVar _ (.scalar (.fma (.var lv) (.var scaleVar) (.var biasVar)))
        (.rawStore ptr2 idx2 rv _ (.ret retVar))) =>
    if idx1 == idxVar && idx2 == idxVar && ptr1 == ptr2 && lv == loadVar &&
       rv == resVar && retVar == accVar then
      some (ptr1, elemTy, scaleVar, biasVar)
    else
      none
  | _ => none

/-- Optimize loop bodies for SIMD vectorization, SWAR/NEON byte scanning, FMA contraction, and borrowed RC elision. -/
def optimizeCodeLoopVectorize (inLoop : Bool) (code : LNIRCode) : LNIRCode × Nat :=
  match code with
  | .incRef objVar count k =>
    let (k', vecCount) := optimizeCodeLoopVectorize inLoop k
    if isBorrowedReadOnlyIn objVar k' && isRcNeutralExcept objVar k' then
      match removeMatchingDecRef objVar count k' with
      | some kWithoutDec => (kWithoutDec, vecCount + 1)
      | none => (.incRef objVar count k', vecCount)
    else
      (.incRef objVar count k', vecCount)
  | .decRef objVar count k =>
    let (k', vecCount) := optimizeCodeLoopVectorize inLoop k
    (.decRef objVar count k', vecCount)
  | .letBind dst ty (.scalar e) k =>
    let e' := if inLoop then contractFmaScalar e else e
    let (k', vecCount) := optimizeCodeLoopVectorize inLoop k
    (.letBind dst ty (.scalar e') k', vecCount)
  | .letBind dst ty val k =>
    let (k', vecCount) := optimizeCodeLoopVectorize inLoop k
    (.letBind dst ty val k', vecCount)
  | .rawStore ptrVar idxVar valVar elemTy k =>
    let (k', vecCount) := optimizeCodeLoopVectorize inLoop k
    (.rawStore ptrVar idxVar valVar elemTy k', vecCount)
  | .ite condVar thenBranch elseBranch =>
    let (t', vc1) := optimizeCodeLoopVectorize inLoop thenBranch
    let (e', vc2) := optimizeCodeLoopVectorize inLoop elseBranch
    (.ite condVar t' e', vc1 + vc2)
  | .seqFor idxVar loVar hiVar accVar accInit accTy stepBody k =>
    let isSimd := isSimdVectorizableBody stepBody || isSwarNeonByteScanBody stepBody
    let (stepBody', vc1) := optimizeCodeLoopVectorize true stepBody
    let (k', vc2) := optimizeCodeLoopVectorize inLoop k
    let bonus := if isSimd then 1 else 0
    (.seqFor idxVar loVar hiVar accVar accInit accTy stepBody' k', vc1 + vc2 + bonus)
  | .parFor outVar lenVar inputs elemTy kernel k =>
    let kernel' := match kernel with
      | .customScalar iv ins body => .customScalar iv ins (contractFmaScalar body)
      | other => other
    let (k', vc) := optimizeCodeLoopVectorize inLoop k
    (.parFor outVar lenVar inputs elemTy kernel' k', vc + 1)
  | .ret v => (.ret v, 0)
  | .unreachable => (.unreachable, 0)

/-- Run `LoopVectorizeOpt` on an `LNIRDecl`, contracting loop FMAs, eliding borrowed RC pairs
    around read-only loops, and updating `borrow` / `isGpuCand` flags. -/
def loopVectorizeOptDecl (d : LNIRDecl) : LNIRDecl × Nat :=
  let (body', vecCount) := optimizeCodeLoopVectorize false d.body
  let params' := d.params.map fun p =>
    if !p.borrow && (! p.ty.isUnboxedScalar) && isBorrowedReadOnlyIn p.id body' then
      { p with borrow := true }
    else
      p
  let gpuTypesOk := params'.all (fun p => p.ty.isGpuCompatible) && (d.retTy.isGpuCompatible || d.retTy == .unit)
  let hasVecMem := hasRawMemoryAccess body' || vecCount > 0
  let isGpuCand' := d.isGpuCand || (gpuTypesOk && hasVecMem && hasRawMemoryAccess body')
  ({ d with params := params', body := body', isGpuCand := isGpuCand' }, vecCount)

def loopVectorizeOptPass : TransformPass where
  name := "LoopVectorizeOpt"
  assurance := .translationValidated
  theoremRef := ``LeanNative.Proofs.hoistExclusivity_sound
  runDecl := fun d =>
    let inHash := d.structuralHash
    let (candDecl, vecCount) := loopVectorizeOptDecl d
    let declUnchanged := candDecl.body == d.body && candDecl.params == d.params && candDecl.isGpuCand == d.isGpuCand
    let (d', stepAssurance, stepThmRef, stepNotes) :=
      if declUnchanged then
        let comb := AssuranceLevel.combine d.assurance .verifiedKernelProof
        ({ candDecl with assurance := comb },
         comb,
         ``LeanNative.Semantics.CodeRefines.refl,
         s!"Analyzed {vecCount} SIMD/data-parallel loop/borrow regions (declaration unchanged)")
      else if candDecl.body == d.body then
        let comb := AssuranceLevel.combine d.assurance .tested
        ({ candDecl with assurance := comb },
         comb,
          `LoopVectorizeOpt.metadata_tested,
          s!"Annotated {vecCount} SIMD/borrow metadata flags (body unchanged; TV not run; metadata tested)")
      else
        let tvRes := LeanNative.Proofs.validateTranslationDecl d candDecl 64
        if tvRes.passed then
          let metadataChanged := candDecl.params != d.params || candDecl.isGpuCand != d.isGpuCand
          let branch := if metadataChanged then AssuranceLevel.tested else .translationValidated
          let comb := AssuranceLevel.combine d.assurance branch
          ({ candDecl with assurance := comb },
           comb,
           ``LeanNative.Proofs.validateTranslationDecl,
           s!"Contracted {vecCount} loop FMA/borrow regions (body validated by SymbolicTV; metadata outside TV; branch assurance={comb})")
        else
          let comb := AssuranceLevel.combine d.assurance .verifiedKernelProof
          ({ d with assurance := comb },
           comb,
           ``LeanNative.Semantics.CodeRefines.refl,
           "TV rejected loop vectorize body rewrite; preserved original declaration via CodeRefines.refl")
    let outHash := d'.structuralHash
    (d', { passName := "LoopVectorizeOpt", declName := d.name, inputHash := inHash, outputHash := outHash,
           changed := inHash != outHash || d != d', assurance := stepAssurance,
           theoremRef := stepThmRef,
           notes := stepNotes })

/-- Verified TV pass contract (`Contract V2`) for `UnboxTupleSROA` gated by `symbolicCodeRefines`. -/
def verifiedUnboxTupleSROATVContract : VerifiedTVPassContract where
  name       := "UnboxTupleSROA"
  theoremRef := ``LeanNative.Proofs.symbolicValidatedDeclOpt_sound
  notes      := "Tuple SROA projection forwarding and dead tuple elimination gated by symbolicCodeRefines_sound"
  run        := LeanNative.Proofs.runSymbolicValidatedDecl unboxTupleSROADecl
  sound      := LeanNative.Proofs.symbolicValidatedDeclOpt_sound unboxTupleSROADecl

/-- Verified TV pass contract (`Contract V2`) for `LoopVectorizeOpt` gated by `symbolicCodeRefines`. -/
def verifiedLoopVectorizeTVContract : VerifiedTVPassContract where
  name       := "LoopVectorizeOpt"
  theoremRef := ``LeanNative.Proofs.symbolicValidatedDeclOpt_sound
  notes      := "Loop FMA contraction and read-only borrow region optimization gated by symbolicCodeRefines_sound"
  run        := LeanNative.Proofs.runSymbolicValidatedDecl (fun d => (loopVectorizeOptDecl d).1)
  sound      := LeanNative.Proofs.symbolicValidatedDeclOpt_sound (fun d => (loopVectorizeOptDecl d).1)

/-- Kernel-verified pass pipeline (`Contract V2` / `P3` baseline): every pass is a `VerifiedCodePassContract`
    backed by an unconditional Lean 4 kernel theorem `∀ c, CodeRefines c (runCode c)`. -/
def proofRetentionContract : VerifiedCodePassContract :=
  LeanNative.Frontend.ProofRetention.verifiedProofRetentionContract
    ``LeanNative.Proofs.dischargeLocalExclusivity_refines
    LeanNative.Proofs.dischargeLocalExclusivity_refines

def proofRetentionPass : TransformPass :=
  TransformPass.ofVerifiedContract proofRetentionContract

def costAutotuneContract : VerifiedCodePassContract :=
  verifiedCostAutotuneContract (HardwareCostProfile.forTarget .x86_64) [] [] []
    ``LeanNative.Proofs.autotuneCodeWithAmdahl_sound
    (LeanNative.Proofs.autotuneCodeWithAmdahl_sound
      (HardwareCostProfile.forTarget .x86_64) [] [] [])

def costAutotunePassFor (base : HardwareCostProfile) (samples : List OpTimingSample)
    (corpus : List CorpusTimingSample) (ablations : List CandidateAblationSample := []) :
    TransformPass :=
  TransformPass.ofVerifiedTransformContract {
    name := "CostAutotune"
    theoremRef := ``LeanNative.Proofs.autotuneDeclWithAmdahl_sound
    notes := "Declaration-bound calibration and ablation evidence"
    run := fun d => (autotuneDeclWithAmdahl base samples corpus d ablations).1
    sound := fun d => LeanNative.Proofs.autotuneDeclWithAmdahl_sound base samples corpus d ablations }

def costAutotunePass : TransformPass :=
  TransformPass.ofVerifiedContract costAutotuneContract

def verifiedKernelPasses : List TransformPass :=
  [eqSatPass, loopSchedulePass, ownershipRCPass, asyncStateMachinePass, proofRetentionPass]

/-- Extended TV-validated pass pipeline (`UnboxTupleSROA`, `HoistExclusivity`, `LoopVectorizeOpt`,
    and extended `AlgebraicOpt` rules gated by `SymbolicTV.validateTranslationDecl`). -/
def extendedTVPasses : List TransformPass :=
  [algebraicOptPass, unboxTupleSROAPass, hoistExclusivityPass, loopVectorizeOptPass]

def defaultPasses : List TransformPass := extendedTVPasses
def runVerifiedKernelPipeline (m : LNIRModule) : LNIRModule × List PassStepCert := runPassPipeline verifiedKernelPasses m
def runDefaultPipelineDecl (d : LNIRDecl) : LNIRDecl × List PassStepCert := runPassPipelineDecl defaultPasses d
def runDefaultPipeline (m : LNIRModule) : LNIRModule × List PassStepCert := runPassPipeline defaultPasses m

private def sharedObjExclusivityBodyReg : LNIRCode :=
  .letBind 1 .objPtr (.scalar (.var 0))
    (.decRef 1 1
      (.letBind 2 .i1 (.isExclusive 0)
        (.decRef 0 1
          (.ret 2))))

private def sharedObjExclusivityCodeReg : LNIRCode :=
  .incRef 0 1 sharedObjExclusivityBodyReg

private def selectAliasExclusivityBodyReg : LNIRCode :=
  .letBind 1 .objPtr (.scalar (.select (.constBool true) (.var 0) (.var 0)))
    (.letBind 2 .i1 (.isExclusive 1)
      (.decRef 0 1
        (.ret 2)))

private def selectAliasExclusivityCodeReg : LNIRCode :=
  .incRef 0 1 selectAliasExclusivityBodyReg

private def boxScalarExclusivityBodyReg : LNIRCode :=
  .letBind 1 .objPtr (.boxScalar 0 .i64)
    (.decRef 1 1
      (.letBind 2 .i1 (.isExclusive 0)
        (.decRef 0 1
          (.ret 2))))

private def boxScalarExclusivityCodeReg : LNIRCode :=
  .incRef 0 1 boxScalarExclusivityBodyReg

#guard isBorrowedReadOnlyIn 0 sharedObjExclusivityBodyReg == false
#guard isBorrowedReadOnlyIn 0 sharedObjExclusivityCodeReg == false
#guard (optimizeCodeLoopVectorize false sharedObjExclusivityCodeReg).1 == sharedObjExclusivityCodeReg
#guard isBorrowedReadOnlyIn 0 selectAliasExclusivityBodyReg == false
#guard isBorrowedReadOnlyIn 0 selectAliasExclusivityCodeReg == false
#guard (optimizeCodeLoopVectorize false selectAliasExclusivityCodeReg).1 == selectAliasExclusivityCodeReg
#guard isBorrowedReadOnlyIn 0 boxScalarExclusivityBodyReg == false
#guard isBorrowedReadOnlyIn 0 boxScalarExclusivityCodeReg == false
#guard (optimizeCodeLoopVectorize false boxScalarExclusivityCodeReg).1 == boxScalarExclusivityCodeReg
#guard isBorrowedReadOnlyIn 0 (.letBind 1 .objPtr (.ctorGetObj 0 0) (.ret 2)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 .i1 (.isExclusive 0) (.ret 2)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 (.tuple [.objPtr]) (.mkTuple [0]) (.ret 2)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 .objPtr (.scalar (.var 0)) (.ret 2)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 .objPtr (.scalar (.binOp .add (.var 0) (.constU64 0))) (.ret 2)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 .objPtr (.boxScalar 0 .i64) (.ret 2)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 .i64 (.unboxScalar 0 .i64) (.ret 2)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 .objPtr (.projTuple 0 0) (.ret 2)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 (.rawPtr .i64) (.sarrayDataPtr 0 .i64) (.ret 2)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 (.sarray .i64) (.sarrayEnsureExclusive 3 .i64) (.ret 0)) == false
#guard isBorrowedReadOnlyIn 0 (.letBind 1 (.sarray .i64) (.sarraySet 3 4 5 .i64) (.ret 0)) == false
#guard isBorrowedReadOnlyIn 0 (.seqFor 1 0 3 4 5 .i64 (.ret 4) (.ret 4)) == false
#guard isBorrowedReadOnlyIn 0 (.seqFor 1 2 0 4 5 .i64 (.ret 4) (.ret 4)) == false
#guard isBorrowedReadOnlyIn 0 (.seqFor 1 2 3 4 0 .i64 (.ret 4) (.ret 4)) == false
#guard isBorrowedReadOnlyIn 0 (.parFor 1 2 [0] .i64 (.mapScaleAdd 1 0) (.ret 3)) == false

/-! P-cert C2 proposer alias regressions: `x2 := ctorGetObj x1 0` may be the same object as `x0`, so dropping
    `incRef 0 1 … decRef 0 1` changes an observed exclusivity (or a release through the alias) and must not be
    proposed. The pass-level SymbolicTV gate already rejected these; the proposer itself is now fail-closed. -/
private def heapFieldAliasExclusivityCodeReg : LNIRCode :=
  .incRef 0 1 (.letBind 2 .objPtr (.ctorGetObj 1 0) (.letBind 3 .i1 (.isExclusive 2) (.decRef 0 1 (.ret 3))))

private def callAliasCodeReg : LNIRCode :=
  .incRef 0 1 (.letBind 3 .i1 (.call "f" [1] .i1) (.decRef 0 1 (.ret 3)))

private def aliasDecRefCodeReg : LNIRCode :=
  .incRef 0 1 (.letBind 2 .objPtr (.ctorGetObj 1 0)
    (.decRef 2 1 (.letBind 4 .i64 (.scalar (.constU64 7)) (.decRef 0 1 (.ret 4)))))

private def readOnlyPairCodeReg : LNIRCode :=
  .incRef 0 1 (.letBind 4 .i64 (.scalar (.constU64 7)) (.decRef 0 1 (.ret 4)))

#guard (optimizeCodeLoopVectorize false heapFieldAliasExclusivityCodeReg).1 == heapFieldAliasExclusivityCodeReg
#guard (optimizeCodeLoopVectorize false callAliasCodeReg).1 == callAliasCodeReg
#guard (optimizeCodeLoopVectorize false aliasDecRefCodeReg).1 == aliasDecRefCodeReg
#guard (optimizeCodeLoopVectorize false readOnlyPairCodeReg).1 == .letBind 4 .i64 (.scalar (.constU64 7)) (.ret 4)

end LeanNative.Transform
