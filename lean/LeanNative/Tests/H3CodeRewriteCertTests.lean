import LeanNative.Transform.CodeRewriteCert
import LeanNative.Proofs.H3.CodeRewriteCertSoundness
import LeanNative.Proofs.H3.HeapRcEquiv
import LeanNative.Proofs.H3.RcPairCancelSoundness
import LeanNative.Proofs.CertChecker
import LeanNative.Semantics.Eval

/-!
# H3.5-P1a Certified Code-Level `CodeRewriteCert` Tests & Mutant Kills

Tests for `LeanNative.Transform.CodeRewriteCert` and
`LeanNative.Proofs.H3.CodeRewriteCertSoundness`:
1. All 17 `CodeRewriteCertSoundness` theorem registrations in `CertChecker.verifiedTheoremRegistry`.
2. Positive end-to-end `proposeCodeRewrite` + `runCodeRewriteCertCatalog` + `replayCodeCertCatalog`
   on multi-step nested programs (`incMerge`, `immElide`, `ctorProjFwd`, nested `ite`/`letBind`).
3. Executable semantic equivalence checks (`evalCode` before vs after replay).
4. All 5 Opus 5.5 adversarial mutants (M1–M5) explicitly rejected:
   - **M1**: Out-of-range `ruleId` and invalid `CodePath` rejected (`none`).
   - **M2**: Invalid `incMerge` (different variables / non-adjacent `incRef`s) rejected (`none`).
   - **M3**: Invalid `ctorProjFwd` (out-of-bounds field index, post-`oset`/`sset`/`setTag`/`del_obj`,
     post-`decRef c`, post-rebind of `c` or `fv`, post-unknown `.call`) rejected (`none`).
   - **M4**: Invalid `immElide` (`boxScalar _ .i64`/`.usize`/`.f64`, unknown `objPtr` param,
     `.call` result, `allocCtor` with fields, shadowed `v`) rejected (`none`).
   - **M5**: Tampered proposer returning a non-replayed target program rejected by
     `checkCodeProposal` (`none`) and failed-closed to `(src, none)` by `codeRewriteCertPassWith`.
-/

namespace LeanNative.Tests.H3CodeRewriteCertTests

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Transform.CodeRewriteCert
open LeanNative.Proofs.H3.CodeRewriteCertSoundness
open LeanNative.Proofs.H3.HeapRcEquiv
open LeanNative.Proofs.H3.RcPairCancelSoundness

/-! ## 1. Theorem registry checks (all 17 `CodeRewriteCertSoundness` theorems) -/

#guard ([
    "incMerge_sound",
    "immElide_sound",
    "ctorProjFwd_sound",
    "applyAtPath_sound",
    "replayCodeCert_sound",
    "replayCodeCert_eq_catalog",
    "checkCodeProposal_sound",
    "codeRewriteCertPassWith_sound",
    "runCodeRewriteCertCatalog_sound",
    "incMerge_nonvacuous_witness",
    "immElide_nonvacuous_witness",
    "ctorProjFwd_nonvacuous_witness",
    "m1_oob_rule_and_bad_path_rejected",
    "m2_incMerge_diff_var_rejected",
    "m3_ctorProjFwd_oob_and_oset_rejected",
    "m4_immElide_boxScalar_u64_and_call_rejected",
    "m5_tampered_target_proposal_rejected"
  ] : List String).all fun n =>
    LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.CodeRewriteCertSoundness." ++ n)

/-! ## 2. Positive multi-step certified rewrites (`proposeCodeRewrite` + `replayCodeCertCatalog`) -/

private def sampleNestedProgram : LNIRCode :=
  .letBind 1 .objPtr (.allocCtor 0 [] [])
    (.incRef 1 1
      (.letBind 2 .objPtr (.allocCtor 1 [0] [1])
        (.letBind 3 .objPtr (.ctorGetObj 2 0)
          (.letBind 4 .objPtr (.ctorGetScalar 2 0 .objPtr)
            (.ite 5
              (.incRef 3 1 (.incRef 3 2 (.ret 3)))
              (.decRef 1 1 (.ret 4)))))))

private def sampleExpectedProgram : LNIRCode :=
  .letBind 1 .objPtr (.allocCtor 0 [] [])
    (.letBind 2 .objPtr (.allocCtor 1 [0] [1])
      (.letBind 3 .objPtr (.scalar (.var 0))
        (.letBind 4 .objPtr (.scalar (.var 1))
          (.ite 5
            (.incRef 3 3 (.ret 3))
            (.ret 4)))))

-- Proposer emits a steps-only certificate that replays to the exact expected program.
#guard
  let (proposed, cert) := proposeCodeRewrite sampleNestedProgram
  let (out, verCert) := runCodeRewriteCertCatalog sampleNestedProgram
  proposed == sampleExpectedProgram &&
  out == sampleExpectedProgram &&
  verCert == cert &&
  replayCodeCertCatalog defaultCodeRuleCatalog cert sampleNestedProgram == some sampleExpectedProgram &&
  countCertRuleFirings cert == (1, 1, 1)

-- Narrow immediate scalar binding (`i8` with `constBool`) elides `incRef`/`decRef`.
#guard
  let src : LNIRCode :=
    .letBind 1 .i8 (.scalar (.constBool true))
      (.incRef 1 1 (.decRef 1 1 (.ret 1)))
  let (out, verCert) := runCodeRewriteCertCatalog src
  out == .letBind 1 .i8 (.scalar (.constBool true)) (.ret 1) &&
  verCert.length == 1

-- Semantic parity check via `evalCode`: both `src` and `out` produce identical result & heap state.
#guard
  let st0 := HeapState.empty
  let (oid, st1) := st0.allocHeapCtor 7 [] []
  let env : VarEnv := fun v =>
    if v == 0 then some (.objPtr oid)
    else if v == 5 then some (.bool true)
    else none
  let (out, _) := runCodeRewriteCertCatalog sampleNestedProgram
  match evalCode 20 env st1 sampleNestedProgram, evalCode 20 env st1 out with
  | .ok (v1, h1), .ok (v2, h2) =>
    v1 == v2 && h1.nextId == h2.nextId && h1.refCounts == h2.refCounts
  | _, _ => false

/-! ## 3. Mutant M1: Out-of-range `ruleId` and invalid `CodePath` rejected -/

#guard replayCodeCertCatalog defaultCodeRuleCatalog [([], 3)] (.ret 0) == none
#guard replayCodeCertCatalog defaultCodeRuleCatalog [([], 99)] (.incRef 0 1 (.incRef 0 2 (.ret 0))) == none
#guard replayCodeCertCatalog defaultCodeRuleCatalog [([0], 0)] (.ret 0) == none
#guard replayCodeCertCatalog defaultCodeRuleCatalog [([2], 0)] (.ite 0 (.ret 1) (.ret 2)) == none
#guard replayCodeCertCatalog defaultCodeRuleCatalog [([1], 0)] (.incRef 0 1 (.incRef 0 2 (.ret 0))) == none
#guard replayCodeCertCatalog defaultCodeRuleCatalog [([0, 0], 0)] (.letBind 1 .i64 (.scalar (.constU64 7)) (.ret 1)) == none

/-! ## 4. Mutant M2: Invalid `incMerge` (different variables / non-adjacent) rejected -/

#guard applyIncMerge (.incRef 0 1 (.incRef 1 2 (.ret 0))) == none
#guard applyIncMerge (.incRef 0 1 (.decRef 0 1 (.incRef 0 2 (.ret 0)))) == none
#guard applyIncMerge (.decRef 0 1 (.decRef 0 2 (.ret 0))) == none
#guard
  -- Forged cert claiming `incMerge` at root on diff-var program must fail closed.
  let bad := LNIRCode.incRef 0 1 (.incRef 1 2 (.ret 0))
  replayCodeCertCatalog defaultCodeRuleCatalog [([], 0)] bad == none

/-! ## 5. Mutant M3: Invalid `ctorProjFwd` (OOB, mutating call, `decRef c`, rebind) rejected -/

-- Out-of-bounds obj / scalar field indices
#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.letBind 3 .objPtr (.ctorGetObj 2 1) (.ret 3))) == none

#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.letBind 3 .i64 (.ctorGetScalar 2 0 .i64) (.ret 3))) == none

-- Mutating calls (`oset`, `sset`, `setTag`, `del_obj`, unknown external call) block forwarding
#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.letBind 9 .unit (.call "lean_native_ctor_set" [2, 0, 1] .unit false)
      (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))) == none

#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.letBind 9 .unit (.call "lean_native_ctor_set_scalar" [2, 0, 1] .unit false)
      (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))) == none

#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.letBind 9 .unit (.call "lean_native_ctor_set_tag" [2, 1] .unit false)
      (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))) == none

#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.letBind 9 .unit (.call "lean_native_del_obj" [2] .unit false)
      (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))) == none

#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.letBind 9 .objPtr (.call "unknown_mutator" [2] .objPtr false)
      (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))) == none

-- `decRef c` blocks forwarding (may free `c`)
#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.decRef 2 1
      (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))) == none

-- Rebinding `c` or rebinding the forwarded field var `fv` blocks forwarding
#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.letBind 2 .objPtr (.allocCtor 1 [1] [])
      (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))) == none

#guard applyCtorProjFwd
  (.letBind 2 .objPtr (.allocCtor 0 [0] [])
    (.letBind 0 .objPtr (.allocCtor 1 [] [])
      (.letBind 3 .objPtr (.ctorGetObj 2 0) (.ret 3)))) == none

/-! ## 6. Mutant M4: Invalid `immElide` (`boxScalar` u64/usize/f64, `objPtr` param, `.call`) rejected -/

#guard applyImmElide (.letBind 1 .objPtr (.boxScalar 0 .i64) (.incRef 1 1 (.ret 1))) == none
#guard applyImmElide (.letBind 1 .objPtr (.boxScalar 0 .f64) (.decRef 1 1 (.ret 1))) == none
#guard applyImmElide (.letBind 1 .i64 (.scalar (.constU64 42)) (.incRef 1 1 (.ret 1))) == none
#guard applyImmElide (.letBind 1 .f64 (.scalar (.constU64 42)) (.incRef 1 1 (.ret 1))) == none
#guard applyImmElide (.incRef 0 1 (.ret 0)) == none
#guard applyImmElide (.decRef 0 1 (.ret 0)) == none
#guard applyImmElide
  (.letBind 1 .i8 (.call "lean_native_ctor_tag" [0] .i8 false) (.incRef 1 1 (.ret 1))) == none
#guard applyImmElide
  (.letBind 1 .objPtr (.allocCtor 0 [0] []) (.incRef 1 1 (.ret 1))) == none
#guard applyImmElide
  (.letBind 1 .objPtr (.allocCtor 0 [] [0]) (.incRef 1 1 (.ret 1))) == none
-- Shadowed binding of `v` stops elision of inner `incRef v`
#guard applyImmElide
  (.letBind 1 .objPtr (.allocCtor 0 [] [])
    (.letBind 1 .objPtr (.allocCtor 1 [0] [])
      (.incRef 1 1 (.ret 1)))) == none

/-! ## 7. Mutant M5: Tampered target proposal rejected (fail-closed to `(src, none)`) -/

private def verifiedCatalog : List VerifiedCodeRule :=
  [verifiedIncMergeRule, verifiedImmElideRule, verifiedCtorProjFwdRule]

#guard
  let src : LNIRCode := .incRef 0 1 (.incRef 0 2 (.ret 0))
  let lyingProposer : LNIRCode → LNIRCode × CodeRewriteCert := fun _ =>
    (.ret 0, [([], 0)])
  let (out, cert?) := codeRewriteCertPassWith verifiedCatalog lyingProposer src
  !checkCodeProposal verifiedCatalog src (.ret 0) [([], 0)] &&
  out == src &&
  cert? == none

#guard
  let src : LNIRCode := .incRef 0 1 (.incRef 0 2 (.ret 0))
  let emptyCertLyingProposer : LNIRCode → LNIRCode × CodeRewriteCert := fun _ =>
    (.incRef 0 99 (.ret 0), [])
  let (out, cert?) := codeRewriteCertPassWith verifiedCatalog emptyCertLyingProposer src
  out == src && cert? == none

/-! ## 8. H3.5-P1b (`pairCancel` + `HeapRcEquiv`): Registry, Positive Rewrites & Mutant Kills -/

#guard ([
    "lookupRc_cons", "evalCode_rcRel_congr", "evalCode_rcSim_congr", "evalCode_rcEquiv_congr",
    "incRefObj_decRefObj_rcEquiv", "CodeRefinesRc.refl", "CodeRefinesRc.trans",
    "codeRefines_to_codeRefinesRc", "incRefObj_decRefObj_multiObj_witness"
  ].all (fun t => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.HeapRcEquiv." ++ t)))

#guard ([
    "pairCancel_sound_rc", "applyAtPath_sound_rc", "replayCodeCertRc_sound",
    "replayCodeCertRc_eq_catalog", "codeRewriteCertPassRcWith_sound",
    "runCodeRewriteCertCatalogRc_sound", "pairCancel_nonvacuous_multiObj_witness",
    "mutant_pairCancel_isExclusive_rejected", "mutant_pairCancel_ensureExclusive_rejected",
    "mutant_pairCancel_other_decRef_rejected", "mutant_pairCancel_call_rejected",
    "mutant_pairCancel_mismatched_gt_rejected", "mutant_pairCancel_partial_keeps_remainder",
    "mutant_pairCancel_rebind_rejected"
  ].all (fun t => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.RcPairCancelSoundness." ++ t)))

-- Positive: balanced `incRef v c; ctorGetObj v 0; incRef w 1; decRef v c; ret r` cancels cleanly
#guard
  let src : LNIRCode :=
    .incRef 1 2
      (.letBind 2 .objPtr (.ctorGetObj 1 0)
        (.incRef 2 1
          (.decRef 1 2 (.ret 2))))
  let (out, cert) := runCodeRewriteCertCatalogRc src
  let expected : LNIRCode :=
    .letBind 2 .objPtr (.ctorGetObj 1 0) (.incRef 2 1 (.ret 2))
  out == expected &&
  countCertRuleFiringsRc cert == (0, 0, 0, 1) &&
  replayCodeCertCatalog defaultCodeRuleCatalogRc cert src == some expected

-- Positive: partial cancellation `incRef v 3; ctorGetObj v 0; decRef v 1; ret r` retains `incRef v 2`
#guard
  let src : LNIRCode :=
    .incRef 1 3 (.letBind 2 .i64 (.ctorGetObj 1 0) (.decRef 1 1 (.ret 2)))
  let (out, cert) := runCodeRewriteCertCatalogRc src
  let expected : LNIRCode :=
    .incRef 1 2 (.letBind 2 .i64 (.ctorGetObj 1 0) (.ret 2))
  out == expected &&
  countCertRuleFiringsRc cert == (0, 0, 0, 1)

-- Positive: multi-object semantic parity check (same return value, same RC lookup map, distinct list order)
#guard
  let src : LNIRCode :=
    .incRef 1 2 (.letBind 2 .i64 (.ctorGetObj 1 0) (.decRef 1 2 (.ret 2)))
  let (out, _) := runCodeRewriteCertCatalogRc src
  let st : HeapState := {
    buffers := []
    nextId := 3
    refCounts := [(true, 1, 2), (true, 2, 1), (true, 3, 4)]
    heapObjs := [
      { id := 1, tag := 0, objFields := [.u64 11], scalarFields := [] },
      { id := 2, tag := 0, objFields := [.u64 42], scalarFields := [] },
      { id := 3, tag := 0, objFields := [.u64 99], scalarFields := [] }
    ]
  }
  let env : VarEnv := VarEnv.empty.bind 1 (.objPtr 2)
  match evalCode 10 env st src, evalCode 10 env st out with
  | .ok (v1, st1), .ok (v2, st2) =>
    v1 == v2 && v1 == .u64 42 &&
    st1.getObjRefCount 1 == st2.getObjRefCount 1 &&
    st1.getObjRefCount 2 == st2.getObjRefCount 2 &&
    st1.getObjRefCount 3 == st2.getObjRefCount 3
  | _, _ => false

-- Negative / Mutant kills for `pairCancel`
#guard applyPairCancel (.incRef 1 1 (.letBind 2 .i1 (.isExclusive 1) (.decRef 1 1 (.ret 2)))) == none
#guard applyPairCancel (.incRef 1 1 (.letBind 2 .i64 (.sarrayEnsureExclusive 1 .i64) (.decRef 1 1 (.ret 2)))) == none
#guard applyPairCancel (.incRef 1 1 (.letBind 2 .i64 (.sarrayDataPtr 1 .i64) (.decRef 1 1 (.ret 2)))) == none
#guard applyPairCancel (.incRef 1 1 (.letBind 2 .i64 (.sarraySet 1 2 3 .i64) (.decRef 1 1 (.ret 2)))) == none
#guard applyPairCancel (.incRef 1 1 (.letBind 2 .i64 (.storageStore 1 2 3) (.decRef 1 1 (.ret 2)))) == none
#guard applyPairCancel (.incRef 1 1 (.decRef 2 1 (.decRef 1 1 (.ret 1)))) == none
#guard applyPairCancel (.incRef 1 1 (.letBind 2 .i64 (.call "foo" [1] .i64 false) (.decRef 1 1 (.ret 2)))) == none
#guard applyPairCancel (.incRef 1 1 (.decRef 1 2 (.ret 1))) == none
#guard applyPairCancel (.incRef 1 1 (.decRef 1 0 (.ret 1))) == none
#guard applyPairCancel (.incRef 1 0 (.decRef 1 0 (.ret 1))) == none
#guard applyPairCancel (.incRef 1 1 (.letBind 1 .i64 (.scalar (.constU64 7)) (.decRef 1 1 (.ret 1)))) == none

-- Tampered proposal under `codeRewriteCertPassRcWith` fails closed to `(src, none)`
#guard
  let src : LNIRCode := .incRef 1 1 (.letBind 2 .i1 (.isExclusive 1) (.decRef 1 1 (.ret 2)))
  let lyingProposer : LNIRCode → LNIRCode × CodeRewriteCert := fun _ =>
    (.letBind 2 .i1 (.isExclusive 1) (.ret 2), [([], 3)])
  let (out, cert?) := codeRewriteCertPassRcWith verifiedCodeRuleCatalogRc lyingProposer src
  out == src && cert? == none

#eval IO.println "H3CodeRewriteCertTests: all P1a+P1b registrations and mutant kills passed"

end LeanNative.Tests.H3CodeRewriteCertTests
