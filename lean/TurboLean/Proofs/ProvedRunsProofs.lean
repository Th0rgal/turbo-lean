import TurboLean.ProvedRuns

/-
  TurboLean.Proofs.ProvedRunsProofs:
  Re-exports the Pillar 2 (`audit-spec --kernel --proved-runs`) soundness, line-lock drift
  rejection, and two-sided mutant-kill theorems into `TurboLean.Proofs` for
  `TurboLean.Proofs.AxiomAudit` and `audit-spec --policy strict-proofs`.
-/

namespace TurboLean.Proofs

theorem provedRuns_certificate_sound_bridge
    (env : TurboLean.ProvedRuns.ProvedRunsEnv)
    (slices : List TurboLean.ProvedRuns.DiskSlice)
    (pins : List TurboLean.ProvedRuns.TrustedPin)
    (reachableSet : List String)
    (h_ok : TurboLean.ProvedRuns.verifyProvedRunsCertificate env slices pins reachableSet = true) :
    env.entryRoots ≠ [] ∧
    (∀ d ∈ env.decls, d.unwaiverable = []) ∧
    (∀ c, TurboLean.ProvedRuns.ExecReachable env c →
      ∃ d, TurboLean.ProvedRuns.lookupDecl env.decls c = some d ∧
        d.unwaiverable = [] ∧
        (∀ k ∈ d.trustBoundaries,
          ∃ pin ∈ pins, TurboLean.ProvedRuns.pinMatchesDecl slices d k pin = true)) ∧
    (∀ pin ∈ pins, TurboLean.ProvedRuns.pinFreshOnDisk slices pin = true) ∧
    (∀ tp ∈ env.twinPairs, TurboLean.ProvedRuns.twinPairBridged env tp = true) :=
  TurboLean.ProvedRuns.verifyProvedRunsCertificate_sound env slices pins reachableSet h_ok

theorem provedRuns_line_lock_rejects_drift_bridge
    (slices : List TurboLean.ProvedRuns.DiskSlice)
    (d : TurboLean.ProvedRuns.ProvedRunsDecl)
    (k : TurboLean.ProvedRuns.TrustBoundaryKind)
    (pin : TurboLean.ProvedRuns.TrustedPin)
    (h_drift :
      d.declLine < pin.startLine ∨
      pin.endLine < d.declLine ∨
      ∀ s ∈ slices,
        s.relFile = pin.relFile →
        s.startLine = pin.startLine →
        s.endLine = pin.endLine →
        s.actualHash ≠ pin.expectedHash) :
    TurboLean.ProvedRuns.pinMatchesDecl slices d k pin = false :=
  TurboLean.ProvedRuns.pinMatchesDecl_rejects_line_or_hash_drift slices d k pin h_drift

theorem provedRuns_mutant_ignore_csimp_killed_bridge :
    TurboLean.ProvedRuns.mutantVerifyIgnoreCSimp
      TurboLean.ProvedRuns.csimpHijackWitnessEnv [] [] ["main", "safeSpec"] = true ∧
    TurboLean.ProvedRuns.ExecReachable
      TurboLean.ProvedRuns.csimpHijackWitnessEnv "evilExtern" ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.csimpHijackWitnessEnv [] [] ["main", "safeSpec"] = false ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.csimpHijackWitnessEnv [] []
      ["main", "safeSpec", "evilExtern", "fakeCSimpThm"] = false :=
  TurboLean.ProvedRuns.mutant_ignore_csimp_killed

theorem provedRuns_mutant_ignore_lcnf_impl_killed_bridge :
    TurboLean.ProvedRuns.mutantVerifyIgnoreLcnfImpl
      TurboLean.ProvedRuns.lcnfImplHijackWitnessEnv [] []
      ["exportedApi", "instHashable"] = true ∧
    TurboLean.ProvedRuns.ExecReachable
      TurboLean.ProvedRuns.lcnfImplHijackWitnessEnv "rawUnsafeHash" ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.lcnfImplHijackWitnessEnv [] []
      ["exportedApi", "instHashable"] = false ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.lcnfImplHijackWitnessEnv [] []
      ["exportedApi", "instHashable", "dictFastHash", "rawUnsafeHash"] = false :=
  TurboLean.ProvedRuns.mutant_ignore_lcnf_impl_killed

theorem provedRuns_mutant_unlocked_pin_killed_bridge :
    let driftedDecl : TurboLean.ProvedRuns.ProvedRunsDecl := {
      name := "ffiHash", relFile := "FFI.lean", declLine := 13,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [.externAttr]
    }
    let lockedPin : TurboLean.ProvedRuns.TrustedPin := {
      declName := "ffiHash", kind := .externAttr, relFile := "FFI.lean",
      startLine := 10, endLine := 12, expectedHash := "blake3:1001"
    }
    let liveSlice : TurboLean.ProvedRuns.DiskSlice := {
      relFile := "FFI.lean", startLine := 10, endLine := 12,
      actualHash := "blake3:9999", mentionedDecls := ["ffiHash"]
    }
    TurboLean.ProvedRuns.mutantPinMatchesUnlocked driftedDecl .externAttr lockedPin = true ∧
    TurboLean.ProvedRuns.pinMatchesDecl [liveSlice] driftedDecl .externAttr lockedPin = false :=
  TurboLean.ProvedRuns.mutant_unlocked_pin_killed

theorem provedRuns_mutant_ignore_twins_killed_bridge :
    TurboLean.ProvedRuns.mutantVerifyIgnoreTwins
      TurboLean.ProvedRuns.disconnectedTwinsWitnessEnv [] [] ["verifyBlock"] = true ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      TurboLean.ProvedRuns.disconnectedTwinsWitnessEnv [] [] ["verifyBlock"] = false ∧
    TurboLean.ProvedRuns.verifyProvedRunsCertificate
      { TurboLean.ProvedRuns.disconnectedTwinsWitnessEnv with
        equivBridges := [("verifyBlock", "verifyBlockLegacy")] }
      [] [] ["verifyBlock"] = true :=
  TurboLean.ProvedRuns.mutant_ignore_twins_killed

end TurboLean.Proofs
