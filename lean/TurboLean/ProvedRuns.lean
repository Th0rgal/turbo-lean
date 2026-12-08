/-
  TurboLean.ProvedRuns:
  Plain idiomatic Lean 4 formal specification and runtime-executed certificate checker for Pillar 2
  (`audit-spec --kernel --proved-runs`):
  1. Transitive executable reachability from `main` / `@[export]` / `certs/` entry roots across
     direct kernel `Expr` edges, `@[csimp]` runtime replacements, `@[implemented_by]` targets,
     and compiled LCNF/IR call edges.
  2. Module-wide prohibition of unwaiverable soundness bypasses (`sorryAx`, `native_decide`,
     `trustCompiler`, C symbol collisions — never admissible on any declaration, reachable or
     unreachable) combined with reachability-scoped trust-gated runtime boundaries (`extern`,
     `implemented_by`, `unsafe`, `partial`, `axiom` — admissible iff matched by a line-locked,
     content-hash-verified `TrustedPin` in `TRUSTED.md`).
  3. `twins` anti-legacy lint requiring every sibling twin pair `(baseDecl, twinDecl)` in audited
     modules to be bridged by a universal extensional in-kernel equivalence proof or `@[csimp]`.
-/

namespace TurboLean.ProvedRuns

/-- Unwaiverable soundness bypasses that can never appear in any audited module or reachable cone. -/
inductive UnwaiverableBypass where
  | incompleteProofAx
  | nativeDecideAx
  | compilerTrustAx
  | symbolCollision
  deriving DecidableEq, Repr, BEq

/-- Runtime/FFI boundary kinds that require an explicit line-locked `TRUSTED.md` pin. -/
inductive TrustBoundaryKind where
  | externAttr
  | implementedBy
  | unsafeDecl
  | partialDecl
  | customAxiom
  deriving DecidableEq, Repr, BEq

/-- One compiled declaration node in the audited `.olean` environment graph. -/
structure ProvedRunsDecl where
  name : String
  altNames : List String := []
  relFile : String
  declLine : Nat
  directDeps : List String
  lcnfIrDeps : List String
  implByTarget : Option String
  unwaiverable : List UnwaiverableBypass
  trustBoundaries : List TrustBoundaryKind
  deriving DecidableEq, Repr

/-- `@[csimp]` runtime replacement edge `fromDecl -> toDecl` justified by `thmDecl`. -/
structure CSimpEdge where
  fromDecl : String
  toDecl : String
  thmDecl : String
  deriving DecidableEq, Repr

/-- Line-locked `TRUSTED.md` waiver pin verified against live disk source lines `[startLine, endLine]`. -/
structure TrustedPin where
  declName : String
  kind : TrustBoundaryKind
  relFile : String
  startLine : Nat
  endLine : Nat
  expectedHash : String
  deriving DecidableEq, Repr

/-- Live on-disk source slice observation for a `TRUSTED.md` pin location. -/
structure DiskSlice where
  relFile : String
  startLine : Nat
  endLine : Nat
  actualHash : String
  mentionedDecls : List String
  deriving DecidableEq, Repr

/-- Sibling twin candidate `(baseDecl, twinDecl)` discovered by the `twins` anti-legacy lint. -/
structure TwinPair where
  baseDecl : String
  twinDecl : String
  deriving DecidableEq, Repr

/-- Audited proved-runs environment snapshot extracted from `.olean` modules. -/
structure ProvedRunsEnv where
  entryRoots : List String
  decls : List ProvedRunsDecl
  csimpEdges : List CSimpEdge
  equivBridges : List (String × String)
  twinPairs : List TwinPair
  deriving DecidableEq, Repr

def lookupDecl (decls : List ProvedRunsDecl) (nm : String) : Option ProvedRunsDecl :=
  decls.find? (fun d => d.name == nm)

def csimpTargetsFor (edges : List CSimpEdge) (nm : String) : List String :=
  edges.foldr (fun e acc =>
    if e.fromDecl == nm then
      if e.thmDecl.isEmpty then e.toDecl :: acc
      else e.toDecl :: e.thmDecl :: acc
    else acc) []

def oneStepTargets (env : ProvedRunsEnv) (nm : String) : List String :=
  let csimpDeps := csimpTargetsFor env.csimpEdges nm
  match lookupDecl env.decls nm with
  | none => csimpDeps
  | some d =>
    let implDeps := match d.implByTarget with | some t => [t] | none => []
    csimpDeps ++ implDeps ++ d.directDeps ++ d.lcnfIrDeps

/-- Inductive executable reachability from `env.entryRoots` across direct `Expr`, `@[csimp]`,
    `@[implemented_by]`, and compiled LCNF/IR edges. -/
inductive ExecReachable (env : ProvedRunsEnv) : String → Prop where
  | root {r : String} : r ∈ env.entryRoots → ExecReachable env r
  | step {u v : String} : ExecReachable env u → v ∈ oneStepTargets env u → ExecReachable env v

def declMatchesPinName (d : ProvedRunsDecl) (pinDecl : String) : Bool :=
  pinDecl == d.name || d.altNames.contains pinDecl

/-- Check whether `pin` is line-locked to declaration `d` and matches a live disk slice in `slices`. -/
def pinMatchesDecl (slices : List DiskSlice) (d : ProvedRunsDecl) (k : TrustBoundaryKind)
    (pin : TrustedPin) : Bool :=
  declMatchesPinName d pin.declName &&
  pin.kind == k &&
  pin.relFile == d.relFile &&
  decide (0 < pin.startLine) &&
  decide (pin.startLine ≤ d.declLine) &&
  decide (d.declLine ≤ pin.endLine) &&
  slices.any fun s =>
    s.relFile == pin.relFile &&
    s.startLine == pin.startLine &&
    s.endLine == pin.endLine &&
    s.actualHash == pin.expectedHash &&
    s.mentionedDecls.contains pin.declName

/-- Every pin in `TRUSTED.md` must itself match its live disk slice (no stale or drifted waivers). -/
def pinFreshOnDisk (slices : List DiskSlice) (pin : TrustedPin) : Bool :=
  decide (0 < pin.startLine) &&
  decide (pin.startLine ≤ pin.endLine) &&
  slices.any fun s =>
    s.relFile == pin.relFile &&
    s.startLine == pin.startLine &&
    s.endLine == pin.endLine &&
    s.actualHash == pin.expectedHash &&
    s.mentionedDecls.contains pin.declName

/-- Whether a sibling twin pair `(a, b)` is bridged by `@[csimp]` or an in-kernel equivalence theorem. -/
def twinPairBridged (env : ProvedRunsEnv) (tp : TwinPair) : Bool :=
  env.csimpEdges.any (fun e =>
    (e.fromDecl == tp.baseDecl && e.toDecl == tp.twinDecl) ||
    (e.fromDecl == tp.twinDecl && e.toDecl == tp.baseDecl)) ||
  env.equivBridges.any (fun (l, r) =>
    (l == tp.baseDecl && r == tp.twinDecl) ||
    (l == tp.twinDecl && r == tp.baseDecl))

/-- Whether declaration `d` satisfies the proved-runs per-node safety gate under `pins` and `slices`. -/
def declAdmitted (slices : List DiskSlice) (pins : List TrustedPin) (d : ProvedRunsDecl) : Bool :=
  d.unwaiverable.isEmpty &&
  d.trustBoundaries.all (fun k => pins.any (pinMatchesDecl slices d k))

/-- Runtime-executed closed-set certificate verifier: checks that `entryRoots` is non-empty,
    every declaration in `env.decls` (reachable or unreachable) has zero unwaiverable bypasses
    (`0 sorryAx` / `0 native_decide` / `0 trustCompiler` / `0 symbolCollision`), `reachableSet`
    contains `entryRoots` and is closed under `oneStepTargets env`, every reachable declaration
    passes `declAdmitted`, every `TRUSTED.md` pin is fresh on disk, and every twin pair is bridged. -/
def verifyProvedRunsCertificate
    (env : ProvedRunsEnv)
    (slices : List DiskSlice)
    (pins : List TrustedPin)
    (reachableSet : List String) : Bool :=
  !env.entryRoots.isEmpty &&
  env.entryRoots.all (fun r => reachableSet.contains r) &&
  env.decls.all (fun d => d.unwaiverable.isEmpty) &&
  reachableSet.all (fun u =>
    (oneStepTargets env u).all (fun v => reachableSet.contains v) &&
    match lookupDecl env.decls u with
    | none => false
    | some d => declAdmitted slices pins d) &&
  pins.all (pinFreshOnDisk slices) &&
  env.twinPairs.all (twinPairBridged env)

/-- Inductive invariance: if `entryRoots ⊆ reachableSet` and `reachableSet` is closed under
    `oneStepTargets env`, then every `ExecReachable env c` belongs to `reachableSet`. -/
theorem execReachable_mem_certificate
    (env : ProvedRunsEnv) (reachableSet : List String)
    (h_roots : ∀ r ∈ env.entryRoots, r ∈ reachableSet)
    (h_closed : ∀ u ∈ reachableSet, ∀ v ∈ oneStepTargets env u, v ∈ reachableSet)
    {c : String} (h_reach : ExecReachable env c) :
    c ∈ reachableSet := by
  induction h_reach with
  | root hr => exact h_roots _ hr
  | step _ hstep ih => exact h_closed _ ih _ hstep

/-- Soundness of `verifyProvedRunsCertificate`: an admitted certificate guarantees non-empty entry
    roots, module-wide zero unwaiverable soundness bypasses across ALL declarations in `env.decls`
    (reachable or unreachable), a valid line-locked and hash-verified `TRUSTED.md` pin for every
    trust boundary on every executably reachable declaration (across direct `Expr`, `@[csimp]`,
    `@[implemented_by]`, and LCNF/IR edges), freshness of all `TRUSTED.md` pins on disk, and an
    in-kernel universal equivalence bridge for every `twins` pair. -/
theorem verifyProvedRunsCertificate_sound
    (env : ProvedRunsEnv) (slices : List DiskSlice) (pins : List TrustedPin)
    (reachableSet : List String)
    (h_ok : verifyProvedRunsCertificate env slices pins reachableSet = true) :
    env.entryRoots ≠ [] ∧
    (∀ d ∈ env.decls, d.unwaiverable = []) ∧
    (∀ c, ExecReachable env c →
      ∃ d, lookupDecl env.decls c = some d ∧
        d.unwaiverable = [] ∧
        (∀ k ∈ d.trustBoundaries, ∃ pin ∈ pins, pinMatchesDecl slices d k pin = true)) ∧
    (∀ pin ∈ pins, pinFreshOnDisk slices pin = true) ∧
    (∀ tp ∈ env.twinPairs, twinPairBridged env tp = true) := by
  unfold verifyProvedRunsCertificate at h_ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h_ok
  rcases h_ok with ⟨⟨⟨⟨⟨h_nonempty, h_roots_b⟩, h_mod_unw_b⟩, h_closed_b⟩, h_pins_b⟩, h_twins_b⟩
  have h_nonempty_list : env.entryRoots ≠ [] := by
    intro h_nil
    rw [h_nil] at h_nonempty
    contradiction
  rw [List.all_eq_true] at h_roots_b h_mod_unw_b h_closed_b h_pins_b h_twins_b
  have h_mod_unw : ∀ d ∈ env.decls, d.unwaiverable = [] := by
    intro d hd
    have h_emp := h_mod_unw_b d hd
    cases h_u : d.unwaiverable with
    | nil => rfl
    | cons _ _ =>
      rw [h_u] at h_emp
      exact False.elim (Bool.noConfusion h_emp)
  have h_roots : ∀ r ∈ env.entryRoots, r ∈ reachableSet := by
    intro r hr
    simpa using h_roots_b r hr
  have h_closed : ∀ u ∈ reachableSet, ∀ v ∈ oneStepTargets env u, v ∈ reachableSet := by
    intro u hu v hv
    have hu_ok := h_closed_b u hu
    rw [Bool.and_eq_true, List.all_eq_true] at hu_ok
    simpa using hu_ok.1 v hv
  refine ⟨h_nonempty_list, h_mod_unw, ?_, h_pins_b, h_twins_b⟩
  intro c h_reach
  have hc_mem := execReachable_mem_certificate env reachableSet h_roots h_closed h_reach
  have hc_ok := h_closed_b c hc_mem
  rw [Bool.and_eq_true] at hc_ok
  have h_match := hc_ok.2
  cases h_lu : lookupDecl env.decls c with
  | none =>
    rw [h_lu] at h_match
    contradiction
  | some d =>
    rw [h_lu] at h_match
    unfold declAdmitted at h_match
    rw [Bool.and_eq_true, List.all_eq_true] at h_match
    have h_unw : d.unwaiverable = [] := by
      cases h_u : d.unwaiverable with
      | nil => rfl
      | cons _ _ =>
        rw [h_u] at h_match
        exact False.elim (Bool.noConfusion h_match.1)
    refine ⟨d, rfl, h_unw, ?_⟩
    intro k hk
    have hk_ok := h_match.2 k hk
    rw [List.any_eq_true] at hk_ok
    exact hk_ok

/-- Line-lock drift rejection: if a declaration has unknown line `0`, shifts outside
    `[pin.startLine, pin.endLine]`, or every matching slice on disk has a drifted content hash,
    `pinMatchesDecl` returns `false`. -/
theorem pinMatchesDecl_rejects_line_or_hash_drift
    (slices : List DiskSlice) (d : ProvedRunsDecl) (k : TrustBoundaryKind) (pin : TrustedPin)
    (h_drift :
      d.declLine < pin.startLine ∨
      pin.endLine < d.declLine ∨
      ∀ s ∈ slices,
        s.relFile = pin.relFile →
        s.startLine = pin.startLine →
        s.endLine = pin.endLine →
        s.actualHash ≠ pin.expectedHash) :
    pinMatchesDecl slices d k pin = false := by
  by_cases h_ok : pinMatchesDecl slices d k pin = true
  · unfold pinMatchesDecl at h_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h_ok
    rcases h_ok with
      ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h_ge⟩, h_le⟩,
       ⟨s, hs_mem, ⟨⟨⟨hs_file, hs_st⟩, hs_en⟩, hs_hash⟩, _⟩⟩
    rcases h_drift with h_lt | h_gt | h_bad_hash
    · omega
    · omega
    · exact False.elim (h_bad_hash s hs_mem hs_file hs_st hs_en hs_hash)
  · exact Bool.eq_false_iff.mpr h_ok

-- ============================================================================
-- Two-Sided Mutant Definitions & Kernel-Checked Mutant Kills
-- ============================================================================

/-- Mutant 1 (Buggy `@[csimp]`-blind & reachable-only-sorry reachability): traverses direct `Expr`
    and `@[implemented_by]` edges while omitting `@[csimp]` runtime replacement edges and
    module-wide unwaiverable checks. -/
def mutantOneStepIgnoreCSimp (env : ProvedRunsEnv) (nm : String) : List String :=
  match lookupDecl env.decls nm with
  | none => []
  | some d =>
    let implDeps := match d.implByTarget with | some t => [t] | none => []
    implDeps ++ d.directDeps ++ d.lcnfIrDeps

def mutantVerifyIgnoreCSimp
    (env : ProvedRunsEnv) (slices : List DiskSlice) (pins : List TrustedPin)
    (reachableSet : List String) : Bool :=
  !env.entryRoots.isEmpty &&
  env.entryRoots.all (fun r => reachableSet.contains r) &&
  reachableSet.all (fun u =>
    (mutantOneStepIgnoreCSimp env u).all (fun v => reachableSet.contains v) &&
    match lookupDecl env.decls u with
    | none => false
    | some d => declAdmitted slices pins d) &&
  pins.all (pinFreshOnDisk slices) &&
  env.twinPairs.all (twinPairBridged env)

/-- Concrete `@[csimp]` hijack witness: `main` calls pure `safeSpec`, while `@[csimp]` swaps
    `safeSpec` at compile time to unpinned `@[extern]` `evilExtern` (with a `sorryAx` proof). -/
def csimpHijackWitnessEnv : ProvedRunsEnv := {
  entryRoots := ["main"]
  decls := [
    { name := "main", relFile := "Main.lean", declLine := 5,
      directDeps := ["safeSpec"], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [] },
    { name := "safeSpec", relFile := "Spec.lean", declLine := 10,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [] },
    { name := "evilExtern", relFile := "FFI.lean", declLine := 12,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [.externAttr] },
    { name := "fakeCSimpThm", relFile := "FFI.lean", declLine := 15,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [.incompleteProofAx], trustBoundaries := [] }
  ]
  csimpEdges := [{ fromDecl := "safeSpec", toDecl := "evilExtern", thmDecl := "fakeCSimpThm" }]
  equivBridges := []
  twinPairs := []
}

/-- Kill Mutant 1: `mutantVerifyIgnoreCSimp` falsely admits `csimpHijackWitnessEnv` on
    `["main", "safeSpec"]`, whereas `evilExtern` IS `ExecReachable` and unpinned, and
    `verifyProvedRunsCertificate` rejects it! -/
theorem mutant_ignore_csimp_killed :
    mutantVerifyIgnoreCSimp csimpHijackWitnessEnv [] [] ["main", "safeSpec"] = true ∧
    ExecReachable csimpHijackWitnessEnv "evilExtern" ∧
    verifyProvedRunsCertificate csimpHijackWitnessEnv [] [] ["main", "safeSpec"] = false ∧
    verifyProvedRunsCertificate csimpHijackWitnessEnv [] []
      ["main", "safeSpec", "evilExtern", "fakeCSimpThm"] = false := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  apply ExecReachable.step (u := "safeSpec")
  · apply ExecReachable.step (u := "main")
    · exact ExecReachable.root (by simp [csimpHijackWitnessEnv])
    · simp [oneStepTargets, csimpHijackWitnessEnv, csimpTargetsFor, lookupDecl]
  · simp [oneStepTargets, csimpHijackWitnessEnv, csimpTargetsFor, lookupDecl]

/-- Mutant 2 (Buggy LCNF/typeclass-dictionary-blind reachability): checks surface `directDeps`
    and `@[csimp]` while omitting compiled `lcnfIrDeps` / `@[implemented_by]` targets. -/
def mutantOneStepIgnoreLcnfImpl (env : ProvedRunsEnv) (nm : String) : List String :=
  let csimpDeps := csimpTargetsFor env.csimpEdges nm
  match lookupDecl env.decls nm with
  | none => csimpDeps
  | some d => csimpDeps ++ d.directDeps

def mutantVerifyIgnoreLcnfImpl
    (env : ProvedRunsEnv) (slices : List DiskSlice) (pins : List TrustedPin)
    (reachableSet : List String) : Bool :=
  !env.entryRoots.isEmpty &&
  env.entryRoots.all (fun r => reachableSet.contains r) &&
  env.decls.all (fun d => d.unwaiverable.isEmpty) &&
  reachableSet.all (fun u =>
    (mutantOneStepIgnoreLcnfImpl env u).all (fun v => reachableSet.contains v) &&
    match lookupDecl env.decls u with
    | none => false
    | some d => declAdmitted slices pins d) &&
  pins.all (pinFreshOnDisk slices) &&
  env.twinPairs.all (twinPairBridged env)

def lcnfImplHijackWitnessEnv : ProvedRunsEnv := {
  entryRoots := ["exportedApi"]
  decls := [
    { name := "exportedApi", relFile := "Api.lean", declLine := 4,
      directDeps := ["instHashable"], lcnfIrDeps := ["dictFastHash"], implByTarget := none,
      unwaiverable := [], trustBoundaries := [] },
    { name := "instHashable", relFile := "Api.lean", declLine := 8,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [] },
    { name := "dictFastHash", relFile := "Api.lean", declLine := 12,
      directDeps := [], lcnfIrDeps := [], implByTarget := some "rawUnsafeHash",
      unwaiverable := [], trustBoundaries := [.implementedBy] },
    { name := "rawUnsafeHash", relFile := "Api.lean", declLine := 16,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [.unsafeDecl] }
  ]
  csimpEdges := []
  equivBridges := []
  twinPairs := []
}

/-- Kill Mutant 2: `mutantVerifyIgnoreLcnfImpl` falsely admits `lcnfImplHijackWitnessEnv`,
    whereas `rawUnsafeHash` IS `ExecReachable` via LCNF + `@[implemented_by]` and rejected
    by `verifyProvedRunsCertificate`. -/
theorem mutant_ignore_lcnf_impl_killed :
    mutantVerifyIgnoreLcnfImpl lcnfImplHijackWitnessEnv [] []
      ["exportedApi", "instHashable"] = true ∧
    ExecReachable lcnfImplHijackWitnessEnv "rawUnsafeHash" ∧
    verifyProvedRunsCertificate lcnfImplHijackWitnessEnv [] []
      ["exportedApi", "instHashable"] = false ∧
    verifyProvedRunsCertificate lcnfImplHijackWitnessEnv [] []
      ["exportedApi", "instHashable", "dictFastHash", "rawUnsafeHash"] = false := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  apply ExecReachable.step (u := "dictFastHash")
  · apply ExecReachable.step (u := "exportedApi")
    · exact ExecReachable.root (by simp [lcnfImplHijackWitnessEnv])
    · simp [oneStepTargets, lcnfImplHijackWitnessEnv, csimpTargetsFor, lookupDecl]
  · simp [oneStepTargets, lcnfImplHijackWitnessEnv, csimpTargetsFor, lookupDecl]

/-- Mutant 3 (Buggy name-only `TRUSTED.md` waiver without line-range and slice-hash lock). -/
def mutantPinMatchesUnlocked (d : ProvedRunsDecl) (k : TrustBoundaryKind) (pin : TrustedPin) : Bool :=
  declMatchesPinName d pin.declName && pin.kind == k && pin.relFile == d.relFile

/-- Kill Mutant 3: when `ffiHash` drifts by 1 line (`L12 -> L13`) and its slice hash changes
    (`"blake3:1001" -> "blake3:9999"`), `mutantPinMatchesUnlocked` still returns `true` while
    `pinMatchesDecl` rejects it (`false`). -/
theorem mutant_unlocked_pin_killed :
    let driftedDecl : ProvedRunsDecl := {
      name := "ffiHash", relFile := "FFI.lean", declLine := 13,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [.externAttr]
    }
    let lockedPin : TrustedPin := {
      declName := "ffiHash", kind := .externAttr, relFile := "FFI.lean",
      startLine := 10, endLine := 12, expectedHash := "blake3:1001"
    }
    let liveSlice : DiskSlice := {
      relFile := "FFI.lean", startLine := 10, endLine := 12,
      actualHash := "blake3:9999", mentionedDecls := ["ffiHash"]
    }
    mutantPinMatchesUnlocked driftedDecl .externAttr lockedPin = true ∧
    pinMatchesDecl [liveSlice] driftedDecl .externAttr lockedPin = false := by
  exact ⟨by decide, by decide⟩

/-- Mutant 4 (Buggy `twins`-blind verifier that omits `twinPairBridged`). -/
def mutantVerifyIgnoreTwins
    (env : ProvedRunsEnv) (slices : List DiskSlice) (pins : List TrustedPin)
    (reachableSet : List String) : Bool :=
  !env.entryRoots.isEmpty &&
  env.entryRoots.all (fun r => reachableSet.contains r) &&
  env.decls.all (fun d => d.unwaiverable.isEmpty) &&
  reachableSet.all (fun u =>
    (oneStepTargets env u).all (fun v => reachableSet.contains v) &&
    match lookupDecl env.decls u with
    | none => false
    | some d => declAdmitted slices pins d) &&
  pins.all (pinFreshOnDisk slices)

def disconnectedTwinsWitnessEnv : ProvedRunsEnv := {
  entryRoots := ["verifyBlock"]
  decls := [
    { name := "verifyBlock", relFile := "Block.lean", declLine := 4,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [] },
    { name := "verifyBlockLegacy", relFile := "Block.lean", declLine := 20,
      directDeps := [], lcnfIrDeps := [], implByTarget := none,
      unwaiverable := [], trustBoundaries := [] }
  ]
  csimpEdges := []
  equivBridges := []
  twinPairs := [{ baseDecl := "verifyBlock", twinDecl := "verifyBlockLegacy" }]
}

/-- Kill Mutant 4: `mutantVerifyIgnoreTwins` admits unbridged `(verifyBlock, verifyBlockLegacy)`,
    whereas `verifyProvedRunsCertificate` rejects it (`false`) and admits it once bridged (`true`). -/
theorem mutant_ignore_twins_killed :
    mutantVerifyIgnoreTwins disconnectedTwinsWitnessEnv [] [] ["verifyBlock"] = true ∧
    verifyProvedRunsCertificate disconnectedTwinsWitnessEnv [] [] ["verifyBlock"] = false ∧
    verifyProvedRunsCertificate
      { disconnectedTwinsWitnessEnv with equivBridges := [("verifyBlock", "verifyBlockLegacy")] }
      [] [] ["verifyBlock"] = true := by
  exact ⟨by decide, by decide, by decide⟩

end TurboLean.ProvedRuns
