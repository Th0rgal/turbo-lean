import Lean
import LeanNative.IR.Bridge
import LeanNative.IR.BridgeHelpers.MutualScc
import LeanNative.Proofs.H3.MutualSccBridge
import LeanNative.Proofs.CertChecker

/-!
# H3.4-MUTUAL-SCC (Slice 40C-1) End-to-End & Mutant Tests (`H3MutualSccTests.lean`)

Verifies SCC-atomic mutual recursion lowering (`LeanNative.IR.MutualScc`):
- **Positive 2-node scalar mutual SCC**: `s40cEven` / `s40cOdd` lower cleanly together with zero
  dangling callee symbols and `"lowered_unproved"` classification.
- **Positive 2-node ADT/heap mutual SCC**: `s40cTreeSum` / `s40cForestSum` over a recursive ADT
  lower cleanly together with borrow ABI resolution and zero dangling callee symbols.
- **Positive 3-node mutual SCC**: `s40cCycleA` / `s40cCycleB` / `s40cCycleC` lower cleanly together
  with zero dangling callee symbols.
- **Killed C1/C4 mutants**:
  1. 2-node mutual SCC where 1 member fails lowering (`s40cFailA` / `s40cFailB`, where `s40cFailB`
     calls excluded `IO.getNumHeartbeats`) -> BOTH members rejected atomically (0 partial output,
     0 dangling symbols).
  2. 2-node SCC where 1 member is non-`leanBody` (extern / implemented_by / non-code / pure
     intrinsic / gfSimd) -> rejected atomically at pre-flight before lowering starts.
  3. Empty SCC -> rejected atomically with `.emptyScc`.
-/

namespace LeanNative.Tests.H3MutualSccTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.MutualScc
open LeanNative.Runtime
open LeanNative.Proofs.H3.MutualSccBridge

/-! ## 1. Real Lean 4 mutual-recursion fixtures -/

mutual
  @[noinline] def s40cEven : Nat → Bool
    | 0 => true
    | n + 1 => s40cOdd n

  @[noinline] def s40cOdd : Nat → Bool
    | 0 => false
    | n + 1 => s40cEven n
end

inductive S40cTree where
  | leaf (v : UInt64)
  | branch (kids : List S40cTree)

mutual
  @[noinline] def s40cTreeSum : S40cTree → UInt64
    | .leaf v => v
    | .branch ks => s40cForestSum ks

  @[noinline] def s40cForestSum : List S40cTree → UInt64
    | [] => 0
    | t :: ts => s40cTreeSum t + s40cForestSum ts
end

mutual
  @[noinline] def s40cCycleA : Nat → UInt64
    | 0 => 1
    | n + 1 => s40cCycleB n + 1

  @[noinline] def s40cCycleB : Nat → UInt64
    | 0 => 2
    | n + 1 => s40cCycleC n + 2

  @[noinline] def s40cCycleC : Nat → UInt64
    | 0 => 3
    | n + 1 => s40cCycleA n + 3
end

mutual
  @[noinline] def s40cFailA : Nat → BaseIO UInt64
    | 0 => pure 0
    | n + 1 => s40cFailB n

  @[noinline] def s40cFailB : Nat → BaseIO UInt64
    | 0 => do
      let hb ← IO.getNumHeartbeats
      pure hb.toUInt64
    | n + 1 => s40cFailA n
end

/-! ## 2. Helpers -/

private def isBuiltinOrRtSym (fn : String) : Bool :=
  fn.startsWith "lean_native_" || fn.startsWith "lean_"

private partial def collectDirectNonRtCalls : LNIRCode → List String
  | .letBind _ _ (.call f _ _ isExt) k =>
    if isExt || isBuiltinOrRtSym f then collectDirectNonRtCalls k
    else f :: collectDirectNonRtCalls k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    collectDirectNonRtCalls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    collectDirectNonRtCalls t ++ collectDirectNonRtCalls e
  | .ret _ | .unreachable => []

private def getImpureOrFail (n : Name) : CoreM (Decl .impure) := do
  match ← getLocalImpureDecl? n with
  | some d => return d
  | none => throwError "missing local impure decl for `{n}`"

private def expectMutualSccOk (label : String) (names : Array Name) : CoreM Unit := do
  let decls ← names.mapM getImpureOrFail
  let outcome ← ingestMutualSccAtomicM decls
  match outcome with
  | .error r =>
    throwError "[{label}] expected atomic SCC lowering to succeed, got: {r.describe}"
  | .ok entries =>
    if entries.length != names.size then
      throwError "[{label}] expected {names.size} lowered members, got {entries.length}"
    let st := mutualSccOutcomeStatus outcome
    if st != "lowered_unproved" then
      throwError "[{label}] C2 violation: expected bucket `lowered_unproved`, got `{st}`"
    let definedSyms : List String :=
      entries.flatMap fun (_, (ld, copies)) => ld.name :: copies.map (·.name)
    for (nm, (ld, copies)) in entries do
      for d in ld :: copies do
        for c in collectDirectNonRtCalls d.body do
          if !definedSyms.contains c then
            throwError "[{label}] dangling callee `{c}` in lowered member `{nm}` (defined={repr definedSyms})"

/-! ## 3. End-to-end & mutant checks -/

#eval show CoreM Unit from do
  -- Positive: 2-node scalar mutual SCC
  expectMutualSccOk "2-node-scalar" #[``s40cEven, ``s40cOdd]
  -- Positive: 2-node heap/ADT mutual SCC
  expectMutualSccOk "2-node-adt" #[``s40cTreeSum, ``s40cForestSum]
  -- Positive: 3-node mutual SCC
  expectMutualSccOk "3-node-cycle" #[``s40cCycleA, ``s40cCycleB, ``s40cCycleC]

  -- Mutant 1 (C1): 2-node SCC where 1 member (`s40cFailB`) fails lowering -> BOTH rejected atomically
  let failDecls ← #[``s40cFailA, ``s40cFailB].mapM getImpureOrFail
  let failRes ← ingestMutualSccAtomicM failDecls
  match failRes with
  | .ok _ =>
    throwError "MUTANT SURVIVED (partial SCC failure): `s40cFailA`/`s40cFailB` unexpectedly lowered!"
  | .error (.memberLoweringFailed failingName _) =>
    if failingName != ``s40cFailB then
      throwError "Expected `s40cFailB` as failing sibling, got `{failingName}`"
    if mutualSccOutcomeStatus failRes != "rejected" then
      throwError "Expected `rejected` status on atomic failure"
  | .error other =>
    throwError "Expected `.memberLoweringFailed`, got `{other.describe}`"

  -- Mutant 2 (C1/C4): synthetic non-code `.extern` member paired with valid `s40cEven` -> rejected at pre-flight
  let evenDecl ← getImpureOrFail ``s40cEven
  let fakeExternDecl : Decl .impure :=
    { evenDecl with value := .extern { entries := [] } }
  let preRes ← ingestMutualSccAtomicM #[evenDecl, fakeExternDecl]
  match preRes with
  | .ok _ =>
    throwError "MUTANT SURVIVED (non-code extern SCC member): unexpectedly lowered!"
  | .error (.nonCodeBodyMember _) => pure ()
  | .error other =>
    throwError "Expected `.nonCodeBodyMember`, got `{other.describe}`"

  -- Mutant 3 (C1/C4): real `IO.getNumHeartbeats` extern name paired with `s40cEven` -> rejected at pre-flight
  let externNamedDecl : Decl .impure := { evenDecl with name := ``IO.getNumHeartbeats }
  let extRes ← ingestMutualSccAtomicM #[evenDecl, externNamedDecl]
  match extRes with
  | .ok _ =>
    throwError "MUTANT SURVIVED (non-leanBody extern SCC member): unexpectedly lowered!"
  | .error (.nonLeanBodyMember n _) =>
    if n != ``IO.getNumHeartbeats then
      throwError "Expected `IO.getNumHeartbeats` as non-leanBody member, got `{n}`"
  | .error other =>
    throwError "Expected `.nonLeanBodyMember`, got `{other.describe}`"

  -- Mutant 4: empty SCC rejected atomically
  match ← ingestMutualSccAtomicM #[] with
  | .error .emptyScc => pure ()
  | _ => throwError "MUTANT SURVIVED (empty SCC): expected `.emptyScc`"

  IO.println "H3MutualSccTests: all Slice 40C-1 2-node, 3-node, and C1/C4 mutant checks passed"

/-! ## 4. Pure pre-flight & CertChecker registration guards -/

#guard (sccAtomicPrecheck [] matches .error .emptyScc)
#guard (sccAtomicPrecheck [⟨`a, .leanBody, true, false, false⟩,
                           ⟨`b, .externNotInTable "foo", true, false, false⟩] matches .error (.nonLeanBodyMember `b _))
#guard (sccAtomicPrecheck [⟨`a, .leanBody, true, false, false⟩,
                           ⟨`b, .implementedBy `bImpl, true, false, false⟩] matches .error (.nonLeanBodyMember `b _))
#guard (sccAtomicPrecheck [⟨`a, .leanBody, true, false, false⟩,
                           ⟨`b, .leanBody, false, false, false⟩] matches .error (.nonCodeBodyMember `b))
#guard (sccAtomicPrecheck [⟨`a, .leanBody, true, false, false⟩,
                           ⟨`b, .leanBody, true, true, false⟩] matches .error (.intrinsicOrSimdMember `b))
#guard (sccAtomicPrecheck [⟨`a, .leanBody, true, false, false⟩,
                           ⟨`b, .leanBody, true, false, true⟩] matches .error (.intrinsicOrSimdMember `b))

#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.MutualSccBridge.sccMemberAdmissible_iff"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.MutualSccBridge.sccAtomicPrecheck_ok_iff"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.MutualSccBridge.sccAtomicPrecheck_rejects_nonLeanBody_member"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.MutualSccBridge.sccAtomicPrecheck_rejects_intrinsic_or_simd_member"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.MutualSccBridge.sccAtomicFinalize_atomic_rollback"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.MutualSccBridge.mutualSccOutcomeStatus_ok_lowered_unproved"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.MutualSccBridge.mutualScc_mutants_killed_witness"

end LeanNative.Tests.H3MutualSccTests
