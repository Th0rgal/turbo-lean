import Lean
import LeanNative.IR.BridgeHelpers.LibClosureIngest
import LeanNative.Runtime.InitCalls
import LeanNative.Runtime.LibClosure

/-!
# H3.4-MUTUAL-SCC (Slice 40C-1): SCC-Atomic Mutual Recursion Lowering

Provides the pure, decidable admission / atomic-commit model and the `CoreM` execution helper
for lowering mutually recursive strongly connected components (SCCs) atomically:

1. **Pre-flight SCC-atomic admission (C1 & C4)**:
   Every member of the SCC MUST pass the `leanBody` gate (`initReason = .leanBody`), have an
   LCNF `.code` body (`hasCodeBody = true`), and NOT be a canonical pure intrinsic or `gfSimd`
   intrinsic (`isPureIntr = false ∧ isGfSimd = false`). If any member fails pre-flight admission,
   the entire SCC is rejected atomically before lowering begins.
2. **All-or-nothing lowering & zero dangling symbols**:
   All SCC members are pre-declared in each member's `localDeclNames` (so sibling calls and
   closures resolve with their exact borrow ABI in `calleeParamAbi`). Results are committed
   through `sccAtomicFinalize`: if ANY member fails to lower, the entire SCC is rejected
   atomically with zero partial declarations emitted.
3. **Honest bucket accounting (C2)**:
   Every successfully lowered mutual SCC is classified strictly as `"lowered_unproved"`
   (never `"proved"`), because cross-sibling edges keep `calleeMap` non-empty.
-/

namespace LeanNative.IR.MutualScc

open Lean
open Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.Runtime

/-- Pre-flight metadata for one member of a candidate mutual SCC. -/
structure SccMemberSpec where
  name        : Lean.Name
  initReason  : InitReason
  hasCodeBody : Bool
  isPureIntr  : Bool := false
  isGfSimd    : Bool := false
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Fail-closed rejection reason for an SCC-atomic admission or lowering failure. -/
inductive SccRejectReason where
  | emptyScc
  | nonLeanBodyMember (name : Lean.Name) (reason : InitReason)
  | nonCodeBodyMember (name : Lean.Name)
  | intrinsicOrSimdMember (name : Lean.Name)
  | memberLoweringFailed (name : Lean.Name) (err : String)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Human-readable single-line diagnostic for `SccRejectReason`. -/
def SccRejectReason.describe : SccRejectReason → String
  | .emptyScc =>
    "[lean-native] mutual SCC atomic rejection: empty SCC"
  | .nonLeanBodyMember n r =>
    s!"[lean-native] mutual SCC atomic rejection: member `{n}` is not leanBody ({r.tag})"
  | .nonCodeBodyMember n =>
    s!"[lean-native] mutual SCC atomic rejection: member `{n}` has no LCNF code body"
  | .intrinsicOrSimdMember n =>
    s!"[lean-native] mutual SCC atomic rejection: member `{n}` is a pure/gfSimd intrinsic"
  | .memberLoweringFailed n err =>
    s!"[lean-native] mutual SCC atomic rejection: member `{n}` failed lowering: {err}"

/-- Pure per-member admission predicate (C1 & C4):
    only a `leanBody` declaration with an LCNF `.code` body that is neither a canonical pure
    intrinsic nor a `gfSimd` intrinsic is admissible inside a lowered mutual SCC. -/
def sccMemberAdmissible (m : SccMemberSpec) : Bool :=
  libCalleeAdmit m.initReason && m.hasCodeBody && !m.isPureIntr && !m.isGfSimd

/-- Detailed per-member pre-flight check matching `sccMemberAdmissible`. -/
def sccMemberCheck (m : SccMemberSpec) : Except SccRejectReason Unit :=
  if !libCalleeAdmit m.initReason then
    .error (.nonLeanBodyMember m.name m.initReason)
  else if !m.hasCodeBody then
    .error (.nonCodeBodyMember m.name)
  else if m.isPureIntr || m.isGfSimd then
    .error (.intrinsicOrSimdMember m.name)
  else
    .ok ()

/-- Helper loop checking every member in `ms`. -/
def sccPrecheckList : List SccMemberSpec → Except SccRejectReason Unit
  | [] => .ok ()
  | m :: ms =>
    match sccMemberCheck m with
    | .ok () => sccPrecheckList ms
    | .error r => .error r

/-- C1 & C4 SCC-atomic pre-flight gate: non-empty SCC and every member passes `sccMemberCheck`. -/
def sccAtomicPrecheck (members : List SccMemberSpec) : Except SccRejectReason Unit :=
  match members with
  | [] => .error .emptyScc
  | _ :: _ => sccPrecheckList members

/-- Helper loop collecting lowered members atomically; fails on the first member error. -/
def sccFinalizeList {α : Type} :
    List (Lean.Name × Except String α) → Except SccRejectReason (List (Lean.Name × α))
  | [] => .ok []
  | (n, .error err) :: _ => .error (.memberLoweringFailed n err)
  | (n, .ok v) :: rest =>
    match sccFinalizeList rest with
    | .ok outs => .ok ((n, v) :: outs)
    | .error r => .error r

/-- Atomic all-or-nothing commit for an SCC's per-member lowering outcomes.
    Returns `.ok` iff the SCC is non-empty AND every member succeeded; otherwise returns `.error`
    with zero partial declarations emitted. -/
def sccAtomicFinalize {α : Type}
    (results : List (Lean.Name × Except String α)) :
    Except SccRejectReason (List (Lean.Name × α)) :=
  match results with
  | [] => .error .emptyScc
  | _ :: _ => sccFinalizeList results

/-- Honest bucket label for any successfully lowered mutual SCC (C2: never `"proved"`). -/
def sccLoweredBucket : String := "lowered_unproved"

/-- Bucket status for a mutual SCC outcome: `"lowered_unproved"` on atomic success,
    `"rejected"` on atomic failure (never `"proved"` and never `"mutual_cycle"`). -/
def mutualSccOutcomeStatus {α : Type} :
    Except SccRejectReason (List (Lean.Name × α)) → String
  | .ok _ => sccLoweredBucket
  | .error _ => "rejected"

/-- Build the deduplicated `localDeclNames` array for lowering a member of an SCC:
    pre-declares all SCC members (so every sibling symbol and `pap` `funId` resolves consistently
    with exact borrow ABI in `calleeParamAbi`), followed by any external local callees. -/
def buildSccMemberCallees (sccNames : Array Lean.Name) (extraLocalCallees : Array Lean.Name) :
    Array Lean.Name :=
  let dedupAppend (acc : Array Lean.Name) (xs : Array Lean.Name) : Array Lean.Name :=
    xs.foldl (fun cur n => if cur.contains n then cur else cur.push n) acc
  dedupAppend (dedupAppend #[] sccNames) extraLocalCallees

/-- Build an `SccMemberSpec` from the live Lean environment and an impure declaration. -/
def readSccMemberSpecM (d : Decl .impure) (arch : TargetArch := .x86_64) :
    CoreM SccMemberSpec := do
  let env ← getEnv
  let reason := initReasonOf env d.name
  let hasCode := match d.value with
    | .code _ => true
    | .extern _ => false
  let isPureIntr :=
    (RealLCNFBridge.lowerCanonicalIntrinsicPure? d.name [0, 1] .i64 [.i64, .i64] true arch []).isSome
  let isGfSimd := (trustedGfSimdIntrinsicOp env d.name).isSome
  return {
    name := d.name
    initReason := reason
    hasCodeBody := hasCode
    isPureIntr := isPureIntr
    isGfSimd := isGfSimd
  }

/-- Lower a mutual SCC atomically in `CoreM`:
    1. Runs `sccAtomicPrecheck` across ALL members (C1 & C4).
    2. Lowers every member with all SCC members pre-declared in `localDeclNames`.
    3. Commits via `sccAtomicFinalize`: all members succeed together, or all are rejected. -/
def ingestMutualSccAtomicM
    (decls : Array (Decl .impure))
    (extraCalleesOf : Lean.Name → Array Lean.Name := fun _ => #[])
    (arch : TargetArch := .x86_64)
    (allowRcAdt : Bool := true)
    (allowClosures : Bool := true) :
    CoreM (Except SccRejectReason (List (Lean.Name × (LNIRDecl × List LNIRDecl)))) := do
  let specs ← decls.toList.mapM fun d => readSccMemberSpecM d arch
  match sccAtomicPrecheck specs with
  | .error r => return .error r
  | .ok () =>
    let sccNames := decls.map (·.name)
    let mut results : List (Lean.Name × Except String (LNIRDecl × List LNIRDecl)) := []
    for d in decls do
      let callees := buildSccMemberCallees sccNames (extraCalleesOf d.name)
      let res ← try
        let lowered ← ingestImpureDeclWithLibM d callees arch allowRcAdt allowClosures
        pure (.ok lowered)
      catch e =>
        pure (.error (← e.toMessageData.toString))
      results := results ++ [(d.name, res)]
    return sccAtomicFinalize results

/-- Graph reachability (`src →+ dst`) in a `HashMap`-encoded directed call graph. -/
partial def reachesInGraph (g : Std.HashMap Lean.Name (List Lean.Name))
    (src dst : Lean.Name) : Bool :=
  let rec go (visited : Std.HashSet Lean.Name) (frontier : Array Lean.Name) : Bool :=
    match frontier.back? with
    | none => false
    | some cur =>
      let rest := frontier.pop
      if cur == dst then true
      else if visited.contains cur then go visited rest
      else go (visited.insert cur) ((g.getD cur []).foldl (·.push ·) rest)
  go {} (g.getD src []).toArray

/-- All nodes reachable from `src` via ≥ 1 step in `g`. -/
partial def reachableFrom (g : Std.HashMap Lean.Name (List Lean.Name))
    (src : Lean.Name) : Std.HashSet Lean.Name :=
  let rec go (visited : Std.HashSet Lean.Name) (frontier : Array Lean.Name) : Std.HashSet Lean.Name :=
    match frontier.back? with
    | none => visited
    | some cur =>
      let rest := frontier.pop
      if visited.contains cur then go visited rest
      else go (visited.insert cur) ((g.getD cur []).foldl (·.push ·) rest)
  go {} (g.getD src []).toArray

/-- Collect every member of `seed`'s strongly connected component from `candidates`, preserving
    `candidates` order (deterministic output) in O(|reachable|²) time rather than scanning the
    whole graph per candidate. -/
def collectMutualSccEntries {α : Type}
    (callGraph : Std.HashMap Lean.Name (List Lean.Name))
    (candidates : Array (α × Decl .impure))
    (seed : Lean.Name) : Array (α × Decl .impure) :=
  let fwd := reachableFrom callGraph seed
  let sccSet := fwd.fold (init := ({} : Std.HashSet Lean.Name).insert seed) fun acc u =>
    if reachesInGraph callGraph u seed then acc.insert u else acc
  candidates.filter fun (_, d) => sccSet.contains d.name

end LeanNative.IR.MutualScc
