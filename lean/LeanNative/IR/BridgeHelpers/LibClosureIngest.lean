import LeanNative.IR.BridgeHelpers.RealBridgeCtxAndSlices
import Lean.Compiler.LCNF.Passes

set_option autoImplicit true

/-!
# H3.2-X Slice 10a: module-private library closure (bridge side)

`collectLibClosureM` copies, into the module, every non-module constant a declaration calls whose
compiled behaviour is its Lean body (`initReasonOf = leanBody`), together with its whole
transitive closure of such constants. Each copy is converted from its mono LCNF to `Decl .impure`
by the stock pipeline and lowered by the same proved `lowerRealLCNFDecl` path, under the private
symbol `libSymbol` (`libCopyMetadata`). It is all or nothing: if a member is not `leanBody`, has no
mono LCNF, fails to lower, or the closure exceeds `libClosureMaxSize`, no copy is admitted and the
caller's call stays unresolved, so the caller is rejected (fail-closed).
-/

namespace LeanNative.IR

open Lean
open Lean.Compiler.LCNF

/-- Callees of `fap`/`const` values in `c` (first occurrence order). `pap` targets are closures,
    not calls, and are never copied. -/
partial def collectFapCallees (acc : List Name) (c : Code .impure) : List Name :=
  let add (xs : List Name) (n : Name) := if xs.contains n then xs else xs ++ [n]
  match c with
  | .let d k =>
    let acc := match d.value with
      | .fap fn _ _ => add acc fn
      | _ => acc
    collectFapCallees acc k
  | .fun d k _ | .jp d k => collectFapCallees (collectFapCallees acc d.value) k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => collectFapCallees acc k
  | .cases cs => cs.alts.foldl (fun a alt => collectFapCallees a alt.getCode) acc
  | .jmp _ _ | .return _ | .unreach _ => acc

/-- `fn` is served without a library copy: a runtime shim (`Nat`, `Array`, `ByteArray`, `Int`, `String`, `mixHash`,
    `ptrEq`, H3.2-REPR-NAME, H3.2-CONV-BA-EMPTY, H3.2-PANIC). -/
def libServedByShim (fn : Name) : Bool :=
  (LeanNative.Runtime.natRuntimeCalleeShim? fn).isSome || (LeanNative.Runtime.arrRuntimeCalleeShim? fn).isSome ||
  (LeanNative.Runtime.baRuntimeCalleeShim? fn).isSome || (LeanNative.Runtime.intRuntimeCalleeShim? fn).isSome ||
  (LeanNative.Runtime.strSymOfLCNFName? fn).isSome || (LeanNative.Runtime.mixHashCalleeShim? fn).isSome ||
  (LeanNative.Runtime.ptrEqCalleeShim? fn).isSome || (LeanNative.Runtime.reprNameRuntimeCalleeShim? fn).isSome ||
  (LeanNative.Runtime.convBaEmptyRuntimeCalleeShim? fn).isSome ||
  (LeanNative.Runtime.panicRuntimeCalleeShim? fn).isSome ||
  (LeanNative.Runtime.exprDataRuntimeCalleeShim? fn).isSome

/-- `fn` is a library copy candidate: not a module declaration, not a shim, and `leanBody`. -/
def libCopyCandidate (env : Environment) (localSet : Array Name) (fn : Name) : Bool :=
  !localSet.contains fn && !libServedByShim fn &&
    LeanNative.Runtime.libCalleeAdmit (LeanNative.Runtime.initReasonOf env fn)

/-- The stock mono → impure pipeline (`toImpure` and the builtin impure passes) on one library
    constant's mono declaration; the result is the declaration of that name. -/
def libImpureDeclM (fn : Name) : CoreM (Option (Decl .impure)) := do
  let some md ← getMonoDecl? fn | return none
  let ds ← CompilerM.run (phase := .mono) do
    let decls ← #[md].mapM (fun d => d.internalize)
    let mut impDecls : Array (Decl .impure) ← toImpure.run decls
    for p in builtinPassManager.impurePasses do
      if h : p.phase.toPurity = .impure ∧ p.phaseOut.toPurity = .impure then
        let declsCast : Array (Decl p.phase.toPurity) := h.1.symm ▸ impDecls
        let next ← (withPhase .impure (p.run declsCast) : CompilerM _)
        impDecls := h.2 ▸ next
    return impDecls
  return ds.find? (·.name == fn)

/-- The transitive library closure of `roots` (each member with its impure declaration), or `none`
    if a member has no impure declaration or the closure exceeds `libClosureMaxSize`. -/
def collectLibClosureDeclsM (localSet : Array Name) (roots : List Name) :
    CoreM (Option (Array (Decl .impure))) := do
  let env ← getEnv
  let mut todo := roots.filter (libCopyCandidate env localSet)
  let mut seen : Array Name := #[]
  let mut out : Array (Decl .impure) := #[]
  while !todo.isEmpty do
    let fn := todo.head!
    todo := todo.tail
    if seen.contains fn then continue
    seen := seen.push fn
    if seen.size > LeanNative.Runtime.libClosureMaxSize then return none
    let some d ← (try libImpureDeclM fn catch _ => pure none) | return none
    out := out.push d
    if let .code c := d.value then
      todo := todo ++ (collectFapCallees [] c).filter (libCopyCandidate env localSet)
  return some out

/-- H3.2-X 10a: the lowered library copies `decl` needs, with their names. Every member is lowered
    under `libCopy := true` with the whole closure as its library callees; `libClosureAccepts`
    re-checks the collected closure. `none` (fail-closed) unless every member lowers. -/
def collectLibClosureM (decl : Decl .impure) (localDeclNames : Array Name) (arch : TargetArch) :
    CoreM (Option (Array Name × List LNIRDecl)) := do
  let env ← getEnv
  let roots := match decl.value with
    | .code c => collectFapCallees [] c
    | .extern _ => []
  let localSet := localDeclNames.push decl.name
  if !roots.any (libCopyCandidate env localSet) then return some (#[], [])
  let some members ← collectLibClosureDeclsM localSet roots | return none
  let names := members.map (·.name)
  let mut lowered : List LNIRDecl := []
  let mut entries : List LeanNative.Runtime.LibEntry := []
  for m in members do
    let d? ← try some <$> ingestImpureDeclViaReal m #[] arch true true names true catch _ => pure none
    let callees := match m.value with
      | .code c => collectFapCallees [] c
      | .extern _ => []
    entries := entries ++ [⟨m.name, LeanNative.Runtime.initReasonOf env m.name, callees, d?.isSome⟩]
    if let some d := d? then lowered := lowered ++ [d]
  let base (c : Name) := !libCopyCandidate env localSet c
  if LeanNative.Runtime.libClosureAccepts base entries then return some (names, lowered)
  return none

/-- H3.2-X 10a: lower `decl` with its library closure. The caller sees every closure member as a
    callee at its private symbol; a rejected closure leaves the caller exactly as without 10a. -/
def ingestImpureDeclWithLibM (decl : Decl .impure) (localDeclNames : Array Name := #[])
    (arch : TargetArch := .x86_64) (allowRcAdt : Bool := false) (allowClosures : Bool := false) :
    CoreM (LNIRDecl × List LNIRDecl) := do
  match ← collectLibClosureM decl localDeclNames arch with
  | some (names, copies) =>
    let d ← ingestImpureDeclViaReal decl localDeclNames arch allowRcAdt allowClosures names
    return (d, copies)
  | none =>
    let d ← ingestImpureDeclViaReal decl localDeclNames arch allowRcAdt allowClosures
    return (d, [])

end LeanNative.IR
