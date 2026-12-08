import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.IR.CompilerM
import Lean.Util.CollectAxioms
import TurboLean.ZygoteWorker.Env
import TurboLean.ZygoteWorker.Wire
import TurboLean.ZygoteWorker.KernelAudit

open Lean

namespace TurboLean.ZygoteWorker

structure ProvedRunsTrustBypass where
  modName : String
  declName : String
  userDecl : String
  kind : String
  line : Nat
  detail : String

def provedRunsIsForbiddenUnwaiverableAxiom (ax : Name) : Option String :=
  let s := ax.toString
  if ax == Name.mkSimple ("sor" ++ "ryAx") then
    some "sorryAx"
  else if ax == Name.mkStr2 "Lean" ("trust" ++ "Compiler") then
    some "trustCompiler"
  else if ax == Name.mkStr2 "Lean" ("ofReduce" ++ "Bool") ||
          ax == Name.mkStr2 "Lean" ("ofReduce" ++ "Nat") ||
          (s.splitOn "._native.native_decide.").length > 1 ||
          (s.splitOn "._native.bv_decide.").length > 1 then
    some "native_decide"
  else
    none

partial def provedRunsCollectLcnfConsts (c : Lean.Compiler.LCNF.Code .pure)
    (acc : Std.HashSet Name := {}) : Std.HashSet Name :=
  match c with
  | .let d k =>
    let acc := match d.value with
      | .const declName _ _ => acc.insert declName
      | _ => acc
    provedRunsCollectLcnfConsts k acc
  | .fun d k | .jp d k =>
    provedRunsCollectLcnfConsts k (provedRunsCollectLcnfConsts d.value acc)
  | .cases cs =>
    cs.alts.foldl (fun a alt =>
      match alt with
      | .alt _ _ k | .default k => provedRunsCollectLcnfConsts k a) acc
  | .return _ | .jmp _ _ | .unreach _ => acc

partial def provedRunsCollectIrCalls (b : Lean.IR.FnBody)
    (acc : Std.HashSet Name := {}) : Std.HashSet Name :=
  match b with
  | .vdecl _ _ (.fap c _) rest | .vdecl _ _ (.pap c _) rest =>
    provedRunsCollectIrCalls rest (acc.insert c)
  | .vdecl _ _ _ rest => provedRunsCollectIrCalls rest acc
  | .jdecl _ _ v rest =>
    provedRunsCollectIrCalls rest (provedRunsCollectIrCalls v acc)
  | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest
  | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest =>
    provedRunsCollectIrCalls rest acc
  | .case _ _ _ alts =>
    alts.foldl (fun a alt =>
      match alt with
      | .ctor _ body | .default body => provedRunsCollectIrCalls body a) acc
  | .ret _ | .jmp _ _ | .unreachable => acc

def provedRunsIsCertModuleName (m : Name) (explicitCertMods : Std.HashSet Name) : Bool :=
  if explicitCertMods.contains m then
    true
  else
    let parts := m.toString.splitOn "."
    parts.any fun seg =>
      let low := seg.toLower
      low == "certs" || low == "cert"

def provedRunsIsMainEntry (c : Name) : Bool :=
  let u := Lean.privateToUserName c
  match u with
  | .str .anonymous "main" => true
  | .str _ "main" => true
  | _ => false

partial def provedRunsStripForall (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => provedRunsStripForall b
  | .letE _ _ _ b _ => provedRunsStripForall b
  | .mdata _ inner => provedRunsStripForall inner
  | _ => e

def provedRunsHeadConst? (e : Expr) : Option Name :=
  match (provedRunsStripForall e).getAppFn with
  | .const nm _ => some nm
  | _ => none

def provedRunsEquivHeads? (ty : Expr) : Option (Name × Name) :=
  let concl := provedRunsStripForall ty
  let fn := concl.getAppFn
  let args := concl.getAppArgs
  if fn.isConstOf ``Eq && args.size == 3 then
    match provedRunsHeadConst? args[1]!, provedRunsHeadConst? args[2]! with
    | some f, some g => if f != g then some (f, g) else none
    | _, _ => none
  else if fn.isConstOf ``Iff && args.size == 2 then
    match provedRunsHeadConst? args[0]!, provedRunsHeadConst? args[1]! with
    | some f, some g => if f != g then some (f, g) else none
    | _, _ => none
  else
    none

def provedRunsDeclLine (env : Environment) (c : Name) : Nat :=
  match Lean.declRangeExt.find? (level := .server) env c with
  | some r => r.selectionRange.pos.line
  | none =>
    match Lean.declRangeExt.find? (level := .exported) env c with
    | some r => r.selectionRange.pos.line
    | none => 0

def hydrateProvedRunsEnv (env0 : Environment) : IO Environment := do
  let mut e := env0
  e ← hydrateOnePersistentExt Lean.externAttr.ext e
  e ← hydrateOnePersistentExt Lean.exportAttr.ext e
  e ← hydrateOnePersistentExt Lean.Compiler.implementedByAttr.ext e
  e ← hydrateOnePersistentExt Lean.Compiler.CSimp.ext.ext e
  e ← hydrateOnePersistentExt Lean.IR.declMapExt e
  return e

def provedRunsReplayModule
    (replayFn : Std.HashMap Name ConstantInfo → Environment → IO Unit)
    (moduleName : Name) : IO (Option String) := do
  try
    let file ← findOLean moduleName
    let mut files := #[file]
    let server := OLeanLevel.server.adjustFileName file
    if ← server.pathExists then
      files := files.push server
      let priv := OLeanLevel.private.adjustFileName file
      if ← priv.pathExists then
        files := files.push priv
    let parts ← readModuleDataParts files
    if h : parts.size = 0 then
      return some s!"[TurboLean.ProvedRuns] missing module data for `{moduleName}`"
    else
      let mod := parts[0].1
      let full := parts[parts.size - 1].1
      let (_, impState) ← importModulesCore mod.imports |>.run
      let base ← finalizeImport impState mod.imports {} 0 false false (isModule := true)
      if (base.getModuleIdx? moduleName).isSome then
        return some s!"[TurboLean.ProvedRuns] `{moduleName}` appears in its own transitive import closure"
      let mut constants : Std.HashMap Name ConstantInfo := {}
      for name in full.constNames, ci in full.constants do
        if !(base.find? name).isSome then
          constants := constants.insert name ci
      replayFn constants base
      return none
  catch e =>
    return some s!"[TurboLean.ProvedRuns] kernel replay failed for `{moduleName}`: {e.toString}"

def provedRunsTrustBypassToJson (b : ProvedRunsTrustBypass) : String :=
  s!"\{\"module\":\"{jsonEscape b.modName}\",\"decl\":\"{jsonEscape b.declName}\",\"user_decl\":\"{jsonEscape b.userDecl}\",\"kind\":\"{jsonEscape b.kind}\",\"line\":{b.line},\"detail\":\"{jsonEscape b.detail}\"}"

def provedRunsAuditCliMain
    (replayFn : Std.HashMap Name ConstantInfo → Environment → IO Unit)
    (rawArgs : List String) : IO (Bool × String) := do
  let mut explicitCertMods : Std.HashSet Name := {}
  let mut targetMods : Array (String × Name) := #[]
  for raw in rawArgs do
    let t := raw.trimAscii.toString
    if t.isEmpty then
      continue
    else if t.startsWith "--cert-mod=" then
      let cm := parseModuleName (t.drop 11).toString
      if !cm.isAnonymous then
        explicitCertMods := explicitCertMods.insert cm
    else if t.startsWith "--" then
      return (false, s!"\{\"ok\":false,\"error\":\"unknown flag `{jsonEscape t}`\"}")
    else
      let nm := parseModuleName t
      if nm.isAnonymous then
        return (false, s!"\{\"ok\":false,\"error\":\"invalid module name `{jsonEscape t}`\"}")
      targetMods := targetMods.push (t, nm)
  if targetMods.isEmpty then
    return (false, "{\"ok\":false,\"error\":\"no modules provided to --proved-runs-audit\"}")

  let sysrootLibPrefix? : Option String ← try
    let libDir ← IO.FS.realPath ((← Lean.findSysroot) / "lib" / "lean")
    let s := libDir.toString
    pure (some (if s.endsWith "/" then s else s ++ "/"))
  catch _ =>
    pure none
  let sysrootCache ← IO.mkRef ({} : Std.HashMap Name Bool)
  let isSysrootMod (moduleName : Name) : IO Bool := do
    if let some ok := (← sysrootCache.get)[moduleName]? then return ok
    let ok ← match sysrootLibPrefix? with
      | none => pure false
      | some pfx =>
        try
          let p ← IO.FS.realPath (← Lean.findOLean moduleName)
          pure (p.toString.startsWith pfx)
        catch _ =>
          pure false
    sysrootCache.modify (·.insert moduleName ok)
    return ok

  let imports := targetMods.map fun (_, nm) =>
    ({ module := nm, importAll := true } : Import)
  let envRaw ← try
    Lean.importModules imports {} 0 #[] true false .private
  catch e =>
    return (false, s!"\{\"ok\":false,\"error\":\"{jsonEscape e.toString}\"}")
  let env ← hydrateProvedRunsEnv envRaw

  let mut nonSysrootIdx : Std.HashSet Nat := {}
  let mut replayErrors : Array String := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if !(← isSysrootMod m) then
      nonSysrootIdx := nonSysrootIdx.insert i
      if let some repErr ← provedRunsReplayModule replayFn m then
        replayErrors := replayErrors.push repErr

  let isNonSysrootConst (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some idx => nonSysrootIdx.contains idx.toNat
    | none => true

  let ownerModName (c : Name) : Name :=
    match env.getModuleIdxFor? c with
    | some idx => env.header.moduleNames[idx.toNat]?.getD .anonymous
    | none => .anonymous

  -- Index all global and scoped `@[csimp]` rules + pre-index LCNF/IR call edges for non-sysroot modules.
  let mut csimpMap : Std.HashMap Name (Array (Name × Name)) := {}
  let mut csimpTriples : Array (String × String × String) := #[]
  let mut seenCSimp : Std.HashSet (Name × Name × Name) := {}
  let addCSimp (fromD toD thmD : Name)
      (m : Std.HashMap Name (Array (Name × Name)))
      (ts : Array (String × String × String))
      (sn : Std.HashSet (Name × Name × Name)) :
      Std.HashMap Name (Array (Name × Name)) × Array (String × String × String) × Std.HashSet (Name × Name × Name) :=
    if sn.contains (fromD, toD, thmD) then (m, ts, sn)
    else
      let cur := m[fromD]?.getD #[]
      let m' := m.insert fromD (cur.push (toD, thmD))
      let ts' := ts.push (
        canonicalName (Lean.privateToUserName fromD),
        canonicalName (Lean.privateToUserName toD),
        canonicalName (Lean.privateToUserName thmD)
      )
      (m', ts', sn.insert (fromD, toD, thmD))

  let csimpGlobalSt := Lean.Compiler.CSimp.ext.getState env
  for (fromD, entry) in csimpGlobalSt.map.toList do
    if isNonSysrootConst fromD || isNonSysrootConst entry.toDeclName then
      let (m', ts', sn') := addCSimp fromD entry.toDeclName entry.thmName csimpMap csimpTriples seenCSimp
      csimpMap := m'
      csimpTriples := ts'
      seenCSimp := sn'

  let mut lcnfIrEdges : Std.HashMap Name (Array Name) := {}
  let mut cSymbolOwners : Std.HashMap String (Array Name) := {}
  let mut explicitRoots : Array Name := #[]
  let mut explicitRootSet : Std.HashSet Name := {}
  let mut fallbackModuleRoots : Array Name := #[]
  let mut fallbackRootSet : Std.HashSet Name := {}
  let mut equivBridges : Array (String × String × String) := #[]

  let targetModSet : Std.HashSet Name := targetMods.foldl (fun s (_, nm) => s.insert nm) {}

  for i in [:env.header.moduleData.size] do
    if nonSysrootIdx.contains i then
      let mIdx : ModuleIdx := i
      let modNm := env.header.moduleNames[i]!
      let isCertMod := provedRunsIsCertModuleName modNm explicitCertMods
      let isRequestedMod := targetModSet.contains modNm

      for scEntry in Lean.Compiler.CSimp.ext.ext.getModuleEntries env mIdx do
        let e := match scEntry with | .global e | .scoped _ e => e
        let (m', ts', sn') := addCSimp e.fromDeclName e.toDeclName e.thmName csimpMap csimpTriples seenCSimp
        csimpMap := m'
        csimpTriples := ts'
        seenCSimp := sn'

      for entries in #[
        Lean.Compiler.LCNF.baseExt.getModuleEntries env mIdx,
        Lean.Compiler.LCNF.baseExt.getModuleEntries (level := .private) env mIdx,
        Lean.Compiler.LCNF.baseExt.getModuleIREntries env mIdx,
        Lean.Compiler.LCNF.monoExt.getModuleEntries env mIdx,
        Lean.Compiler.LCNF.monoExt.getModuleEntries (level := .private) env mIdx,
        Lean.Compiler.LCNF.monoExt.getModuleIREntries env mIdx
      ] do
        for d in entries do
          if let .code code := d.value then
            let used := (provedRunsCollectLcnfConsts code).toArray
            let prev := lcnfIrEdges[d.name]?.getD #[]
            lcnfIrEdges := lcnfIrEdges.insert d.name (prev ++ used)

      for d in Lean.IR.declMapExt.getModuleEntries env mIdx ++
               Lean.IR.declMapExt.getModuleIREntries env mIdx do
        if let .fdecl (body := body) .. := d then
          let used := (provedRunsCollectIrCalls body).toArray
          let prev := lcnfIrEdges[d.name]?.getD #[]
          lcnfIrEdges := lcnfIrEdges.insert d.name (prev ++ used)

      for ci in env.header.moduleData[i]!.constants do
        let c := ci.name
        if let some expSym := Lean.getExportNameFor? env c then
          let sym := expSym.toString
          cSymbolOwners := cSymbolOwners.insert sym ((cSymbolOwners[sym]?.getD #[]).push c)
          if !explicitRootSet.contains c then
            explicitRootSet := explicitRootSet.insert c
            explicitRoots := explicitRoots.push c
        if let some extSym := Lean.getExternNameFor env `c c then
          cSymbolOwners := cSymbolOwners.insert extSym ((cSymbolOwners[extSym]?.getD #[]).push c)
        if provedRunsIsMainEntry c || isCertMod then
          if !explicitRootSet.contains c then
            explicitRootSet := explicitRootSet.insert c
            explicitRoots := explicitRoots.push c
        if isRequestedMod && (Lean.privatePrefix? c).isNone && !fallbackRootSet.contains c then
          fallbackRootSet := fallbackRootSet.insert c
          fallbackModuleRoots := fallbackModuleRoots.push c
        if let .thmInfo tv := ci then
          if let some (lhsH, rhsH) := provedRunsEquivHeads? tv.type then
            let axs : Array Name := Id.run ((Lean.collectAxioms c : ReaderT Environment Id (Array Name)).run env)
            let hasBadAx := axs.any fun ax => (provedRunsIsForbiddenUnwaiverableAxiom ax).isSome
            if !hasBadAx then
              equivBridges := equivBridges.push (
                canonicalName (Lean.privateToUserName lhsH),
                canonicalName (Lean.privateToUserName rhsH),
                canonicalName (Lean.privateToUserName c)
              )

  let (rootMode, entryRoots) :=
    if !explicitRoots.isEmpty then ("entrypoints", explicitRoots)
    else ("module_decls", fallbackModuleRoots)

  -- Transitive BFS reachability across `ConstantInfo` `Expr`, `@[csimp]`, `@[implemented_by]`, and LCNF/IR.
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array Name := #[]
  for r in entryRoots do
    if !visited.contains r then
      visited := visited.insert r
      queue := queue.push r

  let mut qIdx : Nat := 0
  while h : qIdx < queue.size do
    let c := queue[qIdx]
    qIdx := qIdx + 1
    let cNonSys := isNonSysrootConst c

    -- 1. `@[csimp]` replacement & equivalence-proof edges (followed even on sysroot `c` if target is non-sysroot!).
    if let some targets := csimpMap[c]? then
      for (toD, thmD) in targets do
        if (cNonSys || isNonSysrootConst toD) && !visited.contains toD then
          visited := visited.insert toD
          queue := queue.push toD
        if !thmD.isAnonymous && (cNonSys || isNonSysrootConst thmD) && !visited.contains thmD then
          visited := visited.insert thmD
          queue := queue.push thmD

    -- 2. `@[implemented_by]` replacement edge.
    if let some implTgt := Lean.Compiler.getImplementedBy? env c then
      if (cNonSys || isNonSysrootConst implTgt) &&
         !isDerivedCtorIdxImplPair env c implTgt &&
         !visited.contains implTgt then
        visited := visited.insert implTgt
        queue := queue.push implTgt

    -- 3. Non-sysroot kernel `Expr` + `_unsafe_rec` + compiled LCNF/IR call edges.
    if cNonSys then
      let unsafeTwin := Lean.Compiler.mkUnsafeRecName c
      if (env.find? unsafeTwin).isSome && !visited.contains unsafeTwin then
        visited := visited.insert unsafeTwin
        queue := queue.push unsafeTwin
      if let some ci := env.find? c then
        let (_, exprDeps) := constAxiomEdges ci false
        for dep in exprDeps do
          if (isNonSysrootConst dep || (provedRunsIsForbiddenUnwaiverableAxiom dep).isSome || dep == ``unsafeCast) &&
             !visited.contains dep then
            visited := visited.insert dep
            queue := queue.push dep
      for codeKey in #[c, unsafeTwin] do
        if let some cDeps := lcnfIrEdges[codeKey]? then
          for dep in cDeps do
            if (isNonSysrootConst dep || (provedRunsIsForbiddenUnwaiverableAxiom dep).isSome || dep == ``unsafeCast) &&
               !visited.contains dep then
              visited := visited.insert dep
              queue := queue.push dep
        if let some d := Lean.IR.findEnvDecl env codeKey then
          if let .fdecl (body := body) .. := d then
            for dep in provedRunsCollectIrCalls body do
              if (isNonSysrootConst dep || (provedRunsIsForbiddenUnwaiverableAxiom dep).isSome || dep == ``unsafeCast) &&
                 !visited.contains dep then
                visited := visited.insert dep
                queue := queue.push dep

  -- Classify reachable constants into unwaiverable violations and `TRUSTED.md`-gated items.
  let mut unwaiverable : Array String := replayErrors
  let mut seenUnwaiverable : Std.HashSet String := replayErrors.foldl (·.insert ·) {}
  let mut trustBypasses : Array ProvedRunsTrustBypass := #[]
  let mut seenBypassKey : Std.HashSet String := {}

  if entryRoots.isEmpty then
    unwaiverable := unwaiverable.push "[TurboLean.ProvedRuns] no entry roots found (`main`, `@[export]`, `certs/`, or public module declarations)"

  for (sym, owners) in cSymbolOwners.toList do
    let mut dedupOwners : Array Name := #[]
    for o in owners do
      if !dedupOwners.contains o then
        dedupOwners := dedupOwners.push o
    if dedupOwners.size > 1 && dedupOwners.any visited.contains then
      let names := dedupOwners.toList.map (canonicalName ∘ Lean.privateToUserName)
      let msg := s!"[TurboLean.ProvedRuns] C symbol collision on `{sym}` across {String.intercalate ", " names}"
      if !seenUnwaiverable.contains msg then
        seenUnwaiverable := seenUnwaiverable.insert msg
        unwaiverable := unwaiverable.push msg

  for c in queue do
    if let some badKind := provedRunsIsForbiddenUnwaiverableAxiom c then
      let msg := s!"[TurboLean.ProvedRuns] reachable forbidden soundness bypass `{canonicalName c}` ({badKind})"
      if !seenUnwaiverable.contains msg then
        seenUnwaiverable := seenUnwaiverable.insert msg
        unwaiverable := unwaiverable.push msg
    if isNonSysrootConst c then
      let axs : Array Name := Id.run ((Lean.collectAxioms c : ReaderT Environment Id (Array Name)).run env)
      for ax in axs do
        if let some badKind := provedRunsIsForbiddenUnwaiverableAxiom ax then
          let msg := s!"[TurboLean.ProvedRuns] reachable declaration `{canonicalName (Lean.privateToUserName c)}` depends on forbidden `{canonicalName ax}` ({badKind})"
          if !seenUnwaiverable.contains msg then
            seenUnwaiverable := seenUnwaiverable.insert msg
            unwaiverable := unwaiverable.push msg

      let modStr := (ownerModName c).toString
      let declStr := canonicalName c
      let userStr := canonicalName (Lean.privateToUserName c)
      let ln := provedRunsDeclLine env c
      let pushBypass (kind detail : String) (tb : Array ProvedRunsTrustBypass) (sk : Std.HashSet String) :
          Array ProvedRunsTrustBypass × Std.HashSet String :=
        let key := s!"{modStr}:{userStr}:{kind}"
        if sk.contains key then (tb, sk)
        else
          (tb.push { modName := modStr, declName := declStr, userDecl := userStr, kind := kind, line := ln, detail := detail },
           sk.insert key)

      if Lean.isExtern env c then
        let sym := (Lean.getExternNameFor env `c c).getD ""
        let (tb', sk') := pushBypass "extern" sym trustBypasses seenBypassKey
        trustBypasses := tb'
        seenBypassKey := sk'

      if let some implTgt := Lean.Compiler.getImplementedBy? env c then
        if !isDerivedCtorIdxImplPair env c implTgt then
          let (tb', sk') := pushBypass "implemented_by" (canonicalName (Lean.privateToUserName implTgt)) trustBypasses seenBypassKey
          trustBypasses := tb'
          seenBypassKey := sk'

      if let some ci := env.find? c then
        if ci.isUnsafe && !isDerivedCtorIdxImplDecl env c && (Lean.Compiler.isUnsafeRecName? c).isNone then
          let (tb', sk') := pushBypass "unsafe" "" trustBypasses seenBypassKey
          trustBypasses := tb'
          seenBypassKey := sk'
        if ci.isPartial && (Lean.Compiler.isUnsafeRecName? c).isNone then
          let (tb', sk') := pushBypass "partial" "" trustBypasses seenBypassKey
          trustBypasses := tb'
          seenBypassKey := sk'
        if ci matches .axiomInfo _ then
          let isRealAxiom := axs.contains c
          if isRealAxiom && !isAllowedStandardAxiom c && (provedRunsIsForbiddenUnwaiverableAxiom c).isNone then
            let (tb', sk') := pushBypass "axiom" "" trustBypasses seenBypassKey
            trustBypasses := tb'
            seenBypassKey := sk'

  let auditedList := (targetMods.map (·.1)).toList
  let rootsList := (entryRoots.map (canonicalName ∘ Lean.privateToUserName)).toList
  let bypassJson := String.intercalate "," (trustBypasses.toList.map provedRunsTrustBypassToJson)
  let csimpJson := String.intercalate "," (csimpTriples.toList.map fun (f, t, th) =>
    s!"[\"{jsonEscape f}\",\"{jsonEscape t}\",\"{jsonEscape th}\"]")
  let bridgesJson := String.intercalate "," (equivBridges.toList.map fun (l, r, th) =>
    s!"[\"{jsonEscape l}\",\"{jsonEscape r}\",\"{jsonEscape th}\"]")
  let payload :=
    s!"\{\"ok\":true,\"audited\":[{jsonStrList auditedList}],\"root_mode\":\"{jsonEscape rootMode}\",\"entry_roots\":[{jsonStrList rootsList}],\"reachable_count\":{queue.size},\"unwaiverable_violations\":[{jsonStrList unwaiverable.toList}],\"trust_bypasses\":[{bypassJson}],\"csimp_pairs\":[{csimpJson}],\"equiv_bridges\":[{bridgesJson}]}"
  return (true, payload)

end TurboLean.ZygoteWorker
