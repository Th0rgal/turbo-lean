import Lean.Elab.Command
import Lean.Data.Json
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.IR.CompilerM
import Lean.Util.CollectAxioms
import TurboLean.ProvedRuns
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

structure ProvedRunsCertContext where
  manifestParseOk : Bool := true
  modFiles : Std.HashMap String String := {}
  pins : List TurboLean.ProvedRuns.TrustedPin := []
  slices : List TurboLean.ProvedRuns.DiskSlice := []
  twinPairs : List TurboLean.ProvedRuns.TwinPair := []

def provedRunsHexNibble? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

def provedRunsDecodeHexUtf8? (hex : String) : Option String := Id.run do
  let chars := hex.toList.toArray
  if chars.size % 2 != 0 then
    return none
  let mut bytes := ByteArray.emptyWithCapacity (chars.size / 2)
  let mut i : Nat := 0
  while i + 1 < chars.size do
    match provedRunsHexNibble? chars[i]!, provedRunsHexNibble? chars[i + 1]! with
    | some hi, some lo =>
      bytes := bytes.push ((hi <<< 4) ||| lo)
      i := i + 2
    | _, _ =>
      return none
  String.fromUTF8? bytes

def provedRunsParseTrustBoundaryKind? (s : String) : Option TurboLean.ProvedRuns.TrustBoundaryKind :=
  match s with
  | "extern" => some .externAttr
  | "implemented_by" => some .implementedBy
  | "unsafe" => some .unsafeDecl
  | "partial" => some .partialDecl
  | "axiom" => some .customAxiom
  | _ => none

def provedRunsParseCertContextHex (hex : String) : Except String ProvedRunsCertContext := do
  let some rawJson := provedRunsDecodeHexUtf8? hex
    | throw "invalid hex in `--cert-ctx-hex`"
  let j ← Lean.Json.parse rawJson
  let manifestOk := match j.getObjValAs? Bool "manifest_parse_ok" with
    | .ok b => b
    | .error _ => false
  let mut modFiles : Std.HashMap String String := {}
  if let .ok (.obj kvs) := j.getObjVal? "mod_files" then
    for (k, v) in kvs.toList do
      if let .ok s := v.getStr? then
        modFiles := modFiles.insert k s
  let mut pins : List TurboLean.ProvedRuns.TrustedPin := []
  if let .ok (.arr pArr) := j.getObjVal? "pins" then
    for pj in pArr do
      let decl ← pj.getObjValAs? String "decl"
      let kindStr ← pj.getObjValAs? String "kind"
      let some kind := provedRunsParseTrustBoundaryKind? kindStr
        | throw s!"invalid pin kind `{kindStr}` in cert context"
      let relFile ← pj.getObjValAs? String "rel_file"
      let startLine ← pj.getObjValAs? Nat "start_line"
      let endLine ← pj.getObjValAs? Nat "end_line"
      let expectedHash ← pj.getObjValAs? String "expected_hash"
      pins := pins ++ [{
        declName := decl
        kind := kind
        relFile := relFile
        startLine := startLine
        endLine := endLine
        expectedHash := expectedHash
      }]
  let mut slices : List TurboLean.ProvedRuns.DiskSlice := []
  if let .ok (.arr sArr) := j.getObjVal? "slices" then
    for sj in sArr do
      let relFile ← sj.getObjValAs? String "rel_file"
      let startLine ← sj.getObjValAs? Nat "start_line"
      let endLine ← sj.getObjValAs? Nat "end_line"
      let actualHash ← sj.getObjValAs? String "actual_hash"
      let mut mentioned : List String := []
      if let .ok (.arr mArr) := sj.getObjVal? "mentioned_decls" then
        for mj in mArr do
          if let .ok ms := mj.getStr? then
            mentioned := mentioned ++ [ms]
      slices := slices ++ [{
        relFile := relFile
        startLine := startLine
        endLine := endLine
        actualHash := actualHash
        mentionedDecls := mentioned
      }]
  let mut twinPairs : List TurboLean.ProvedRuns.TwinPair := []
  if let .ok (.arr tArr) := j.getObjVal? "twin_pairs" then
    for tj in tArr do
      let baseDecl ← tj.getObjValAs? String "base_decl"
      let twinDecl ← tj.getObjValAs? String "twin_decl"
      twinPairs := twinPairs ++ [{ baseDecl := baseDecl, twinDecl := twinDecl }]
  return {
    manifestParseOk := manifestOk
    modFiles := modFiles
    pins := pins
    slices := slices
    twinPairs := twinPairs
  }

def provedRunsIsForbiddenUnwaiverableAxiom (ax : Name) :
    Option (String × TurboLean.ProvedRuns.UnwaiverableBypass) :=
  let s := ax.toString
  if ax == Name.mkSimple ("sor" ++ "ryAx") then
    some ("sorryAx", .incompleteProofAx)
  else if ax == Name.mkStr2 "Lean" ("trust" ++ "Compiler") then
    some ("trustCompiler", .compilerTrustAx)
  else if ax == Name.mkStr2 "Lean" ("ofReduce" ++ "Bool") ||
          ax == Name.mkStr2 "Lean" ("ofReduce" ++ "Nat") ||
          (s.splitOn "._native.native_decide.").length > 1 ||
          (s.splitOn "._native.bv_decide.").length > 1 then
    some ("native_decide", .nativeDecideAx)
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

partial def provedRunsCleanExpr (e : Expr) : Expr :=
  match e with
  | .mdata _ inner => provedRunsCleanExpr inner
  | _ => e

partial def provedRunsPeelForall (e : Expr) (numBinders : Nat := 0) : Nat × Expr :=
  match e with
  | .forallE _ _ b _ => provedRunsPeelForall b (numBinders + 1)
  | .mdata _ inner => provedRunsPeelForall inner numBinders
  | _ => (numBinders, e)

/-- Extract `(lhsHead, rhsHead)` iff `ty` is a genuine universal extensional equivalence
    `∀ x₀ ... x_{k-1}, @Eq τ (f a₀ ... a_{k-1}) (g a₀ ... a_{k-1})` (or `Iff`), where:
    1. `f != g` are distinct constants,
    2. `lhsArgs == rhsArgs` (identical argument spine in the exact same order on both sides),
    3. Every argument `a_i` is a distinct bound variable `.bvar b_i` with `b_i < k`, and
    4. `lhsArgs.size == k` (every outer binder `0 .. k-1` is consumed as an argument to `f` and `g`,
       rejecting propositional hypotheses like `(h : False)` or `(h : n = 0)`, pointwise constants
       like `computeLegacy 0 = computeSpec 0`, and diagonalized arguments `f x x = g x x`). -/
def provedRunsEquivHeads? (ty : Expr) : Option (Name × Name) :=
  let (k, concl0) := provedRunsPeelForall ty 0
  let concl := provedRunsCleanExpr concl0
  let fn := concl.getAppFn
  let args := concl.getAppArgs
  let pair? : Option (Expr × Expr) :=
    if fn.isConstOf ``Eq && args.size == 3 then some (args[1]!, args[2]!)
    else if fn.isConstOf ``Iff && args.size == 2 then some (args[0]!, args[1]!)
    else none
  match pair? with
  | none => none
  | some (lhs0, rhs0) =>
    let lhs := provedRunsCleanExpr lhs0
    let rhs := provedRunsCleanExpr rhs0
    match lhs.getAppFn, rhs.getAppFn with
    | .const f _, .const g _ =>
      if f == g then
        none
      else
        let lArgs := lhs.getAppArgs.map provedRunsCleanExpr
        let rArgs := rhs.getAppArgs.map provedRunsCleanExpr
        if lArgs.size != k || rArgs.size != k || lArgs != rArgs then
          none
        else
          Id.run do
            let mut seen : Std.HashSet Nat := {}
            let mut ok := true
            for a in lArgs do
              match a with
              | .bvar idx =>
                if idx >= k || seen.contains idx then
                  ok := false
                else
                  seen := seen.insert idx
              | _ =>
                ok := false
            if ok && seen.size == k then some (f, g) else none
    | _, _ => none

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

/-- Strictly injective length-prefixed encoding of Lean kernel `Name`s
    (`provedRunsNodeId a == provedRunsNodeId b ↔ a == b`).
    Distinguishes `.num p 0` (compiler-generated `_private.M.0.f` -> `.../n:0/...`) from
    `.str p "0"` (user-written `_private.M.«0».f` -> `.../s:1:0/...`) as well as multi-segment
    namespaces `A.B` (`.../s:1:A/s:1:B`) from guillemet-escaped `«A.B»` (`.../s:3:A.B`). -/
def provedRunsNodeId : Name → String
  | .anonymous => ""
  | .str p s => s!"{provedRunsNodeId p}/s:{s.utf8ByteSize}:{s}"
  | .num p n => s!"{provedRunsNodeId p}/n:{n}"

/-- True iff `c` carries the compiler-assigned `Name.mkNum (Lean.privateHeader ++ modNm) 0`
    ancestor prefix of `modNm` (including nested hygienic, `match`, or `_proof` suffixes). -/
def provedRunsIsOwnModulePrivate (modNm : Name) : Name → Bool
  | .anonymous => false
  | .num p n =>
    (n == 0 && p == Lean.privateHeader ++ modNm) || provedRunsIsOwnModulePrivate modNm p
  | .str p _ => provedRunsIsOwnModulePrivate modNm p

/-- True iff `c` carries a valid compiler-assigned `Name.mkNum (Lean.privateHeader ++ origMod) 0`
    ancestor for `modNm` or a loaded module `origMod` in `env` (supporting `initialize` hygienic
    helpers and cross-module `realizeConst` `congr_simp`/`induct_unfolding` lemmas). Any
    user-written `_private.*` identifier lacks a `.num 0` module prefix and returns `false`. -/
def provedRunsHasValidPrivateAncestor (env : Environment) (modNm : Name) : Name → Bool
  | .anonymous => false
  | .num p n =>
    (if n == 0 then
      let origMod := p.replacePrefix Lean.privateHeader .anonymous
      !origMod.isAnonymous && p == Lean.privateHeader ++ origMod &&
        (origMod == modNm || (env.getModuleIdx? origMod).isSome)
     else false) || provedRunsHasValidPrivateAncestor env modNm p
  | .str p _ => provedRunsHasValidPrivateAncestor env modNm p

def provedRunsTwinSuffixes : List String := [
  "_unverified", "Unverified",
  "_legacy", "Legacy",
  "_fast", "Fast",
  "_slow", "Slow",
  "_impl", "Impl",
  "_spec", "Spec",
  "_old", "Old",
  "_new", "New",
  "_ref", "Ref",
  "_v1", "V1",
  "_v2", "V2"
]

def provedRunsSplitTwinStem (shortName : String) : String × Bool := Id.run do
  for suf in provedRunsTwinSuffixes do
    if shortName.endsWith suf then
      let stemLen := shortName.utf8ByteSize - suf.utf8ByteSize
      if stemLen > 0 then
        let stem := String.Pos.Raw.extract shortName ⟨0⟩ ⟨stemLen⟩
        if !stem.isEmpty && stem != "ctorIdx" then
          return (stem.toLower, true)
  return (shortName.toLower, false)

/-- Compute transitive equivalence closure strictly over injective `provedRunsNodeId` kernel keys
    (never stripping namespaces, `_private` prefixes, `.num` vs `.str` constructors, or guillemet
    segment boundaries). -/
def provedRunsComputeTransitiveTwinBridges
    (rawPairs : List (String × String))
    (candidates : List TurboLean.ProvedRuns.TwinPair) :
    List (String × String) := Id.run do
  let mut adj : Std.HashMap String (Array String) := {}
  let insertEdge (u v : String) (m : Std.HashMap String (Array String)) :
      Std.HashMap String (Array String) :=
    if u.isEmpty || v.isEmpty || u == v then m
    else
      let curU := m[u]?.getD #[]
      let m1 := if curU.contains v then m else m.insert u (curU.push v)
      let curV := m1[v]?.getD #[]
      if curV.contains u then m1 else m1.insert v (curV.push u)
  for (a, b) in rawPairs do
    adj := insertEdge a b adj
  let isConnected (d1 d2 : String) : Bool := Id.run do
    if d1.isEmpty || d2.isEmpty then
      return false
    let mut vis : Std.HashSet String := {}
    let mut stk : Array String := #[d1]
    while !stk.isEmpty do
      let cur := stk.back!
      stk := stk.pop
      if cur == d2 then
        return true
      if !vis.contains cur then
        vis := vis.insert cur
        for nxt in adj[cur]?.getD #[] do
          if !vis.contains nxt then
            stk := stk.push nxt
    return false
  let mut out : List (String × String) := []
  for tp in candidates do
    if isConnected tp.baseDecl tp.twinDecl then
      out := (tp.baseDecl, tp.twinDecl) :: out
  return out

def provedRunsAuditCliMain
    (replayFn : Std.HashMap Name ConstantInfo → Environment → IO Unit)
    (rawArgs : List String) : IO (Bool × String) := do
  let mut explicitCertMods : Std.HashSet Name := {}
  let mut targetMods : Array (String × Name) := #[]
  let mut certCtx : ProvedRunsCertContext := {}
  for raw in rawArgs do
    let t := raw.trimAscii.toString
    if t.isEmpty then
      continue
    else if t.startsWith "--cert-mod=" then
      let cm := parseModuleName (t.drop 11).toString
      if !cm.isAnonymous then
        explicitCertMods := explicitCertMods.insert cm
    else if t.startsWith "--cert-ctx-hex=" then
      let hex := (t.drop 15).toString
      match provedRunsParseCertContextHex hex with
      | .ok parsed => certCtx := parsed
      | .error err =>
        return (false, s!"\{\"ok\":false,\"error\":\"{jsonEscape err}\"}")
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
  let mut csimpRawEdges : Array (Name × Name × Name) := #[]
  let mut csimpTriples : Array (String × String × String) := #[]
  let mut seenCSimp : Std.HashSet (Name × Name × Name) := {}
  let addCSimp (fromD toD thmD : Name)
      (m : Std.HashMap Name (Array (Name × Name)))
      (raws : Array (Name × Name × Name))
      (ts : Array (String × String × String))
      (sn : Std.HashSet (Name × Name × Name)) :
      Std.HashMap Name (Array (Name × Name)) × Array (Name × Name × Name) × Array (String × String × String) × Std.HashSet (Name × Name × Name) :=
    if sn.contains (fromD, toD, thmD) then (m, raws, ts, sn)
    else
      let cur := m[fromD]?.getD #[]
      let m' := m.insert fromD (cur.push (toD, thmD))
      let raws' := raws.push (fromD, toD, thmD)
      let ts' := ts.push (
        provedRunsNodeId fromD,
        provedRunsNodeId toD,
        provedRunsNodeId thmD
      )
      (m', raws', ts', sn.insert (fromD, toD, thmD))

  let csimpGlobalSt := Lean.Compiler.CSimp.ext.getState env
  for (fromD, entry) in csimpGlobalSt.map.toList do
    if isNonSysrootConst fromD || isNonSysrootConst entry.toDeclName then
      let (m', raws', ts', sn') := addCSimp fromD entry.toDeclName entry.thmName csimpMap csimpRawEdges csimpTriples seenCSimp
      csimpMap := m'
      csimpRawEdges := raws'
      csimpTriples := ts'
      seenCSimp := sn'

  let mut lcnfIrEdges : Std.HashMap Name (Array Name) := {}
  let mut cSymbolOwners : Std.HashMap String (Array Name) := {}
  let mut explicitRoots : Array Name := #[]
  let mut explicitRootSet : Std.HashSet Name := {}
  let mut fallbackModuleRoots : Array Name := #[]
  let mut fallbackRootSet : Std.HashSet Name := {}
  let mut equivBridges : Array (String × String × String) := #[]
  let mut allNonSysConsts : Array Name := #[]
  let mut allNonSysConstSet : Std.HashSet Name := {}
  let mut unwaiverable : Array String := replayErrors
  let mut seenUnwaiverable : Std.HashSet String := replayErrors.foldl (·.insert ·) {}
  let mut declUnwaiverableMap : Std.HashMap Name (List TurboLean.ProvedRuns.UnwaiverableBypass) := {}
  let recordDeclUnwaiverable (c : Name) (b : TurboLean.ProvedRuns.UnwaiverableBypass)
      (mp : Std.HashMap Name (List TurboLean.ProvedRuns.UnwaiverableBypass)) :
      Std.HashMap Name (List TurboLean.ProvedRuns.UnwaiverableBypass) :=
    let cur := mp[c]?.getD []
    if cur.contains b then mp else mp.insert c (cur ++ [b])

  let targetModSet : Std.HashSet Name := targetMods.foldl (fun s (_, nm) => s.insert nm) {}
  let mut theoremReferencedCustomAxioms : Array Name := #[]
  let mut requestedCompDecls : Array (Name × Name × Bool × Name × String) := #[]

  for i in [:env.header.moduleData.size] do
    if nonSysrootIdx.contains i then
      let mIdx : ModuleIdx := i
      let modNm := env.header.moduleNames[i]!
      let isCertMod := provedRunsIsCertModuleName modNm explicitCertMods
      let isRequestedMod := targetModSet.contains modNm

      for scEntry in Lean.Compiler.CSimp.ext.ext.getModuleEntries env mIdx do
        let e := match scEntry with | .global e | .scoped _ e => e
        if isNonSysrootConst e.fromDeclName || isNonSysrootConst e.toDeclName then
          let (m', raws', ts', sn') := addCSimp e.fromDeclName e.toDeclName e.thmName csimpMap csimpRawEdges csimpTriples seenCSimp
          csimpMap := m'
          csimpRawEdges := raws'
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
        if !allNonSysConstSet.contains c then
          allNonSysConstSet := allNonSysConstSet.insert c
          allNonSysConsts := allNonSysConsts.push c

        -- Reject forged user-written `_private.*` declarations (`c.getRoot == `_private` without
        -- a genuine compiler-assigned `Name.mkNum (Lean.privateHeader ++ origMod) 0` ancestor).
        if c.getRoot == `_private && !provedRunsHasValidPrivateAncestor env modNm c then
          declUnwaiverableMap := recordDeclUnwaiverable c .symbolCollision declUnwaiverableMap
          let msg := s!"[TurboLean.ProvedRuns] module `{modNm}` contains forged `_private` namespace declaration `{canonicalName c}` (`{provedRunsNodeId c}`)"
          if !seenUnwaiverable.contains msg then
            seenUnwaiverable := seenUnwaiverable.insert msg
            unwaiverable := unwaiverable.push msg

        -- Module-wide `0 sorryAx` / `0 native_decide` / `0 trustCompiler` across ALL declarations
        -- (public or private, reachable or unreachable) so `--proved-runs` is strictly stronger than
        -- `--kernel` on proof soundness!
        if let some (badKind, badTag) := provedRunsIsForbiddenUnwaiverableAxiom c then
          declUnwaiverableMap := recordDeclUnwaiverable c badTag declUnwaiverableMap
          let msg := s!"[TurboLean.ProvedRuns] module `{modNm}` contains forbidden soundness bypass `{canonicalName c}` ({badKind})"
          if !seenUnwaiverable.contains msg then
            seenUnwaiverable := seenUnwaiverable.insert msg
            unwaiverable := unwaiverable.push msg
        let axs : Array Name := Id.run ((Lean.collectAxioms c : ReaderT Environment Id (Array Name)).run env)
        for ax in axs do
          if let some (badKind, badTag) := provedRunsIsForbiddenUnwaiverableAxiom ax then
            declUnwaiverableMap := recordDeclUnwaiverable c badTag declUnwaiverableMap
            let msg := s!"[TurboLean.ProvedRuns] module `{modNm}` declaration `{canonicalName (Lean.privateToUserName c)}` depends on forbidden `{canonicalName ax}` ({badKind})"
            if !seenUnwaiverable.contains msg then
              seenUnwaiverable := seenUnwaiverable.insert msg
              unwaiverable := unwaiverable.push msg
          else if isRequestedMod && (ci matches .thmInfo _ || ci matches .axiomInfo _) && !isAllowedStandardAxiom ax then
            if !theoremReferencedCustomAxioms.contains ax then
              theoremReferencedCustomAxioms := theoremReferencedCustomAxioms.push ax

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
        if isRequestedMod && c.getRoot != `_private && !fallbackRootSet.contains c then
          fallbackRootSet := fallbackRootSet.insert c
          fallbackModuleRoots := fallbackModuleRoots.push c
        if isRequestedMod &&
           (ci matches .defnInfo _ || ci matches .opaqueInfo _ || ci matches .axiomInfo _) &&
           provedRunsDeclLine env c > 0 &&
           !(Lean.privateToUserName c).isInternalDetail &&
           (Lean.Compiler.isUnsafeRecName? c).isNone &&
           !isDerivedCtorIdxImplDecl env c then
          let u := Lean.privateToUserName c
          if let .str nsPfx shortNm := u then
            requestedCompDecls := requestedCompDecls.push (modNm, c, provedRunsIsOwnModulePrivate modNm c, nsPfx, shortNm)
        if let .thmInfo tv := ci then
          if let some (lhsH, rhsH) := provedRunsEquivHeads? tv.type then
            let pureStandardAxioms := axs.all isAllowedStandardAxiom
            if pureStandardAxioms then
              equivBridges := equivBridges.push (
                provedRunsNodeId lhsH,
                provedRunsNodeId rhsH,
                provedRunsNodeId c
              )

  let (rootMode, baseEntryRoots) :=
    if !explicitRoots.isEmpty then ("entrypoints", explicitRoots)
    else ("module_decls", fallbackModuleRoots)

  -- Include any custom axiom declared or referenced by a theorem in `targetMods` as an audit root
  -- so unpinned custom axioms on unreachable theorems also require a line-locked `TRUSTED.md` pin.
  let mut entryRoots := baseEntryRoots
  for ax in theoremReferencedCustomAxioms do
    if isNonSysrootConst ax && !entryRoots.contains ax then
      entryRoots := entryRoots.push ax

  let shouldVisitDep (dep : Name) : Bool :=
    isNonSysrootConst dep ||
    (provedRunsIsForbiddenUnwaiverableAxiom dep).isSome ||
    dep == ``unsafeCast ||
    csimpMap.contains dep ||
    (Lean.Compiler.getImplementedBy? env dep).any isNonSysrootConst

  -- Transitive BFS reachability across `ConstantInfo` `Expr`, `@[csimp]`, `@[implemented_by]`, and LCNF/IR,
  -- simultaneously recording exact per-node graph edges for `TurboLean.ProvedRuns.verifyProvedRunsCertificate`.
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array Name := #[]
  let mut nodeDirectDeps : Std.HashMap Name (List String) := {}
  let mut nodeLcnfIrDeps : Std.HashMap Name (List String) := {}
  let mut nodeImplTarget : Std.HashMap Name (Option String) := {}

  for r in entryRoots do
    if !visited.contains r then
      visited := visited.insert r
      queue := queue.push r

  let mut qIdx : Nat := 0
  while h : qIdx < queue.size do
    let c := queue[qIdx]
    qIdx := qIdx + 1
    let cNonSys := isNonSysrootConst c
    let mut cDirect : Array String := #[]
    let mut cLcnfIr : Array String := #[]
    let mut cImpl : Option String := none

    -- 1. `@[csimp]` replacement & equivalence-proof edges (followed even on sysroot `c` if target is non-sysroot!).
    if let some targets := csimpMap[c]? then
      for (toD, thmD) in targets do
        if cNonSys || isNonSysrootConst toD then
          if !visited.contains toD then
            visited := visited.insert toD
            queue := queue.push toD
        if !thmD.isAnonymous && (cNonSys || isNonSysrootConst thmD) then
          if !visited.contains thmD then
            visited := visited.insert thmD
            queue := queue.push thmD

    -- 2. `@[implemented_by]` replacement edge.
    if let some implTgt := Lean.Compiler.getImplementedBy? env c then
      if (cNonSys || isNonSysrootConst implTgt) &&
         !isDerivedCtorIdxImplPair env c implTgt then
        cImpl := some (provedRunsNodeId implTgt)
        if !visited.contains implTgt then
          visited := visited.insert implTgt
          queue := queue.push implTgt

    -- 3. Non-sysroot kernel `Expr` + `_unsafe_rec` + compiled LCNF/IR call edges.
    if cNonSys then
      let unsafeTwin := Lean.Compiler.mkUnsafeRecName c
      if (env.find? unsafeTwin).isSome then
        let utStr := provedRunsNodeId unsafeTwin
        if !cDirect.contains utStr then
          cDirect := cDirect.push utStr
        if !visited.contains unsafeTwin then
          visited := visited.insert unsafeTwin
          queue := queue.push unsafeTwin
      if let some ci := env.find? c then
        let (_, exprDeps) := constAxiomEdges ci false
        for dep in exprDeps do
          if shouldVisitDep dep then
            let dStr := provedRunsNodeId dep
            if !cDirect.contains dStr then
              cDirect := cDirect.push dStr
            if !visited.contains dep then
              visited := visited.insert dep
              queue := queue.push dep
      for codeKey in #[c, unsafeTwin] do
        if let some cDeps := lcnfIrEdges[codeKey]? then
          for dep in cDeps do
            if shouldVisitDep dep then
              let dStr := provedRunsNodeId dep
              if !cLcnfIr.contains dStr then
                cLcnfIr := cLcnfIr.push dStr
              if !visited.contains dep then
                visited := visited.insert dep
                queue := queue.push dep
        if let some d := Lean.IR.findEnvDecl env codeKey then
          if let .fdecl (body := body) .. := d then
            for dep in provedRunsCollectIrCalls body do
              if shouldVisitDep dep then
                let dStr := provedRunsNodeId dep
                if !cLcnfIr.contains dStr then
                  cLcnfIr := cLcnfIr.push dStr
                if !visited.contains dep then
                  visited := visited.insert dep
                  queue := queue.push dep

    nodeDirectDeps := nodeDirectDeps.insert c cDirect.toList
    nodeLcnfIrDeps := nodeLcnfIrDeps.insert c cLcnfIr.toList
    nodeImplTarget := nodeImplTarget.insert c cImpl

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
      for o in dedupOwners do
        declUnwaiverableMap := recordDeclUnwaiverable o .symbolCollision declUnwaiverableMap
      let names := dedupOwners.toList.map (canonicalName ∘ Lean.privateToUserName)
      let msg := s!"[TurboLean.ProvedRuns] C symbol collision on `{sym}` across {String.intercalate ", " names}"
      if !seenUnwaiverable.contains msg then
        seenUnwaiverable := seenUnwaiverable.insert msg
        unwaiverable := unwaiverable.push msg

  let computeTrustBoundariesFor (c : Name) : List TurboLean.ProvedRuns.TrustBoundaryKind :=
    if !isNonSysrootConst c then
      []
    else Id.run do
      let mut kinds : List TurboLean.ProvedRuns.TrustBoundaryKind := []
      if Lean.isExtern env c then
        kinds := kinds ++ [.externAttr]
      if let some implTgt := Lean.Compiler.getImplementedBy? env c then
        if !isDerivedCtorIdxImplPair env c implTgt then
          kinds := kinds ++ [.implementedBy]
      if let some ci := env.find? c then
        if ci.isUnsafe && !isDerivedCtorIdxImplDecl env c && (Lean.Compiler.isUnsafeRecName? c).isNone then
          kinds := kinds ++ [.unsafeDecl]
        if ci.isPartial && (Lean.Compiler.isUnsafeRecName? c).isNone then
          kinds := kinds ++ [.partialDecl]
        if ci matches .axiomInfo _ then
          let axs : Array Name := Id.run ((Lean.collectAxioms c : ReaderT Environment Id (Array Name)).run env)
          let isRealAxiom := axs.contains c
          if isRealAxiom && !isAllowedStandardAxiom c && (provedRunsIsForbiddenUnwaiverableAxiom c).isNone then
            kinds := kinds ++ [.customAxiom]
      return kinds

  for c in queue do
    if let some (badKind, badTag) := provedRunsIsForbiddenUnwaiverableAxiom c then
      declUnwaiverableMap := recordDeclUnwaiverable c badTag declUnwaiverableMap
      let msg := s!"[TurboLean.ProvedRuns] reachable forbidden soundness bypass `{canonicalName c}` ({badKind})"
      if !seenUnwaiverable.contains msg then
        seenUnwaiverable := seenUnwaiverable.insert msg
        unwaiverable := unwaiverable.push msg
    if isNonSysrootConst c then
      let axs : Array Name := Id.run ((Lean.collectAxioms c : ReaderT Environment Id (Array Name)).run env)
      for ax in axs do
        if let some (badKind, badTag) := provedRunsIsForbiddenUnwaiverableAxiom ax then
          declUnwaiverableMap := recordDeclUnwaiverable c badTag declUnwaiverableMap
          let msg := s!"[TurboLean.ProvedRuns] reachable declaration `{canonicalName (Lean.privateToUserName c)}` depends on forbidden `{canonicalName ax}` ({badKind})"
          if !seenUnwaiverable.contains msg then
            seenUnwaiverable := seenUnwaiverable.insert msg
            unwaiverable := unwaiverable.push msg

      let modStr := (ownerModName c).toString
      let nodeId := provedRunsNodeId c
      let declStr := canonicalName c
      let userStr := canonicalName (Lean.privateToUserName c)
      let ln := provedRunsDeclLine env c
      let pushBypass (kind detail : String) (tb : Array ProvedRunsTrustBypass) (sk : Std.HashSet String) :
          Array ProvedRunsTrustBypass × Std.HashSet String :=
        let key := s!"{nodeId}:{kind}"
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

  -- Construct the concrete `TurboLean.ProvedRuns.ProvedRunsEnv` snapshot and execute the
  -- proven `TurboLean.ProvedRuns.verifyProvedRunsCertificate` decision procedure in-process!
  let mut certConstOrder : Array Name := allNonSysConsts
  let mut certConstSeen : Std.HashSet Name := allNonSysConstSet
  for c in queue do
    if !certConstSeen.contains c then
      certConstSeen := certConstSeen.insert c
      certConstOrder := certConstOrder.push c

  let mut certDecls : Array TurboLean.ProvedRuns.ProvedRunsDecl := #[]
  let mut seenCertDeclName : Std.HashSet String := {}
  for c in certConstOrder do
    let nmStr := provedRunsNodeId c
    if !seenCertDeclName.contains nmStr then
      seenCertDeclName := seenCertDeclName.insert nmStr
      let ownerMod := ownerModName c
      let modStr := ownerMod.toString
      let relFile := certCtx.modFiles[modStr]?.getD ""
      let userStr := canonicalName (Lean.privateToUserName c)
      let isGenuinePrivate := provedRunsIsOwnModulePrivate ownerMod c
      let isForgedPrivate := c.getRoot == `_private && !isGenuinePrivate
      let alts : List String :=
        if isForgedPrivate then []
        else [canonicalName c, userStr, s!"{modStr}.{userStr}"]
      let declNode : TurboLean.ProvedRuns.ProvedRunsDecl := {
        name := nmStr
        altNames := alts
        relFile := relFile
        declLine := provedRunsDeclLine env c
        directDeps := nodeDirectDeps[c]?.getD []
        lcnfIrDeps := nodeLcnfIrDeps[c]?.getD []
        implByTarget := nodeImplTarget[c]?.getD none
        unwaiverable := declUnwaiverableMap[c]?.getD []
        trustBoundaries := computeTrustBoundariesFor c
      }
      certDecls := certDecls.push declNode

  let certCSimpEdges : List TurboLean.ProvedRuns.CSimpEdge :=
    csimpRawEdges.toList.map fun (fromD, toD, thmD) =>
      let cNonSys := isNonSysrootConst fromD
      let thmStr :=
        if !thmD.isAnonymous && (cNonSys || isNonSysrootConst thmD) then provedRunsNodeId thmD
        else ""
      { fromDecl := provedRunsNodeId fromD, toDecl := provedRunsNodeId toD, thmDecl := thmStr }

  let auditedList := (targetMods.map (·.1)).toList
  let mut rawTwinBridgePairs : List (String × String) := []
  for (l, r, _) in equivBridges do
    rawTwinBridgePairs := (l, r) :: rawTwinBridgePairs
  for (fromD, toD, thmD) in csimpRawEdges do
    let thmPure :=
      if thmD.isAnonymous then true
      else
        let axs : Array Name := Id.run ((Lean.collectAxioms thmD : ReaderT Environment Id (Array Name)).run env)
        axs.all isAllowedStandardAxiom
    if thmPure then
      rawTwinBridgePairs :=
        (provedRunsNodeId fromD, provedRunsNodeId toD) :: rawTwinBridgePairs

  -- Discover sibling twin pairs directly from the compiled `.olean` `Environment`, keyed strictly
  -- by injective `provedRunsNodeId` (`Name.num` vs `Name.str` and `A.B` vs `«A.B»` never collide).
  let mut kernelTwinEntries : Array (String × String × String × String) := #[]
  let mut allTwinPairs : List TurboLean.ProvedRuns.TwinPair := []
  let mut seenTwinKey : Std.HashSet String := {}
  for idx1 in [:requestedCompDecls.size] do
    let (m1, c1, priv1, ns1, s1) := requestedCompDecls[idx1]!
    let (stem1, hasSuf1) := provedRunsSplitTwinStem s1
    for idx2 in [idx1 + 1 : requestedCompDecls.size] do
      let (m2, c2, priv2, ns2, s2) := requestedCompDecls[idx2]!
      if m1 == m2 && priv1 == priv2 && ns1 == ns2 && c1 != c2 then
        let (stem2, hasSuf2) := provedRunsSplitTwinStem s2
        if stem1 == stem2 && (hasSuf1 || hasSuf2) then
          let bId := provedRunsNodeId c1
          let tId := provedRunsNodeId c2
          let bUser := canonicalName (Lean.privateToUserName c1)
          let tUser := canonicalName (Lean.privateToUserName c2)
          let key := if bId ≤ tId then s!"{bId}|{tId}" else s!"{tId}|{bId}"
          if !seenTwinKey.contains key then
            seenTwinKey := seenTwinKey.insert key
            kernelTwinEntries := kernelTwinEntries.push (bId, tId, bUser, tUser)
            allTwinPairs := allTwinPairs ++ [{ baseDecl := bId, twinDecl := tId }]

  let certEquivBridges := provedRunsComputeTransitiveTwinBridges rawTwinBridgePairs allTwinPairs
  let certReachable : List String := (queue.map provedRunsNodeId).toList
  let certEnv : TurboLean.ProvedRuns.ProvedRunsEnv := {
    entryRoots := (entryRoots.map provedRunsNodeId).toList
    decls := certDecls.toList
    csimpEdges := certCSimpEdges
    equivBridges := certEquivBridges
    twinPairs := allTwinPairs
  }
  let certVerified : Bool :=
    certCtx.manifestParseOk &&
    replayErrors.isEmpty &&
    TurboLean.ProvedRuns.verifyProvedRunsCertificate certEnv certCtx.slices certCtx.pins certReachable

  let rootsList := (baseEntryRoots.map (canonicalName ∘ Lean.privateToUserName)).toList
  let bypassJson := String.intercalate "," (trustBypasses.toList.map provedRunsTrustBypassToJson)
  let csimpJson := String.intercalate "," (csimpTriples.toList.map fun (f, t, th) =>
    s!"[\"{jsonEscape f}\",\"{jsonEscape t}\",\"{jsonEscape th}\"]")
  let bridgesJson := String.intercalate "," (equivBridges.toList.map fun (l, r, th) =>
    s!"[\"{jsonEscape l}\",\"{jsonEscape r}\",\"{jsonEscape th}\"]")
  let kernelTwinsJson := String.intercalate "," (kernelTwinEntries.toList.map fun (bc, tc, bu, tu) =>
    s!"[\"{jsonEscape bc}\",\"{jsonEscape tc}\",\"{jsonEscape bu}\",\"{jsonEscape tu}\"]")
  let certBoolJson := if certVerified then "true" else "false"
  let payload :=
    s!"\{\"ok\":true,\"audited\":[{jsonStrList auditedList}],\"root_mode\":\"{jsonEscape rootMode}\",\"entry_roots\":[{jsonStrList rootsList}],\"reachable_count\":{queue.size},\"certificate_verified\":{certBoolJson},\"unwaiverable_violations\":[{jsonStrList unwaiverable.toList}],\"trust_bypasses\":[{bypassJson}],\"csimp_pairs\":[{csimpJson}],\"equiv_bridges\":[{bridgesJson}],\"kernel_twin_pairs\":[{kernelTwinsJson}]}"
  return (true, payload)

end TurboLean.ZygoteWorker
