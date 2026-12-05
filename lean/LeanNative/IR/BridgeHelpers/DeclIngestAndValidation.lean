import LeanNative.IR.BridgeHelpers.RealBridgeCtxAndSlices

set_option autoImplicit true

namespace LeanNative.IR

open Lean
open Lean.Compiler.LCNF

def isClosedConstHelperName : Lean.Name → Bool
  | .str p s =>
    s == "_boxed_const" || (s.splitOn "_boxed_const_").length > 1 ||
    s == "_closed" || (s.splitOn "_closed_").length > 1 ||
    isClosedConstHelperName p
  | .num p _ => isClosedConstHelperName p
  | .anonymous => false

def nameHasCompilerAuxComponent : Lean.Name → Bool
  | .str p s =>
    s == "_boxed" || s == "ctorIdx" || s == "ctorElim" || s == "ctorElimType" ||
    s == "noConfusion" || s == "noConfusionType" || s == "recOn" || s == "casesOn" ||
    s == "brecOn" || s == "below" || s == "ibelow" || s == "elim" ||
    (s.splitOn "___closed__").length > 1 || (s.splitOn "instRepr").length > 1 ||
    (s.splitOn "_cstage").length > 1 || (s.splitOn "_sparseCasesOn_").length > 1 ||
    (s.splitOn "_sizeOf_").length > 1 || s == "sizeOf_spec" ||
    nameHasCompilerAuxComponent p
  | .num p _ => nameHasCompilerAuxComponent p
  | .anonymous => false

def isCompilerGeneratedAuxDecl (env : Lean.Environment) (name : Lean.Name) : Bool :=
  if isClosedConstHelperName name then false
  else Lean.isAuxRecursor env name || Lean.isNoConfusion env name || nameHasCompilerAuxComponent name

private def isBuiltinLNIRRuntimeCall (fn : String) : Bool :=
  fn == "lean_native_ctor_tag" || fn == "lean_native_ctor_set" ||
  fn == "lean_native_ctor_set_scalar" || fn == "lean_native_ctor_set_tag" || fn == "lean_native_del_obj" ||
  fn == "lean_native_box_u64" || fn == "lean_native_unbox_u64" ||
  fn == "lean_native_ensure_exclusive" || fn == "lean_native_sarray_len"

private partial def collectDirectCallees : LNIRCode → List String
  | .letBind _ _ (.call fn _ _ isExt) k =>
    if isExt || isBuiltinLNIRRuntimeCall fn then collectDirectCallees k else fn :: collectDirectCallees k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    collectDirectCallees k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => collectDirectCallees t ++ collectDirectCallees e
  | .ret _ | .unreachable => []

/-- Module gate before inlining: every direct callee is a module declaration and symbols are
    unique, the driver side of `LeanNative.Proofs.ModuleCallees`. Call cycles are accepted: self- and mutually
    recursive modules lower through `lowerRealLCNFModule`, and the coverage accounting keeps
    declarations whose runs take a local call `lowered_unproved` until a non-empty audited
    call-table witness lands (`scripts/lcnf_coverage.py`, pass 2). -/
def validateIngestedModule (mod : LNIRModule) : Lean.CoreM Unit := do
  let knownNames := mod.decls.map (·.name)
  if knownNames.eraseDups.length != knownNames.length then
    Lean.throwError s!"[lean-native] Duplicate lowered symbol in `{mod.moduleName}`"
  for d in mod.decls do
    for c in (collectDirectCallees d.body).eraseDups do
      if !knownNames.contains c then
        Lean.throwError s!"[lean-native] Unsupported unresolved call `{c}` in `{d.name}`"

partial def codeHasResidualHeapOrTupleAbiOp : LNIRCode → Bool
  | .letBind _ ty val k =>
    (ty == .objPtr || ty == .taggedPtr) ||
    (match val with
      | .allocCtor .. | .ctorGetObj .. | .ctorGetScalar .. | .boxScalar .. | .unboxScalar .. | .isExclusive .. => true
      | .call "lean_native_ctor_set" .. | .call "lean_native_ctor_tag" .. => true
      | .call "lean_native_ctor_set_scalar" .. | .call "lean_native_ctor_set_tag" .. | .call "lean_native_del_obj" .. => true
      | _ => false) ||
    codeHasResidualHeapOrTupleAbiOp k
  | .incRef .. | .decRef .. => true
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => codeHasResidualHeapOrTupleAbiOp k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => codeHasResidualHeapOrTupleAbiOp t || codeHasResidualHeapOrTupleAbiOp e
  | .ret _ | .unreachable => false

def filterNonInternalHelperDecls (env : Lean.Environment) (rawPairs : List (Lean.Name × String))
    (arch : TargetArch) (mod : LNIRModule) : Lean.CoreM LNIRModule := do
  let stage1DMangled : List String := rawPairs.filterMap fun (origName, mangled) =>
    if declQualifiesForStage1DHeap env origName arch then some mangled else none
  let isStage1DParamOrRet (ty : LNIRType) : Bool :=
    isSupportedStage1BScalarOrTuple ty arch || ty == .objPtr || ty == .taggedPtr
  let keepNames : List String ← rawPairs.filterMapM fun (origName, mangled) => do
    let isExported := (Lean.getExportNameFor? env origName).isSome
    let isUserConst := (env.find? origName).isSome && !origName.isInternalDetail && !isClosedConstHelperName origName
    if !(isExported || isUserConst) then
      return none
    match mod.decls.find? (·.name == mangled) with
    | none => return none
    | some d =>
      let hasExportedNonScalarSig :=
        d.params.any (fun p => !(isSupportedStage1BScalarType p.ty arch ||
          (arch.isFreestandingEmbedded && p.borrow && isSupportedSliceType p.ty))) ||
        !isSupportedStage1BScalarType d.retTy arch ||
        (inferReturnedType d.body |>.any (fun rt => !isSupportedStage1BScalarType rt arch))
      let hasUserUnsupportedSig :=
        d.params.any (fun p => !(isSupportedScalarOrFloat p.ty arch || (p.borrow && isSupportedSliceType p.ty))) ||
        !isSupportedScalarOrFloat d.retTy arch ||
        (inferReturnedType d.body |>.any (fun rt => !isSupportedScalarOrFloat rt arch))
      if isExported then
        if hasExportedNonScalarSig || codeHasResidualHeapOrTupleAbiOp d.body then
          Lean.throwError s!"[lean-native] Exported function `{origName}` has unsupported non-scalar signature or unlowered tuple/heap operations"
        return some mangled
      else if stage1DMangled.contains mangled then
        if d.params.any (fun p => !isStage1DParamOrRet p.ty) || !isStage1DParamOrRet d.retTy then
          Lean.throwError s!"[lean-native] Stage 1D helper `{origName}` has unsupported signature"
        return some mangled
      else if hasUserUnsupportedSig then
        return none
      else
        if codeHasResidualHeapOrTupleAbiOp d.body then
          Lean.throwError s!"[lean-native] Function `{origName}` contains unlowered heap/object operations after helper inlining"
        return some mangled
  let edges := mod.decls.map fun d => (d.name, collectDirectCallees d.body)
  let neededBy (roots : List String) : List String :=
    let step (acc : List String) : List String :=
      acc.foldl (fun cur nm =>
        let cs := (edges.lookup nm).getD []
        cs.foldl (fun a c => if a.contains c then a else c :: a) cur) acc
    (List.range (mod.decls.length + 1)).foldl (fun acc _ => step acc) roots
  let liveNames := neededBy keepNames
  if keepNames.isEmpty && !rawPairs.isEmpty then
    Lean.throwError "[lean-native] Module contains no Stage 1B scalar functions after filtering non-scalar helpers"
  let filteredDecls := mod.decls.filter (fun d => liveNames.contains d.name)
  for d in filteredDecls do
    if stage1DMangled.contains d.name then
      if d.params.any (fun p => !isStage1DParamOrRet p.ty) || !isStage1DParamOrRet d.retTy then
        Lean.throwError s!"[lean-native] Live Stage 1D declaration `{d.name}` has unsupported signature"
    else if d.params.any (fun p => !(isSupportedScalarOrFloat p.ty arch || (p.borrow && isSupportedSliceType p.ty))) ||
       !isSupportedScalarOrFloat d.retTy arch ||
       codeHasResidualHeapOrTupleAbiOp d.body then
      Lean.throwError s!"[lean-native] Live declaration `{d.name}` retains non-scalar signature or unlowered object operations"
  return { mod with decls := filteredDecls }

def expandCompilerAuxDecls (declNames : Array Lean.Name) : Lean.CoreM (Array Lean.Name) := do
  let mut out := declNames
  for name in declNames do
    let red := Lean.Name.str name "_redArg"
    if !out.contains red then
      -- L1: mono-only `_redArg` forms fed the deleted mono arm.
      if (← Lean.Compiler.LCNF.getLocalImpureDecl? red).isSome then
        out := out.push red
  return out

def ingestModuleDeclsWith (ingestImpure : Lean.Compiler.LCNF.Decl .impure → Array Lean.Name → TargetArch → Lean.CoreM LNIRDecl)
    (rawDeclNames : Array Lean.Name) (moduleName : String := "LeanNative.Ingested")
    (arch : TargetArch := .x86_64) : Lean.CoreM LNIRModule := do
  let declNames ← expandCompilerAuxDecls rawDeclNames
  let env ← getEnv
  let mut decls : List LNIRDecl := []
  let mut rawPairs : List (Lean.Name × String) := []
  for name in declNames do
    if let some impureDecl ← Lean.Compiler.LCNF.getLocalImpureDecl? name then
      let d ← ingestImpure impureDecl declNames arch
      decls := decls ++ [d]
      rawPairs := rawPairs ++ [(name, d.name)]
    else
      -- L1: an explicitly
      -- requested declaration whose constant kind carries compiled code (a computable
      -- def or opaque) fails closed by name instead of being dropped silently. The kind
      -- check replaces the earlier base/mono LCNF lookups: those also see IMPORTED
      -- entries, which mislabeled imported names as "no impure LCNF form", and they add
      -- nothing the kind check misses (projections are `defnInfo` too). The whole module
      -- ingest throws; there is no per-declaration fallback here.
      let info? := env.find? name
      -- A name that resolves to no constant at all (a CLI typo) is the most direct
      -- "explicit request dropped silently" shape: before this check it fell through the
      -- compiled-code kind test and the ingest returned an empty module with no error
      -- (measured; `Tests/RealLCNFBridgeTests.lean` pins the throw).
      if info?.isNone then
        Lean.throwError s!"[lean-native] Unknown constant `{name}`: the ingest request names no constant in the environment"
      let hasCode := match info? with
        | some (.defnInfo _) | some (.opaqueInfo _) => !Lean.isNoncomputable env name
        | _ => false
      if hasCode then
        if (env.getModuleIdxFor? name).isSome then
          Lean.throwError s!"[lean-native] Unsupported declaration `{name}`: imported declarations are outside the Stage 1B ingest (it lowers the current module's impure LCNF forms only)"
        else
          Lean.throwError s!"[lean-native] Unsupported declaration `{name}`: no impure LCNF form"
    -- constants whose kind carries no compiled code (theorems, axioms, inductives and
    -- constructors, noncomputable defs) are skipped silently; a local `opaque` never
    -- reaches this arm — Lean compiles it (its `Inhabited` default), so it has an impure
    -- LCNF form and lowers above
  let rawMod : LNIRModule := { moduleName := moduleName, decls := decls }
  validateIngestedModule rawMod
  filterNonInternalHelperDecls env rawPairs arch (normalizeAndInlineLocalDefs rawMod)

/-- H3.2-C1b: the targets of every `pap` in `c`, in first-occurrence order. -/
partial def collectPapTargets (acc : List Lean.Name) (c : Lean.Compiler.LCNF.Code .impure) : List Lean.Name :=
  match c with
  | .let d k =>
    let acc := match d.value with
      | .pap fn _ _ => if acc.contains fn then acc else acc ++ [fn]
      | _ => acc
    collectPapTargets acc k
  | .fun d k _ | .jp d k => collectPapTargets (collectPapTargets acc d.value) k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => collectPapTargets acc k
  | .cases cs => cs.alts.foldl (fun a alt => collectPapTargets a alt.getCode) acc
  | .jmp _ _ | .return _ | .unreach _ => acc

/-- H3.2-C1b / H3.2-PAP-LIB (Slice 30): the `closureBoxedSym funId` wrappers for every `pap` target
    referenced by `declNames` (and optional `extraImpureDecls`, e.g. copied library declarations):
    * Tier 0 local targets (`0 .. declNames.size - 1`), calling `mangleDeclNameInEnv env base`,
    * Tier 1 zero-erased runtime-shim targets (`declNames.size + idx`), calling `papTargetShimSymM base`,
    * Tier 2 admitted copied `leanBody` library targets
      (`declNames.size + papZeroErasedShimTable.length + idx`), calling `libSymbol base`.
    A target with a `ByteArray` parameter or an unsupported wrapper signature fails closed.
    When `libDeclNames = #[]`, `extraImpureDecls = []`, and no external `pap` appears, the output
    is bit-for-bit identical to H3.2-C1b. -/
def boxedWrapperDeclsM (declNames : Array Lean.Name)
    (libDeclNames : Array Lean.Name := #[])
    (extraImpureDecls : List (Lean.Compiler.LCNF.Decl .impure) := [])
    (arch : TargetArch := .x86_64) :
    Lean.CoreM (List LNIRDecl) := do
  let env ← getEnv
  let localList := declNames.toList
  let libList := libDeclNames.toList
  let shimList := papZeroErasedShimTable
  let mut targets : List (RealLCNFBridge.PapTargetTier × Lean.Name × Nat) := []
  let addFromCode (fromLibCopy : Bool)
      (acc : List (RealLCNFBridge.PapTargetTier × Lean.Name × Nat))
      (c : Lean.Compiler.LCNF.Code .impure) :
      List (RealLCNFBridge.PapTargetTier × Lean.Name × Nat) :=
    (collectPapTargets [] c).foldl (fun cur fn =>
      let resolved :=
        if fromLibCopy then
          RealLCNFBridge.papTargetFunIdAt? localList.length [] libList shimList fn
        else
          RealLCNFBridge.papTargetFunId? localList libList shimList fn
      match resolved with
      | some entry@(_, _, funId) =>
        if cur.any (fun (_, _, id) => id == funId) then cur else cur ++ [entry]
      | none => cur) acc
  for name in declNames do
    if let some d ← Lean.Compiler.LCNF.getLocalImpureDecl? name then
      if let .code c := d.value then
        targets := addFromCode false targets c
  for d in extraImpureDecls do
    if let .code c := d.value then
      targets := addFromCode true targets c
  let mut out : List LNIRDecl := []
  for (tier, base, funId) in targets do
    let some sig ← Lean.Compiler.LCNF.getImpureSignature? base
      | Lean.throwError s!"[lean-native] `pap {base}`: no impure signature for its boxed wrapper"
    if arch.isFreestandingEmbedded then
      if !(← papTargetNoBaParamM base sig.params.size) then
        Lean.throwError s!"[lean-native] Unsupported `ByteArray` parameter in boxed wrapper of `{base}`"
    let ps := sig.params.toList.map fun p =>
      ({ ty := lowerImpureType p.type (some env), borrow := p.borrow } : RealLCNFBridge.WParam)
    let retTy := lowerImpureType sig.type (some env)
    let fSym ← match tier with
      | .localDecl => pure (mangleDeclNameInEnv env base)
      | .libCopy =>
        if !LeanNative.Runtime.libCalleeAdmit (LeanNative.Runtime.initReasonOf env base) then
          Lean.throwError s!"[lean-native] Library `pap` target `{base}` is not `leanBody`"
        pure (LeanNative.Runtime.libSymbol base)
      | .rtShim =>
        match ← papTargetShimSymM base with
        | some sym => pure sym
        | none => Lean.throwError s!"[lean-native] Unsupported runtime shim `pap` target `{base}`"
    match RealLCNFBridge.mkBoxedWrapperDecl? funId fSym ps retTy with
    | some w => out := out ++ [w]
    | none => Lean.throwError s!"[lean-native] Unsupported boxed wrapper signature of `{base}`"
  return out

private def u64Param : LNIRParam := { id := 0, name := "x", ty := .i64 }

/-- `f` calls itself and `g`, and `g` calls `f`: a recursive module passes the gate. -/
private def recCallGraphRegMod : LNIRModule where
  moduleName := "rec_call_graph_regression"
  decls := [
    { name := "f", params := [u64Param], retTy := .i64,
      body := .letBind 1 .i64 (.call "f" [0] .i64)
        (.letBind 2 .i64 (.call "g" [1] .i64) (.ret 2)) },
    { name := "g", params := [u64Param], retTy := .i64,
      body := .letBind 1 .i64 (.call "f" [0] .i64) (.ret 1) }
  ]

#eval validateIngestedModule recCallGraphRegMod

private def gateRejects (m : LNIRModule) : Lean.CoreM Bool :=
  tryCatch (validateIngestedModule m *> pure false) fun _ => pure true

-- An unresolved callee and a duplicated symbol still fail closed.
#eval show Lean.CoreM Unit from do
  let fOnly := { recCallGraphRegMod with decls := recCallGraphRegMod.decls.take 1 }
  let ds := recCallGraphRegMod.decls
  let dup := { recCallGraphRegMod with decls := ds ++ ds }
  unless (← gateRejects fOnly) && (← gateRejects dup) do
    Lean.throwError "validateIngestedModule accepted an unresolved call or a duplicate symbol"

end LeanNative.IR
