import Lean
import Lean.Compiler.LCNF
import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.IR.BridgeHelpers.MutualScc
import LeanNative.Backend.LLVM
import LeanNative.Driver.HybridFallback

/-!
# H3.4 (Slice 42, C6–C8): Multi-Module Hybrid Native Compiler for `con-leche`

Invoked by `scripts/h3_con_leche_native_build.py` (parallel sharded by module subset):
  `lake env lean --run ../scripts/h3_con_leche_native_build.lean <oleansDir> <stockSymsFile> <workerId> <targetModsCsv> <outLL> <outManifestTsv> <allModules>...`

Uses the exact same bridge context as `scripts/h3_con_leche_lowering.lean`:
1. Loads all 124 `con-leche` closure modules to build the exact `localSet`, `symMap`
   (`lp_con_x2dleche_<mangle>`, `_lean_main`), `stockSigMap`, and `calleeMap`.
2. Processes the worker's assigned `targetModsCsv` slice (or all modules if `"ALL"`),
   pre-filtering `stockOnlyReason?` and exact C ABI parameter/return eligibility before calling
   `ingestImpureDeclWithLibM`.
3. Classifies every declaration into exactly one disjoint bucket:
   `native_proved` | `native_lowered` | `stock_linked` (with recorded reason).
4. Uniquely prefixes private `copies` helpers (`ln_w<workerId>_d<idx>_...`) so parallel workers
   emit 100% disjoint LLVM `.ll` → `.o` units with zero symbol collisions and zero
   `-Wl,--allow-multiple-definition`.
-/

open Lean Lean.Compiler.LCNF LeanNative.IR LeanNative.Backend LeanNative.Backend.LLVM
open LeanNative.Driver.HybridFallback

partial def collectLocalCalleesInto (localSet : Std.HashSet Name) (acc : Std.HashSet Name)
    (c : Code .impure) (boxedAlias : Bool := false) : Std.HashSet Name :=
  match c with
  | .let d k =>
    let acc := match d.value with
      | .pap (.str f "_boxed") _ _ =>
        if boxedAlias && localSet.contains f then acc.insert f
        else if localSet.contains (.str f "_boxed") then acc.insert (.str f "_boxed") else acc
      | .fap fn _ _ | .pap fn _ _ | .const fn _ _ _ => if localSet.contains fn then acc.insert fn else acc
      | _ => acc
    collectLocalCalleesInto localSet acc k boxedAlias
  | .fun d k _ | .jp d k =>
    collectLocalCalleesInto localSet (collectLocalCalleesInto localSet acc d.value boxedAlias) k boxedAlias
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectLocalCalleesInto localSet acc k boxedAlias
  | .cases cs => cs.alts.foldl (fun a alt => collectLocalCalleesInto localSet a alt.getCode boxedAlias) acc
  | .jmp _ _ | .return _ | .unreach _ => acc

def runCoreOnEnv (env : Environment) (x : CoreM α) : IO (Except String α) := do
  let ctx : Core.Context := { fileName := "<h3.4-native>", fileMap := default, maxHeartbeats := 0 }
  let res ← (x.run' ctx { env := env }).toIO'
  match res with
  | .ok v => return .ok v
  | .error e => return .error (← e.toMessageData.toString)

def toImpureDecls (env : Environment) (decls : Array (Decl .pure)) : IO (Array (Decl .impure)) := do
  let res ← runCoreOnEnv env (CompilerM.run (phase := .mono) do
    let decls ← decls.mapM (fun d => d.internalize)
    let mut impDecls : Array (Decl .impure) ← toImpure.run decls
    for p in builtinPassManager.impurePasses do
      if h : p.phase.toPurity = .impure ∧ p.phaseOut.toPurity = .impure then
        let declsCast : Array (Decl p.phase.toPurity) := h.1.symm ▸ impDecls
        let next ← (withPhase .impure (p.run declsCast) : CompilerM _)
        impDecls := h.2 ▸ next
    return impDecls)
  match res with
  | .ok d => return d
  | .error e => throw (IO.userError s!"module toImpure conversion failed: {e}")

def cleanLine (s : String) : String :=
  ((s.splitOn "\n").headD "").replace "\t" " "

def isUnsafeDecl (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some info => info.isUnsafe
  | none => false

unsafe def main (args : List String) : IO Unit := do
  let oleanDir :: stockSymsFile :: workerId :: targetModsCsv :: outLL :: outManifest :: modArgs := args
    | throw (IO.userError "usage: <oleans> <stock_T_syms> <workerId> <targetModsCsv|ALL> <out.ll> <out.tsv> <allMods>...")
  enableInitializersExecution
  initSearchPath (← findSysroot) [oleanDir]
  let mods := modArgs.toArray.map String.toName
  let targetAll := targetModsCsv == "ALL"
  let targetModSet : Std.HashSet Name :=
    if targetAll then {}
    else (targetModsCsv.splitOn ",").foldl (fun acc s => if s.isEmpty then acc else acc.insert s.toName) {}
  let env ← importModules #[{ module := `Main }] {} (loadExts := true)

  -- Load stock `T` text symbols from nm output
  let mut stockTextSyms : Std.HashSet String := {}
  for line in (← IO.FS.lines stockSymsFile) do
    let parts := (line.splitOn " ").filter (!·.isEmpty)
    match parts.reverse with
    | sym :: _ => if !sym.isEmpty then stockTextSyms := stockTextSyms.insert sym
    | [] => pure ()

  let stderr ← IO.getStderr
  -- Partition pure mono decls BEFORE `toImpureDecls`: nullary constants (incl. 27k+ NatOpPins)
  -- are always `stock_linked` (C7) and skip `toImpure` completely!
  let mut group : Array (Name × Decl .impure) := #[]
  let mut preStockRows : Array String := #[]
  let mut preStockCount : Nat := 0
  let mut localSet : Std.HashSet Name := {}
  let mut symMap : Std.HashMap String String := {}
  for m in mods do
    let some idx := env.getModuleIdx? m
      | throw (IO.userError s!"module `{m}` not found")
    let rawPure := monoExt.getModuleEntries env idx
    let mut nonNullary : Array (Decl .pure) := #[]
    for dp in rawPure do
      if !isCompilerGeneratedAuxDecl env dp.name then
        localSet := localSet.insert dp.name
        let bridgeSym := mangleDeclNameInEnv env dp.name
        let cSym := lean435CSymName "lp_con_x2dleche_" dp.name
        symMap := symMap.insert bridgeSym cSym
        if dp.params.isEmpty || isInitOrClosedSymbol cSym then
          if targetAll || targetModSet.contains m then
            let r := if isInitOrClosedSymbol cSym then "init_or_closed_const" else "nullary_constant"
            preStockCount := preStockCount + 1
            preStockRows := preStockRows.push s!"{m}\t{dp.name}\t{cSym}\tstock_linked\t{r}"
        else
          nonNullary := nonNullary.push dp
    if !nonNullary.isEmpty then
      for d in (← toImpureDecls env nonNullary) do
        group := group.push (m, d)

  let mut stockSigMap : Std.HashMap String (List LNIRType × LNIRType) := {}
  let mut stockSigs : List (String × List LNIRType × LNIRType) := []
  for (_, d) in group do
    let cSym := lean435CSymName "lp_con_x2dleche_" d.name
    if stockTextSyms.contains cSym && !d.params.isEmpty && !isInitOrClosedSymbol cSym && !stockSigMap.contains cSym then
      let pTys := d.params.toList.map fun p => lowerImpureType p.type (some env)
      let rTy := lowerImpureType d.type (some env)
      if pTys.all hybridAbiParamOk && hybridAbiRetOk rTy then
        stockSigMap := stockSigMap.insert cSym (pTys, rTy)
        stockSigs := (cSym, pTys, rTy) :: stockSigs

  stderr.putStrLn s!"[w{workerId}] loaded {mods.size} modules, {group.size} non-nullary decls ({preStockCount} pre-stock nullary/init), {stockSigs.length} stock ABI sigs"
  stderr.flush

  let mut calleeMap : Std.HashMap Name (List Name) := {}
  for (m, d) in group do
    if targetAll || targetModSet.contains m then
      if let .code c := d.value then
        calleeMap := calleeMap.insert d.name
          ((collectLocalCalleesInto localSet {} c (boxedAlias := true)).toList.filter (· != d.name))

  let mut manifestRows : Array String := preStockRows
  let mut nativeDecls : Array LNIRDecl := #[]
  let mut helperDecls : Array LNIRDecl := #[]
  let mut seenNative : Std.HashSet String := {}
  let mut cntProved : Nat := 0
  let mut cntLowered : Nat := 0
  let mut cntStock : Nat := preStockCount
  let mut curMod : Name := .anonymous
  let mut modDone : Nat := 0
  let mut declIdx : Nat := 0

  for (m, d) in group do
    if !targetAll && !targetModSet.contains m then continue
    if m != curMod then
      curMod := m
      modDone := modDone + 1
      stderr.putStrLn s!"[w{workerId} mod {modDone}] {m} (proved={cntProved} lowered={cntLowered} stock={cntStock})"
      stderr.flush
    declIdx := declIdx + 1
    let n := d.name.toString
    let cSym := lean435CSymName "lp_con_x2dleche_" d.name
    let isAux := isCompilerGeneratedAuxDecl env d.name
    let isNullary := d.params.isEmpty
    let isUns := isUnsafeDecl env d.name
    let isPol := !stockTextSyms.contains cSym
    let preReason? := stockOnlyReason? true isAux isNullary isUns isPol cSym
    match preReason? with
    | some r =>
      cntStock := cntStock + 1
      manifestRows := manifestRows.push s!"{m}\t{n}\t{cSym}\tstock_linked\t{r}"
    | none =>
      -- Fast O(1) pre-filter on parameter/return C ABI compatibility before lowering
      let rawParamTys := d.params.toList.map fun p => lowerImpureType p.type (some env)
      let rawRetTy := lowerImpureType d.type (some env)
      if !rawParamTys.all hybridAbiParamOk then
        cntStock := cntStock + 1
        manifestRows := manifestRows.push s!"{m}\t{n}\t{cSym}\tstock_linked\tabi_param_mismatch"
      else if !hybridAbiRetOk rawRetTy then
        cntStock := cntStock + 1
        manifestRows := manifestRows.push s!"{m}\t{n}\t{cSym}\tstock_linked\tabi_ret_mismatch"
      else
        let callees := (calleeMap.getD d.name []).toArray
        let t0 ← IO.monoMsNow
        match ← runCoreOnEnv env (ingestImpureDeclWithLibM d callees .x86_64 true true) with
        | .error e =>
          cntStock := cntStock + 1
          manifestRows := manifestRows.push s!"{m}\t{n}\t{cSym}\tstock_linked\t{cleanLine e}"
        | .ok (ldRaw, copiesRaw) =>
          let hasClosureWrapper := copiesRaw.any fun h => isClosureBoxedWrapperName h.name
          let hasJpHelper := copiesRaw.any fun h => LeanNative.IR.JpOutline.isJpHelperSymbol h.name
          let fastErr? : Option String :=
            if hasClosureWrapper then some "per_decl_closure_wrapper_collision_guard"
            else if seenNative.contains cSym then some "duplicate_native_symbol"
            else
              hybridDeclAbiReason? ldRaw <|>
              copiesRaw.findSome? (fun h =>
                if isInitOrClosedSymbol h.name then some "helper_init_or_closed"
                else hybridDeclAbiReason? h)
          match fastErr? with
          | some r =>
            cntStock := cntStock + 1
            manifestRows := manifestRows.push s!"{m}\t{n}\t{cSym}\tstock_linked\t{r}"
          | none =>
            -- Give private copies helpers worker+decl-unique symbol names via tiny localMap (never copy symMap)
            let mut localMap : Std.HashMap String String := {}
            for (h, hIdx) in copiesRaw.zipIdx do
              let privName := s!"ln_priv_w{workerId}_d{declIdx}_h{hIdx}"
              localMap := localMap.insert h.name privName
            let ld := rewriteDeclSymbols2 localMap symMap ldRaw
            let copies := copiesRaw.map (rewriteDeclSymbols2 localMap symMap)
            let copiesOk := copies.all fun h =>
              !isInitOrClosedSymbol h.name && !stockTextSyms.contains h.name
            let helperSigs := copies.map fun h => (h.name, h.params.map (·.ty), h.retTy)
            let calleeSet0 := collectCodeCalleesInto {} ld.body
            let calleeSet := copies.foldl (fun acc h => collectCodeCalleesInto acc h.body) calleeSet0
            let localStockSigs := calleeSet.toList.filterMap fun nm =>
              (stockSigMap.get? nm).map fun (ps, r) => (nm, ps, r)
            let checkSigs := (ld.name, ld.params.map (·.ty), ld.retTy) :: helperSigs ++ localStockSigs
            let checkSigMap : Std.HashMap String (List LNIRType × LNIRType) :=
              checkSigs.foldl (fun acc (nm, ps, r) => acc.insert nm (ps, r)) {}
            let llvmErr? :=
              if !copiesOk then some "helper_abi_or_symbol_conflict"
              else if declHasScalarToPtrCoercion checkSigMap ld ||
                      copies.any (declHasScalarToPtrCoercion checkSigMap) then
                some "untagged_scalar_to_ptr_coercion"
              else
                findUnsupportedRcAdtLLVMInDecl checkSigs ld .x86_64 [] <|>
                copies.findSome? fun h => findUnsupportedRcAdtLLVMInDecl checkSigs h .x86_64 []
            let dt := (← IO.monoMsNow) - t0
            if dt > 2000 then
              stderr.putStrLn s!"[w{workerId} slow] {n} ({dt}ms, copies={copies.length}, err={llvmErr?.isSome})"
              stderr.flush
            let isProvedTier := callees.isEmpty && !hasJpHelper
            let cls := classifyHybridDecl true isAux isNullary isUns isPol cSym true llvmErr?.isNone isProvedTier
              (llvmErr?.getD "")
            match cls with
            | .nativeProved =>
              cntProved := cntProved + 1
              seenNative := seenNative.insert ld.name
              nativeDecls := nativeDecls.push ld
              for h in copies do helperDecls := helperDecls.push h
              manifestRows := manifestRows.push s!"{m}\t{n}\t{cSym}\tnative_proved\t"
            | .nativeLowered =>
              cntLowered := cntLowered + 1
              seenNative := seenNative.insert ld.name
              nativeDecls := nativeDecls.push ld
              for h in copies do helperDecls := helperDecls.push h
              manifestRows := manifestRows.push s!"{m}\t{n}\t{cSym}\tnative_lowered\t"
            | .stockLinked r =>
              cntStock := cntStock + 1
              manifestRows := manifestRows.push s!"{m}\t{n}\t{cSym}\tstock_linked\t{r}"

  let allEmitted := nativeDecls.toList ++ helperDecls.toList
  let llText := emitHybridLLVMModule s!"con_leche_native_w{workerId}" allEmitted stockSigs .x86_64 true
  IO.FS.writeFile outLL llText
  IO.FS.writeFile outManifest (String.intercalate "\n" manifestRows.toList ++ "\n")
  IO.println s!"[h3.4-native-w{workerId}] native_proved={cntProved} native_lowered={cntLowered} helpers={helperDecls.size} stock_linked={cntStock}"
