import Lean.Elab.Command

/-!
# In-Process Stock-`lean` Checking-Weakening Poison Plugin (`--plugin=...`)

Loaded directly into stock `lean` via `--plugin=<libTurboPoisonGate{,Strict}.{so,dylib,dll}>`
whenever `--allow-macro-cmd` is active, eliminating two-process parser/elaborator divergence.

Unforgeable integrity invariants:
1. At startup (`loadPlugin`), generates a fresh 128-bit CSPRNG nonce (`IO.getRandomBytes 16`)
   and allocates private heap closures (`elabFn`, `macroFn`), recording both the per-process random
   `poisonDeclName` and the exact closure pointer addresses (`ptrAddrUnsafe elabFn`,
   `ptrAddrUnsafe macroFn`). Any closure with behavior different from `poisonElab`/`poisonMacro`
   necessarily has a distinct `ptrAddrUnsafe` address.
2. Replaces `commandElabAttribute.tableRef` and `macroAttribute.tableRef` entries for all poisoned
   command kinds (`Lean.runCmd`, `Lean.runElab`, `Lean.runMeta`, and `#eval`/`#eval!`/`#exit` in
   the strict variant).
3. Wraps `Lean.builtinInitAttr`, `Lean.Elab.macroAttribute`, and
   `Lean.Elab.Command.commandElabAttribute` inside `Lean.persistentEnvExtensionsRef` (`addImportedFn`,
   which runs in `finalizePersistentExtensions` strictly AFTER `Lean.regularInitAttr` executes all
   imported module `initialize` blocks and strictly BEFORE `importModules` returns to parse any
   command of the target file): any imported `initialize` tampering with `tableRef` or any imported
   `.olean` entry shadowing/erasing a poisoned kind aborts `importModules` immediately with zero
   target-command execution.
4. Wraps `command_elab` and `macro` in `Lean.attributeMapRef` (with `savedEnv` rollback) and
   registers `TurboLean.KernelGate.poisonLinter` checking full `(declName, ptrAddrUnsafe value)`
   identity across both `tableRef` and `Environment` extension tables after every command.
Zero `OLeanEntry` records are added to `newEntries`, so emitted `.olean` files remain clean.
-/

namespace TurboLean.PoisonGatePlugin

open Lean Elab Command

def poisonEvalEnabled : Bool := false

@[noinline] private def mkPoisonElabClosure (_tag : Nat) : CommandElab := fun _ =>
  throwError "[TurboLean.KernelGate] top-level checking-weakening command is forbidden"

@[noinline] private def mkPoisonMacroClosure (_tag : Nat) : Macro := fun _ =>
  Macro.throwError "[TurboLean.KernelGate] top-level checking-weakening command is forbidden"

def basePoisonedKinds : List Name := [
  `Lean.runCmd,
  `Lean.runElab,
  `Lean.runMeta,
  `Lean.Parser.Command.runCmd,
  `Lean.Parser.Command.runElab,
  `Lean.Parser.Command.runMeta
]

def evalPoisonedKinds : List Name := [
  `Lean.Parser.Command.eval,
  `Lean.Parser.Command.evalBang,
  `Lean.Parser.Command.exit
]

private def randomNonceNat : IO Nat := do
  let bytes ← IO.getRandomBytes 16
  return bytes.foldl (fun acc b => acc * 256 + b.toNat) 1

private unsafe def entryMatchesElab (expectedName : Name) (expectedAddr : USize)
    (e : KeyedDeclsAttribute.AttributeEntry CommandElab) : Bool :=
  e.declName == expectedName && ptrAddrUnsafe e.value == expectedAddr

private unsafe def entryMatchesMacro (expectedName : Name) (expectedAddr : USize)
    (e : KeyedDeclsAttribute.AttributeEntry Macro) : Bool :=
  e.declName == expectedName && ptrAddrUnsafe e.value == expectedAddr

private unsafe def verifyTablesIntact (activeKinds : List Name) (poisonName : Name)
    (elabAddr : USize) (macroAddr : USize) (envOpt : Option Environment) : IO Bool := do
  let ceTable ← commandElabAttribute.tableRef.get
  let meTable ← macroAttribute.tableRef.get
  for k in activeKinds do
    match (ceTable.find? k).bind (·.head?) with
    | some e => if !entryMatchesElab poisonName elabAddr e then return false
    | none => return false
    match (meTable.find? k).bind (·.head?) with
    | some e => if !entryMatchesMacro poisonName macroAddr e then return false
    | none => return false
    if let some env := envOpt then
      match (commandElabAttribute.getEntries env k).head? with
      | some e => if !entryMatchesElab poisonName elabAddr e then return false
      | none => return false
      match (macroAttribute.getEntries env k).head? with
      | some e => if !entryMatchesMacro poisonName macroAddr e then return false
      | none => return false
  return true

partial def stxReferencesPoisonedKind (kinds : List Name) : Syntax → Bool
  | .ident _ _ n _ =>
      let s := n.toString
      kinds.contains n ||
      s == "runCmd" || s == "runElab" || s == "runMeta" ||
      s.endsWith ".runCmd" || s.endsWith ".runElab" || s.endsWith ".runMeta" ||
      (kinds.contains `Lean.Parser.Command.eval && (
        s == "eval" || s == "evalBang" || s == "exit" ||
        s.endsWith ".eval" || s.endsWith ".evalBang" || s.endsWith ".exit"
      ))
  | .atom _ v =>
      let t := v.trimAscii.toString
      t == "run_cmd" || t == "run_elab" || t == "run_meta" ||
      (kinds.contains `Lean.Parser.Command.eval && (t == "#eval" || t == "#eval!" || t == "#exit"))
  | .node _ _ args => args.any (stxReferencesPoisonedKind kinds)
  | _ => false

private unsafe def installPoisonGateHooks : IO Unit := do
  let activeKinds :=
    if poisonEvalEnabled then basePoisonedKinds ++ evalPoisonedKinds else basePoisonedKinds
  let nonce ← randomNonceNat
  let poisonDeclName := Name.mkNum `TurboLean.KernelGate.poisonBuiltinElab nonce
  let elabRef ← IO.mkRef (mkPoisonElabClosure nonce)
  let macroRef ← IO.mkRef (mkPoisonMacroClosure nonce)
  let elabFn ← elabRef.get
  let macroFn ← macroRef.get
  let elabAddr := ptrAddrUnsafe elabFn
  let macroAddr := ptrAddrUnsafe macroFn
  commandElabAttribute.tableRef.modify fun m =>
    activeKinds.foldl
      (fun acc k => SMap.insert acc k [{
        key := k
        declName := poisonDeclName
        value := elabFn
        isBuiltin := true
      }])
      m
  macroAttribute.tableRef.modify fun m =>
    activeKinds.foldl
      (fun acc k => SMap.insert acc k [{
        key := k
        declName := poisonDeclName
        value := macroFn
        isBuiltin := true
      }])
      m
  persistentEnvExtensionsRef.modify fun exts =>
    exts.map fun ext =>
      if ext.name == `Lean.builtinInitAttr ||
         ext.name == `Lean.Elab.macroAttribute ||
         ext.name == `Lean.Elab.Command.commandElabAttribute then
        let origAddImported := ext.addImportedFn
        { ext with
          addImportedFn := fun entries ctx => do
            unless (← (verifyTablesIntact activeKinds poisonDeclName elabAddr macroAddr none : IO Bool)) do
              throw <| IO.userError "[TurboLean.KernelGate] imported initializer tampered with poisoned command/macro table"
            let st ← origAddImported entries ctx
            let postEnv := ext.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) ctx.env {
              importedEntries := entries
              state := st
            }
            if ext.name == `Lean.Elab.Command.commandElabAttribute then
              for k in activeKinds do
                match (commandElabAttribute.getEntries postEnv k).head? with
                | some e =>
                  unless entryMatchesElab poisonDeclName elabAddr e do
                    throw <| IO.userError "[TurboLean.KernelGate] imported module shadowed poisoned command elaborator"
                | none =>
                  throw <| IO.userError "[TurboLean.KernelGate] imported module erased poisoned command elaborator"
            if ext.name == `Lean.Elab.macroAttribute then
              for k in activeKinds do
                match (macroAttribute.getEntries postEnv k).head? with
                | some e =>
                  unless entryMatchesMacro poisonDeclName macroAddr e do
                    throw <| IO.userError "[TurboLean.KernelGate] imported module shadowed poisoned macro"
                | none =>
                  throw <| IO.userError "[TurboLean.KernelGate] imported module erased poisoned macro"
            return st
        }
      else
        ext
  attributeMapRef.modify fun m => Id.run do
    let mut out := m
    for attrName in [`command_elab, `macro] do
      if let some impl := out[attrName]? then
        let wrapped : AttributeImpl := {
          impl with
          add := fun declName stx attrKind => do
            if stxReferencesPoisonedKind activeKinds stx then
              throwError "[TurboLean.KernelGate] registering macro or command_elab on checking-weakening syntax is forbidden"
            let savedEnv ← getEnv
            impl.add declName stx attrKind
            let env ← getEnv
            let ok ← (verifyTablesIntact activeKinds poisonDeclName elabAddr macroAddr (some env) : IO Bool)
            unless ok do
              setEnv savedEnv
              throwError "[TurboLean.KernelGate] shadowing poisoned command elaborator or macro is forbidden"
          erase := fun declName => do
            if declName == poisonDeclName then
              throwError "[TurboLean.KernelGate] erasing poisoned command elaborator is forbidden"
            let savedEnv ← getEnv
            impl.erase declName
            let env ← getEnv
            let ok ← (verifyTablesIntact activeKinds poisonDeclName elabAddr macroAddr (some env) : IO Bool)
            unless ok do
              setEnv savedEnv
              throwError "[TurboLean.KernelGate] erasing poisoned command elaborator is forbidden"
        }
        out := out.insert attrName wrapped
    return out
  addLinter {
    name := `TurboLean.KernelGate.poisonLinter
    run := fun _ => do
      let env ← getEnv
      let ok ← (verifyTablesIntact activeKinds poisonDeclName elabAddr macroAddr (some env) : IO Bool)
      unless ok do
        logError "[TurboLean.KernelGate] poisoned command elaborator or macro table was tampered"
  }

@[implemented_by installPoisonGateHooks]
private opaque installPoisonGateHooksSafe : IO Unit

initialize installPoisonGateHooksSafe

end TurboLean.PoisonGatePlugin
