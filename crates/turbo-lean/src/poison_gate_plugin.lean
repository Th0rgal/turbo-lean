import Lean.Elab.Command

/-!
# In-Process Stock-`lean` Checking-Weakening Poison Plugin (`--plugin=...`)

Loaded directly into stock `lean` via `--plugin=<libTurboPoisonGate{,Strict}.{so,dylib,dll}>`
whenever `--allow-macro-cmd` is active, eliminating two-process parser/elaborator divergence
between `turbo-zygote` and stock `lean`.

## Trust Model (Position (a) — Trusted Git-Pinned Dependencies, Gated Non-Pinned Workspace Modules)
- In `--mode untrusted` (`pr-verify --mode untrusted`), `--allow-macro-cmd` is forcibly disabled
  (`main.rs`) and every compiler invocation is confined inside a read-only `bwrap` sandbox.
- In trusted mode (`build` / `check` / `pr-verify --mode trusted`), clean git-pinned manifest
  packages (`lake-manifest.json` `type = "git"`, e.g. Mathlib, Batteries, Aesop) are **trusted
  code** (`module_builder/host_effects.rs`): their `initialize` blocks and `CommandElab`
  elaborators execute with host privileges even without `--allow-macro-cmd`, so hostile arbitrary
  `IO` / `elabRunCmd` / single-command `modifyEnv → elabCommand → setEnv` inside a git-pinned
  dependency elaborator is outside the `--allow-macro-cmd` boundary (this plugin is NOT a host-IO
  sandbox against trusted git-pinned dependency `IO` code).
- **Security guarantee (non-pinned workspace/root modules)**: Non-pinned modules (whose own source
  is checked by Layer 1 `splitter.rs` + `reject_imported_macro_trigger_invocations`, forbidding
  unquoted `run_*`, imperative attribute/table APIs, and invocations of upstream checking-weakening
  triggers) may contain `run_cmd` / `run_elab` / `run_meta` only as inert syntax data inside
  balanced quotations (`Mathlib.Tactic.Linter.MinImports`). Running this plugin inside the real
  stock-`lean` process guarantees quoted `run_*` (and `#eval`/`#eval!`/`#exit` in the strict
  variant) cannot execute via parser error recovery or two-process (`IO.appPath`, `_hygCtx`,
  `mainModule`, or benign imported runtime token registration such as `Parser.addToken`) divergence.

## Defense-in-Depth Table Guards (Import & Command-Boundary Checks)
As defense-in-depth against accidental or cross-command table mutation (not as a sandbox against
single-command `IO` inside trusted git-pinned dependency elaborators):
1. At startup (`loadPlugin`), generates a 128-bit CSPRNG nonce (`IO.getRandomBytes 16`), allocates
   private heap closures (`elabFn`, `macroFn`), wraps builtin `CommandElab` entries in
   `commandElabAttribute.tableRef` with `wrapSingleElab`, and installs `elabFn` / `macroFn` on all
   poisoned command kinds (`Lean.runCmd`, `Lean.runElab`, `Lean.runMeta`, and `#eval`/`#eval!`/
   `#exit` in the strict variant).
2. Wraps `Lean.builtinInitAttr`, `Lean.Elab.macroAttribute`, and
   `Lean.Elab.Command.commandElabAttribute` `addImportedFn` inside `Lean.persistentEnvExtensionsRef`
   to wrap imported global/`scoped` `CommandElab` entries and verify `verifyTablesIntact` after
   imported `initialize` blocks run.
3. Wraps `command_elab` and `macro` in `Lean.attributeMapRef` (with `savedEnv` rollback, leaving
   `newEntries` untouched so emitted `.olean` files remain byte-identical to stock `lean`).
4. Each `wrapSingleElab` checks `verifyTablesIntact` at command entry and inside a `try ... finally`
   block at command exit (`IO.Process.exit 2` on cross-command table mutation).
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

private unsafe def tableAllWrapped
    (wrapped : Std.HashSet USize)
    (t : KeyedDeclsAttribute.Table CommandElab) : Bool :=
  t.fold (init := true) fun ok _ es =>
    ok && es.all fun e => wrapped.contains (ptrAddrUnsafe e.value)

private unsafe def scopedAllWrapped
    (wrapped : Std.HashSet USize)
    (se : ScopedEnvExtension.ScopedEntries (KeyedDeclsAttribute.AttributeEntry CommandElab)) : Bool :=
  se.map.fold (init := true) fun ok _ es =>
    ok && es.foldl (init := true) fun ok2 e => ok2 && wrapped.contains (ptrAddrUnsafe e.value)

private unsafe def verifyTablesIntact
    (activeKinds : List Name)
    (poisonName : Name)
    (elabAddr : USize)
    (macroAddr : USize)
    (wrappedRef : IO.Ref (Std.HashSet USize))
    (envOpt : Option Environment) : IO Bool := do
  let wrapped ← wrappedRef.get
  let ceTable ← commandElabAttribute.tableRef.get
  let meTable ← macroAttribute.tableRef.get
  if !tableAllWrapped wrapped ceTable then
    return false
  for k in activeKinds do
    match (ceTable.find? k).bind (·.head?) with
    | some e => if !entryMatchesElab poisonName elabAddr e then return false
    | none => return false
    match (meTable.find? k).bind (·.head?) with
    | some e => if !entryMatchesMacro poisonName macroAddr e then return false
    | none => return false
  if let some env := envOpt then
    for k in activeKinds do
      match (commandElabAttribute.getEntries env k).head? with
      | some e => if !entryMatchesElab poisonName elabAddr e then return false
      | none => return false
      match (macroAttribute.getEntries env k).head? with
      | some e => if !entryMatchesMacro poisonName macroAddr e then return false
      | none => return false
    let st := commandElabAttribute.ext.ext.getState (asyncMode := .local) env
    for frame in st.stateStack do
      if !tableAllWrapped wrapped frame.state.table then
        return false
    if !scopedAllWrapped wrapped st.scopedEntries then
      return false
  return true

private unsafe def abortOnTamper (msg : String) : IO α := do
  let err ← IO.getStderr
  err.putStrLn msg
  err.flush
  IO.Process.exit 2

private unsafe def wrapSingleElab
    (activeKinds : List Name)
    (poisonName : Name)
    (elabAddr : USize)
    (macroAddr : USize)
    (wrappedRef : IO.Ref (Std.HashSet USize))
    (inner : CommandElab) : IO CommandElab := do
  let w ← wrappedRef.get
  if w.contains (ptrAddrUnsafe inner) then
    return inner
  let guarded : CommandElab := fun stx => do
    let preEnv ← getEnv
    unless (← (verifyTablesIntact activeKinds poisonName elabAddr macroAddr wrappedRef (some preEnv) : IO Bool)) do
      let _ ← (abortOnTamper "[TurboLean.KernelGate] poisoned command/macro table was tampered before command dispatch" : IO Unit)
    try
      inner stx
    finally
      let postEnv ← getEnv
      unless (← (verifyTablesIntact activeKinds poisonName elabAddr macroAddr wrappedRef (some postEnv) : IO Bool)) do
        let _ ← (abortOnTamper "[TurboLean.KernelGate] command elaborator tampered with poisoned command/macro table" : IO Unit)
  let box ← IO.mkRef guarded
  let pinned ← box.get
  let addr := ptrAddrUnsafe pinned
  wrappedRef.modify (·.insert addr)
  return pinned

private unsafe def wrapElabTable
    (activeKinds : List Name)
    (poisonName : Name)
    (elabAddr : USize)
    (macroAddr : USize)
    (wrappedRef : IO.Ref (Std.HashSet USize))
    (t : KeyedDeclsAttribute.Table CommandElab) : IO (KeyedDeclsAttribute.Table CommandElab) := do
  let mut pairs : Array (Name × List (KeyedDeclsAttribute.AttributeEntry CommandElab)) := #[]
  pairs := t.fold (init := pairs) fun acc k es => acc.push (k, es)
  let mut out : KeyedDeclsAttribute.Table CommandElab := {}
  for (k, es) in pairs do
    let mut wes : List (KeyedDeclsAttribute.AttributeEntry CommandElab) := []
    for e in es do
      let wf ← wrapSingleElab activeKinds poisonName elabAddr macroAddr wrappedRef e.value
      wes := wes ++ [{ e with value := wf }]
    out := SMap.insert out k wes
  return if t.stage₁ then out else out.switch

private unsafe def wrapScopedElabEntries
    (activeKinds : List Name)
    (poisonName : Name)
    (elabAddr : USize)
    (macroAddr : USize)
    (wrappedRef : IO.Ref (Std.HashSet USize))
    (se : ScopedEnvExtension.ScopedEntries (KeyedDeclsAttribute.AttributeEntry CommandElab))
    : IO (ScopedEnvExtension.ScopedEntries (KeyedDeclsAttribute.AttributeEntry CommandElab)) := do
  let mut pairs : Array (Name × PArray (KeyedDeclsAttribute.AttributeEntry CommandElab)) := #[]
  pairs := se.map.fold (init := pairs) fun acc ns arr => acc.push (ns, arr)
  let mut outMap : SMap Name (PArray (KeyedDeclsAttribute.AttributeEntry CommandElab)) := {}
  for (ns, arr) in pairs do
    let mut newArr : PArray (KeyedDeclsAttribute.AttributeEntry CommandElab) := {}
    for e in arr do
      let wf ← wrapSingleElab activeKinds poisonName elabAddr macroAddr wrappedRef e.value
      newArr := newArr.push { e with value := wf }
    outMap := SMap.insert outMap ns newArr
  return { map := if se.map.stage₁ then outMap else outMap.switch }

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
  let wrappedRef ← IO.mkRef (({} : Std.HashSet USize).insert elabAddr)
  let initCeTable ← commandElabAttribute.tableRef.get
  let wrappedCeTable ← wrapElabTable activeKinds poisonDeclName elabAddr macroAddr wrappedRef initCeTable
  let poisonedCeTable := activeKinds.foldl
    (fun acc k => SMap.insert acc k [{
      key := k
      declName := poisonDeclName
      value := elabFn
      isBuiltin := true
    }])
    wrappedCeTable
  commandElabAttribute.tableRef.set (if initCeTable.stage₁ then poisonedCeTable else poisonedCeTable.switch)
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
            unless (← (verifyTablesIntact activeKinds poisonDeclName elabAddr macroAddr wrappedRef none : IO Bool)) do
              throw <| IO.userError "[TurboLean.KernelGate] imported initializer tampered with poisoned command/macro table"
            let st ← origAddImported entries ctx
            if ext.name == `Lean.Elab.Command.commandElabAttribute then
              let stTyped : ScopedEnvExtension.StateStack
                KeyedDeclsAttribute.OLeanEntry
                (KeyedDeclsAttribute.AttributeEntry CommandElab)
                (KeyedDeclsAttribute.ExtensionState CommandElab) := unsafeCast st
              let mut newFrames := []
              for frame in stTyped.stateStack do
                let wt ← wrapElabTable activeKinds poisonDeclName elabAddr macroAddr wrappedRef frame.state.table
                newFrames := newFrames ++ [{ frame with state := { frame.state with table := wt } }]
              let newScoped ← wrapScopedElabEntries activeKinds poisonDeclName elabAddr macroAddr wrappedRef stTyped.scopedEntries
              let stWrapped := { stTyped with stateStack := newFrames, scopedEntries := newScoped }
              let postEnv := ext.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) ctx.env {
                importedEntries := entries
                state := unsafeCast stWrapped
              }
              unless (← (verifyTablesIntact activeKinds poisonDeclName elabAddr macroAddr wrappedRef (some postEnv) : IO Bool)) do
                throw <| IO.userError "[TurboLean.KernelGate] imported module shadowed or tampered poisoned command elaborator"
              return unsafeCast stWrapped
            if ext.name == `Lean.Elab.macroAttribute then
              let postEnv := ext.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) ctx.env {
                importedEntries := entries
                state := st
              }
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
            if attrName == `command_elab then
              let curEnv ← getEnv
              let stTyped := commandElabAttribute.ext.ext.getState (asyncMode := .local) curEnv
              let mut newFrames := []
              for frame in stTyped.stateStack do
                let wt ← (wrapElabTable activeKinds poisonDeclName elabAddr macroAddr wrappedRef frame.state.table : IO _)
                newFrames := newFrames ++ [{ frame with state := { frame.state with table := wt } }]
              let newScoped ← (wrapScopedElabEntries activeKinds poisonDeclName elabAddr macroAddr wrappedRef stTyped.scopedEntries : IO _)
              let envWrapped := commandElabAttribute.ext.ext.modifyState (asyncMode := .local) curEnv fun s =>
                { s with stateStack := newFrames, scopedEntries := newScoped }
              setEnv envWrapped
            let env ← getEnv
            let ok ← (verifyTablesIntact activeKinds poisonDeclName elabAddr macroAddr wrappedRef (some env) : IO Bool)
            unless ok do
              setEnv savedEnv
              throwError "[TurboLean.KernelGate] shadowing poisoned command elaborator or macro is forbidden"
          erase := fun declName => do
            if declName == poisonDeclName then
              throwError "[TurboLean.KernelGate] erasing poisoned command elaborator is forbidden"
            let savedEnv ← getEnv
            impl.erase declName
            let env ← getEnv
            let ok ← (verifyTablesIntact activeKinds poisonDeclName elabAddr macroAddr wrappedRef (some env) : IO Bool)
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
      let ok ← (verifyTablesIntact activeKinds poisonDeclName elabAddr macroAddr wrappedRef (some env) : IO Bool)
      unless ok do
        let _ ← (abortOnTamper "[TurboLean.KernelGate] poisoned command elaborator or macro table was tampered" : IO Unit)
  }

@[implemented_by installPoisonGateHooks]
private opaque installPoisonGateHooksSafe : IO Unit

initialize installPoisonGateHooksSafe

end TurboLean.PoisonGatePlugin
