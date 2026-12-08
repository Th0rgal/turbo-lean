import Lean.Elab.Command

/-!
# In-Process Stock-`lean` Checking-Weakening Poison Plugin (`--plugin=...`)

Loaded directly into stock `lean` via `--plugin=<libTurboPoisonGate.{so,dylib,dll}>` so the
parser/elaborator environment cannot diverge across separate OS processes (`IO.appPath`, PID,
environment variables, `_hygCtx` snapshot tasks, or imported imperative parser mutations).

During `importModules` (`Lean.loadPlugin`), this initializer runs inside the target `lean` process
before `KeyedDeclsAttribute.mkInitial` materializes `commandElabAttribute` / `macroAttribute`:
1. Replaces `tableRef` entries for `Lean.runCmd`, `Lean.runElab`, `Lean.runMeta` (and `#eval`,
   `#eval!`, `#exit` in the strict `--allow-macro-cmd` variant) with `poisonBuiltinElab` /
   `poisonBuiltinMacro`, removing `elabRunCmd` / `elabRunElab` / `elabRunMeta` from `tableRef`
   so even raw extension erasure leaves `[]` rather than falling back to host `IO` execution.
2. Wraps `command_elab` and `macro` inside `Lean.attributeMapRef` (with `savedEnv` rollback) so
   same-file `@[command_elab]`, `elab`, `elab_rules`, `@[macro]`, `macro`, `macro_rules`, and
   `attribute [-...]` cannot shadow or erase any poisoned command kind.
3. Installs `TurboLean.KernelGate.poisonLinter` via `Command.addLinter` so any raw `modifyEnv`
   or imported extension tampering on poisoned command kinds logs a fatal compilation error.
Zero `OLeanEntry` records are added to `newEntries`, so emitted `.olean` files remain clean and
importable by stock `lean` without this plugin.
-/

namespace TurboLean.PoisonGatePlugin

open Lean Elab Command

def poisonEvalEnabled : Bool := false

def poisonDeclName : Name :=
  Name.mkNum `TurboLean.KernelGate.poisonBuiltinElab 0

def poisonElab : CommandElab := fun _ =>
  throwError "[TurboLean.KernelGate] top-level checking-weakening command is forbidden"

def poisonMacro : Macro := fun _ =>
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

initialize
  let activeKinds :=
    if poisonEvalEnabled then basePoisonedKinds ++ evalPoisonedKinds else basePoisonedKinds
  commandElabAttribute.tableRef.modify fun m =>
    activeKinds.foldl
      (fun acc k => SMap.insert acc k [{
        key := k
        declName := poisonDeclName
        value := poisonElab
        isBuiltin := true
      }])
      m
  macroAttribute.tableRef.modify fun m =>
    activeKinds.foldl
      (fun acc k => SMap.insert acc k [{
        key := k
        declName := poisonDeclName
        value := poisonMacro
        isBuiltin := true
      }])
      m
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
            for k in activeKinds do
              let ceBad := (commandElabAttribute.getEntries env k).head?.map (·.declName) != some poisonDeclName
              let meBad := (macroAttribute.getEntries env k).head?.map (·.declName) != some poisonDeclName
              if ceBad || meBad then
                setEnv savedEnv
                throwError "[TurboLean.KernelGate] shadowing poisoned command elaborator or macro is forbidden"
          erase := fun declName => do
            if declName == poisonDeclName then
              throwError "[TurboLean.KernelGate] erasing poisoned command elaborator is forbidden"
            let savedEnv ← getEnv
            impl.erase declName
            let env ← getEnv
            for k in activeKinds do
              let ceBad := (commandElabAttribute.getEntries env k).head?.map (·.declName) != some poisonDeclName
              let meBad := (macroAttribute.getEntries env k).head?.map (·.declName) != some poisonDeclName
              if ceBad || meBad then
                setEnv savedEnv
                throwError "[TurboLean.KernelGate] erasing poisoned command elaborator is forbidden"
        }
        out := out.insert attrName wrapped
    return out
  addLinter {
    name := `TurboLean.KernelGate.poisonLinter
    run := fun _ => do
      let env ← getEnv
      for k in activeKinds do
        if (commandElabAttribute.getEntries env k).head?.map (·.declName) != some poisonDeclName then
          logError "[TurboLean.KernelGate] poisoned command elaborator table was tampered"
        if (macroAttribute.getEntries env k).head?.map (·.declName) != some poisonDeclName then
          logError "[TurboLean.KernelGate] poisoned macro table was tampered"
  }

end TurboLean.PoisonGatePlugin
