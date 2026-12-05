import LeanNative

namespace LeanNative.Driver

open LeanNative.IR
open LeanNative.IR.Codec
open LeanNative.Proofs
open LeanNative.Transform
open LeanNative.Backend.LLVM
open LeanNative.Backend.GPUIR
open LeanNative.Backend.MLIRGPU
open LeanNative.Backend.Metal
open LeanNative.Backend.Hybrid
open LeanNative.Backend.FastCheck
open LeanNative.Driver.CoreCLI

def frontendHook (allowRcAdt : Bool := false) : Option (String → TargetArch → IO LNIRModule) :=
  some (fun path arch => ingestLeanSourceFile path path arch allowRcAdt)

def runBuildExe (args : List String) : IO UInt32 := do
  -- one resolved input (conflicting selectors are a hard error); `--lnir` is not a `.lean` source
  let sel ← resolveInput args
  let inFile := sel.path
  if sel.flag == "--lnir" then throw <| IO.userError "[lean-native] build-exe: --lnir is unsupported; pass a <file.lean> source"
  if inFile.isEmpty then
    IO.eprintln "[lean-native] Error: build-exe requires a <file.lean> input path"
    return 1
  let outBin := findFlagValue args "-o" "a.out"
  let optLevel := findFlagValue args "--opt" "-O3"
  let (optMod, lnirLlPath) ← buildNativeExecutable inFile outBin optLevel args
  IO.println s!"[lean-native] Built native executable {outBin} from {inFile} (lowered & optimized {optMod.decls.length} LCNF declarations; LNIR LLVM IR at {lnirLlPath})"
  return 0

def runAuditAxioms (args : List String) : IO UInt32 := do
  let jsonFlag := hasFlag args "--json"
  let report := verifiedAxiomAuditReport
  if jsonFlag then
    IO.println report.toJson
  else
    IO.println report.formatSummary
  return if report.passed then 0 else 1

def runTurboStatus : IO UInt32 := do
  let ok ← runFastCheckBridgeSelfTest
  IO.println s!"[lean-native] In-Process FastCheck & BLAKE3: {if ok then "PASSED" else "FAILED"}"
  return if ok then 0 else 1

def runFullSelfTest : IO UInt32 := do
  let coreRc ← runCoreSelfTest "lean-native"
  let turboOk ← runFastCheckBridgeSelfTest
  let ledgerSmokeOk ← LeanNative.Tests.LedgerEmbedded32Tests.runLedgerEmbeddedClangSmokeSuite
  IO.println s!"15. Turbo Lean Receipt & Fast-Check: {if turboOk then "PASSED" else "FAILED"}"
  IO.println s!"16. Ledger 32-Bit Freestanding ELF : {if ledgerSmokeOk then "PASSED" else "FAILED"} (thumbv6m, thumbv7em, thumbv8m.main, riscv32imac)"
  return if coreRc == 0 && turboOk && ledgerSmokeOk then 0 else 1

def runMain (args : List String) : IO UInt32 := do
  unsafe Lean.enableInitializersExecution
  try
    let allowRcAdt := hasFlag args "--allow-rc-adt" && rcAdtSupportedCommands.contains (args.headD "")
    if let some rc ← dispatchSharedCommand "lean-native" (frontendHook allowRcAdt) args then
      return rc
    match args with
    | "eval-lcnf" :: rest | "eval-lcnf-diff" :: rest => LeanNative.Driver.EvalLCNFCLI.run rest
    | "llvm-diff-suite" :: rest => LeanNative.Driver.LLVMDiffCLI.run rest
    | "gpu-tpu-diff-suite" :: rest => LeanNative.Driver.GPUDiffCLI.run rest
    | "target-ir-fuzz-suite" :: rest => LeanNative.Driver.TargetIRFuzzCLI.run rest
    | "build-exe" :: rest    => runBuildExe rest
    | "audit-axioms" :: rest => runAuditAxioms rest
    | "turbo-status" :: _    => runTurboStatus
    | "self-test" :: _       => runFullSelfTest
    | "--version" :: _ | "-v" :: _ =>
      IO.println s!"lean-native v{LeanNative.version}"
      return 0
    | "--help" :: _ | "-h" :: _ | [] =>
      printCoreUsage "lean-native" true
      return 0
    | cmd :: _ =>
      IO.eprintln s!"Unknown command: {cmd}"
      printCoreUsage "lean-native" true
      return 1
  catch e =>
    IO.eprintln s!"{e}"
    return 1

end LeanNative.Driver

def main (args : List String) : IO UInt32 :=
  LeanNative.Driver.runMain args
