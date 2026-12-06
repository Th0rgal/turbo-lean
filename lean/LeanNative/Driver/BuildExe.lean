import Lean
import Lean.Compiler.LCNF.EmitC
import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.IR.Codec
import LeanNative.IR.Bridge
import LeanNative.Transform.EqSat
import LeanNative.Transform.LoopVectorizeOpt
import LeanNative.Transform.Plugins
import LeanNative.Backend.LLVM
import LeanNative.Backend.FastCheck
import LeanNative.Driver.BuildExeHelpers

set_option autoImplicit true

namespace LeanNative.IR

open Lean
open Lean.Compiler.LCNF

/-- Decide whether native executable linking uses standalone static `libleanrt.a` + `libInit.a` (`true`)
    or shared `libleanshared` (`false`), failing closed when `--standalone` is explicitly requested
    alongside `--dynamic-runtime`, on Darwin, or when static runtime archives are missing. -/
def resolveStandaloneLinkMode (isDarwin forceStandalone forceDynamic hasStaticLeanRt hasStaticInit : Bool) :
    Except String Bool :=
  if forceStandalone && forceDynamic then
    .error "[lean-native] conflicting flags: `--standalone` and `--dynamic-runtime` cannot be combined"
  else if forceStandalone && isDarwin then
    .error "[lean-native] `--standalone` static runtime linking is not supported on Darwin targets"
  else if forceStandalone && (!hasStaticLeanRt || !hasStaticInit) then
    .error "[lean-native] `--standalone` requested, but static Lean runtime archives (`libleanrt.a`, `libInit.a`) are missing"
  else
    .ok (!isDarwin && !forceDynamic && hasStaticLeanRt && hasStaticInit)

/-- Resolve the Lean 4.36 sysroot path reliably even when `lean` is not on `PATH`.
    When running inside the `lean` binary itself (e.g. an `#eval` during a sandboxed module build
    with a cleared environment), the sysroot is the parent of the running executable's `bin/`. -/
def resolveLeanSysroot : IO System.FilePath := do
  if let some envRoot ← IO.getEnv "LEAN_SYSROOT" then
    if !envRoot.isEmpty then
      return System.FilePath.mk envRoot
  try
    let app ← IO.appPath
    if app.fileStem == some "lean" then
      if let some root := app.parent.bind (·.parent) then
        if ← (root / "lib" / "lean" / "Init.olean").pathExists then
          return root
  catch _ => pure ()
  try
    Lean.findSysroot
  catch _ =>
    let home := (← IO.getEnv "HOME").getD ""
    let candidates := [
      s!"{home}/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/sandboxed-node/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/sandboxed-node/caches/elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/orb-node/work/caches/elan/toolchains/leanprover--lean4---v4.36.0"
    ]
    for c in candidates do
      let p := System.FilePath.mk c
      if ← p.pathExists then
        return p
    return System.FilePath.mk "/var/lib/sandboxed-node/.elan/toolchains/leanprover--lean4---v4.36.0"

/-- When `filePath` (e.g., `SnarkFast/Kernels.lean`) is an umbrella module that re-exports
    domain submodules in `<filePath_without_.lean>/<Sub>.lean` (`Field`, `Ntt`, `Hashes`, `Pcs`),
    inline those local submodule sources (stripping their `import ` headers) so `Lean.Elab.runFrontend`
    elaborates all `@[export]` kernels in a single local LCNF unit. -/
private def expandUmbrellaSubmodules (filePath : String) (raw : String) : IO String := do
  if (System.FilePath.mk filePath).extension != some "lean" then return raw
  let subDir := System.FilePath.mk ((filePath.dropEnd 5).toString)
  if !(← subDir.pathExists) then return raw
  let stem := subDir.fileName.getD ""
  let mut outLines : Array String := #[]
  for line in raw.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if trimmed.startsWith "import " then
      let modPath := (trimmed.drop 7).trimAscii.toString
      let parts := modPath.splitOn "."
      match parts.reverse with
      | leaf :: parent :: _ =>
        let candPath := subDir / s!"{leaf}.lean"
        if parent == stem && (← candPath.pathExists) then
          let subRaw ← IO.FS.readFile candPath
          for subLine in subRaw.splitOn "\n" do
            if !subLine.trimAscii.toString.startsWith "import " then
              outLines := outLines.push subLine
        else
          outLines := outLines.push line
      | _ => outLines := outLines.push line
    else
      outLines := outLines.push line
  return String.intercalate "\n" outLines.toList

/-- Run `Lean.Elab.runFrontend` on `filePath` and execute `act` inside `CoreM`.
    Automatically includes `.lake/build/lib/lean` (populated by `turbo-lean build`'s
    transactional module-DAG publisher) and `build/olean` in the Lean search path. -/
def withElaboratedFrontend {α : Type} (filePath : String) (modName : Lean.Name) (act : Lean.CoreM α) : IO α := do
  let mut extraPaths : Lean.SearchPath := []
  for cand in [".lake/build/lib/lean", "build/olean"] do
    let p := System.FilePath.mk cand
    if ← p.pathExists then
      extraPaths := extraPaths ++ [p]
  Lean.initSearchPath (← resolveLeanSysroot) extraPaths
  let rawInput ← IO.FS.readFile filePath
  let input ← expandUmbrellaSubmodules filePath rawInput
  let opts : Lean.Options := {}
  let some env ← Lean.Elab.runFrontend input opts filePath modName
    | throw <| IO.userError s!"Elaboration failed for {filePath}"
  let coreCtx : Lean.Core.Context := { fileName := filePath, fileMap := filePath.toFileMap, options := opts }
  Prod.fst <$> act.toIO coreCtx { env := env }

/-- Elaborate a `.lean` source file and inline local calls while preserving every
    lowered declaration. An ABI symbol's spelling does not establish internal ownership. -/
def ingestLeanSourceFile (filePath : String) (moduleName : String := "LeanNative.FileInput")
    (arch : TargetArch := .host) (allowRcAdt : Bool := false) : IO LNIRModule :=
  normalizeAndInlineLocalDefs <$> withElaboratedFrontend filePath `LeanNativeInput (ingestAllLocalDecls moduleName arch allowRcAdt)

/-- Elaborate `filePath` with `Lean.Elab.runFrontend`, extracting both the Lean 4.31 C module code
    (`Lean.Compiler.LCNF.emitC modName`) and the lowered `LNIRModule` via `ingestAllLocalDecls`. -/
def emitLeanCFromSourceFile (filePath : String) (modName : Lean.Name := `Main)
    (arch : TargetArch := .host) (allowRcAdt : Bool := false) : IO (String × LNIRModule) :=
  withElaboratedFrontend filePath modName do
    let mod ← ingestAllLocalDecls modName.toString arch allowRcAdt
    return (← Lean.Compiler.LCNF.emitC modName, mod)

/-- P-cert C4/C5 `build-exe` gate (fail closed, checked before any file is written): the Bridge
    already refuses RC-ADT decls without `allowRcAdt`, and by default the LLVM backend accepts no
    heap code, so `build-exe` re-checks `findRcAdtDecl?` on the lowered module and
    `findUnsupportedLLVMCall?` on the optimized one. H3.1 `--allow-rc-adt-llvm` (`allowRcAdt`)
    drops the blanket refusal and applies the RC-ADT leaf gate instead. -/
def buildExeLLVMGate? (rawMod optMod : LNIRModule) (arch : TargetArch := .host)
    (allowRcAdt : Bool := false) : Option String :=
  let rcAdt? := if allowRcAdt then none else rawMod.findRcAdtDecl?
  (rcAdt?.map fun d =>
    s!"[lean-native] build-exe: RC-ADT declaration '{d}' is unsupported by the LLVM backend") <|>
  ((LeanNative.Backend.LLVM.findUnsupportedLLVMCallWith? allowRcAdt optMod arch).map fun (d, c) =>
    s!"[lean-native] build-exe: unsupported external or non-scalar call '{c}' in '{d}'")

/-- Full LCNF-to-Executable builder (`buildNativeExecutable` / `buildExecutableFromLeanFile`). -/
def buildNativeExecutable (filePath : String) (outBin : String) (optLevel : String := "-O3")
    (cliArgs : List String := []) : IO (LNIRModule × String) := do
  let sysroot ← resolveLeanSysroot
  let hostArch : TargetArch := .host
  let allowRcAdt := LeanNative.Backend.LLVM.rcAdtLLVMOptIn cliArgs
  let (cCode, rawMod) ← emitLeanCFromSourceFile filePath `Main hostArch allowRcAdt
  let (optMod, _) := LeanNative.Transform.runDefaultPipeline rawMod
  if let some err := buildExeLLVMGate? rawMod optMod hostArch allowRcAdt then
    throw <| IO.userError err
  let superoptTgt := LeanNative.Transform.SuperoptTarget.ofTargetArch hostArch
  let batchEnv ← IO.getEnv "SANDBOXED_TELEMETRY_BATCH_ONLY"
  let isBatchOnly := (batchEnv.map (fun s => s.trimAscii.toString) |>.getD "") == "1"
  if !isBatchOnly then
    let telCfg ← LeanNative.Backend.FastCheck.TelemetryConfig.probe cliArgs
    if telCfg.enabled then
      let _ ← LeanNative.Transform.emitModuleTelemetryEvents telCfg superoptTgt false rawMod
  let lnirLlPath := s!"{outBin}.lnir.ll"
  let lnirOptLlPath := s!"{outBin}.lnir.opt.ll"
  let lnirLlText := LeanNative.Backend.LLVM.emitLLVMOptimized optMod hostArch
  IO.FS.writeFile lnirLlPath lnirLlText

  let cPath := s!"{outBin}.lean.c"
  let rawLlPath := s!"{outBin}.raw.ll"
  let optLlPath := s!"{outBin}.opt.ll"
  IO.FS.writeFile cPath cCode

  let incDir := (sysroot / "include").toString
  let clangIncDir := (sysroot / "include" / "clang").toString
  let libDir := (sysroot / "lib" / "lean").toString

  let envRuntime? ← IO.getEnv "LEAN_NATIVE_RUNTIME_C"
  let rtCandidates ← (runtimeShimCandidatePaths envRuntime?).mapM fun p => do
    pure (p, ← (System.FilePath.mk p).pathExists)
  let runtimePath ← match resolveRuntimeShimPath rtCandidates with
    | .ok p => pure p
    | .error msg => throw <| IO.userError msg
  let runtimeDir := ((System.FilePath.mk runtimePath).parent.getD (System.FilePath.mk "crates/turbo-lean/runtime")).toString
  let cOptScript : System.FilePath := ((System.FilePath.mk runtimeDir).parent.getD (System.FilePath.mk ".")) / "scripts" / "ln_c_opt.py"
  let cOptPath := if (← cOptScript.pathExists) then cOptScript.toString else "scripts/ln_c_opt.py"
  if (← (System.FilePath.mk cOptPath).pathExists) then
    discard <| IO.Process.output { cmd := "python3", args := #[cOptPath, cPath, cPath] }

  let sysClang : System.FilePath := "/usr/bin/clang"
  let tcClang : System.FilePath := sysroot / "bin" / "clang"
  let clangCmd ←
    if (← sysClang.pathExists) then pure sysClang.toString
    else if (← tcClang.pathExists) then pure tcClang.toString
    else pure "clang"
  let extraIncArgs : Array String :=
    if clangCmd == tcClang.toString then #[s!"-isystem{clangIncDir}"] else #[]

  let isDarwinHost := (System.Platform.target.splitOn "darwin").length > 1 || (System.Platform.target.splitOn "apple").length > 1
  -- Apple clang on arm64 rejects `-march=native`; use `-mcpu=native` there.
  let nativeTuneFlag := if isDarwinHost && hostArch == .arm64 then "-mcpu=native" else "-march=native"
  let clangEmitOut ← IO.Process.output {
    cmd  := clangCmd
    args := #["-S", "-emit-llvm", optLevel, "-Xclang", "-disable-llvm-passes", "-DNDEBUG", nativeTuneFlag, s!"-I{incDir}", s!"-I{runtimeDir}"] ++ extraIncArgs ++ #[cPath, "-o", rawLlPath]
  }
  if clangEmitOut.exitCode != 0 then
    throw <| IO.userError s!"clang -emit-llvm failed:\n{clangEmitOut.stderr}"

  let intrDecls := optMod.decls.filter fun d =>
    ["l_clmul64Hi", "l_clmul64", "l_gf2Affine", "l_eor3"].any fun s => (d.name.splitOn s).length > 1
  if !intrDecls.isEmpty then
    let intrPath := s!"{outBin}.intr.ll"
    IO.FS.writeFile intrPath ((LeanNative.Backend.LLVM.emitLLVMOptimized { optMod with decls := intrDecls } hostArch).replace ") #0 {" ") alwaysinline #0 {")
    if (← (System.FilePath.mk "/usr/lib/llvm-18/bin/llvm-link").pathExists) then
      discard <| IO.Process.output { cmd := "/usr/lib/llvm-18/bin/llvm-link", args := #["-S", rawLlPath, s!"--override={intrPath}", "-o", rawLlPath] }
    else
      discard <| IO.Process.output { cmd := "python3", args := #[cOptPath, "--override-ll", rawLlPath, intrPath, rawLlPath] }

  let optBin : System.FilePath := "/usr/lib/llvm-18/bin/opt"
  let hasOptBin ← optBin.pathExists
  let runOptPass (inLl outLl : String) : IO Unit := do
    let mut optExit? : Option UInt32 := none
    let mut optErr : String := ""
    if hasOptBin then
      try
        let out ← IO.Process.output {
          cmd  := optBin.toString
          args := #["-S", "-passes=default<O3>,loop-vectorize,slp-vectorizer", "-vectorize-loops", "-vectorize-slp", inLl, "-o", outLl]
        }
        optExit? := some out.exitCode
        optErr := out.stderr
      catch e =>
        optErr := e.toString
    if hasOptBin && optExit? == some 0 then
      return ()
    let mut clangExit? : Option UInt32 := none
    let mut clangErr : String := optErr
    try
      let clangIrOut ← IO.Process.output {
        cmd  := clangCmd
        args := #["-x", "ir", optLevel, "-S", "-emit-llvm", "-Wno-override-module", inLl, "-o", outLl]
      }
      clangExit? := some clangIrOut.exitCode
      if clangIrOut.exitCode != 0 then
        clangErr := if optErr.isEmpty then clangIrOut.stderr else s!"{optErr}\n{clangIrOut.stderr}"
    catch e =>
      clangErr := if optErr.isEmpty then e.toString else s!"{optErr}\n{e.toString}"
    match checkOptPassOutcome hasOptBin optExit? clangExit? clangErr with
    | .ok _ => return ()
    | .error msg => throw <| IO.userError msg
  runOptPass rawLlPath optLlPath
  runOptPass lnirLlPath lnirOptLlPath

  let isDarwin := isDarwinHost
  -- H3.4 (Slice 42, C8): clean ELF linking via `objcopy --weaken-symbols` (no duplicate-definition override flag)!
  -- Compile stock & LNIR `.ll` to `.o`, extract strong `T` symbols defined by LNIR `.o`,
  -- weaken those symbols in stock `.o` via `objcopy --weaken-symbols`, then link cleanly.
  let linkInputs : Array String ← do
    if isDarwin then
      pure #[optLlPath, runtimePath]
    else
      let stockObjPath := s!"{outBin}.stock.o"
      let lnirObjPath := s!"{outBin}.lnir.o"
      let symsPath := s!"{outBin}.lnir.syms"
      let c1 ← IO.Process.output { cmd := clangCmd, args := #["-c", optLevel, "-Wno-override-module", optLlPath, "-o", stockObjPath] }
      if c1.exitCode != 0 then
        throw <| IO.userError s!"clang -c stock IR failed:\n{c1.stderr}"
      let c2 ← IO.Process.output { cmd := clangCmd, args := #["-c", optLevel, "-Wno-override-module", lnirOptLlPath, "-o", lnirObjPath] }
      if c2.exitCode != 0 then
        throw <| IO.userError s!"clang -c LNIR IR failed:\n{c2.stderr}"
      let nmOut ← IO.Process.output { cmd := "nm", args := #["--defined-only", lnirObjPath] }
      if nmOut.exitCode != 0 then
        throw <| IO.userError s!"nm on LNIR object failed:\n{nmOut.stderr}"
      let mut lnirSyms : Array String := #[]
      for line in nmOut.stdout.splitOn "\n" do
        let parts := (line.splitOn " ").filter (!·.isEmpty)
        match parts with
        | [_, "T", sym] => lnirSyms := lnirSyms.push sym
        | _ => pure ()
      if !lnirSyms.isEmpty then
        IO.FS.writeFile symsPath (String.intercalate "\n" lnirSyms.toList ++ "\n")
        let oc ← IO.Process.output { cmd := "objcopy", args := #[s!"--weaken-symbols={symsPath}", stockObjPath] }
        if oc.exitCode != 0 then
          throw <| IO.userError s!"objcopy --weaken-symbols failed:\n{oc.stderr}"
      pure #[stockObjPath, lnirObjPath, runtimePath]
  let sysLibDir := (sysroot / "lib").toString
  let hasStaticLeanRt ← ((sysroot / "lib" / "lean" / "libleanrt.a").pathExists)
  let hasStaticInit ← ((sysroot / "lib" / "lean" / "libInit.a").pathExists)
  let hasStaticStd ← ((sysroot / "lib" / "lean" / "libStd.a").pathExists)
  let forceDynamic := cliArgs.contains "--dynamic-runtime"
  let forceStandalone := cliArgs.contains "--standalone"
  let useStandaloneStatic ← match resolveStandaloneLinkMode isDarwin forceStandalone forceDynamic hasStaticLeanRt hasStaticInit with
    | .ok mode => pure mode
    | .error msg => throw <| IO.userError msg
  let runtimeLinkFlags : Array String ← do
    if useStandaloneStatic then
      let leanLibDir := sysroot / "lib" / "lean"
      let mut leanArchives := #[(leanLibDir / "libInit.a").toString]
      if hasStaticStd then leanArchives := leanArchives.push (leanLibDir / "libStd.a").toString
      leanArchives := leanArchives.push (leanLibDir / "libleanrt.a").toString
      if (← (leanLibDir / "libleancpp.a").pathExists) then
        leanArchives := leanArchives.push (leanLibDir / "libleancpp.a").toString
      let mut extStatic := #[]
      for cand in #["libgmp.a", "libunwind.a", "libuv.a", "libc++.a", "libc++abi.a"] do
        if (← (sysroot / "lib" / cand).pathExists) then
          extStatic := extStatic.push (sysroot / "lib" / cand).toString
      pure (#[s!"-L{libDir}", s!"-L{sysLibDir}", "-Wl,--gc-sections", "-Wl,--start-group"] ++
        leanArchives ++ extStatic ++ #["-Wl,--end-group", "-lm", "-lpthread", "-ldl", "-lrt"])
    else
      pure #[s!"-L{libDir}", "-lleanshared", s!"-Wl,-rpath,{libDir}", "-lm", "-lpthread", "-ldl"]
  let mut linkOut ← IO.Process.output {
    cmd  := clangCmd
    args := #[optLevel, "-DNDEBUG", nativeTuneFlag, "-Wno-override-module", s!"-I{incDir}", s!"-I{runtimeDir}"] ++
      extraIncArgs ++ linkInputs ++ runtimeLinkFlags ++ #["-o", outBin]
  }
  if linkOut.exitCode != 0 && useStandaloneStatic && !cliArgs.contains "--standalone" then
    linkOut ← IO.Process.output {
      cmd  := clangCmd
      args := #[optLevel, "-DNDEBUG", nativeTuneFlag, "-Wno-override-module", s!"-I{incDir}", s!"-I{runtimeDir}"] ++
        extraIncArgs ++ linkInputs ++ #[s!"-L{libDir}", "-lleanshared", s!"-Wl,-rpath,{libDir}", "-lm", "-lpthread", "-ldl", "-o", outBin]
    }
  if linkOut.exitCode != 0 then
    throw <| IO.userError s!"clang native link failed:\n{linkOut.stderr}"

  return (optMod, lnirLlPath)

abbrev buildExecutableFromLeanFile := buildNativeExecutable

abbrev collatzStepsDecl : LNIRDecl := LeanNative.IR.Codec.collatzStepsDecl
abbrev tupleAccumSumDecl : LNIRDecl := LeanNative.IR.Codec.tupleAccumSumDecl
abbrev sarrayScaleBiasDecl : LNIRDecl := LeanNative.IR.Codec.sarrayScaleBiasDecl
abbrev dotProductU64Decl : LNIRDecl := LeanNative.IR.Codec.dotProductU64Decl
abbrev saxpyKernelDecl : LNIRDecl := LeanNative.IR.Codec.saxpyKernelDecl
abbrev matmulTiledU64Decl : LNIRDecl := LeanNative.IR.Codec.matmulTiledU64Decl
abbrev mkCollatzStepsDecl : LNIRDecl := LeanNative.IR.Codec.collatzStepsDecl
abbrev mkTupleAccumSumDecl : LNIRDecl := LeanNative.IR.Codec.tupleAccumSumDecl
abbrev mkSArrayScaleBiasDecl : LNIRDecl := LeanNative.IR.Codec.sarrayScaleBiasDecl
abbrev mkDotProductU64Decl : LNIRDecl := LeanNative.IR.Codec.dotProductU64Decl
abbrev mkSaxpyKernelDecl : LNIRDecl := LeanNative.IR.Codec.saxpyKernelDecl
abbrev mkMatmulTiledU64Decl : LNIRDecl := LeanNative.IR.Codec.matmulTiledU64Decl
abbrev mkEvmErc20TransferU256Decl : LNIRDecl := LeanNative.IR.evmErc20TransferU256Decl
abbrev mkEvmMulDivWadU256Decl : LNIRDecl := LeanNative.IR.evmMuldivWadU256Decl
abbrev mkCanonicalBenchmarkModule : LNIRModule := LeanNative.IR.Codec.mkCanonicalBenchmarkModule

end LeanNative.IR
