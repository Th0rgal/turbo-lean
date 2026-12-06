/-!
# H3.4 (Slice 41, C9) Pure `BuildExe` Helpers (Hermetic Runtime Path & Fail-Closed `-O3`)

Pure, dependency-free helpers shared between `LeanNative.Driver.BuildExe` and
`LeanNative.Proofs.H3.ClosureMfunLiteralsBridge` so proof auditing does not transitively import
the full `BuildExe` driver module.
-/

namespace LeanNative.IR

/-- H3.4 (Slice 41, C9): hermetic candidate locations for the generated Lean runtime C shim
    `crates/turbo-lean/runtime/lean_native_rt.c` (zero hardcoded job paths). -/
def runtimeShimCandidatePaths (envOverride? : Option String := none) : List String :=
  let envList := match envOverride? with
    | some p => if p.isEmpty then [] else [p]
    | none => []
  envList ++ [
    "crates/turbo-lean/runtime/lean_native_rt.c",
    "../crates/turbo-lean/runtime/lean_native_rt.c",
    "../../crates/turbo-lean/runtime/lean_native_rt.c"
  ]

/-- H3.4 (Slice 41, C9): select the first existing runtime C shim path or fail closed. -/
def resolveRuntimeShimPath (candidates : List (String × Bool)) : Except String String :=
  match candidates.find? Prod.snd with
  | some (p, _) => .ok p
  | none =>
    .error "[lean-native] build-exe: missing runtime shim `crates/turbo-lean/runtime/lean_native_rt.c`"

/-- H3.4 (Slice 41, C9): fail-closed outcome check for the `-O3` LLVM optimization pass.
    Refuses to silently fall back to unoptimized IR when both `opt` and `clang -x ir -O3` fail. -/
def checkOptPassOutcome (hasOptBin : Bool) (optExit? : Option UInt32)
    (clangExit? : Option UInt32) (stderr : String) : Except String String :=
  if hasOptBin && optExit? == some 0 then
    .ok "opt"
  else if clangExit? == some 0 then
    .ok "clang-O3"
  else
    .error s!"[lean-native] build-exe: LLVM -O3 optimization pass failed (refusing silent unoptimized fallback): {stderr}"

end LeanNative.IR
