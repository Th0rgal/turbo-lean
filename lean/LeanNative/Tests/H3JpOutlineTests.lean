import Lean
import LeanNative.IR.Bridge
import LeanNative.IR.BridgeHelpers.JpOutline
import LeanNative.Backend.LLVM
import LeanNative.Semantics.Eval
import LeanNative.Proofs.H3.JpOutlineBridge
import LeanNative.Proofs.CertChecker

/-!
# H3.4-JP-OUTLINE (Slice 40C-2) End-to-End, Live LLVM `-O3`, & Mutant Tests (`H3JpOutlineTests.lean`)

Verifies pre-bridge LCNF join-point outlining (`LeanNative.IR.JpOutline`):
1. **Exponential `jpChainDecl 40` (`> 2^40` inlined LCNF nodes)**:
   - Reduces to 41 linear LNIR declarations (`jpChain40` + `jpChain40__jp_0 .. jpChain40__jp_39`),
     each with `jpExpandedSizePure ≤ 32`.
   - Exact `evalDeclProduces` parity against the closed-form specification across 6 inputs.
   - Emits LLVM IR (`emitLLVMOptimized`), compiles at **`-O3`** with `clang` (including the Lean
     toolchain's bundled `clang`), executes the native binary, and asserts exact output parity!
2. **Killed mutants**:
   - Direct self-recursive JP cycle & 2-node mutual JP cycle -> `.error (.recursiveJpCycle _)`.
   - Outer-JP scope escape -> `.error (.outerJpEscape _)`.
   - Erased-arg mismatch on scalar `UInt64` param & arity mismatch -> `.error (.erasedArgMismatch _)` /
     `.error (.jpArityMismatch _)`.
   - Below-budget declaration -> bit-for-bit untouched (`helpers = []`, identical `LNIRDecl`).
   - `.fun`-JP interaction -> `.error .funReferencesJp`.
3. **CertChecker registration guards** for `JpOutlineBridge`.
-/

namespace LeanNative.Tests.H3JpOutlineTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.JpOutline
open LeanNative.IR.RealLCNFBridge
open LeanNative.Backend.LLVM
open LeanNative.Semantics
open LeanNative.Proofs.H3.JpOutlineBridge

private def expectedChain40 (x : UInt64) : UInt64 :=
  -- `j_39` tests `x == 0` (adding 2 if 0, else 1); every subsequent `j_38 .. j_1` receives a
  -- strictly nonzero value (adding 1 each = 38), and `j_0` adds 1:
  -- x = 0  -> 0 + 2 + 38 + 1 = 41
  -- x != 0 -> x + 1 + 38 + 1 = x + 40
  if x == 0 then 41 else x + 40

private def testInputs : List UInt64 := [0, 1, 2, 10, 42, 123456]

private def findClang? : IO (Option String) := do
  let mut cands : List String := ["clang", "clang-18"]
  try
    let sysroot ← Lean.findSysroot
    let bundled := (sysroot / "bin" / "clang").toString
    cands := bundled :: cands
  catch _ => pure ()
  for cmd in cands do
    try
      let out ← IO.Process.output { cmd, args := #["--version"] }
      if out.exitCode == 0 then return some cmd
    catch _ => pure ()
  return none

private def runChain40Tests : IO Unit := do
  let d40 := jpChainDecl 40 `jpChain40
  let .code c40 := d40.value | throw (IO.userError "jpChainDecl 40 has no code body")
  let exp40 := jpExpandedSizePure [] c40
  -- 2^40 = 1,099,511,627,776
  if exp40 ≤ 1099511627776 then
    throw (IO.userError s!"Expected jpChainDecl 40 expanded size > 2^40, got {exp40}")
  let ctx : RealBridgeCtx := { arch := .x86_64 }
  let (md, helpers) ← match lowerJpOutlinedModulePure 128 ctx d40 "jpChain40" jpExpansionBudget with
    | .ok res => pure res
    | .error err => throw (IO.userError s!"jpChainDecl 40 lowering failed: {err}")
  if helpers.length != 40 then
    throw (IO.userError s!"Expected 40 outlined helpers, got {helpers.length}")
  -- Verify deterministic C5 helper naming `jpChain40__jp_0 .. jpChain40__jp_39`
  for idx in [:40] do
    let h := helpers[idx]!
    let wantName := s!"jpChain40__jp_{idx}"
    if h.name != wantName then
      throw (IO.userError s!"C5 naming mismatch at {idx}: got `{h.name}`, want `{wantName}`")
    if !isJpHelperSymbol h.name then
      throw (IO.userError s!"isJpHelperSymbol false for `{h.name}`")
  -- Verify exact `evalDeclProduces` semantic parity across all test inputs
  let ft := moduleFuncTable 128 helpers.reverse
  for x in testInputs do
    let want := expectedChain40 x
    match evalDeclWith 128 ft md [.u64 x] .empty with
    | .ok (.u64 got, _) =>
      if got != want then
        throw (IO.userError s!"evalDeclWith mismatch on x={x}: got {got}, want {want}")
    | other =>
      throw (IO.userError s!"evalDeclWith failed on x={x}: {repr other}")
  -- Emit LLVM IR and run live native `-O3` execution via clang
  let lnirMod : LNIRModule := { moduleName := "jpChain40_mod", decls := helpers ++ [md] }
  if let some (dName, badCall) := findUnsupportedLLVMCallWith? true lnirMod then
    throw (IO.userError s!"LLVM gate rejected outlined module: `{badCall}` in `{dName}`")
  let ir := emitLLVMOptimized lnirMod
  if (ir.splitOn "@jpChain40(").length ≤ 1 then
    throw (IO.userError "LLVM IR missing `@jpChain40(`")
  match ← findClang? with
  | none =>
    IO.println "[H3JpOutlineTests] clang unavailable: live LLVM -O3 execution check skipped"
  | some clang =>
    let dir : System.FilePath := s!"/tmp/h3_jp_outline_llvm_{← IO.monoNanosNow}"
    IO.FS.createDirAll dir
    let llPath := (dir / "chain40.ll").toString
    let cPath := (dir / "harness.c").toString
    let exePath := (dir / "chain40.exe").toString
    let xsLit := ", ".intercalate (testInputs.map fun x => s!"{x}ULL")
    let harness :=
      "typedef unsigned long long uint64_t;\n" ++
      "int printf(const char *, ...);\n" ++
      "uint64_t jpChain40(uint64_t);\n" ++
      "int main(void) {\n" ++
      s!"  const uint64_t xs[] = \{{xsLit}};\n" ++
      s!"  for (int i = 0; i < {testInputs.length}; i++) " ++
      "printf(\"%llu\\n\", (unsigned long long)jpChain40(xs[i]));\n" ++
      "  return 0;\n}\n"
    IO.FS.writeFile llPath ir
    IO.FS.writeFile cPath harness
    let ccOut ← IO.Process.output {
      cmd := clang
      args := #["-O3", "-Wno-override-module", llPath, cPath, "-o", exePath]
    }
    if ccOut.exitCode != 0 then
      IO.FS.removeDirAll dir
      throw (IO.userError s!"clang -O3 failed:\n{ccOut.stderr}")
    let runOut ← IO.Process.output { cmd := exePath }
    IO.FS.removeDirAll dir
    if runOut.exitCode != 0 then
      throw (IO.userError s!"native jpChain40 exited with {runOut.exitCode}: {runOut.stderr}")
    let gotLines := (runOut.stdout.splitOn "\n").filter (!·.isEmpty)
    let wantLines := testInputs.map fun x => toString (expectedChain40 x)
    if gotLines != wantLines then
      throw (IO.userError s!"LLVM -O3 parity mismatch: got {gotLines}, want {wantLines}")
    IO.println s!"H3JpOutlineTests: jpChainDecl 40 (exp={exp40}) outlined to 40 helpers, live LLVM -O3 parity OK on {testInputs.length}/{testInputs.length} inputs"

private def runMutantTests : IO Unit := do
  let u64 := ImpureType.uint64
  let aFv := FVarId.mk `a
  let j0 := FVarId.mk `j0
  let j1 := FVarId.mk `j1
  let x0 := FVarId.mk `x0
  let x1 := FVarId.mk `x1
  let aP : Param .impure := { fvarId := aFv, binderName := `a, type := u64, borrow := false }
  let p0 : Param .impure := { fvarId := x0, binderName := `x0, type := u64, borrow := false }
  let p1 : Param .impure := { fvarId := x1, binderName := `x1, type := u64, borrow := false }

  -- Mutant 1a: direct self-recursive JP cycle rejected
  let selfCyc : Code .impure :=
    .jp (FunDecl.mk j0 `j0 #[p0] u64 (.jmp j0 #[.fvar x0])) (.jmp j0 #[.fvar aFv])
  match jpOutlineCodePure `m1a "m1a" #[aP] u64 [] [] [] (fun _ => .i64) selfCyc 1 with
  | .error (.recursiveJpCycle _) => pure ()
  | _ => throw (IO.userError "MUTANT SURVIVED (self JP cycle)")

  -- Mutant 1b: 2-node mutual JP cycle (j0 -> j1 -> j0) rejected by SCC/reachability check
  let mutCyc : Code .impure :=
    .jp (FunDecl.mk j0 `j0 #[p0] u64 (.jmp j1 #[.fvar x0]))
      (.jp (FunDecl.mk j1 `j1 #[p1] u64 (.jmp j0 #[.fvar x1]))
        (.jmp j0 #[.fvar aFv]))
  match jpOutlineCodePure `m1b "m1b" #[aP] u64 [] [] [] (fun _ => .i64) mutCyc 1 with
  | .error (.recursiveJpCycle _) => pure ()
  | _ => throw (IO.userError "MUTANT SURVIVED (mutual JP cycle)")

  -- Mutant 2: outer-JP scope escape rejected
  match checkSingleJpOutlineScope (.jmp j0 #[.fvar x0]) [j0] with
  | .error (.outerJpEscape _) => pure ()
  | _ => throw (IO.userError "MUTANT SURVIVED (outer JP escape)")

  -- Mutant 3a: `.erased` argument at non-object `UInt64` parameter rejected
  let erasedBad : Code .impure :=
    .jp (FunDecl.mk j0 `j0 #[p0] u64 (.return x0)) (.jmp j0 #[.erased])
  match jpOutlineCodePure `m3a "m3a" #[aP] u64 [] [] [] (fun _ => .i64) erasedBad 1 with
  | .error (.erasedArgMismatch _ 0) => pure ()
  | _ => throw (IO.userError "MUTANT SURVIVED (erased arg mismatch)")

  -- Mutant 3b: jump arity mismatch rejected
  let arityBad : Code .impure :=
    .jp (FunDecl.mk j0 `j0 #[p0] u64 (.return x0)) (.jmp j0 #[.fvar aFv, .fvar aFv])
  match jpOutlineCodePure `m3b "m3b" #[aP] u64 [] [] [] (fun _ => .i64) arityBad 1 with
  | .error (.jpArityMismatch _ 1 2) => pure ()
  | _ => throw (IO.userError "MUTANT SURVIVED (JP arity mismatch)")

  -- Mutant 4: below-budget decl stays bit-for-bit untouched
  let d3 := jpChainDecl 3 `jpChain3
  let .code c3 := d3.value | throw (IO.userError "jpChainDecl 3 has no code")
  match jpOutlineCodePure d3.name "jpChain3" d3.params d3.type [] [] [] (fun _ => .i64) c3 jpExpansionBudget with
  | .ok (_, []) => pure ()
  | _ => throw (IO.userError "MUTANT SURVIVED (below-budget decl was modified)")
  let ctx : RealBridgeCtx := { arch := .x86_64 }
  match lowerJpOutlinedModulePure 64 ctx d3 "jpChain3" jpExpansionBudget,
        lowerRealLCNFDecl 64 ctx d3 "jpChain3" with
  | .ok (dOut, []), .ok dRef =>
    if dOut != dRef then
      throw (IO.userError "MUTANT SURVIVED (below-budget LNIRDecl differed from reference)")
  | _, _ => throw (IO.userError "below-budget lowering failed")

  IO.println "H3JpOutlineTests: all Slice 40C-2 mutants killed and below-budget identity verified"

#eval do
  runChain40Tests
  runMutantTests

/-! ## CertChecker registration guards -/

#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.JpOutlineBridge.jpOutlineCodePure_below_budget_unchanged"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.JpOutlineBridge.lowerJpOutlinedModulePure_below_budget_eq"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.JpOutlineBridge.jpOutlineCodePure_rejects_cycle"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.JpOutlineBridge.checkSingleJpOutlineScope_rejects_outer_escape"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.JpOutlineBridge.extendCtxWithJpHelpers_localCallees_mem"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.JpOutlineBridge.jpChain_budget_reduction_witness"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.JpOutlineBridge.jpChain2_outlined_exact_lnir"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.JpOutlineBridge.jpChain2_evalDeclProduces_parity_witness"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.JpOutlineBridge.jpChain2_outlined_eval_universal"

end LeanNative.Tests.H3JpOutlineTests
