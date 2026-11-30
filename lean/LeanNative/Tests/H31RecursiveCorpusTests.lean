import Lean
import LeanNative.Driver.EvalLCNFCLI

/-!
# H3.1 Slice 1: recursive / mutual heap ADTs on the real expanded LCNF path

`verification/h31-recursive-corpus/H31Rec.lean` (a list, a binary tree, a `ConLeche.Expr`-style
ADT and a mutual inductive) is run through `eval-lcnf` against Lean's compiled-IR and
kernel-reduction references:
1. Parity: at least 15 recursive declarations compared, `mismatch_count == 0`.
2. Killing mutants (`TestOnlyFaultHook`, unreachable from CLI flags): a dropped `inc`, a doubled
   `dec` (double release / use-after-free) and a wrong constructor tag each give `mismatch_count > 0`
   and a non-zero exit status.
-/

namespace LeanNative.Tests.H31RecursiveCorpusTests

open LeanNative.Driver.EvalLCNFCLI

def corpusPath : IO String := do
  for p in ["../verification/h31-recursive-corpus/H31Rec.lean",
            "verification/h31-recursive-corpus/H31Rec.lean"] do
    if ← System.FilePath.pathExists p then return p
  throw <| IO.userError "H31Rec.lean corpus not found"

#eval show IO Unit from do
  let path ← corpusPath
  let rep ← runDifferentialOnSourceFile path
  IO.println rep.formatSummary
  if rep.mismatchCount != 0 || rep.comparedCount < 15 || exitStatusForReports [rep] != 0 then
    throw <| IO.userError s!"H3.1 recursive corpus: compared={rep.comparedCount} mismatch={rep.mismatchCount}"
  let mut survivors : List String := []
  for fault in [TestOnlyFaultHook.droppedInc, .doubleDec, .wrongCtorTag] do
    let killRep ← runDifferentialOnSourceFileWithFault path none .x86_64 4096 fault
    IO.println s!"[h31-kill] {repr fault} mismatch_count={killRep.mismatchCount}"
    if killRep.mismatchCount == 0 || exitStatusForReports [killRep] == 0 then
      survivors := survivors ++ [s!"{repr fault}"]
  if !survivors.isEmpty then
    throw <| IO.userError s!"H3.1 mutants survived: {survivors}"

end LeanNative.Tests.H31RecursiveCorpusTests
