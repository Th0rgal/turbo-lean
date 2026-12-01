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

private def h31RelPath : System.FilePath :=
  System.FilePath.mk "verification" / "h31-recursive-corpus" / "H31Rec.lean"

/-- Exact mirror of `verification/h31-recursive-corpus/H31Rec.lean` for sandboxed
`turbo-lean ci-verify` builds (`bwrap` mounts only `lean/` and `/tmp`, not `verification/`).
Whenever the repo file is mounted, `withCorpusPath` asserts byte-for-byte equality. -/
private def h31RecCorpusSrc : String :=
  "namespace H31Rec

/-! List-shaped ADT -/
inductive L where
  | nil
  | cons (h : UInt64) (t : L)

@[noinline] def lSum : L → UInt64
  | .nil => 0
  | .cons h t => h + lSum t

@[noinline] def lLen : L → UInt64
  | .nil => 0
  | .cons _ t => 1 + lLen t

@[noinline] def lInc : L → L
  | .nil => .nil
  | .cons h t => .cons (h + 1) (lInc t)

@[noinline] def lBumpHead : L → L
  | .nil => .nil
  | .cons h t => .cons (h * 2) t

@[noinline] def lPush (x : UInt64) (l : L) : L := .cons x l

@[noinline] def lTail : L → L
  | .nil => .nil
  | .cons _ t => t

@[noinline] def lMax : L → UInt64
  | .nil => 0
  | .cons h t => let m := lMax t; if h > m then h else m

@[noinline] def lDouble : L → L
  | .nil => .nil
  | .cons h t => .cons h (.cons h (lDouble t))

/-! Binary tree -/
inductive T where
  | leaf
  | node (l : T) (v : UInt64) (r : T)

@[noinline] def tSum : T → UInt64
  | .leaf => 0
  | .node l v r => tSum l + v + tSum r

@[noinline] def tSize : T → UInt64
  | .leaf => 0
  | .node l _ r => tSize l + 1 + tSize r

@[noinline] def tMirror : T → T
  | .leaf => .leaf
  | .node l v r => .node (tMirror r) v (tMirror l)

@[noinline] def tIncr : T → T
  | .leaf => .leaf
  | .node l v r => .node (tIncr l) (v + 3) (tIncr r)

@[noinline] def tLeftmost : T → UInt64
  | .leaf => 0
  | .node .leaf v _ => v
  | .node l _ _ => tLeftmost l

/-! ConLeche.Expr-style ADT -/
inductive E where
  | lit (n : UInt64)
  | var (i : UInt64)
  | add (a b : E)
  | mul (a b : E)
  | neg (a : E)

@[noinline] def eEval (x : UInt64) : E → UInt64
  | .lit n => n
  | .var _ => x
  | .add a b => eEval x a + eEval x b
  | .mul a b => eEval x a * eEval x b
  | .neg a => 0 - eEval x a

@[noinline] def eSimp : E → E
  | .add (.lit 0) b => eSimp b
  | .mul (.lit 1) b => eSimp b
  | .add a b => .add (eSimp a) (eSimp b)
  | .mul a b => .mul (eSimp a) (eSimp b)
  | .neg a => .neg (eSimp a)
  | e => e

@[noinline] def eDepth : E → UInt64
  | .lit _ | .var _ => 1
  | .add a b | .mul a b => 1 + (let da := eDepth a; let db := eDepth b; if da > db then da else db)
  | .neg a => 1 + eDepth a

@[noinline] def eSwap : E → E
  | .add a b => .add (eSwap b) (eSwap a)
  | .mul a b => .mul (eSwap b) (eSwap a)
  | .neg a => .neg (eSwap a)
  | e => e

/-! Mutual inductive -/
mutual
inductive Ev where
  | zero
  | succ (o : Od)
inductive Od where
  | one
  | succ (e : Ev)
end

mutual
@[noinline] def evVal : Ev → UInt64
  | .zero => 0
  | .succ o => 1 + odVal o
@[noinline] def odVal : Od → UInt64
  | .one => 1
  | .succ e => 1 + evVal e
end


end H31Rec
"

/-- Locate `verification/h31-recursive-corpus/H31Rec.lean` relative to `cwd` or any ancestor
of `srcFile` (up to 6 parent hops). Returns `none` when `verification/` is outside the sandbox. -/
def findRepoCorpusPath (srcFile : String) : IO (Option String) := do
  for p in ["../verification/h31-recursive-corpus/H31Rec.lean",
            "verification/h31-recursive-corpus/H31Rec.lean"] do
    if ← System.FilePath.pathExists p then return some p
  let mut cur : System.FilePath := (System.FilePath.mk srcFile).normalize
  for _ in [:6] do
    let some parent := cur.parent | break
    let cand := parent / h31RelPath
    if ← cand.pathExists then return some cand.toString
    cur := parent
  return none

/-- Run `k` on the repo `H31Rec.lean` (checking mirror parity) or a `/tmp` mirror inside `bwrap`. -/
def withCorpusPath {α : Type} (srcFile : String) (k : String → IO α) : IO α := do
  if let some p ← findRepoCorpusPath srcFile then
    let diskSrc ← IO.FS.readFile p
    if diskSrc != h31RecCorpusSrc then
      throw <| IO.userError s!"H31Rec.lean mirror drifted from {p}"
    k p
  else
    let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
    let tmpPath := s!"{tmpBase}/h31-rec-corpus-{← IO.monoMsNow}.lean"
    IO.FS.writeFile tmpPath h31RecCorpusSrc
    try
      k tmpPath
    finally
      IO.FS.removeFile tmpPath

#eval show Lean.CoreM Unit from do
  let srcFile ← Lean.getFileName
  withCorpusPath srcFile fun path => do
    let rep ← runDifferentialOnSourceFile path
    IO.println rep.formatSummary
    if rep.mismatchCount != 0 || rep.comparedCount < 15 || exitStatusForReports [rep] != 0 then
      throw <| IO.userError
        s!"H3.1 recursive corpus: compared={rep.comparedCount} mismatch={rep.mismatchCount}"
    let mut survivors : List String := []
    for fault in [TestOnlyFaultHook.droppedInc, .doubleDec, .wrongCtorTag] do
      let killRep ← runDifferentialOnSourceFileWithFault path none .x86_64 4096 fault
      IO.println s!"[h31-kill] {repr fault} mismatch_count={killRep.mismatchCount}"
      if killRep.mismatchCount == 0 || exitStatusForReports [killRep] == 0 then
        survivors := survivors ++ [s!"{repr fault}"]
    if !survivors.isEmpty then
      throw <| IO.userError s!"H3.1 mutants survived: {survivors}"

end LeanNative.Tests.H31RecursiveCorpusTests
