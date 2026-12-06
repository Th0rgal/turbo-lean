import LeanNative.Runtime.IOLowering
import LeanNative.Proofs.H3.IOSoundness

/-!
# H3.3-IO2 corpus (`tests/h3/io_error.lean`)

Fourteen `main` bodies covering `EST.Out.error`, `throw (IO.userError s)`, `try … catch`,
and the process exit of the C `main` Lean v4.36.0 emits (`Lean/Compiler/LCNF/EmitC.lean:1136-1150`):
`EST.Out.ok ()` from `main : IO Unit` exits `0`; `EST.Out.ok c` from `main : IO UInt32` exits `c`;
`EST.Out.error` exits `1` after `lean_io_result_show_error` appends exactly one line,
`"uncaught exception: " ++ s`, to stderr.

Each `def` is one declaration. `isMainExit` checks a body twice: the reference `evalIOMain`
must give the expected `IOMainExit` and stderr, and the lowered `main` (`lowerIOMain`) must
return the same exit code (`IOMainExit.code`) and leave the same `IOWorld`.
-/

namespace LeanNative.Tests.H3.IOError

open LeanNative.Runtime LeanNative.Semantics LeanNative.Proofs.H3.IO

def worldEq (got : Except UBError IOWorld) (expect : IOWorld) : Bool :=
  match got with
  | .ok w => w == expect
  | .error _ => false

/-- `act` run as `main` from `w` exits with `exit`, and stderr ends as `exit.stderrLines prior`
    (`prior` = lines the body itself wrote to stderr), in both `evalIOMain` and the lowered `main`. -/
def isMainExit (bound : Nat) (w : IOWorld) (act : IOAction) (exit : IOMainExit)
    (prior : List String := []) : Bool :=
  match evalIOMain IOSrcEnv.empty w act with
  | .ok (exit', w') =>
    exit' == exit && w'.stderr == exit.stderrLines prior &&
      match evalCodeRt ioRuntimeTableFull 32 VarEnv.empty (heapWithIOWorld w) (lowerIOMain bound act) with
      | .ok (v, st') => v == .u64 exit.code.toUInt64 && worldEq (readIOWorld st') w'
      | .error _ => false
  | .error _ => false

/-! ## The fourteen declarations. -/

def throwBare : IOAction := .bind 0 (.pureStr "boom") (.throwUser 0)

def throwAfterStdout : IOAction :=
  .bind 0 (.pureStr "hi")
    (.bind 1 (.putStr .stdout 0)
      (.bind 2 (.pureStr "nope") (.throwUser 2)))

def throwStderrThenError : IOAction :=
  .bind 0 (.pureStr "warn")
    (.bind 1 (.putStr .stderr 0)
      (.bind 2 (.pureStr "fail") (.throwUser 2)))

def caughtAndPrinted : IOAction :=
  .tryCatch 0
    (.bind 1 (.pureStr "boom") (.throwUser 1))
    (.bind 2 (.errMessage 0) (.putStr .stderr 2))

def caughtAndSwallowed : IOAction :=
  .tryCatch 0 (.bind 1 (.pureStr "boom") (.throwUser 1)) (.pureUnit)

def catchThenRethrow : IOAction :=
  .tryCatch 0
    (.bind 1 (.pureStr "disk full") (.throwUser 1))
    (.bind 2 (.showError 0) (.throwErr 0))

def catchReplacesPayload : IOAction :=
  .tryCatch 0
    (.bind 1 (.pureStr "first") (.throwUser 1))
    (.bind 2 (.pureStr "second") (.throwUser 2))

def nestedCatch : IOAction :=
  .tryCatch 0
    (.tryCatch 1
      (.bind 2 (.pureStr "inner") (.throwUser 2))
      (.bind 3 (.pureStr "outer") (.throwUser 3)))
    (.pureU32 7)

def iteThrows : IOAction :=
  .bind 0 (.pureBool false)
    (.ite 0 (.pureUnit) (.bind 1 (.pureStr "no") (.throwUser 1)))

def iteCaught : IOAction :=
  .tryCatch 0
    (.bind 1 (.pureBool false)
      (.ite 1 (.pureUnit) (.bind 2 (.pureStr "no") (.throwUser 2))))
    (.bind 3 (.errMessage 0) (.bind 4 (.pureStr "recovered") (.putStr .stdout 4)))

def bindShortCircuit : IOAction :=
  .bind 0 (.pureStr "before")
    (.bind 1 (.putStr .stdout 0)
      (.bind 2 (.pureStr "fatal")
        (.bind 3 (.throwUser 2) (.putStr .stdout 2))))

def uncaughtNonAscii : IOAction := .bind 0 (.pureStr "err: café ☕") (.throwUser 0)

def exitCodeThree : IOAction := .pureU32 3

def caughtExitCode : IOAction :=
  .tryCatch 0
    (.bind 1 (.pureStr "boom") (.throwUser 1))
    (.bind 2 (.errMessage 0) (.bind 3 (.putStr .stderr 2) (.pureU32 42)))

/-! ## Exit code 1, message on stderr. -/

#guard isMainExit 8 IOWorld.empty throwBare (.error "boom")
#guard isMainExit 8 IOWorld.empty throwAfterStdout (.error "nope")
#guard isMainExit 8 IOWorld.empty throwStderrThenError (.error "fail") ["warn"]
#guard isMainExit 8 IOWorld.empty catchThenRethrow (.error "disk full")
  ["uncaught exception: disk full"]
#guard isMainExit 8 IOWorld.empty catchReplacesPayload (.error "second")
#guard isMainExit 8 IOWorld.empty iteThrows (.error "no")
#guard isMainExit 8 IOWorld.empty bindShortCircuit (.error "fatal")
#guard isMainExit 8 IOWorld.empty uncaughtNonAscii (.error "err: café ☕")

/-! ## `main : IO Unit` exits 0: the `catch` consumed the error. -/

#guard isMainExit 8 IOWorld.empty caughtAndPrinted (.ok 0) ["boom"]
#guard isMainExit 8 IOWorld.empty caughtAndSwallowed (.ok 0)
#guard isMainExit 8 IOWorld.empty iteCaught (.ok 0)

/-! ## `main : IO UInt32` exits with the returned code, not 0. -/

#guard isMainExit 8 IOWorld.empty nestedCatch (.ok 7)
#guard isMainExit 8 IOWorld.empty exitCodeThree (.ok 3)
#guard isMainExit 8 IOWorld.empty caughtExitCode (.ok 42) ["boom"]
#guard !isMainExit 8 IOWorld.empty exitCodeThree (.ok 0)
#guard !isMainExit 8 IOWorld.empty nestedCatch (.ok 0)

/-! ## A `main` whose payload is neither `Unit` nor `UInt32` has no exit. -/

#guard match evalIOMain IOSrcEnv.empty IOWorld.empty (.pureU64 7) with
  | .error _ => true
  | .ok _ => false

/-! ## Exit-code and stderr arithmetic. -/

#guard (IOMainExit.error "boom").code = 1
#guard (IOMainExit.ok 0).code = 0
#guard (IOMainExit.ok 4294967295).code = 4294967295
#guard (IOMainExit.error "boom").stderrLines [] = ["uncaught exception: boom"]
#guard (IOMainExit.error "disk full").stderrLines ["warn"] =
  ["warn", "uncaught exception: disk full"]

/-! ## `main`-boundary mutants refuted against `IOMainExitSound'`, including the §3.6 mutant
    (`catch` drops the error payload). The lowered mutants also disagree on the corpus. -/

#check (mutantLowerIOMainExitZero_killed : ¬ IOMainExitSound' ioRuntimeTableFull mutantLowerIOMainExitZero)
#check (mutantLowerIOMainNoShowError_killed :
  ¬ IOMainExitSound' ioRuntimeTableFull mutantLowerIOMainNoShowError)
#check (mutantLowerIOMainCatchDropsError_killed :
  ¬ IOMainExitSound' ioRuntimeTableFull mutantLowerIOMainCatchDropsError)

def mutantExit (lowerMain : Nat → IOAction → LeanNative.IR.LNIRCode) (act : IOAction) : Option Val :=
  match evalCodeRt ioRuntimeTableFull 32 VarEnv.empty (heapWithIOWorld IOWorld.empty) (lowerMain 8 act) with
  | .ok (v, _) => some v
  | .error _ => none

#guard mutantExit lowerIOMain exitCodeThree == some (.u64 3)
#guard mutantExit mutantLowerIOMainExitZero exitCodeThree == some (.u64 0)
#guard mutantExit lowerIOMain caughtAndPrinted == some (.u64 0)
#guard mutantExit mutantLowerIOMainCatchDropsError caughtAndPrinted == none

end LeanNative.Tests.H3.IOError
