import LeanNative.Runtime.IOLowering
import LeanNative.Proofs.H3.IOSoundness

/-!
# H3.3-IO2 corpus (`tests/h3/io_error.lean`)

Twelve `main` bodies covering `EST.Out.error`, `throw (IO.userError s)`, `try … catch`,
and the process exit Lean's runtime actually produces (`src/runtime/io.cpp`, probed on
`v4.35.0`): an `EST.Out.ok` exits `0`; an `EST.Out.error` exits `1` and appends exactly
one `lean_io_result_show_error` line, `"uncaught exception: " ++ s`, to stderr.

Each `def` is one declaration. `diffIOMain` checks the lowered `main` (`lowerIOMain`)
against that exit: code, stderr line, and the `EST.Out` tag left in the result.
-/

namespace LeanNative.Tests.H3.IOError

open LeanNative.Runtime LeanNative.Semantics LeanNative.Proofs.H3.IO

def worldEq (got : Except UBError IOWorld) (expect : IOWorld) : Bool :=
  match got with
  | .ok w => w == expect
  | .error _ => false

def resultTag (st : HeapState) (v : Val) (wantError : Bool) : Bool :=
  match decodeIOResult st v, wantError with
  | .ok (.ok _ _), false => true
  | .ok (.error _ _), true => true
  | _, _ => false

def isMainExit (bound : Nat) (w : IOWorld) (act : IOAction) (exit : IOMainExit)
    (prior : List String := []) (okStderr : List String := []) : Bool :=
  match evalIOMain IOSrcEnv.empty w act with
  | .ok (.ok, w') =>
    match exit with
    | .ok =>
      w'.stderr == okStderr &&
        match evalCodeRt ioRuntimeTableFull 32 VarEnv.empty (heapWithIOWorld w) (lowerIOMain bound act) with
        | .ok (v, st') => worldEq (readIOWorld st') w' && resultTag st' v false
        | .error _ => false
    | .error _ => false
  | .ok (.error msg, w') =>
    match exit with
    | .error msg' =>
      msg == msg' && w'.stderr == exit.stderrLines prior && exit.code == 1 &&
        match evalCodeRt ioRuntimeTableFull 32 VarEnv.empty (heapWithIOWorld w) (lowerIOMain bound act) with
        | .ok (v, st') => worldEq (readIOWorld st') w' && resultTag st' v true
        | .error _ => false
    | .ok => false
  | .error _ => false

/-! ## The twelve declarations. -/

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
    (.pureU64 7)

def iteThrows : IOAction :=
  .bind 0 (.pureBool false)
    (.ite 0 (.pureUnit) (.bind 1 (.pureStr "no") (.throwUser 1)))

def iteCaught : IOAction :=
  .tryCatch 0
    (.bind 1 (.pureBool false)
      (.ite 1 (.pureUnit) (.bind 2 (.pureStr "no") (.throwUser 2))))
    (.bind 3 (.errMessage 0) (.pureStr "recovered"))

def bindShortCircuit : IOAction :=
  .bind 0 (.pureStr "before")
    (.bind 1 (.putStr .stdout 0)
      (.bind 2 (.pureStr "fatal")
        (.bind 3 (.throwUser 2) (.putStr .stdout 2))))

def uncaughtNonAscii : IOAction := .bind 0 (.pureStr "err: café ☕") (.throwUser 0)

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

/-! ## Exit code 0: the `catch` consumed the error. -/

#guard isMainExit 8 IOWorld.empty caughtAndPrinted .ok [] ["boom"]
#guard isMainExit 8 IOWorld.empty caughtAndSwallowed .ok
#guard isMainExit 8 IOWorld.empty nestedCatch .ok
#guard isMainExit 8 IOWorld.empty iteCaught .ok

/-! ## The mutant named in §3.6: `catch` drops the error payload. -/

#guard (IOMainExit.error "boom").code = 1
#guard (IOMainExit.error "boom").stderrLines [] = ["uncaught exception: boom"]
#guard (IOMainExit.error "disk full").stderrLines ["warn"] =
  ["warn", "uncaught exception: disk full"]

end LeanNative.Tests.H3.IOError
