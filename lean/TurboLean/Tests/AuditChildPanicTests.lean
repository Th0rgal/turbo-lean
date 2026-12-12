import Lean
import TurboLean.ZygoteWorker

/-!
# Kernel-gate regression tests: exit-0 child processes with runtime panic output

Guards the two nested Lean child-process boundaries in `TurboLean.ZygoteWorker`:
1. `replayOnce` (`--kernel-replay-module`) via `evalKernelReplayChildOutput` (checks both
   stderr and stdout, since direct replay emits no JSON), and
2. `auditModuleSlice` / `runSubSlice` (bisected `--audit-modules`) via `evalAuditSubSliceChildOutput`
   (checks stderr only, keeping JSON names on stdout out of panic classification),

both reusing `isRuntimePanicText`. Exit 0 with runtime panic output must fail closed and
never yield accepted kernel-replay or `csimp_entries` / `module_csimp` evidence, while
legitimate non-panic diagnostics, JSON names, strict JSON validation, and non-zero failure
reporting remain intact.
-/

namespace TurboLean.Tests.AuditChildPanicTests

open Lean TurboLean.ZygoteWorker

private def hasSub (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def mkOut (exitCode : UInt32) (stdout stderr : String) : IO.Process.Output :=
  { exitCode, stdout, stderr }

def checkAuditChildPanicGuards : CoreM Unit := do
  let failuresRef ← IO.mkRef ([] : List String)
  let check (label : String) (cond : Bool) (detail : String := "") : CoreM Unit := do
    if !cond then
      let msg := if detail.isEmpty then label else s!"{label}: {detail}"
      failuresRef.modify (· ++ [msg])

  -- 1. Exact production predicate `isRuntimePanicText`: panic markers vs legitimate diagnostics.
  let panicSamples : List String := [
    "PANIC at Lean.EnvExtension.setState Lean/Environment.lean:42:0: invalid write\n",
    "INTERNAL PANIC: out of memory\n",
    "invalid environment extension\n",
    "warning: unused variable 'x'\nPANIC at Foo.bar Mod.lean:1:0: boom\nnote: trailing\n"
  ]
  for s in panicSamples do
    check s!"isRuntimePanicText matches {repr s}" (isRuntimePanicText s)

  let benignDiagnostics : List String := [
    "",
    "warning: unused variable 'x'\n",
    "note: PANIC is only a plain word here\n",
    "PANIC: custom non-runtime label without prefix\n",
    "info: environment extension initialized cleanly\n",
    "error: type mismatch\n"
  ]
  for s in benignDiagnostics do
    check s!"isRuntimePanicText ignores benign {repr s}" (!isRuntimePanicText s)

  -- 2. `replayOnce` production child-output path (`evalKernelReplayChildOutput`).
  match evalKernelReplayChildOutput (mkOut 0 "" "") with
  | .ok () => pure ()
  | .error e => check "replay clean exit-0 empty stderr" false e

  for s in benignDiagnostics do
    match evalKernelReplayChildOutput (mkOut 0 "" s) with
    | .ok () => pure ()
    | .error e => check s!"replay exit-0 benign stderr {repr s}" false e
    match evalKernelReplayChildOutput (mkOut 0 s "") with
    | .ok () => pure ()
    | .error e => check s!"replay exit-0 benign stdout {repr s}" false e

  for s in panicSamples do
    match evalKernelReplayChildOutput (mkOut 0 "" s) with
    | .ok () => check s!"replay exit-0 panic stderr rejected ({repr s})" false "unexpected ok"
    | .error e =>
      check s!"replay exit-0 panic stderr preserves diagnostic ({repr s})"
        (hasSub e "exited 0" && hasSub e "runtime panic on stderr" && hasSub e s.trimAscii.toString) e
    match evalKernelReplayChildOutput (mkOut 0 s "") with
    | .ok () => check s!"replay exit-0 panic stdout rejected ({repr s})" false "unexpected ok"
    | .error e =>
      check s!"replay exit-0 panic stdout preserves diagnostic ({repr s})"
        (hasSub e "exited 0" && hasSub e "runtime panic on stdout" && hasSub e s.trimAscii.toString) e

  -- Exit-0 with benign stderr + panic stdout preserves both diagnostics and rejects.
  match evalKernelReplayChildOutput (mkOut 0 "PANIC at Lean.Kernel: stdout boom\n" "warning: benign diag\n") with
  | .ok () => check "replay exit-0 benign stderr + panic stdout rejected" false "unexpected ok"
  | .error e =>
    check "replay exit-0 benign stderr + panic stdout preserves both"
      (hasSub e "runtime panic on stdout" && hasSub e "warning: benign diag" && hasSub e "PANIC at Lean.Kernel: stdout boom") e

  -- Exit-0 with panic on both stderr and stdout reports stderr/stdout and preserves both.
  match evalKernelReplayChildOutput (mkOut 0 "INTERNAL PANIC: out\n" "PANIC at Err: err\n") with
  | .ok () => check "replay exit-0 panic stderr+stdout rejected" false "unexpected ok"
  | .error e =>
    check "replay exit-0 panic stderr+stdout preserves both"
      (hasSub e "runtime panic on stderr/stdout" && hasSub e "PANIC at Err: err" && hasSub e "INTERNAL PANIC: out") e

  -- Non-zero exit preserves existing `kernel replay child exited <code>: <stderr>` reporting.
  let nzClean := "duplicate realized theorem `t` failed\n"
  match evalKernelReplayChildOutput (mkOut 1 "" nzClean) with
  | .ok () => check "replay exit-1 clean stderr rejected" false "unexpected ok"
  | .error e =>
    check "replay exit-1 clean stderr exact format"
      (e == s!"kernel replay child exited 1: {nzClean}") e

  let nzPanic := "PANIC at Lean.Kernel: failed\n"
  match evalKernelReplayChildOutput (mkOut 2 "" nzPanic) with
  | .ok () => check "replay exit-2 panic stderr rejected" false "unexpected ok"
  | .error e =>
    check "replay exit-2 panic stderr exact format"
      (e == s!"kernel replay child exited 2: {nzPanic}") e

  -- 3. `auditModuleSlice` / `runSubSlice` production child-output path (`evalAuditSubSliceChildOutput`).
  let mods : Array String := #["FxMainA"]
  let validJson : String :=
    "{\"ok\":true,\"audited\":[\"FxMainA\"],\"violations\":[]," ++
    "\"csimp_entries\":[[\"slow_eq\",\"slow\",\"fast\"]]," ++
    "\"module_csimp\":{\"FxMainA\":[\"global:slow->fast:slow_eq\"]}}\n"
  let expectedCSimp : List (String × String × String) := [("slow_eq", "slow", "fast")]
  let expectedModCSimp : List (String × List String) := [("FxMainA", ["global:slow->fast:slow_eq"])]

  -- Clean exit-0 with empty and legitimate non-panic stderr accepts and preserves evidence.
  for s in benignDiagnostics do
    let (vs, cs, mcs) := evalAuditSubSliceChildOutput mods false (mkOut 0 validJson s)
    check s!"sub-slice exit-0 benign stderr accepted ({repr s})"
      (vs.isEmpty && cs == expectedCSimp && mcs == expectedModCSimp)
      s!"vs={vs} cs={cs} mcs={mcs}"

  -- JSON names inside audit sub-batch stdout must NOT trigger panic classification.
  let panicNamedMods : Array String := #["PANIC at Mod"]
  let panicNamedJson : String :=
    "{\"ok\":true,\"audited\":[\"PANIC at Mod\"],\"violations\":[]," ++
    "\"csimp_entries\":[[\"INTERNAL PANIC\",\"PANIC at lhs\",\"invalid environment extension\"]]," ++
    "\"module_csimp\":{\"PANIC at Mod\":[\"global:PANIC at lhs->invalid environment extension:INTERNAL PANIC\"]}}\n"
  let (vsJsonNames, csJsonNames, mcsJsonNames) :=
    evalAuditSubSliceChildOutput panicNamedMods false (mkOut 0 panicNamedJson "warning: benign\n")
  check "sub-slice JSON names containing panic substrings stay out of panic classification"
    (vsJsonNames.isEmpty &&
      csJsonNames == [("INTERNAL PANIC", "PANIC at lhs", "invalid environment extension")] &&
      mcsJsonNames == [("PANIC at Mod", ["global:PANIC at lhs->invalid environment extension:INTERNAL PANIC"])])
    s!"vs={vsJsonNames} cs={csJsonNames} mcs={mcsJsonNames}"

  -- Exit-0 with runtime panic stderr rejects and yields zero csimp / module_csimp evidence.
  for s in panicSamples do
    let (vs, cs, mcs) := evalAuditSubSliceChildOutput mods false (mkOut 0 validJson s)
    let hasPanicMsg := vs.any fun v =>
      v.startsWith "[TurboLean.KernelGate]" && hasSub v "runtime panic" && hasSub v s.trimAscii.toString
    check s!"sub-slice exit-0 panic stderr rejected without evidence ({repr s})"
      (!vs.isEmpty && hasPanicMsg && cs.isEmpty && mcs.isEmpty)
      s!"vs={vs} cs={cs} mcs={mcs}"

  -- Exit-0 with invalid JSON AND runtime panic stderr still fails closed without evidence.
  let (vsBadPanic, csBadPanic, mcsBadPanic) :=
    evalAuditSubSliceChildOutput mods false (mkOut 0 "not-json\n" (panicSamples.head!))
  check "sub-slice exit-0 invalid JSON + panic stderr fails closed"
    (!vsBadPanic.isEmpty && csBadPanic.isEmpty && mcsBadPanic.isEmpty &&
      vsBadPanic.any (fun v => hasSub v "runtime panic" && hasSub v "PANIC at "))
    s!"vs={vsBadPanic}"

  -- Existing strict JSON validation on exit-0 with benign stderr remains enforced.
  let badJsonCases : List (String × String × String) := [
    ("empty stdout", "", "expected single JSON line"),
    ("multi-line stdout", validJson ++ validJson, "expected single JSON line"),
    ("non-object line", "hello\n", "not a JSON object"),
    ("invalid json", "{broken}\n", "invalid JSON reply"),
    ("ok=false", "{\"ok\":false,\"audited\":[\"FxMainA\"],\"violations\":[]}\n", "did not report ok=true"),
    ("audited mismatch", "{\"ok\":true,\"audited\":[\"Other\"],\"violations\":[]}\n", "did not match requested"),
    ("non-empty violations", "{\"ok\":true,\"audited\":[\"FxMainA\"],\"violations\":[\"v\"]}\n", "non-empty violations"),
    ("disallowed used_sorry", "{\"ok\":true,\"audited\":[\"FxMainA\"],\"violations\":[],\"used_sorry\":true}\n", "used_sorry=true"),
    ("disallowed sorry_decls", "{\"ok\":true,\"audited\":[\"FxMainA\"],\"violations\":[],\"sorry_decls\":[\"t\"]}\n", "non-empty sorry_decls"),
    ("malformed csimp_entries", "{\"ok\":true,\"audited\":[\"FxMainA\"],\"violations\":[],\"csimp_entries\":[[\"only2\",\"x\"]]}\n", "malformed `csimp_entries`"),
    ("malformed module_csimp", "{\"ok\":true,\"audited\":[\"FxMainA\"],\"violations\":[],\"module_csimp\":42}\n", "malformed `module_csimp`")
  ]
  for (label, out, expectedReason) in badJsonCases do
    let (vs, cs, mcs) := evalAuditSubSliceChildOutput mods false (mkOut 0 out "warning: benign\n")
    check s!"sub-slice strict JSON ({label})"
      (!vs.isEmpty && cs.isEmpty && mcs.isEmpty &&
        vs.any (fun v => hasSub v "invalid exit-0 reply" && hasSub v expectedReason))
      s!"vs={vs}"

  -- `allowSorry = true` still accepts clean sorry reply, and still rejects panicked stderr.
  let sorryJson :=
    "{\"ok\":true,\"audited\":[\"FxMainA\"],\"violations\":[],\"used_sorry\":true,\"sorry_decls\":[\"t\"]}\n"
  let (vsSorryOk, csSorryOk, mcsSorryOk) :=
    evalAuditSubSliceChildOutput mods true (mkOut 0 sorryJson "warning: declaration uses sorry\n")
  check "sub-slice allowSorry clean accepted"
    (vsSorryOk.isEmpty && csSorryOk.isEmpty && mcsSorryOk.isEmpty)
    s!"vs={vsSorryOk}"
  let (vsSorryPanic, csSorryPanic, mcsSorryPanic) :=
    evalAuditSubSliceChildOutput mods true (mkOut 0 sorryJson "INTERNAL PANIC: boom\n")
  check "sub-slice allowSorry panic stderr rejected"
    (!vsSorryPanic.isEmpty && csSorryPanic.isEmpty && mcsSorryPanic.isEmpty &&
      vsSorryPanic.any (fun v => hasSub v "INTERNAL PANIC: boom"))
    s!"vs={vsSorryPanic}"

  -- Non-zero exit preserves existing failure reporting (`detail` and `errTail`).
  let failJson := "{\"ok\":false,\"audited\":[\"FxMainA\"],\"violations\":[\"unsafe decl\"]}\n"
  let (vsNzBoth, csNzBoth, mcsNzBoth) :=
    evalAuditSubSliceChildOutput mods false (mkOut 1 failJson "extra stderr diag\n")
  check "sub-slice exit-1 preserves json detail and stderr"
    (csNzBoth.isEmpty && mcsNzBoth.isEmpty &&
      vsNzBoth == [s!"[TurboLean.KernelGate] sub-batch audit failed (exit 1) on [FxMainA]: {failJson.trimAscii.toString} (extra stderr diag)"])
    s!"vs={vsNzBoth}"

  let (vsNzErrOnly, _, _) :=
    evalAuditSubSliceChildOutput mods false (mkOut 1 "" "stderr only failure\n")
  check "sub-slice exit-1 stderr-only format"
    (vsNzErrOnly == ["[TurboLean.KernelGate] sub-batch audit failed (exit 1) on [FxMainA]: stderr only failure"])
    s!"vs={vsNzErrOnly}"

  let (vsNzOutOnly, _, _) :=
    evalAuditSubSliceChildOutput mods false (mkOut 1 failJson "")
  check "sub-slice exit-1 stdout-only format"
    (vsNzOutOnly == [s!"[TurboLean.KernelGate] sub-batch audit failed (exit 1) on [FxMainA]: {failJson.trimAscii.toString}"])
    s!"vs={vsNzOutOnly}"

  let failures ← failuresRef.get
  unless failures.isEmpty do
    throwError s!"[AuditChildPanicTests] failures:\n{String.intercalate "\n" failures}"
  IO.println "[AuditChildPanicTests] isRuntimePanicText, evalKernelReplayChildOutput, and evalAuditSubSliceChildOutput verified (clean + negative)"

#eval checkAuditChildPanicGuards

end TurboLean.Tests.AuditChildPanicTests
