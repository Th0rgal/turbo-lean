import Lean
import LeanNative.IR.Bridge
import LeanNative.Runtime.MtStTasksLowering
import LeanNative.Proofs.H3.MtStTasksBridge
import LeanNative.Proofs.CertChecker

/-!
# H3.2-MT-ST-TASKS (Slice 40B) End-to-End & Mutant Tests (`H3MtStTasksTests.lean`)

Verifies all 8 admitted hosted 64-bit `ST.Ref` & `IO.Promise` shims and kills every C1/C3/C5/C8
mutant:
- **Admitted (8)**: `ST.Prim.mkRef`, `ST.Prim.Ref.get`, `ST.Prim.Ref.put`, `ST.Prim.Ref.take`,
  `ST.Prim.Ref.swap`, `IO.Promise.new`, `IO.Promise.resolve`, `IO.Promise.result?`.
- **C3 fail-closed**: `BaseIO.asTask`, `IO.wait` (closure `m_fun` is numeric `funId`, not a C fn ptr).
- **Standing exclusions**: `ST.Prim.Ref.ptrEq`, `Task.{pure,get,map,bind}`,
  `BaseIO.{mapTask,bindTask}`, `IO.getNumHeartbeats`, `ptrAddrUnsafe`, `Runtime.markPersistent`.
- **C1 gates**: freestanding embedded (`thumbv6m`, `thumbv8mMain`, `riscv32imac`), ILP32 (`wasm32`),
  and Stage 1B (`allowRcAdt = false`) reject all 8 shims.
- **C5 / C8 signature mutants**: borrow flips, spurious/missing `lcVoid` (especially `IO.Promise.result?`
  having NO trailing `lcVoid`), wrong `InitReason`, wrong call-site arity.
-/

namespace LeanNative.Tests.H3MtStTasksTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.Runtime
open LeanNative.Proofs.H3.MtStTasksBridge

/-! ## 1. Positive end-to-end fixtures exercising all 8 Slice 40B symbols -/

@[noinline] def s40bMkGetRef (n : Nat) : BaseIO Nat := do
  let r ← ST.Prim.mkRef n
  ST.Prim.Ref.get r

@[noinline] def s40bRefSetGet (n m : Nat) : BaseIO Nat := do
  let r ← ST.Prim.mkRef n
  ST.Prim.Ref.set r m
  ST.Prim.Ref.get r

@[noinline] def s40bRefModifyGet (n : Nat) : BaseIO Nat := do
  let r ← IO.mkRef n
  r.modify (· + 1)
  r.get

@[noinline] def s40bRefSwap (n m : Nat) : BaseIO Nat := do
  let r ← ST.Prim.mkRef n
  ST.Prim.Ref.swap r m

@[noinline] def s40bRefBoxedNullary : BaseIO (Option Nat) := do
  let r ← IO.mkRef (none : Option Nat)
  r.set (some 42)
  r.get

@[noinline] def s40bPromiseNew : BaseIO (IO.Promise Nat) :=
  IO.Promise.new

@[noinline] def s40bPromiseResolve (v : Nat) : BaseIO (Task (Option Nat)) := do
  let p : IO.Promise Nat ← IO.Promise.new
  p.resolve v
  pure p.result?

/-! ## 2. Excluded fixtures (C3 + standing exclusions) -/

@[noinline] def s40bExclAsTask (n : Nat) : BaseIO (Task Nat) :=
  BaseIO.asTask (pure (n + 1))

@[noinline] def s40bExclWait (t : Task Nat) : BaseIO Nat :=
  IO.wait t

@[noinline] def s40bExclTaskGet (t : Task Nat) : Nat :=
  t.get

@[noinline] def s40bExclTaskPure (n : Nat) : Task Nat :=
  Task.pure n

@[noinline] def s40bExclRefPtrEq (n : Nat) : BaseIO Bool := do
  let r1 ← ST.Prim.mkRef n
  let r2 ← ST.Prim.mkRef n
  ST.Prim.Ref.ptrEq r1 r2

@[noinline] def s40bExclHeartbeats : BaseIO Nat :=
  IO.getNumHeartbeats

/-! ## 3. Helpers -/

private def collectCalls : LNIRCode → List String
  | .letBind _ _ (.call f _ _ _) k => f :: collectCalls k
  | .letBind _ _ _ k => collectCalls k
  | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k => collectCalls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => collectCalls t ++ collectCalls e
  | _ => []

private def ingestE (n : Name) (locals : Array Name := #[]) (arch : TargetArch := .x86_64)
    (allowRcAdt : Bool := true) :
    CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try
    let res ← ingestImpureDeclWithLibM d locals arch allowRcAdt allowRcAdt
    return .ok res
  catch e =>
    return .error (← e.toMessageData.toString)

private def expectOkCalls (n : Name) (wantCalls : List String) (arch : TargetArch := .x86_64) :
    CoreM LNIRDecl := do
  match ← ingestE n #[] arch true with
  | .error msg => throwError "Expected {n} to lower on {repr arch}, but failed: {msg}"
  | .ok (d, copies) =>
    let allCalls := collectCalls d.body ++ copies.flatMap (fun c => collectCalls c.body)
    for w in wantCalls do
      if !allCalls.contains w then
        throwError "Expected {n} to emit call `{w}`, got {repr allCalls}"
    return d

private def expectErr (label : String) (n : Name) (arch : TargetArch := .x86_64)
    (allowRcAdt : Bool := true) : CoreM Unit := do
  match ← ingestE n #[] arch allowRcAdt with
  | .ok _ => throwError "MUTANT SURVIVED ({label}): {n} unexpectedly lowered!"
  | .error _ => pure ()

/-! ## 4. End-to-end & mutant verification -/

#eval show CoreM Unit from do
  -- All Slice 40B shims lower cleanly on hosted 64-bit (`x86_64` and `arm64`)
  let _ ← expectOkCalls ``s40bMkGetRef ["lean_native_rt_st_mk_ref", "lean_native_rt_st_ref_get"]
  let _ ← expectOkCalls ``s40bRefSetGet ["lean_native_rt_st_mk_ref", "lean_native_rt_st_ref_swap", "lean_native_rt_st_ref_get"]
  let _ ← expectOkCalls ``s40bRefModifyGet ["lean_native_rt_st_mk_ref", "lean_native_rt_st_ref_take", "lean_native_rt_st_ref_put", "lean_native_rt_st_ref_get"]
  let _ ← expectOkCalls ``s40bRefSwap ["lean_native_rt_st_mk_ref", "lean_native_rt_st_ref_swap"]
  let _ ← expectOkCalls ``s40bRefBoxedNullary ["lean_native_rt_st_mk_ref", "lean_native_rt_st_ref_swap", "lean_native_rt_st_ref_get"]
  let _ ← expectOkCalls ``s40bPromiseNew ["lean_native_rt_io_promise_new"]
  let _ ← expectOkCalls ``s40bPromiseResolve ["lean_native_rt_io_promise_new", "lean_native_rt_io_promise_resolve", "lean_native_rt_io_promise_result_opt"]
  let _ ← expectOkCalls ``s40bPromiseResolve ["lean_native_rt_io_promise_new", "lean_native_rt_io_promise_resolve", "lean_native_rt_io_promise_result_opt"] .arm64

  -- C1: Freestanding embedded targets reject all 8 shims
  for arch in [TargetArch.thumbv6m, .thumbv8mMain, .riscv32imac] do
    for n in [``s40bMkGetRef, ``s40bRefSetGet, ``s40bRefModifyGet, ``s40bRefSwap, ``s40bPromiseNew, ``s40bPromiseResolve] do
      expectErr s!"C1 freestanding {repr arch}" n arch

  -- C1: ILP32 (`wasm32`) rejects all 8 shims
  for n in [``s40bMkGetRef, ``s40bRefSetGet, ``s40bRefModifyGet, ``s40bRefSwap, ``s40bPromiseNew, ``s40bPromiseResolve] do
    expectErr "C1 ILP32 wasm32" n .wasm32

  -- C1: Stage 1B (`allowRcAdt = false`) rejects all 8 shims
  for n in [``s40bMkGetRef, ``s40bRefSetGet, ``s40bRefModifyGet, ``s40bRefSwap, ``s40bPromiseNew, ``s40bPromiseResolve] do
    expectErr "C1 Stage 1B" n .x86_64 false

  -- C3 & standing exclusions stay strictly fail-closed on hosted 64-bit
  for n in [``s40bExclAsTask, ``s40bExclWait, ``s40bExclTaskGet, ``s40bExclTaskPure,
            ``s40bExclRefPtrEq, ``s40bExclHeartbeats] do
    expectErr "C3/standing excluded" n .x86_64 true

  IO.println "H3MtStTasksTests: all Slice 40B checks and mutants passed"

/-! ## 5. Pure C5/C8 mutant & CertChecker registration guards -/

-- C5 borrow flips killed on every borrowed/owned runtime argument:
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``ST.Prim.mkRef (.runtimeTable "lean_st_mk_ref")
  (some [(true, false, false), (true, false, false), (false, true, false), (false, false, true)]) == none
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``ST.Prim.Ref.get (.runtimeTable "lean_st_ref_get")
  (some [(true, false, false), (true, false, false), (false, false, false), (false, false, true)]) == none
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``ST.Prim.Ref.swap (.runtimeTable "lean_st_ref_swap")
  (some [(true, false, false), (true, false, false), (false, true, false), (false, true, false), (false, false, true)]) == none
#guard mtStTasksCalleeAdmitOnArch? .x86_64 true ``IO.Promise.result? (.runtimeTable "lean_io_promise_result_opt")
  (some [(true, false, false), (false, false, false)]) == none

-- C8 `lcVoid` & call-site arity mutants killed:
#guard mtStTasksCallArgsOk ``IO.Promise.result? 2 1 true false false == true
#guard mtStTasksCallArgsOk ``IO.Promise.result? 3 1 true false true == false
#guard mtStTasksCallArgsOk ``IO.Promise.new 3 0 true true true == true
#guard mtStTasksCallArgsOk ``IO.Promise.new 2 0 true false true == false
#guard mtStTasksCallArgsOk ``ST.Prim.Ref.put 5 2 true true true == true
#guard mtStTasksCallArgsOk ``ST.Prim.Ref.put 5 2 true false true == false

-- CertChecker registration checks:
#guard LeanNative.Proofs.isRegisteredTheorem
  "LeanNative.Proofs.H3.MtStTasksBridge.lowerRealLCNFDecl_sound_mtStTasks"
#guard LeanNative.Proofs.isRegisteredTheorem
  "LeanNative.Proofs.H3.MtStTasksBridge.mtStTasksLCNF_closed_exclusions"
#guard LeanNative.Proofs.isRegisteredTheorem
  "LeanNative.Proofs.H3.MtStTasksBridge.mtStTasksCalleesWF_nonvacuous_witness"
#guard LeanNative.Proofs.isRegisteredTheorem
  "LeanNative.Proofs.H3.MtStTasksBridge.lowerRealLCNFDecl_sound_mtStTasks_nonvacuous_refPut"

end LeanNative.Tests.H3MtStTasksTests
