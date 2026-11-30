import LeanNative.Runtime.IORuntime

/-!
# H3.3 Step 2: `IO` / `EStateM` Source Semantics, World-Token Erasure Lowering, & Mutants (`IOLowering.lean`)

Defines:
1. The monadic `IO` / `EStateM IO.Error IO.RealWorld` source fragment (`IOSrcVal`, `IOSrcResult`,
   `IOAction`, `evalIOAction`), threading an explicit linear `IOWorld` (`stdout`, `stderr`,
   `stdin`, ordered `trace`, `initialized`) across `pure`, `bind` (short-circuiting on error),
   `throwUser` / `throwErr`, `tryCatch`, `errMessage`, `showError`, `putStr`, `getLine`,
   `markEndInit`, and `ite` (`docs/H3_RUNTIME_OBJECTS.md` §3.6).
2. Deterministic world-token-erasing lowering (`lowerIOActionInto`, `lowerIOAction`) to
   `LeanNative.IR.LNIRCode`, reusing `evalExprRt` / `evalCodeRt` from `NatLowering.lean`:
   - `IO.RealWorld` is completely erased from every runtime call (exact `lean.h` v4.35.0 ABI
     conformance, `externCallsIOAbiConformant`);
   - Scalar payloads stored in `IO.Result` field 0 are properly boxed per Lean v4.35.0 C ABI:
     `pureU64 n` emits `lean_box_uint64(n)`, `pureBool b` emits `lean_box(b)`, `pureU32 c`
     emits `lean_box(c)` (`lean_box_uint32` on 64-bit targets, `lean.h:3095-3105`), and `ite`
     unboxes via `lean_unbox` (so `pure ()` ≠ `pure (1 : UInt64)` at runtime);
   - `EST.Out.ok` / `EST.Out.error` lower to 1-field `lean_io_result_mk_ok` (`tag = 0`) /
     `lean_io_result_mk_error` (`tag = 1`);
   - `bind` uses owned extraction (`lean_io_result_take_value`) and releases the bound variable
     at scope exit (`.decRef`); `tryCatch` borrows `lean_io_result_get_error`, increments
     (`.incRef`) before releasing the `IO.Result` (`.decRef`), and releases the error variable
     at handler exit;
   - `putStr` / `getLine` obtain an `IO.FS.Stream` via `lean_get_{stdout,stderr,stdin}`, project
     field 4 (`putStr`) / field 3 (`getLine`), retain the closure (`.incRef`), release the stream
     (`.decRef`), and invoke via `lean_apply_2` / `lean_apply_1` (`docs/H3_RUNTIME_OBJECTS.md` §3.6).
3. Value, result (including exact `IOWorld` / trace equality and exclusive RC ownership),
   environment, and `OwnedWithFrame` RC-framing refinement relations (`ValRefinesIOSrc`,
   `ValRefinesIOResult`, `EnvRefinesIOSrc`, `IOLoweringSoundSpec`).
4. Positive non-vacuity witness (`witnessIOFullAction`) and 7 semantic/ABI/RC mutants
   (ok/error tag swap, dropped IO effect, swapped `bind` effect ordering, un-erased world token
   arity mismatch, dropped `tryCatch` error payload, non-short-circuiting `bind`, and borrowed
   `bind` extraction UAF) for kernel-checked refutation in `LeanNative.Proofs.H3.IOSoundness`.
5. **H3.3-IO2 process exit** (`IOMainExit`, `evalIOMain`, `lowerIOMain`), matching the C `main`
   Lean v4.35.0 emits (`Lean/Compiler/LCNF/EmitC.lean:1136-1150`): `main : IO UInt32` returning
   `EST.Out.ok c` exits with `c`; `main : IO Unit` returning `EST.Out.ok ()` exits `0`; any `main`
   returning `EST.Out.error` (`throw (IO.userError s)`, including an error that escapes
   `try … catch`) exits `1` and writes `lean_io_result_show_error`'s
   `"uncaught exception: " ++ s` line to `stderr`. `IOMainExitSound'` is parameterized over
   the `main` lowerer, so `main`-boundary mutants are refuted against the same contract.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## Pure `IO` / `EStateM` source values, results, and evaluator -/

/-- Boxed `UInt32` runtime representation on 64-bit targets: `lean_box_uint32(c) = lean_box(c)`
    (`lean.h:3095-3105`), the tagged immediate `(c << 1) | 1`. -/
def ioBoxedUInt32Val (c : UInt32) : Val :=
  .u64 (tagSmallWord c.toNat)

/-- Source values carried inside `IO` / `EStateM IO.Error IO.RealWorld`. -/
inductive IOSrcVal where
  | unit
  | u64   (w : UInt64)
  | u32   (c : UInt32)
  | bool  (b : Bool)
  | str   (s : String)
  | ioErr (msg : String)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Logical `EST.Out IO.Error IO.RealWorld α` / `EStateM.Result` carrying the linear `IOWorld`. -/
inductive IOSrcResult where
  | ok    (val : IOSrcVal) (world : IOWorld)
  | error (err : String)   (world : IOWorld)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Project the final `IOWorld` from either branch of `IOSrcResult`. -/
def IOSrcResult.world : IOSrcResult → IOWorld
  | .ok _ w    => w
  | .error _ w => w

/-- Source variable environment mapping `VarId` to `IOSrcVal`. -/
abbrev IOSrcEnv := VarId → Option IOSrcVal

namespace IOSrcEnv

def empty : IOSrcEnv := fun _ => none

def bind (env : IOSrcEnv) (x : VarId) (v : IOSrcVal) : IOSrcEnv :=
  fun y => if y == x then some v else env y

end IOSrcEnv

/-- Structured `IO` / `EStateM` source actions before linear `RealWorld` token erasure. -/
inductive IOAction where
  | pureUnit
  | pureU64     (w : UInt64)
  | pureU32     (c : UInt32)
  | pureBool    (b : Bool)
  | pureStr     (s : String)
  | pureVar     (x : VarId)
  | throwUser   (msgVar : VarId)
  | throwErr    (errVar : VarId)
  | errMessage  (errVar : VarId)
  | showError   (errVar : VarId)
  | markEndInit
  | putStr      (channel : IOChannel) (strVar : VarId)
  | getLine
  | bind        (dst : VarId) (act k : IOAction)
  | tryCatch    (errVar : VarId) (act handler : IOAction)
  | ite         (condVar : VarId) (thenAct elseAct : IOAction)
  deriving Repr, DecidableEq, Inhabited

/-- Reference `EStateM IO.Error IO.RealWorld` operational semantics with explicit linear `IOWorld`. -/
def evalIOAction (env : IOSrcEnv) (w : IOWorld) : IOAction → Except UBError IOSrcResult
  | .pureUnit => .ok (.ok .unit w)
  | .pureU64 n => .ok (.ok (.u64 n) w)
  | .pureU32 c => .ok (.ok (.u32 c) w)
  | .pureBool b => .ok (.ok (.bool b) w)
  | .pureStr s => .ok (.ok (.str s) w)
  | .pureVar x =>
    match env x with
    | some v => .ok (.ok v w)
    | none => .error (.unboundVar x)
  | .throwUser msgVar =>
    match env msgVar with
    | some (.str msg) => .ok (.error msg w)
    | some _ => .error (.typeError "evalIOAction: throwUser expects string")
    | none => .error (.unboundVar msgVar)
  | .throwErr errVar =>
    match env errVar with
    | some (.ioErr msg) => .ok (.error msg w)
    | some _ => .error (.typeError "evalIOAction: throwErr expects ioErr")
    | none => .error (.unboundVar errVar)
  | .errMessage errVar =>
    match env errVar with
    | some (.ioErr msg) => .ok (.ok (.str msg) w)
    | some _ => .error (.typeError "evalIOAction: errMessage expects ioErr")
    | none => .error (.unboundVar errVar)
  | .showError errVar =>
    match env errVar with
    | some (.ioErr msg) => .ok (.ok .unit (w.recordShowError msg))
    | some _ => .error (.typeError "evalIOAction: showError expects ioErr")
    | none => .error (.unboundVar errVar)
  | .markEndInit => .ok (.ok .unit w.markEndInit)
  | .putStr ch strVar =>
    match env strVar with
    | some (.str s) => .ok (.ok .unit (w.appendOut ch s))
    | some _ => .error (.typeError "evalIOAction: putStr expects string")
    | none => .error (.unboundVar strVar)
  | .getLine =>
    let (line, w') := w.popIn
    .ok (.ok (.str line) w')
  | .bind dst act k =>
    match evalIOAction env w act with
    | .error err => .error err
    | .ok (.ok v w1) => evalIOAction (env.bind dst v) w1 k
    | .ok (.error msg w1) => .ok (.error msg w1)
  | .tryCatch errVar act handler =>
    match evalIOAction env w act with
    | .error err => .error err
    | .ok (.ok v w1) => .ok (.ok v w1)
    | .ok (.error msg w1) => evalIOAction (env.bind errVar (.ioErr msg)) w1 handler
  | .ite condVar t e =>
    match env condVar with
    | some (.bool true) => evalIOAction env w t
    | some (.bool false) => evalIOAction env w e
    | some _ => .error (.typeError "evalIOAction: ite expects bool")
    | none => .error (.unboundVar condVar)

/-! ## Hygienic world-token-erasing lowering to `LNIRCode` over `IORtSym` + `ClosureRtSym` -/

/-- Variable renaming map used during ANF lowering so nested `bind`/`tryCatch` binders
    never shadow outer user or temporary variables. -/
abbrev IOVarRename := VarId → VarId

namespace IOVarRename

def update (ren : IOVarRename) (srcVar dstVar : VarId) : IOVarRename :=
  fun y => if y == srcVar then dstVar else ren y

end IOVarRename

/-- Continuation-passing lowering of `IOAction` into flat ANF `LNIRCode`, storing the resulting
    exclusively owned 1-field `EST.Out` (`IO.Result`) object pointer into `resVar` and then
    running `k`, using only scratch temporaries `≥ tmp` (`resVar < tmp` guarantees zero shadowing).
    - Linear `IO.RealWorld` tokens are erased from every native runtime call;
    - Scalar payloads are boxed via `lean_box_uint64` / `lean_box` (`lean.h:349,3117`);
    - `putStr` / `getLine` project `FS.Stream` closure fields 4 / 3 and invoke via `lean_apply_2` /
      `lean_apply_1` (`Init/System/IO.lean:701,742-754`, `docs/H3_RUNTIME_OBJECTS.md` §3.6);
    - `bind` / `tryCatch` perform owned extraction (`lean_io_result_take_value`, or
      `lean_io_result_get_error` + `incRef` + `decRef`) and release scoped bindings on exit. -/
def lowerIOActionInto (resVar tmp : VarId) (ren : IOVarRename) :
    IOAction → LNIRCode → LNIRCode
  | .pureUnit, k =>
    .letBind tmp .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp] .objPtr true) k)
  | .pureU64 n, k =>
    .letBind tmp .i64 (.scalar (.constU64 n))
      (.letBind (tmp + 1) .objPtr (.call IORtSym.boxUInt64.sym [tmp] .objPtr true)
        (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp + 1] .objPtr true) k))
  | .pureU32 c, k =>
    .letBind tmp .i64 (.scalar (.constU64 c.toUInt64))
      (.letBind (tmp + 1) .objPtr (.call IORtSym.box.sym [tmp] .objPtr true)
        (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp + 1] .objPtr true) k))
  | .pureBool b, k =>
    .letBind tmp .i64 (.scalar (.constU64 (if b then 1 else 0)))
      (.letBind (tmp + 1) .objPtr (.call IORtSym.box.sym [tmp] .objPtr true)
        (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp + 1] .objPtr true) k))
  | .pureStr s, k =>
    .letBind tmp .objPtr (.call (ioStrLitSym s) [] .objPtr true)
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp] .objPtr true) k)
  | .pureVar x, k =>
    .incRef (ren x) 1
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [ren x] .objPtr true) k)
  | .throwUser msgVar, k =>
    .incRef (ren msgVar) 1
      (.letBind tmp .objPtr (.call IORtSym.mkIoUserError.sym [ren msgVar] .objPtr true)
        (.letBind resVar .objPtr (.call IORtSym.ioResultMkError.sym [tmp] .objPtr true) k))
  | .throwErr errVar, k =>
    .incRef (ren errVar) 1
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkError.sym [ren errVar] .objPtr true) k)
  | .errMessage errVar, k =>
    .letBind tmp .objPtr (.ctorGetObj (ren errVar) 0)
      (.incRef tmp 1
        (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp] .objPtr true) k))
  | .showError errVar, k =>
    .incRef (ren errVar) 1
      (.letBind tmp .objPtr (.call IORtSym.ioResultMkError.sym [ren errVar] .objPtr true)
        (.letBind (tmp + 1) .unit (.call IORtSym.ioResultShowError.sym [tmp] .unit true)
          (.decRef tmp 1
            (.letBind (tmp + 2) .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
              (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp + 2] .objPtr true) k)))))
  | .markEndInit, k =>
    .letBind tmp .unit (.call IORtSym.ioMarkEndInit.sym [] .unit true)
      (.letBind (tmp + 1) .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
        (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp + 1] .objPtr true) k))
  | .putStr ch strVar, k =>
    let getSym := match ch with
      | .stdout => IORtSym.getStdout.sym
      | .stderr => IORtSym.getStderr.sym
    .letBind tmp .objPtr (.call getSym [] .objPtr true)
      (.letBind (tmp + 1) .objPtr (.ctorGetObj tmp ioStreamPutStrIdx)
        (.incRef (tmp + 1) 1
          (.decRef tmp 1
            (.incRef (ren strVar) 1
              (.letBind (tmp + 2) .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
                (.letBind resVar .objPtr
                  (.call ClosureRtSym.apply2.sym [tmp + 1, ren strVar, tmp + 2] .objPtr true) k))))))
  | .getLine, k =>
    .letBind tmp .objPtr (.call IORtSym.getStdin.sym [] .objPtr true)
      (.letBind (tmp + 1) .objPtr (.ctorGetObj tmp ioStreamGetLineIdx)
        (.incRef (tmp + 1) 1
          (.decRef tmp 1
            (.letBind (tmp + 2) .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
              (.letBind resVar .objPtr
                (.call ClosureRtSym.apply1.sym [tmp + 1, tmp + 2] .objPtr true) k)))))
  | .bind dst act1 act2, k =>
    let r1 := tmp
    let isOkVar := tmp + 1
    let freshDst := tmp + 2
    let tmpNext := tmp + 3
    lowerIOActionInto r1 tmpNext ren act1
      (.letBind isOkVar .i1 (.call IORtSym.ioResultIsOk.sym [r1] .i1 true)
        (.ite isOkVar
          (.letBind freshDst .objPtr (.call IORtSym.ioResultTakeValue.sym [r1] .objPtr true)
            (lowerIOActionInto resVar tmpNext (ren.update dst freshDst) act2
              (.decRef freshDst 1 k)))
          (.letBind resVar .objPtr (.scalar (.var r1)) k)))
  | .tryCatch errVar act1 handler, k =>
    let r1 := tmp
    let isErrVar := tmp + 1
    let freshErr := tmp + 2
    let tmpNext := tmp + 3
    lowerIOActionInto r1 tmpNext ren act1
      (.letBind isErrVar .i1 (.call IORtSym.ioResultIsError.sym [r1] .i1 true)
        (.ite isErrVar
          (.letBind freshErr .objPtr (.call IORtSym.ioResultGetError.sym [r1] .objPtr true)
            (.incRef freshErr 1
              (.decRef r1 1
                (lowerIOActionInto resVar tmpNext (ren.update errVar freshErr) handler
                  (.decRef freshErr 1 k)))))
          (.letBind resVar .objPtr (.scalar (.var r1)) k)))
  | .ite condVar t e, k =>
    .letBind tmp .i64 (.call IORtSym.unbox.sym [ren condVar] .i64 true)
      (.ite tmp
        (lowerIOActionInto resVar (tmp + 1) ren t k)
        (lowerIOActionInto resVar (tmp + 1) ren e k))

/-- Top-level world-token-erasing lowering of an `IOAction` whose free input variables are
    below `bound` (reserving `bound` for the final `EST.Out` result and `≥ bound + 1` for
    scratch temporaries). -/
def lowerIOAction (bound : VarId) (act : IOAction) : LNIRCode :=
  lowerIOActionInto bound (bound + 1) id act (.ret bound)

/-- Exact C ABI operand-count conformance for lowered IO code: every emitted extern call
    targets either an `IORtSym` entry with exact `r.sig.args.length` operands (zero un-erased
    world tokens), a `ClosureRtSym` entry (`lean_apply_1`/`lean_apply_2`) with exact
    `c.sig.args.length` operands, or an `ioStrLitSym` entry with 0 operands. -/
def externCallsIOAbiConformant : LNIRCode → Prop
  | .letBind _ _ (.call fnName args _ true) k =>
    ((∃ r : IORtSym, r.sym = fnName ∧ args.length = r.sig.args.length) ∨
     (∃ c : ClosureRtSym, c.sym = fnName ∧ args.length = c.sig.args.length) ∨
     (∃ s : String, ioStrLitSym s = fnName ∧ args.length = 0)) ∧
    externCallsIOAbiConformant k
  | .letBind _ _ _ k => externCallsIOAbiConformant k
  | .rawStore _ _ _ _ k => externCallsIOAbiConformant k
  | .incRef _ _ k => externCallsIOAbiConformant k
  | .decRef _ _ k => externCallsIOAbiConformant k
  | .ite _ t e => externCallsIOAbiConformant t ∧ externCallsIOAbiConformant e
  | .seqFor _ _ _ _ _ _ body k => externCallsIOAbiConformant body ∧ externCallsIOAbiConformant k
  | .parFor _ _ _ _ _ k => externCallsIOAbiConformant k
  | .ret _ => True
  | .unreachable => True

/-! ## Value, world-trace, RC ownership, and environment refinement relations -/

/-- Value refinement between a source `IOSrcVal` and a boxed `lean_obj_arg` runtime `Val` in `st`:
    - `unit` ↦ `lean_box(0) = .u64 1`
    - `u64 w` ↦ live boxed `UInt64` heap object (`lean_box_uint64`, `tag = 0`, `scalarFields = [.u64 w]`)
    - `u32 c` ↦ tagged scalar `lean_box(c)` (`ioBoxedUInt32Val c`; `lean_box_uint32` on 64-bit)
    - `bool b` ↦ tagged scalar `lean_box(b)` (`false ↦ 1`, `true ↦ 3`)
    - `str s` ↦ live UTF-8 string heap object
    - `ioErr msg` ↦ live `IO.Error.userError msg` heap object (`tag = 18`). -/
def ValRefinesIOSrc (st : HeapState) : IOSrcVal → Val → Prop
  | .unit, v       => v = ioWorldTokenVal
  | .u64 w, v      => ValRepresentsBoxedUInt64 st v w
  | .u32 c, v      => v = ioBoxedUInt32Val c
  | .bool b, v     => v = ioBoxedBoolVal b
  | .str s, v      => ∃ strId, v = .objPtr strId ∧ st.readStr strId = .ok s
  | .ioErr msg, v  => ValRepresentsIOUserError st v msg

/-- Full `EST.Out` + linear `IOWorld` trace + exclusive RC ownership refinement:
    1. The ambient `IOWorld` in `st` (`stdout`, `stderr`, `stdin`, ordered `trace`, `initialized`)
       equals the source `IOSrcResult.world` byte-for-byte;
    2. The runtime `Val` is a live, **exclusively owned (`rc = 1`)** 1-field `EST.Out.ok`
       (`tag = 0`) or `EST.Out.error` (`tag = 1`) constructor whose boxed `lean_obj_arg` payload
       refines the source value / `IO.Error.userError`. -/
def ValRefinesIOResult (st : HeapState) : IOSrcResult → Val → Prop
  | .ok sv w, v =>
    readIOWorld st = .ok w ∧
    ∃ objId payload,
      v = .objPtr objId ∧
      st.getObjRefCount objId = 1 ∧
      ValRepresentsIOResultOk st v payload ∧
      ValRefinesIOSrc st sv payload
  | .error msg w, v =>
    readIOWorld st = .ok w ∧
    ∃ objId errVal,
      v = .objPtr objId ∧
      st.getObjRefCount objId = 1 ∧
      ValRepresentsIOResultError st v errVal ∧
      ValRepresentsIOUserError st errVal msg

/-- Environment refinement under renaming `ren` with all active targets strictly below `tmp`
    and distinct from `resVar`. -/
def EnvRefinesIOSrcRen (resVar tmp : VarId) (ren : IOVarRename) (st : HeapState)
    (senv : IOSrcEnv) (env : VarEnv) : Prop :=
  ∀ x sv, senv x = some sv →
    ren x < tmp ∧ ren x ≠ resVar ∧ ∃ v, env (ren x) = some v ∧ ValRefinesIOSrc st sv v

/-- Top-level environment refinement for user variables `< bound`. -/
def EnvRefinesIOSrc (bound : VarId) (st : HeapState) (senv : IOSrcEnv) (env : VarEnv) : Prop :=
  ∀ x sv, senv x = some sv → x < bound ∧ ∃ v, env x = some v ∧ ValRefinesIOSrc st sv v

/-- Forward-simulation contract for H3.3 Step 2 IO / `EStateM` lowering under runtime table `rt`
    and lowerer `lower`, enforcing:
    - exact `ValRefinesIOResult` (boxed payloads, exclusive `rc = 1` `EST.Out`, exact `IOWorld`);
    - `HeapLiveExtends st st'` (zero premature release of caller-owned heap objects);
    - `OwnedWithFrame st st' (fun _ => 0) [v]` (full RC credit for the returned `IO.Result` and
      all fresh internal edges above baseline `st`);
    - preservation of `HeapIdsBounded`, `HeapAcyclic`, and `HeapClosed`. -/
def IOLoweringSoundSpec (rt : RuntimeTable) (lower : VarId → IOAction → LNIRCode) : Prop :=
  ∀ (fuel : Nat) (bound : VarId) (senv : IOSrcEnv) (env : VarEnv)
    (st : HeapState) (w : IOWorld) (act : IOAction) (res : IOSrcResult),
    HeapIdsBounded st →
    HeapAcyclic st →
    HeapClosed st →
    readIOWorld st = .ok w →
    EnvRefinesIOSrc bound st senv env →
    evalIOAction senv w act = .ok res →
    ∃ v st',
      evalCodeRt rt fuel env st (lower bound act) = .ok (v, st') ∧
      ValRefinesIOResult st' res v ∧
      HeapLiveExtends st st' ∧
      OwnedWithFrame st st' (fun _ => 0) [v] ∧
      HeapIdsBounded st' ∧
      HeapAcyclic st' ∧
      HeapClosed st'

/-! ## Positive non-vacuity witness & test programs -/

/-- Seeded initial world with one `stdin` line `"world"`. -/
def witnessIOSeedWorld : IOWorld := IOWorld.withStdin ["world"]

/-- End-to-end positive witness program exercising:
    1. `markEndInit` (`lean_io_mark_end_initialization`),
    2. `putStr .stdout "hello "` (`lean_get_stdout` → `FS.Stream.putStr` + `lean_apply_2`),
    3. `getLine` reading `"world"` from `stdin` (`lean_get_stdin` → `FS.Stream.getLine` + `lean_apply_1`),
    4. `putStr .stdout` echoing the read line in exact order,
    5. `throwUser "boom"` (`lean_mk_io_user_error` + `lean_io_result_mk_error`),
    6. `tryCatch` catching `IO.Error.userError "boom"`, extracting the message via `errMessage`,
       logging it to `stderr` via `putStr .stderr`, and returning boxed `42` (`lean_box_uint64`)! -/
def witnessIOFullAction : IOAction :=
  .bind 0 .markEndInit
    (.bind 1 (.pureStr "hello ")
      (.bind 2 (.putStr .stdout 1)
        (.bind 3 .getLine
          (.bind 4 (.putStr .stdout 3)
            (.tryCatch 5
              (.bind 6 (.pureStr "boom")
                (.bind 7 (.throwUser 6)
                  (.putStr .stdout 6)))   -- unreachable after throwUser!
              (.bind 8 (.errMessage 5)
                (.bind 9 (.putStr .stderr 8)
                  (.pureU64 42))))))))

/-- Expected final `IOWorld` of `witnessIOFullAction` starting from `witnessIOSeedWorld`. -/
def witnessIOExpectedWorld : IOWorld :=
  { stdout := ["hello ", "world"]
    stderr := ["boom"]
    stdin  := []
    trace  := [.endInit, .putStr .stdout "hello ", .getLine "world",
               .putStr .stdout "world", .putStr .stderr "boom"]
    initialized := true }

/-- Witness program for Mutant 1 (ok/error tag swap): `pure (42 : UInt64)`. -/
def witnessPure42Action : IOAction := .pureU64 42

/-- Witness program for Mutant 2a (dropped IO effect), Mutant 3 (un-erased world token),
    and Mutant 6 (borrowed `bind` extraction UAF): writes `"hello"` to `stdout`. -/
def witnessPutHelloAction : IOAction :=
  .bind 0 (.pureStr "hello") (.putStr .stdout 0)

/-- Witness program for Mutant 2b (swapped `bind` effect order): writes `"A"` then `"B"`. -/
def witnessSeqPutStrAction : IOAction :=
  .bind 0 (.pureStr "A")
    (.bind 1 (.pureStr "B")
      (.bind 2 (.putStr .stdout 0)
        (.putStr .stdout 1)))

/-- Witness program for Mutant 4 (`tryCatch` drops caught error payload):
    throws `"boom"`, catches it, extracts its message, and writes it to `stderr`. -/
def witnessCatchMsgAction : IOAction :=
  .tryCatch 0
    (.bind 1 (.pureStr "boom") (.throwUser 1))
    (.bind 2 (.errMessage 0) (.putStr .stderr 2))

/-- Witness program for Mutant 5 (`bind` does not short-circuit on error):
    throws `"fatal"` and follows it with a `putStr` that must NOT execute. -/
def witnessBindNoShortCircuitAction : IOAction :=
  .bind 0 (.pureStr "fatal")
    (.bind 1 (.throwUser 0)
      (.putStr .stdout 0))

/-! ## 7 H3.3 Step 2 Mutants for kernel-checked refutation (`*_killed`) -/

/-- Mutant 1 (ok/error tag swap): `lean_io_result_mk_ok` allocates tag `1` (`ioResultErrorTag`)
    and `lean_io_result_mk_error` allocates tag `0` (`ioResultOkTag`). -/
def mutantTableSwapOkErrorTag : RuntimeTable := fun s =>
  if s == IORtSym.ioResultMkOk.sym then
    some ⟨IORtSym.ioResultMkOk.sym, IORtSym.ioResultMkOk.shim, IORtSym.ioResultMkOk.sig,
      rtIOResultMkError⟩
  else if s == IORtSym.ioResultMkError.sym then
    some ⟨IORtSym.ioResultMkError.sym, IORtSym.ioResultMkError.shim, IORtSym.ioResultMkError.sig,
      rtIOResultMkOk⟩
  else
    ioRuntimeTableFull s

/-- Mutant 2a (dropped IO effect): `stdout.putStr` closure consumes its string argument and
    returns `EST.Out.ok ()` without appending to `world.stdout` or recording the trace event. -/
def rtStreamPutStrDropEffect : FnSem :=
  mkIOBoxedWrapper fun args st =>
    match args with
    | [sVal] =>
      match strArg st sVal, readIOWorld st with
      | .ok _, .ok _ =>
        match decRefVal st sVal with
        | .error err => .error err
        | .ok st1 =>
          let (resId, st2) := st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []
          .ok (.objPtr resId, st2)
      | .error err, _ => .error err
      | .ok _, .error err => .error err
    | _ => .error (.typeError "mutant FS.Stream.putStr expects 1 string argument")

def ioStreamFnTableDropPutStr : ClosureFnTable := fun funId =>
  if funId == ioStdoutPutStrFnId then
    some ⟨ioStdoutPutStrFnId, "lean_native_rt_stdout_put_str", 2, rtStreamPutStrDropEffect⟩
  else
    ioStreamFnTable funId

def mutantTableDropPutStrEffect : RuntimeTable := fun s =>
  ioRuntimeTable s <|>
  ioStrLitEntry? s <|>
  closureRuntimeTable 2 ioStreamFnTableDropPutStr s <|>
  leanRuntimeTable s

/-- Mutant 2b (swapped IO effect ordering in `bind`, `docs/H3_RUNTIME_OBJECTS.md` §3.6 IO1):
    when sequencing two `putStr` actions via `bind`, swaps their execution order (`act2` before `act1`). -/
def mutantLowerIOActionIntoSwapBind (resVar tmp : VarId) (ren : IOVarRename) :
    IOAction → LNIRCode → LNIRCode
  | .bind dst (.putStr ch1 s1) (.putStr ch2 s2), k =>
    lowerIOActionInto resVar tmp ren (.bind dst (.putStr ch2 s2) (.putStr ch1 s1)) k
  | .bind dst act1 act2, k =>
    let r1 := tmp
    let isOkVar := tmp + 1
    let freshDst := tmp + 2
    let tmpNext := tmp + 3
    mutantLowerIOActionIntoSwapBind r1 tmpNext ren act1
      (.letBind isOkVar .i1 (.call IORtSym.ioResultIsOk.sym [r1] .i1 true)
        (.ite isOkVar
          (.letBind freshDst .objPtr (.call IORtSym.ioResultTakeValue.sym [r1] .objPtr true)
            (mutantLowerIOActionIntoSwapBind resVar tmpNext (ren.update dst freshDst) act2
              (.decRef freshDst 1 k)))
          (.letBind resVar .objPtr (.scalar (.var r1)) k)))
  | other, k => lowerIOActionInto resVar tmp ren other k

def mutantLowerSwapBindOrder (bound : VarId) (act : IOAction) : LNIRCode :=
  mutantLowerIOActionIntoSwapBind bound (bound + 1) id act (.ret bound)

/-- Mutant 3 (un-erased world token arity mismatch): passes an extra `lean_io_mk_world()`
    argument to `lean_get_stdout` (1 operand instead of the v4.35.0 0-operand C ABI),
    violating both `externCallsIOAbiConformant` and runtime soundness. -/
def mutantLowerIOActionIntoUnerasedWorld (resVar tmp : VarId) (ren : IOVarRename) :
    IOAction → LNIRCode → LNIRCode
  | .putStr ch strVar, k =>
    let getSym := match ch with
      | .stdout => IORtSym.getStdout.sym
      | .stderr => IORtSym.getStderr.sym
    .letBind tmp .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
      (.letBind (tmp + 1) .objPtr (.call getSym [tmp] .objPtr true)
        (.letBind (tmp + 2) .objPtr (.ctorGetObj (tmp + 1) ioStreamPutStrIdx)
          (.incRef (tmp + 2) 1
            (.decRef (tmp + 1) 1
              (.incRef (ren strVar) 1
                (.letBind resVar .objPtr
                  (.call ClosureRtSym.apply2.sym [tmp + 2, ren strVar, tmp] .objPtr true) k))))))
  | .bind dst act1 act2, k =>
    let r1 := tmp
    let isOkVar := tmp + 1
    let freshDst := tmp + 2
    let tmpNext := tmp + 3
    mutantLowerIOActionIntoUnerasedWorld r1 tmpNext ren act1
      (.letBind isOkVar .i1 (.call IORtSym.ioResultIsOk.sym [r1] .i1 true)
        (.ite isOkVar
          (.letBind freshDst .objPtr (.call IORtSym.ioResultTakeValue.sym [r1] .objPtr true)
            (mutantLowerIOActionIntoUnerasedWorld resVar tmpNext (ren.update dst freshDst) act2
              (.decRef freshDst 1 k)))
          (.letBind resVar .objPtr (.scalar (.var r1)) k)))
  | other, k => lowerIOActionInto resVar tmp ren other k

def mutantLowerUnerasedWorldToken (bound : VarId) (act : IOAction) : LNIRCode :=
  mutantLowerIOActionIntoUnerasedWorld bound (bound + 1) id act (.ret bound)

/-- Mutant 4 (`tryCatch` drops error payload, `docs/H3_RUNTIME_OBJECTS.md` §3.6 IO2):
    binds `freshErr` to `lean_io_mk_world()` (`lean_box(0)`) instead of `lean_io_result_get_error(r1)`. -/
def mutantLowerIOActionIntoCatchDropsErr (resVar tmp : VarId) (ren : IOVarRename) :
    IOAction → LNIRCode → LNIRCode
  | .tryCatch errVar act1 handler, k =>
    let r1 := tmp
    let isErrVar := tmp + 1
    let freshErr := tmp + 2
    let tmpNext := tmp + 3
    lowerIOActionInto r1 tmpNext ren act1
      (.letBind isErrVar .i1 (.call IORtSym.ioResultIsError.sym [r1] .i1 true)
        (.ite isErrVar
          (.decRef r1 1
            (.letBind freshErr .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
              (lowerIOActionInto resVar tmpNext (ren.update errVar freshErr) handler k)))
          (.letBind resVar .objPtr (.scalar (.var r1)) k)))
  | other, k => lowerIOActionInto resVar tmp ren other k

def mutantLowerCatchDropsError (bound : VarId) (act : IOAction) : LNIRCode :=
  mutantLowerIOActionIntoCatchDropsErr bound (bound + 1) id act (.ret bound)

/-- Mutant 5 (`bind` does not short-circuit on error): on the error branch of `bind`, drops
    the error `IO.Result` and still executes the continuation `act2` with `lean_box(0)`. -/
def mutantLowerIOActionIntoBindNoShortCircuit (resVar tmp : VarId) (ren : IOVarRename) :
    IOAction → LNIRCode → LNIRCode
  | .bind dst act1 act2, k =>
    let r1 := tmp
    let isOkVar := tmp + 1
    let freshDst := tmp + 2
    let tmpNext := tmp + 3
    mutantLowerIOActionIntoBindNoShortCircuit r1 tmpNext ren act1
      (.letBind isOkVar .i1 (.call IORtSym.ioResultIsOk.sym [r1] .i1 true)
        (.ite isOkVar
          (.letBind freshDst .objPtr (.call IORtSym.ioResultTakeValue.sym [r1] .objPtr true)
            (mutantLowerIOActionIntoBindNoShortCircuit resVar tmpNext (ren.update dst freshDst) act2
              (.decRef freshDst 1 k)))
          (.decRef r1 1
            (.letBind freshDst .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
              (mutantLowerIOActionIntoBindNoShortCircuit resVar tmpNext (ren.update dst freshDst) act2 k)))))
  | other, k => lowerIOActionInto resVar tmp ren other k

def mutantLowerBindNoShortCircuit (bound : VarId) (act : IOAction) : LNIRCode :=
  mutantLowerIOActionIntoBindNoShortCircuit bound (bound + 1) id act (.ret bound)

/-- Mutant 6 (B3 RC regression — borrowed extraction UAF in `bind`): uses borrowed
    `lean_io_result_get_value(r1)` WITHOUT `incRef` before releasing `r1` (`.decRef r1 1`),
    causing a use-after-free when `act2` dereferences `freshDst`. -/
def mutantLowerIOActionIntoBindBorrowedUAF (resVar tmp : VarId) (ren : IOVarRename) :
    IOAction → LNIRCode → LNIRCode
  | .bind dst act1 act2, k =>
    let r1 := tmp
    let isOkVar := tmp + 1
    let freshDst := tmp + 2
    let tmpNext := tmp + 3
    lowerIOActionInto r1 tmpNext ren act1
      (.letBind isOkVar .i1 (.call IORtSym.ioResultIsOk.sym [r1] .i1 true)
        (.ite isOkVar
          (.letBind freshDst .objPtr (.call IORtSym.ioResultGetValue.sym [r1] .objPtr true)
            (.decRef r1 1
              (lowerIOActionInto resVar tmpNext (ren.update dst freshDst) act2 k)))
          (.letBind resVar .objPtr (.scalar (.var r1)) k)))
  | other, k => lowerIOActionInto resVar tmp ren other k

def mutantLowerBindBorrowedUAF (bound : VarId) (act : IOAction) : LNIRCode :=
  mutantLowerIOActionIntoBindBorrowedUAF bound (bound + 1) id act (.ret bound)

/-! ## H3.3-IO2: `main` process exit (exit code + `lean_io_result_show_error` on stderr)

Lean v4.35.0 compiles `main` to a C `main` (`Lean/Compiler/LCNF/EmitC.lean:1136-1150`) that
finishes with

```c
if (lean_io_result_is_ok(res)) {
  int ret = lean_unbox_uint32(lean_io_result_get_value(res)); // `main : IO UInt32`
  // int ret = 0;                                             // `main : IO Unit`
  lean_dec_ref(res);
  return ret;
} else {
  lean_io_result_show_error(res);
  lean_dec_ref(res);
  return 1;
}
```

The value modelled here is that returned C `int` (the POSIX wait status then keeps its low
8 bits, which is outside this model). -/

/-- Observed process exit of a compiled `main`. `ok code` is a returned `EST.Out.ok`: `code` is
    the returned `UInt32` for `main : IO UInt32` and `0` for `main : IO Unit`. `error msg` is an
    `EST.Out.error` whose `IO.Error.userError` payload is `msg`: the runtime calls
    `lean_io_result_show_error` and returns `1`. -/
inductive IOMainExit where
  | ok (code : UInt32)
  | error (msg : String)
  deriving Repr, DecidableEq, Inhabited

/-- Exit code returned by the C `main`: `ok code ↦ code`, `error _ ↦ 1`. -/
def IOMainExit.code : IOMainExit → UInt32
  | .ok code => code
  | .error _ => 1

/-- Stderr lines produced while finishing `main`. An error appends exactly the line
    `lean_io_result_show_error` writes (`"uncaught exception: " ++ msg`). -/
def IOMainExit.stderrLines (prior : List String) : IOMainExit → List String
  | .ok _ => prior
  | .error msg => prior ++ [ioUncaughtExceptionPrefix ++ msg]

/-- Exit code of a `main` body that returned `EST.Out.ok sv`. Lean only accepts `main` returning
    `Unit` (exit `0`) or `UInt32` (exit with that value); any other payload is refused. -/
def ioMainOkCode? : IOSrcVal → Option UInt32
  | .unit => some 0
  | .u32 code => some code
  | _ => none

/-- Run `act` as `main` from world `w` and read the process exit Lean's runtime would produce:
    the `Unit ↦ 0` / `UInt32 ↦ code` exit code on `EST.Out.ok`, and code `1` plus one
    `lean_io_result_show_error` line on `EST.Out.error`. -/
def evalIOMain (env : IOSrcEnv) (w : IOWorld) (act : IOAction) :
    Except UBError (IOMainExit × IOWorld) :=
  match evalIOAction env w act with
  | .error err => .error err
  | .ok (.ok sv w') =>
    match ioMainOkCode? sv with
    | some code => .ok (.ok code, w')
    | none => .error (.typeError "evalIOMain: main must return Unit or UInt32")
  | .ok (.error msg w') => .ok (.error msg, w'.recordShowError msg)

/-- Epilogue `main` runs on the `EST.Out` its body returned (`bound`), mirroring the emitted C
    `main`: `lean_io_result_is_ok`; on the ok branch return
    `lean_unbox(lean_io_result_get_value(res))` (`lean_unbox_uint32` on 64-bit; for `IO Unit`
    the payload is `lean_box(0)`, so this is the emitted constant `0`); on the error branch
    call `lean_io_result_show_error` and return `1`. The final `lean_dec_ref(res)` before
    process exit has no observable effect and is not modelled. -/
def ioMainEpilogue (bound : VarId) : LNIRCode :=
  .letBind (bound + 1) .i1 (.call IORtSym.ioResultIsOk.sym [bound] .i1 true)
    (.ite (bound + 1)
      (.letBind (bound + 2) .objPtr (.call IORtSym.ioResultGetValue.sym [bound] .objPtr true)
        (.letBind (bound + 3) .i64 (.call IORtSym.unbox.sym [bound + 2] .i64 true)
          (.ret (bound + 3))))
      (.letBind (bound + 2) .unit (.call IORtSym.ioResultShowError.sym [bound] .unit true)
        (.letBind (bound + 3) .i64 (.scalar (.constU64 1))
          (.ret (bound + 3)))))

/-- Lower `act` as `main`: the body, then `ioMainEpilogue`. -/
def lowerIOMain (bound : VarId) (act : IOAction) : LNIRCode :=
  lowerIOActionInto bound (bound + 2) id act (ioMainEpilogue bound)

/-- H3.3-IO2 contract for a `main` lowerer `lowerMain` under runtime table `rt`: whenever
    `evalIOMain` produces `(exit, w')`, the lowered `main` returns exactly the exit code
    `exit.code` and leaves the world `w'` (so on `EST.Out.error`, `world.stderr` gains exactly
    `"uncaught exception: " ++ msg`). -/
def IOMainExitSound' (rt : RuntimeTable) (lowerMain : VarId → IOAction → LNIRCode) : Prop :=
  ∀ (fuel : Nat) (bound : VarId) (senv : IOSrcEnv) (env : VarEnv)
    (st : HeapState) (w : IOWorld) (act : IOAction) (exit : IOMainExit) (w' : IOWorld),
    HeapIdsBounded st →
    HeapAcyclic st →
    HeapClosed st →
    readIOWorld st = .ok w →
    EnvRefinesIOSrc bound st senv env →
    evalIOMain senv w act = .ok (exit, w') →
    ∃ st',
      evalCodeRt rt fuel env st (lowerMain bound act) = .ok (.u64 exit.code.toUInt64, st') ∧
      readIOWorld st' = .ok w'

/-- `IOMainExitSound'` for the real `main` lowerer `lowerIOMain`. -/
def IOMainExitSound (rt : RuntimeTable) : Prop :=
  IOMainExitSound' rt lowerIOMain

/-- Witness `main : IO UInt32 := pure 3`; it must exit with code `3`. -/
def witnessMainExit3Action : IOAction := .pureU32 3

/-- Witness `main : IO Unit := throw (IO.userError "boom")`; it must exit `1` and print
    `uncaught exception: boom` on stderr. -/
def witnessMainThrowAction : IOAction := .bind 0 (.pureStr "boom") (.throwUser 0)

/-- `main`-boundary mutant A (the pre-fix `Unit`-only exit model): every `EST.Out.ok` exits `0`,
    ignoring the `UInt32` a `main : IO UInt32` returned. -/
def mutantIOMainEpilogueExitZero (bound : VarId) : LNIRCode :=
  .letBind (bound + 1) .i1 (.call IORtSym.ioResultIsOk.sym [bound] .i1 true)
    (.ite (bound + 1)
      (.letBind (bound + 3) .i64 (.scalar (.constU64 0)) (.ret (bound + 3)))
      (.letBind (bound + 2) .unit (.call IORtSym.ioResultShowError.sym [bound] .unit true)
        (.letBind (bound + 3) .i64 (.scalar (.constU64 1))
          (.ret (bound + 3)))))

def mutantLowerIOMainExitZero (bound : VarId) (act : IOAction) : LNIRCode :=
  lowerIOActionInto bound (bound + 2) id act (mutantIOMainEpilogueExitZero bound)

/-- `main`-boundary mutant B: the error branch returns `1` without calling
    `lean_io_result_show_error`, so the uncaught exception never reaches stderr. -/
def mutantIOMainEpilogueNoShowError (bound : VarId) : LNIRCode :=
  .letBind (bound + 1) .i1 (.call IORtSym.ioResultIsOk.sym [bound] .i1 true)
    (.ite (bound + 1)
      (.letBind (bound + 2) .objPtr (.call IORtSym.ioResultGetValue.sym [bound] .objPtr true)
        (.letBind (bound + 3) .i64 (.call IORtSym.unbox.sym [bound + 2] .i64 true)
          (.ret (bound + 3))))
      (.letBind (bound + 3) .i64 (.scalar (.constU64 1)) (.ret (bound + 3))))

def mutantLowerIOMainNoShowError (bound : VarId) (act : IOAction) : LNIRCode :=
  lowerIOActionInto bound (bound + 2) id act (mutantIOMainEpilogueNoShowError bound)

/-- `main`-boundary mutant C (the §3.6 IO2 mutant, `catch` drops the error payload), lowered as a
    whole `main`: a top-level `tryCatch` hands its handler the erased world token instead of the
    caught `IO.Error`, followed by the real `ioMainEpilogue`. -/
def mutantLowerIOMainCatchDropsError (bound : VarId) (act : IOAction) : LNIRCode :=
  mutantLowerIOActionIntoCatchDropsErr bound (bound + 2) id act (ioMainEpilogue bound)

end LeanNative.Runtime
