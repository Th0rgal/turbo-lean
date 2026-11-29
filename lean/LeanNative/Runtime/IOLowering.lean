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
   - `EST.Out.ok` / `EST.Out.error` lower to 1-field `lean_io_result_mk_ok` (`tag = 0`) /
     `lean_io_result_mk_error` (`tag = 1`);
   - `bind` and `tryCatch` inspect `lean_io_result_is_ok` / `lean_io_result_is_error` and
     extract via `lean_io_result_get_value` / `lean_io_result_get_error` with hygienic
     fresh-binder renaming (`IOVarRename`), preserving arbitrary nested shadowing;
   - `putStr` / `getLine` lower to `lean_get_{stdout,stderr,stdin}` +
     `lean_io_prim_handle_{put_str,get_line}` with zero world-token operands.
3. Value, result (including exact `IOWorld` / trace equality), and environment refinement
   relations (`ValRefinesIOSrc`, `ValRefinesIOResult`, `EnvRefinesIOSrc`, `IOLoweringSoundSpec`).
4. Positive non-vacuity witness (`witnessIOFullAction`) and 5 semantic/ABI mutants
   (ok/error tag swap, dropped IO effect, swapped `bind` effect ordering, un-erased world token
   arity mismatch, and dropped `tryCatch` error payload) for kernel-checked refutation in
   `LeanNative.Proofs.H3.IOSoundness`.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## Pure `IO` / `EStateM` source values, results, and evaluator -/

/-- Source values carried inside `IO` / `EStateM IO.Error IO.RealWorld`. -/
inductive IOSrcVal where
  | unit
  | u64   (w : UInt64)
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

/-! ## Hygienic world-token-erasing lowering to `LNIRCode` over `IORtSym` -/

/-- Variable renaming map used during ANF lowering so nested `bind`/`tryCatch` binders
    never shadow outer user or temporary variables. -/
abbrev IOVarRename := VarId → VarId

namespace IOVarRename

def update (ren : IOVarRename) (srcVar dstVar : VarId) : IOVarRename :=
  fun y => if y == srcVar then dstVar else ren y

end IOVarRename

/-- Continuation-passing lowering of `IOAction` into flat ANF `LNIRCode`, storing the resulting
    1-field `EST.Out` (`IO.Result`) object pointer into `resVar` and then running `k`, using
    only scratch temporaries `≥ tmp` (so `resVar < tmp` guarantees zero shadowing).
    Linear `IO.RealWorld` tokens are completely erased from all emitted calls. -/
def lowerIOActionInto (resVar tmp : VarId) (ren : IOVarRename) :
    IOAction → LNIRCode → LNIRCode
  | .pureUnit, k =>
    .letBind tmp .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp] .objPtr true) k)
  | .pureU64 n, k =>
    .letBind tmp .i64 (.scalar (.constU64 n))
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp] .objPtr true) k)
  | .pureBool b, k =>
    .letBind tmp .i1 (.scalar (.constBool b))
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp] .objPtr true) k)
  | .pureStr s, k =>
    .letBind tmp .objPtr (.call (ioStrLitSym s) [] .objPtr true)
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp] .objPtr true) k)
  | .pureVar x, k =>
    .letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [ren x] .objPtr true) k
  | .throwUser msgVar, k =>
    .letBind tmp .objPtr (.call IORtSym.mkIoUserError.sym [ren msgVar] .objPtr true)
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkError.sym [tmp] .objPtr true) k)
  | .throwErr errVar, k =>
    .letBind resVar .objPtr (.call IORtSym.ioResultMkError.sym [ren errVar] .objPtr true) k
  | .errMessage errVar, k =>
    .letBind tmp .objPtr (.ctorGetObj (ren errVar) 0)
      (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp] .objPtr true) k)
  | .showError errVar, k =>
    .letBind tmp .objPtr (.call IORtSym.ioResultMkError.sym [ren errVar] .objPtr true)
      (.letBind (tmp + 1) .unit (.call IORtSym.ioResultShowError.sym [tmp] .unit true)
        (.letBind (tmp + 2) .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
          (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp + 2] .objPtr true) k)))
  | .markEndInit, k =>
    .letBind tmp .unit (.call IORtSym.ioMarkEndInit.sym [] .unit true)
      (.letBind (tmp + 1) .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
        (.letBind resVar .objPtr (.call IORtSym.ioResultMkOk.sym [tmp + 1] .objPtr true) k))
  | .putStr ch strVar, k =>
    let getSym := match ch with
      | .stdout => IORtSym.getStdout.sym
      | .stderr => IORtSym.getStderr.sym
    .letBind tmp .objPtr (.call getSym [] .objPtr true)
      (.letBind resVar .objPtr (.call IORtSym.ioPrimHandlePutStr.sym [tmp, ren strVar] .objPtr true) k)
  | .getLine, k =>
    .letBind tmp .objPtr (.call IORtSym.getStdin.sym [] .objPtr true)
      (.letBind resVar .objPtr (.call IORtSym.ioPrimHandleGetLine.sym [tmp] .objPtr true) k)
  | .bind dst act1 act2, k =>
    let r1 := tmp
    let isOkVar := tmp + 1
    let freshDst := tmp + 2
    let tmpNext := tmp + 3
    lowerIOActionInto r1 tmpNext ren act1
      (.letBind isOkVar .i1 (.call IORtSym.ioResultIsOk.sym [r1] .i1 true)
        (.ite isOkVar
          (.letBind freshDst .objPtr (.call IORtSym.ioResultGetValue.sym [r1] .objPtr true)
            (lowerIOActionInto resVar tmpNext (ren.update dst freshDst) act2 k))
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
            (lowerIOActionInto resVar tmpNext (ren.update errVar freshErr) handler k))
          (.letBind resVar .objPtr (.scalar (.var r1)) k)))
  | .ite condVar t e, k =>
    .ite (ren condVar)
      (lowerIOActionInto resVar tmp ren t k)
      (lowerIOActionInto resVar tmp ren e k)

/-- Top-level world-token-erasing lowering of an `IOAction` whose free input variables are
    below `bound` (reserving `bound` for the final `EST.Out` result and `≥ bound + 1` for
    scratch temporaries). -/
def lowerIOAction (bound : VarId) (act : IOAction) : LNIRCode :=
  lowerIOActionInto bound (bound + 1) id act (.ret bound)

/-- Exact C ABI operand-count conformance for lowered IO code: every emitted extern call
    targets either an `IORtSym` entry with exact `r.sig.args.length` operands (zero un-erased
    world tokens) or an `ioStrLitSym` entry with 0 operands. -/
def externCallsIOAbiConformant : LNIRCode → Prop
  | .letBind _ _ (.call fnName args _ true) k =>
    ((∃ r : IORtSym, r.sym = fnName ∧ args.length = r.sig.args.length) ∨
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

/-! ## Value, world-trace, and environment refinement relations -/

/-- Value refinement between a source `IOSrcVal` and a runtime `Val` in `st`. -/
def ValRefinesIOSrc (st : HeapState) : IOSrcVal → Val → Prop
  | .unit, v       => v = ioWorldTokenVal
  | .u64 w, v      => v = .u64 w
  | .bool b, v     => v = .bool b
  | .str s, v      => ∃ strId, v = .objPtr strId ∧ st.readStr strId = .ok s
  | .ioErr msg, v  => ValRepresentsIOUserError st v msg

/-- Full `EST.Out` + linear `IOWorld` trace refinement:
    1. The runtime `Val` is a live 1-field `EST.Out.ok` (`tag = 0`) or `EST.Out.error` (`tag = 1`)
       constructor whose payload refines the source value / `IO.Error.userError`;
    2. The ambient `IOWorld` in `st` (`stdout`, `stderr`, `stdin`, ordered `trace`, `initialized`)
       equals the source `IOSrcResult.world` byte-for-byte. -/
def ValRefinesIOResult (st : HeapState) : IOSrcResult → Val → Prop
  | .ok sv w, v =>
    readIOWorld st = .ok w ∧
    ∃ payload, ValRepresentsIOResultOk st v payload ∧ ValRefinesIOSrc st sv payload
  | .error msg w, v =>
    readIOWorld st = .ok w ∧
    ∃ errVal, ValRepresentsIOResultError st v errVal ∧ ValRepresentsIOUserError st errVal msg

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
    and lowerer `lower`. -/
def IOLoweringSoundSpec (rt : RuntimeTable) (lower : VarId → IOAction → LNIRCode) : Prop :=
  ∀ (fuel : Nat) (bound : VarId) (senv : IOSrcEnv) (env : VarEnv)
    (st : HeapState) (w : IOWorld) (act : IOAction) (res : IOSrcResult),
    HeapIdsBounded st →
    readIOWorld st = .ok w →
    EnvRefinesIOSrc bound st senv env →
    evalIOAction senv w act = .ok res →
    ∃ v st',
      evalCodeRt rt fuel env st (lower bound act) = .ok (v, st') ∧
      ValRefinesIOResult st' res v ∧
      HeapExtends st st' ∧
      HeapIdsBounded st'

/-! ## Positive non-vacuity witness & test programs -/

/-- Seeded initial world with one `stdin` line `"world"`. -/
def witnessIOSeedWorld : IOWorld := IOWorld.withStdin ["world"]

/-- End-to-end positive witness program exercising:
    1. `markEndInit` (`lean_io_mark_end_initialization`),
    2. `putStr .stdout "hello "` (`lean_get_stdout` + `lean_io_prim_handle_put_str`),
    3. `getLine` reading `"world"` from `stdin` (`lean_get_stdin` + `lean_io_prim_handle_get_line`),
    4. `putStr .stdout` echoing the read line in exact order,
    5. `throwUser "boom"` (`lean_mk_io_user_error` + `lean_io_result_mk_error`),
    6. `tryCatch` catching `IO.Error.userError "boom"`, extracting the message via `errMessage`,
       logging it to `stderr` via `putStr .stderr`, and returning `42`! -/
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

/-- Witness program for Mutant 1 (ok/error tag swap): `pure 42`. -/
def witnessPure42Action : IOAction := .pureU64 42

/-- Witness program for Mutant 2a (dropped IO effect) and Mutant 3 (un-erased world token):
    writes `"hello"` to `stdout`. -/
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

/-! ## 5 H3.3 Step 2 Mutants for kernel-checked refutation (`*_killed`) -/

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

/-- Mutant 2a (dropped IO effect): `lean_io_prim_handle_put_str` returns `EST.Out.ok ()`
    without appending to `world.stdout`/`world.stderr` or recording the trace event. -/
def rtIOPrimHandlePutStrDropEffect : FnSem := fun args st =>
  match args with
  | [hVal, sVal] =>
    match decodeIOHandle st hVal, strArg st sVal, readIOWorld st with
    | .ok hid, .ok _, .ok _ =>
      if hid == ioStdoutHandleId || hid == ioStderrHandleId then
        let (resId, st') := st.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []
        .ok (.objPtr resId, st')
      else
        .error (.unsupportedCall "lean_io_prim_handle_put_str")
    | .error err, _, _ => .error err
    | .ok _, .error err, _ => .error err
    | .ok _, .ok _, .error err => .error err
  | _ => .error (.typeError "mutant put_str expects 2 arguments")

def mutantTableDropPutStrEffect : RuntimeTable := fun s =>
  if s == IORtSym.ioPrimHandlePutStr.sym then
    some ⟨IORtSym.ioPrimHandlePutStr.sym, IORtSym.ioPrimHandlePutStr.shim,
      IORtSym.ioPrimHandlePutStr.sig, rtIOPrimHandlePutStrDropEffect⟩
  else
    ioRuntimeTableFull s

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
          (.letBind freshDst .objPtr (.call IORtSym.ioResultGetValue.sym [r1] .objPtr true)
            (mutantLowerIOActionIntoSwapBind resVar tmpNext (ren.update dst freshDst) act2 k))
          (.letBind resVar .objPtr (.scalar (.var r1)) k)))
  | other, k => lowerIOActionInto resVar tmp ren other k

def mutantLowerSwapBindOrder (bound : VarId) (act : IOAction) : LNIRCode :=
  mutantLowerIOActionIntoSwapBind bound (bound + 1) id act (.ret bound)

/-- Mutant 3 (un-erased world token arity mismatch): passes an extra `lean_io_mk_world()`
    argument to `lean_io_prim_handle_put_str` (3 operands instead of the v4.35.0 2-operand ABI),
    violating both `externCallsIOAbiConformant` and runtime soundness. -/
def mutantLowerIOActionIntoUnerasedWorld (resVar tmp : VarId) (ren : IOVarRename) :
    IOAction → LNIRCode → LNIRCode
  | .putStr ch strVar, k =>
    let getSym := match ch with
      | .stdout => IORtSym.getStdout.sym
      | .stderr => IORtSym.getStderr.sym
    .letBind tmp .objPtr (.call getSym [] .objPtr true)
      (.letBind (tmp + 1) .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
        (.letBind resVar .objPtr
          (.call IORtSym.ioPrimHandlePutStr.sym [tmp, ren strVar, tmp + 1] .objPtr true) k))
  | .bind dst act1 act2, k =>
    let r1 := tmp
    let isOkVar := tmp + 1
    let freshDst := tmp + 2
    let tmpNext := tmp + 3
    mutantLowerIOActionIntoUnerasedWorld r1 tmpNext ren act1
      (.letBind isOkVar .i1 (.call IORtSym.ioResultIsOk.sym [r1] .i1 true)
        (.ite isOkVar
          (.letBind freshDst .objPtr (.call IORtSym.ioResultGetValue.sym [r1] .objPtr true)
            (mutantLowerIOActionIntoUnerasedWorld resVar tmpNext (ren.update dst freshDst) act2 k))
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
          (.letBind freshErr .objPtr (.call IORtSym.ioMkWorld.sym [] .objPtr true)
            (lowerIOActionInto resVar tmpNext (ren.update errVar freshErr) handler k))
          (.letBind resVar .objPtr (.scalar (.var r1)) k)))
  | other, k => lowerIOActionInto resVar tmp ren other k

def mutantLowerCatchDropsError (bound : VarId) (act : IOAction) : LNIRCode :=
  mutantLowerIOActionIntoCatchDropsErr bound (bound + 1) id act (.ret bound)

end LeanNative.Runtime
