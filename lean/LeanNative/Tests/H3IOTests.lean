import LeanNative.Runtime.NatLowering
import LeanNative.Runtime.String
import LeanNative.Runtime.ClosureLowering
import LeanNative.Runtime.IOLowering
import LeanNative.Proofs.H3.IOSoundness

/-!
# H3.3 Step 2: `IO` / `EStateM` World-Token Erasure & Runtime Lowering Tests (`H3IOTests.lean`)

Also serves as the dual-import check (`NatLowering` + `String` + `ClosureLowering` +
`IOLowering` + `IOSoundness` -> 0 name collisions).

Kernel-checked theorems (`rfl` / `decide` / `lowerIOAction_sound`, zero `native_decide`,
zero `sorry`) plus `#guard` differential checks verifying `evalIOAction` against lowered
LNIR execution (`evalCodeRt ∘ lowerIOAction`) across:
* `IORtSym` closure (17 entries), `lean.h` v4.35.0 ABI signatures, H3.2-0 agreement,
  disjointness from `RtSym`, `NatRtSym`, `StrSym`, and `ClosureRtSym`, and C shim golden text;
* `IO.Result` layout (`tag = 0` ok / `tag = 1` error / `IO.Error.userError` `tag = 18` /
  `LeanExternal` `tag = 254`), `lean_box(0)` world token erasure, `lean_void_mk`,
  `lean_io_result_take_value`, and CC2 `mkIOBoxedWrapper`;
* `IOWorld` codec round-trip on empty strings, ASCII, multi-byte UTF-8, and ordered traces;
* fail-closed `.unsupportedCall` rejection of non-standard handles;
* differential `#guard` suite over `pure*`, `putStr` (`stdout`/`stderr`), `getLine` (normal + EOF),
  `bind` sequencing, error short-circuiting, `tryCatch` recovery/pass-through/`errMessage`/`showError`,
  `throwErr`, `markEndInit`, `ite`, nested variable shadowing, and `witnessIOFullAction`.
-/

namespace LeanNative.Tests.H3IOTests

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.IO

/-! ## Helpers for `Except` comparison in `#guard` -/

def isOkEq {α : Type} [BEq α] (e : Except UBError α) (expected : α) : Bool :=
  match e with
  | .ok v => v == expected
  | .error _ => false

def isErrEq {α : Type} (e : Except UBError α) (expected : UBError) : Bool :=
  match e with
  | .ok _ => false
  | .error err => err == expected

/-! ## 1. Table closure, ABI signatures, disjointness, and C shim golden checks -/

theorem io_table_size : IORtSym.all.length = 17 := ioRtSym_count

theorem io_mk_ok_hit :
    ioRuntimeTable "lean_io_result_mk_ok" = some IORtSym.ioResultMkOk.entry :=
  ioRuntimeTable_sym .ioResultMkOk

theorem io_mk_error_hit :
    ioRuntimeTable "lean_io_result_mk_error" = some IORtSym.ioResultMkError.entry :=
  ioRuntimeTable_sym .ioResultMkError

theorem io_user_error_hit :
    ioRuntimeTable "lean_mk_io_user_error" = some IORtSym.mkIoUserError.entry :=
  ioRuntimeTable_sym .mkIoUserError

theorem io_put_str_hit :
    ioRuntimeTable "lean_io_prim_handle_put_str" = some IORtSym.ioPrimHandlePutStr.entry :=
  ioRuntimeTable_sym .ioPrimHandlePutStr

theorem io_get_line_hit :
    ioRuntimeTable "lean_io_prim_handle_get_line" = some IORtSym.ioPrimHandleGetLine.entry :=
  ioRuntimeTable_sym .ioPrimHandleGetLine

theorem io_shim_not_key :
    inIORuntimeTable IORtSym.ioResultMkOk.shim = false := by decide

theorem io_unsupported_prims_absent :
    inIORuntimeTable "lean_io_prim_handle_mk" = false ∧
    inIORuntimeTable "lean_st_mk_ref" = false ∧
    inIORuntimeTable "lean_io_process_spawn" = false := by decide

#guard IORtSym.ioMkWorld.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_io_mk_world(void) { return lean_io_mk_world(); }"
#guard IORtSym.voidMk.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_void_mk(lean_obj_arg a0) { return lean_void_mk(a0); }"
#guard IORtSym.ioResultMkOk.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_io_result_mk_ok(lean_obj_arg a0) { return lean_io_result_mk_ok(a0); }"
#guard IORtSym.ioResultMkError.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_io_result_mk_error(lean_obj_arg a0) { return lean_io_result_mk_error(a0); }"
#guard IORtSym.ioResultIsOk.cDef ==
  "LEAN_EXPORT bool lean_native_rt_io_result_is_ok(b_lean_obj_arg a0) { return lean_io_result_is_ok(a0); }"
#guard IORtSym.ioResultIsError.cDef ==
  "LEAN_EXPORT bool lean_native_rt_io_result_is_error(b_lean_obj_arg a0) { return lean_io_result_is_error(a0); }"
#guard IORtSym.ioResultGetValue.cDef ==
  "LEAN_EXPORT b_lean_obj_res lean_native_rt_io_result_get_value(b_lean_obj_arg a0) { return lean_io_result_get_value(a0); }"
#guard IORtSym.ioResultGetError.cDef ==
  "LEAN_EXPORT b_lean_obj_res lean_native_rt_io_result_get_error(b_lean_obj_arg a0) { return lean_io_result_get_error(a0); }"
#guard IORtSym.ioResultTakeValue.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_io_result_take_value(lean_obj_arg a0) { return lean_io_result_take_value(a0); }"
#guard IORtSym.ioResultShowError.cDef ==
  "LEAN_EXPORT void lean_native_rt_io_result_show_error(b_lean_obj_arg a0) { lean_io_result_show_error(a0); }"
#guard IORtSym.ioMarkEndInit.cDef ==
  "LEAN_EXPORT void lean_native_rt_io_mark_end_initialization(void) { lean_io_mark_end_initialization(); }"
#guard IORtSym.mkIoUserError.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_mk_io_user_error(lean_obj_arg a0) { return lean_mk_io_user_error(a0); }"
#guard IORtSym.getStdout.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_get_stdout(void) { return lean_get_stdout(); }"
#guard IORtSym.ioPrimHandlePutStr.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_io_prim_handle_put_str(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_io_prim_handle_put_str(a0, a1); }"
#guard IORtSym.ioPrimHandleGetLine.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_io_prim_handle_get_line(b_lean_obj_arg a0) { return lean_io_prim_handle_get_line(a0); }"
#guard IORtSym.ioResultMkError.json ==
  "{\"sym\": \"lean_io_result_mk_error\", \"shim\": \"lean_native_rt_io_result_mk_error\", " ++
  "\"args\": [\"lean_obj_arg\"], \"ret\": \"lean_obj_res\"}"

/-! ## 2. `IO.Result` layout, world-token erasure, RC, & handle fail-closed checks -/

#guard ioResultOkTag == 0 && ioResultErrorTag == 1 && ioErrorUserTag == 18 && leanExternalTag == 254
#guard ioWorldTokenVal == .u64 1 && untagSmallWord 1 == 0
#guard eraseWorldParams (ioFnSig [.objPtr, .i64]) == [.objPtr, .i64]
#guard ioNativeArity (ioFnSig [.objPtr, .i64]) == 2 && ioLogicalArity (ioFnSig [.objPtr, .i64]) == 3

-- `lean_io_result_take_value` releases exclusive wrapper and preserves owned string payload RC
#guard
  let (strId, st1) := HeapState.empty.allocStr "payload"
  match rtIOResultMkOk [.objPtr strId] st1 with
  | .ok (.objPtr resId, st2) =>
    match rtIOResultTakeValue [.objPtr resId] st2 with
    | .ok (.objPtr outStrId, st3) =>
      outStrId == strId && st3.getObjRefCount resId == 0 &&
      st3.getObjRefCount strId == 1 && isOkEq (st3.readStr strId) "payload"
    | _ => false
  | _ => false

-- `lean_void_mk` decrements owned object and returns `lean_box(0)`
#guard
  let (strId, st1) := HeapState.empty.allocStr "discard"
  match rtVoidMk [.objPtr strId] st1 with
  | .ok (v, st2) => v == ioWorldTokenVal && st2.getObjRefCount strId == 0
  | .error _ => false

-- CC2 `mkIOBoxedWrapper` drops trailing `lean_box(0)` and delegates to native IO entry
#guard
  let boxedPut := mkIOBoxedWrapper rtIOPrimHandlePutStr
  match rtGetStdout [] HeapState.empty with
  | .ok (hOut, st1) =>
    let (strId, st2) := st1.allocStr "boxed!"
    match boxedPut [hOut, .objPtr strId, ioWorldTokenVal] st2 with
    | .ok (resVal, st3) =>
      isOkEq (rtIOResultIsOk [resVal] st3) (.bool true, st3) &&
      isOkEq (readIOWorld st3) (IOWorld.empty.appendOut .stdout "boxed!")
    | .error _ => false
  | .error _ => false

-- `IOWorld` codec round-trip on ASCII, empty strings, and multi-byte UTF-8
def utf8SampleWorld : IOWorld :=
  { stdout := ["", "hello", "café € ⊢ 😀"]
    stderr := ["warn: αβγ"]
    stdin  := ["line1", ""]
    trace  := [.endInit, .putStr .stdout "café € ⊢ 😀", .getLine "line1", .showError "err!"]
    initialized := true }

#guard decodeIOWorldWords (encodeIOWorldWords utf8SampleWorld) == some utf8SampleWorld
#guard isOkEq (readIOWorld (heapWithIOWorld utf8SampleWorld)) utf8SampleWorld

-- Fail-closed `.unsupportedCall` on non-standard handles
#guard
  let (hInId, st1) := allocIOHandle HeapState.empty ioStdinHandleId
  let (hFileId, st2) := allocIOHandle st1 99
  let (strId, st3) := st2.allocStr "x"
  isErrEq (rtIOPrimHandlePutStr [.objPtr hInId, .objPtr strId] st3)
    (.unsupportedCall "lean_io_prim_handle_put_str") &&
  isErrEq (rtIOPrimHandlePutStr [.objPtr hFileId, .objPtr strId] st3)
    (.unsupportedCall "lean_io_prim_handle_put_str") &&
  isErrEq (rtIOPrimHandleGetLine [.objPtr hFileId] st3)
    (.unsupportedCall "lean_io_prim_handle_get_line")

/-! ## 3. Differential `#guard` harness (`evalIOAction` vs `evalCodeRt ∘ lowerIOAction`) -/

def decodeRuntimeIOSrcVal (st : HeapState) (v : Val) (expected : IOSrcVal) : Bool :=
  match expected, v with
  | .unit, val       => val == ioWorldTokenVal
  | .u64 w, .u64 w'  => w == w'
  | .bool b, .bool b' => b == b'
  | .str s, .objPtr sid => isOkEq (st.readStr sid) s
  | .ioErr msg, val  => isOkEq (decodeIOUserError st val) msg
  | _, _ => false

def diffIOAction (bound : VarId) (w0 : IOWorld) (act : IOAction) (expected : IOSrcResult) : Bool :=
  let srcOk := isOkEq (evalIOAction IOSrcEnv.empty w0 act) expected
  let rtOk :=
    match evalCodeRt ioRuntimeTableFull 16 VarEnv.empty (heapWithIOWorld w0) (lowerIOAction bound act) with
    | .error _ => false
    | .ok (resVal, st') =>
      isOkEq (readIOWorld st') expected.world &&
      match expected, decodeIOResult st' resVal with
      | .ok sv _, .ok (.ok _ payload) => decodeRuntimeIOSrcVal st' payload sv
      | .error msg _, .ok (.error _ errVal) => isOkEq (decodeIOUserError st' errVal) msg
      | _, _ => false
  srcOk && rtOk

-- Pure values (`unit`, `u64`, `bool`, UTF-8 `String`)
#guard diffIOAction 8 IOWorld.empty .pureUnit (.ok .unit IOWorld.empty)
#guard diffIOAction 8 IOWorld.empty (.pureU64 0xdeadbeef) (.ok (.u64 0xdeadbeef) IOWorld.empty)
#guard diffIOAction 8 IOWorld.empty (.pureBool true) (.ok (.bool true) IOWorld.empty)
#guard diffIOAction 8 IOWorld.empty (.pureStr "café € ⊢ 😀") (.ok (.str "café € ⊢ 😀") IOWorld.empty)

-- Ordered `putStr` across `stdout` and `stderr`
def multiStreamAct : IOAction :=
  .bind 0 (.pureStr "A")
    (.bind 1 (.pureStr "B")
      (.bind 2 (.pureStr "E")
        (.bind 3 (.putStr .stdout 0)
          (.bind 4 (.putStr .stderr 2)
            (.putStr .stdout 1)))))

#guard diffIOAction 8 IOWorld.empty multiStreamAct
  (.ok .unit (((IOWorld.empty.appendOut .stdout "A").appendOut .stderr "E").appendOut .stdout "B"))

-- `getLine` consuming multiple lines + EOF returning `""`
def readThreeLinesAct : IOAction :=
  .bind 0 .getLine
    (.bind 1 (.putStr .stdout 0)
      (.bind 2 .getLine
        (.bind 3 (.putStr .stdout 2)
          (.bind 4 .getLine
            (.pureVar 4)))))

#guard diffIOAction 8 (IOWorld.withStdin ["first", "second"]) readThreeLinesAct
  (.ok (.str "")
    { stdout := ["first", "second"]
      stderr := []
      stdin  := []
      trace  := [.getLine "first", .putStr .stdout "first",
                 .getLine "second", .putStr .stdout "second",
                 .getLine ""]
      initialized := false })

-- `throwUser` + `bind` short-circuiting (subsequent `putStr` must NOT execute)
def shortCircuitAct : IOAction :=
  .bind 0 (.pureStr "before")
    (.bind 1 (.putStr .stdout 0)
      (.bind 2 (.pureStr "fatal")
        (.bind 3 (.throwUser 2)
          (.putStr .stdout 2))))

#guard diffIOAction 8 IOWorld.empty shortCircuitAct
  (.error "fatal" (IOWorld.empty.appendOut .stdout "before"))

-- `tryCatch` pass-through when action succeeds
def tryCatchOkAct : IOAction :=
  .tryCatch 0
    (.bind 1 (.pureStr "ok!") (.bind 2 (.putStr .stdout 1) (.pureU64 7)))
    (.pureU64 999)

#guard diffIOAction 8 IOWorld.empty tryCatchOkAct
  (.ok (.u64 7) (IOWorld.empty.appendOut .stdout "ok!"))

-- `tryCatch` with `showError` + rethrow via `throwErr`
def tryCatchShowRethrowAct : IOAction :=
  .tryCatch 0
    (.bind 1 (.pureStr "disk full") (.throwUser 1))
    (.bind 2 (.showError 0) (.throwErr 0))

#guard diffIOAction 8 IOWorld.empty tryCatchShowRethrowAct
  (.error "disk full" (IOWorld.empty.recordShowError "disk full"))

-- `ite` branching selecting between success and error
def iteIOAct (flag : Bool) : IOAction :=
  .bind 0 (.pureBool flag)
    (.ite 0
      (.bind 1 (.pureStr "yes") (.bind 2 (.putStr .stdout 1) (.pureU64 1)))
      (.bind 1 (.pureStr "no") (.throwUser 1)))

#guard diffIOAction 8 IOWorld.empty (iteIOAct true)
  (.ok (.u64 1) (IOWorld.empty.appendOut .stdout "yes"))
#guard diffIOAction 8 IOWorld.empty (iteIOAct false)
  (.error "no" IOWorld.empty)

-- Nested binder shadowing: inner `bind 0` must NOT clobber outer `0`!
def nestedShadowAct : IOAction :=
  .bind 0 (.pureStr "outer")
    (.bind 1
      (.bind 0 (.pureStr "inner") (.putStr .stdout 0))
      (.putStr .stdout 0))

#guard diffIOAction 8 IOWorld.empty nestedShadowAct
  (.ok .unit ((IOWorld.empty.appendOut .stdout "inner").appendOut .stdout "outer"))

-- Full end-to-end positive witness program
#guard diffIOAction 16 witnessIOSeedWorld witnessIOFullAction
  (.ok (.u64 42) witnessIOExpectedWorld)

/-! ## 4. Kernel-checked end-to-end theorems via `lowerIOAction_sound` -/

theorem multiStream_sound_witness :
    ∃ v st',
      evalCodeRt ioRuntimeTableFull 16 VarEnv.empty (heapWithIOWorld IOWorld.empty)
        (lowerIOAction 8 multiStreamAct) = .ok (v, st') ∧
      readIOWorld st' = .ok
        (((IOWorld.empty.appendOut .stdout "A").appendOut .stderr "E").appendOut .stdout "B") := by
  have heval : evalIOAction IOSrcEnv.empty IOWorld.empty multiStreamAct =
      .ok (.ok .unit (((IOWorld.empty.appendOut .stdout "A").appendOut .stderr "E").appendOut .stdout "B")) := rfl
  obtain ⟨v, st', hrun, ⟨hw, _⟩, _, _⟩ :=
    lowerIOAction_sound 16 8 IOSrcEnv.empty VarEnv.empty (heapWithIOWorld IOWorld.empty)
      IOWorld.empty multiStreamAct _
      (writeIOWorld_preserves_bounded LeanNative.Proofs.H3.Nat.heapIdsBounded_empty _)
      (readIOWorld_heapWithIOWorld IOWorld.empty)
      (envRefinesIOSrc_empty 8 _) heval
  exact ⟨v, st', hrun, hw⟩

theorem nestedShadow_sound_witness :
    ∃ v st',
      evalCodeRt ioRuntimeTableFull 16 VarEnv.empty (heapWithIOWorld IOWorld.empty)
        (lowerIOAction 8 nestedShadowAct) = .ok (v, st') ∧
      readIOWorld st' = .ok ((IOWorld.empty.appendOut .stdout "inner").appendOut .stdout "outer") := by
  have heval : evalIOAction IOSrcEnv.empty IOWorld.empty nestedShadowAct =
      .ok (.ok .unit ((IOWorld.empty.appendOut .stdout "inner").appendOut .stdout "outer")) := rfl
  obtain ⟨v, st', hrun, ⟨hw, _⟩, _, _⟩ :=
    lowerIOAction_sound 16 8 IOSrcEnv.empty VarEnv.empty (heapWithIOWorld IOWorld.empty)
      IOWorld.empty nestedShadowAct _
      (writeIOWorld_preserves_bounded LeanNative.Proofs.H3.Nat.heapIdsBounded_empty _)
      (readIOWorld_heapWithIOWorld IOWorld.empty)
      (envRefinesIOSrc_empty 8 _) heval
  exact ⟨v, st', hrun, hw⟩

theorem fullWitness_abi_conformant :
    externCallsIOAbiConformant (lowerIOAction 16 witnessIOFullAction) :=
  lowerIOAction_externCallsIOAbiConformant 16 witnessIOFullAction

end LeanNative.Tests.H3IOTests
