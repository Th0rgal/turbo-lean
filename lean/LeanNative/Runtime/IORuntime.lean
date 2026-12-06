import LeanNative.Runtime.String
import LeanNative.Runtime.ClosureRuntime

/-!
# H3.3 Step 2: `IO` / `EStateM` World-Token Erasure & Runtime Model (`IORuntime.lean`)

Formal model of Lean 4's `IO` / `EST` (`EStateM IO.Error IO.RealWorld`) runtime objects,
linear `RealWorld` token erasure, boxed scalar payloads, `IO.FS.Stream` closure structures,
and `IO.FS.Handle` primitives (`include/lean/lean.h`, v4.36.0, lines 124, 362–363, 3172–3180,
3223–3254, 3280; `Init/System/ST.lean:68–95`; `Init/System/IOError.lean:24–150`;
`Init/System/IO.lean:701–869`; `docs/H3_RUNTIME_OBJECTS.md` §2.4 CC2, §3.6) directly over
`LeanNative.Semantics.Val` and `LeanNative.Semantics.HeapState`:

* **Boxed `lean_obj_arg` payloads in `IO.Result`**:
  - `lean_io_result_mk_ok` / `lean_io_result_mk_error` enforce `isLeanObjVal` (either a heap
    `.objPtr` or a tagged immediate scalar `(w &&& 1) == 1`): raw unboxed `.i64`/`.i1` scalars
    are rejected fail-closed!
  - `lean_box_uint64(n)` allocates `lean_alloc_ctor(0, 0, sizeof(uint64_t))` (`tag = 0`,
    `objFields = []`, `scalarFields = [.u64 n]`); `lean_unbox_uint64` reads scalar field 0.
  - `lean_box(n)` returns the tagged immediate `.u64 ((n <<< 1) ||| 1)` (used for `Bool`:
    `false ↦ lean_box(0) = 1`, `true ↦ lean_box(1) = 3`); `lean_unbox` shifts right by 1.
  - Because `pure ()` stores `lean_box(0) = .u64 1` while `pure (1 : UInt64)` stores a boxed
    `.objPtr boxId`, `pure ()` and `pure (1 : UInt64)` are strictly distinct at runtime.
* **`IO.Result` (`EST.Out` / `EStateM.Result`) layout**:
  - `EST.Out.ok a w` (`tag = 0`, `ioResultOkTag`) lowers to `lean_io_result_mk_ok(a)`:
    `lean_alloc_ctor(0, 1, 0)` with `objFields = [a]` and `scalarFields = []` (world erased).
  - `EST.Out.error e w` (`tag = 1`, `ioResultErrorTag`) lowers to `lean_io_result_mk_error(e)`:
    `lean_alloc_ctor(1, 1, 0)` with `objFields = [e]` and `scalarFields = []` (world erased).
  - `IO.Error.userError msg` (`tag = 18`, `ioErrorUserTag`, `Init/System/IOError.lean:140`)
    lowers to `lean_mk_io_user_error(msg)`: `lean_alloc_ctor(18, 1, 0)` with `objFields = [msg]`.
  - `lean_io_result_show_error` formats `"uncaught exception: " ++ msg` to `stderr`, matching
    `src/runtime/io.cpp`.
* **`IO.FS.Stream` vs `IO.FS.Handle` separation (`Init/System/IO.lean:701,742-754,862-869`)**:
  - `lean_get_stdout()`, `lean_get_stderr()`, and `lean_get_stdin()` return owned `IO.FS.Stream`
    constructor objects (`tag = 0`, 6 closure fields: `flush`, `read`, `write`, `getLine` (idx 3),
    `putStr` (idx 4), `isTty`), NOT `LeanExternal` `FILE*` handles!
  - `putStr` / `getLine` on standard streams project field 4 / field 3, retain (`incRef`),
    release the stream (`decRef`), and dispatch through `lean_apply_2` / `lean_apply_1` over
    `ioStreamFnTable` (`docs/H3_RUNTIME_OBJECTS.md` §3.6).
  - `lean_io_prim_handle_put_str` / `lean_io_prim_handle_get_line` operate strictly on
    `LeanExternal` (`tag = 254`) `IO.FS.Handle` objects; passing an `IO.FS.Stream` to them
    fails closed with `.typeError`, and non-standard handles fail closed with `.unsupportedCall`.
* **Linear `RealWorld` token erasure (`lean_box(0)`, CC2)** & **linear `IOWorld` channel**:
  - `IOWorld` (`stdout`, `stderr`, `stdin`, ordered `trace`, `initialized`) lives in reserved
    `HeapState.buffers[ioWorldBufId]` (`0`), completely disjoint from `heapObjs` (`id ≥ 1`).
* **Closed `IORtSym` enumeration (21 entries)**:
  - Exact `lean.h` v4.36.0 & `libleanshared` ABI signatures, composed with `closureRuntimeTable`
    (`lean_apply_1..16`) and `leanRuntimeTable` in `ioRuntimeTableFull`.

All proofs live in `LeanNative.Proofs.H3.IOSoundness` so `audit-spec --policy strict-proofs`
sees zero `inductive`, `structure`, or spec `def` declarations inside `Proofs/`.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## `lean.h` (`v4.36.0`) IO ABI constants -/

/-- `EST.Out.ok` / `EStateM.Result.ok` constructor tag (`lean.h:3175, 3191`). -/
def ioResultOkTag : Nat := 0

/-- `EST.Out.error` / `EStateM.Result.error` constructor tag (`lean.h:3176, 3196`). -/
def ioResultErrorTag : Nat := 1

/-- `IO.Error.userError` constructor tag (`Init/System/IOError.lean:140`, constructor index 18). -/
def ioErrorUserTag : Nat := 18

/-- `IO.FS.Stream` structure constructor tag (`Init/System/IO.lean:701`, 6 closure fields). -/
def ioStreamCtorTag : Nat := 0

/-- Field indices of `IO.FS.Stream` (`Init/System/IO.lean:701-735`):
    `0 = flush`, `1 = read`, `2 = write`, `3 = getLine`, `4 = putStr`, `5 = isTty`. -/
def ioStreamFlushIdx   : Nat := 0
def ioStreamReadIdx    : Nat := 1
def ioStreamWriteIdx   : Nat := 2
def ioStreamGetLineIdx : Nat := 3
def ioStreamPutStrIdx  : Nat := 4
def ioStreamIsTtyIdx   : Nat := 5

/-- `LeanExternal` (`lean.h:112`): heap object tag for external handle objects (`IO.FS.Handle`). -/
def leanExternalTag : Nat := 254

/-- Erased `IO.RealWorld` / `Void` / `Unit` runtime token: `lean_box(0)` (`lean.h:3168`). -/
def ioWorldTokenVal : Val := .u64 (tagSmallWord 0)

/-- Boxed `Bool` runtime representation (`lean.h:349`): `false ↦ lean_box(0) = 1`,
    `true ↦ lean_box(1) = 3`. -/
def ioBoxedBoolVal (b : Bool) : Val :=
  .u64 (tagSmallWord (if b then 1 else 0))

/-- Prefix emitted by `lean_io_result_show_error` (`src/runtime/io.cpp`) before the error message. -/
def ioUncaughtExceptionPrefix : String := "uncaught exception: "

/-- Reserved `HeapState.buffers` ID for the ambient `IOWorld` state (`0`, disjoint from all
    allocated object/buffer IDs which start at `nextId + 1 ≥ 1`). -/
def ioWorldBufId : Nat := 0

/-- Standard handle identifiers stored in `LeanExternal` `IO.FS.Handle` objects. -/
def ioStdinHandleId  : Nat := 0
def ioStdoutHandleId : Nat := 1
def ioStderrHandleId : Nat := 2

/-- Distinct closure function IDs backing `IO.FS.Stream` method closures in `ioStreamFnTable`. -/
def ioStdoutPutStrFnId       : Nat := 1001
def ioStderrPutStrFnId       : Nat := 1002
def ioStdinGetLineFnId       : Nat := 1003
def ioStreamUnsupported1FnId : Nat := 1004
def ioStreamUnsupported2FnId : Nat := 1005

/-- True iff `v` is a valid Lean `lean_obj_arg` value: either a heap `.objPtr` or a tagged
    immediate scalar (`lean_is_scalar`, low bit `1`). Raw unboxed `.bool` / even `.u64` / `.unit`
    values are NOT valid `lean_obj_arg` payloads in `IO.Result` field 0 (`lean.h:348-350,3190`). -/
def isLeanObjVal : Val → Bool
  | .objPtr _ => true
  | .u64 w => (w &&& 1) == 1
  | _ => false

/-! ## IO channels, ordered event trace, and linear `IOWorld` model -/

/-- Output stream channel modeled in H3.3 Step 2 (`stdout` and `stderr`). -/
inductive IOChannel where
  | stdout
  | stderr
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Observable IO effect events recorded in execution order. -/
inductive IOEvent where
  | putStr    (channel : IOChannel) (s : String)
  | getLine   (s : String)
  | showError (msg : String)
  | endInit
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Linear abstract world state (`IO.RealWorld`) threaded by `EStateM` / `IO`. -/
structure IOWorld where
  stdout      : List String := []
  stderr      : List String := []
  stdin       : List String := []
  trace       : List IOEvent := []
  initialized : Bool := false
  deriving Repr, DecidableEq, Inhabited, BEq

namespace IOWorld

/-- Initial empty world state with empty streams and trace. -/
def empty : IOWorld := {}

/-- Seed an empty world with a list of queued `stdin` lines. -/
def withStdin (lines : List String) : IOWorld :=
  { stdin := lines }

/-- Append string `s` to `channel` (`stdout` or `stderr`) and record the event in `trace`. -/
def appendOut (w : IOWorld) (ch : IOChannel) (s : String) : IOWorld :=
  match ch with
  | .stdout => { w with stdout := w.stdout ++ [s], trace := w.trace ++ [.putStr .stdout s] }
  | .stderr => { w with stderr := w.stderr ++ [s], trace := w.trace ++ [.putStr .stderr s] }

/-- Read the next line from `stdin` (returning `""` on EOF per `Init/System/IO.lean:860`)
    and record `.getLine` in `trace`. -/
def popIn (w : IOWorld) : String × IOWorld :=
  match w.stdin with
  | line :: rest => (line, { w with stdin := rest, trace := w.trace ++ [.getLine line] })
  | [] => ("", { w with trace := w.trace ++ [.getLine ""] })

/-- Record `lean_io_result_show_error`: prints `"uncaught exception: " ++ msg` to `stderr`
    and records `.showError ("uncaught exception: " ++ msg)` in `trace`, matching `io.cpp`. -/
def recordShowError (w : IOWorld) (msg : String) : IOWorld :=
  let formatted := ioUncaughtExceptionPrefix ++ msg
  { w with stderr := w.stderr ++ [formatted], trace := w.trace ++ [.showError formatted] }

/-- Record `lean_io_mark_end_initialization`. -/
def markEndInit (w : IOWorld) : IOWorld :=
  { w with initialized := true, trace := w.trace ++ [.endInit] }

end IOWorld

/-! ## Side-condition-free `IOWorld` codec into `HeapState.buffers[ioWorldBufId]` -/

/-- Delimiter words outside `0..255` (UTF-8 byte range) for injective `IOWorld` serialization. -/
def ioDelimStrEnd    : UInt64 := 256
def ioDelimListEnd   : UInt64 := 257
def ioTagEvPutStdout : UInt64 := 258
def ioTagEvPutStderr : UInt64 := 259
def ioTagEvGetLine   : UInt64 := 260
def ioTagEvShowError : UInt64 := 261
def ioTagEvEndInit   : UInt64 := 262

/-- Encode raw bytes into `UInt64` words in `0..255`. -/
def ioEncodeBytesWords (bs : List UInt8) : List UInt64 :=
  bs.map UInt8.toUInt64

/-- Decode `UInt64` words strictly below `256` back to raw bytes. -/
def ioDecodeBytesWords : List UInt64 → Option (List UInt8)
  | [] => some []
  | w :: rest =>
    if w < 256 then (ioDecodeBytesWords rest).map (w.toUInt8 :: ·)
    else none

/-- Encode a `String` as its UTF-8 bytes in `0..255`. -/
def ioEncodeStrWords (s : String) : List UInt64 :=
  ioEncodeBytesWords s.toByteArray.data.toList

/-- Decode UTF-8 byte words back into a `String`, validating UTF-8. -/
def ioDecodeStrWords (ws : List UInt64) : Option String :=
  (ioDecodeBytesWords ws).bind fun bs => String.fromUTF8? ⟨bs.toArray⟩

/-- Encode one `IOEvent` using tag words `258..262` (never using `256` or `257`). -/
def ioEncodeEventWords : IOEvent → List UInt64
  | .putStr .stdout s => ioTagEvPutStdout :: ioEncodeStrWords s
  | .putStr .stderr s => ioTagEvPutStderr :: ioEncodeStrWords s
  | .getLine s        => ioTagEvGetLine   :: ioEncodeStrWords s
  | .showError msg    => ioTagEvShowError :: ioEncodeStrWords msg
  | .endInit          => [ioTagEvEndInit]

/-- Decode one `IOEvent` from its tagged word list. -/
def ioDecodeEventWords : List UInt64 → Option IOEvent
  | w :: rest =>
    if w == ioTagEvPutStdout then (ioDecodeStrWords rest).map (.putStr .stdout)
    else if w == ioTagEvPutStderr then (ioDecodeStrWords rest).map (.putStr .stderr)
    else if w == ioTagEvGetLine then (ioDecodeStrWords rest).map .getLine
    else if w == ioTagEvShowError then (ioDecodeStrWords rest).map .showError
    else if w == ioTagEvEndInit && rest.isEmpty then some .endInit
    else none
  | [] => none

/-- Terminate each chunk in `xss` with `delim` and concatenate. -/
def ioJoinWithDelim (delim : UInt64) : List (List UInt64) → List UInt64
  | [] => []
  | xs :: rest => xs ++ delim :: ioJoinWithDelim delim rest

/-- Structural decoder inverse to `ioJoinWithDelim delim` when no chunk contains `delim`. -/
def ioSplitByDelimAux (delim : UInt64) (cur : List UInt64) :
    List UInt64 → Option (List (List UInt64))
  | [] => if cur.isEmpty then some [] else none
  | w :: rest =>
    if w == delim then
      (ioSplitByDelimAux delim [] rest).map (cur.reverse :: ·)
    else
      ioSplitByDelimAux delim (w :: cur) rest

def ioSplitByDelim (delim : UInt64) (ws : List UInt64) : Option (List (List UInt64)) :=
  ioSplitByDelimAux delim [] ws

/-- Encode an `IOWorld` into a flat `List UInt64` (bijective across all `IOWorld` values). -/
def encodeIOWorldWords (w : IOWorld) : List UInt64 :=
  ioJoinWithDelim ioDelimListEnd
    [ ioJoinWithDelim ioDelimStrEnd (w.stdout.map ioEncodeStrWords)
    , ioJoinWithDelim ioDelimStrEnd (w.stderr.map ioEncodeStrWords)
    , ioJoinWithDelim ioDelimStrEnd (w.stdin.map ioEncodeStrWords)
    , ioJoinWithDelim ioDelimStrEnd (w.trace.map ioEncodeEventWords)
    , [if w.initialized then 1 else 0] ]

/-- Decode a flat `List UInt64` back into `IOWorld`. -/
def decodeIOWorldWords (ws : List UInt64) : Option IOWorld :=
  match ioSplitByDelim ioDelimListEnd ws with
  | some [outW, errW, inW, trW, [initW]] =>
    match ioSplitByDelim ioDelimStrEnd outW >>= List.mapM ioDecodeStrWords,
          ioSplitByDelim ioDelimStrEnd errW >>= List.mapM ioDecodeStrWords,
          ioSplitByDelim ioDelimStrEnd inW  >>= List.mapM ioDecodeStrWords,
          ioSplitByDelim ioDelimStrEnd trW  >>= List.mapM ioDecodeEventWords with
    | some stdout, some stderr, some stdin, some trace =>
      if initW == 0 then some { stdout, stderr, stdin, trace, initialized := false }
      else if initW == 1 then some { stdout, stderr, stdin, trace, initialized := true }
      else none
    | _, _, _, _ => none
  | _ => none

/-- Read the linear `IOWorld` from `HeapState`. Absent buffer defaults to `IOWorld.empty`;
    a corrupted world buffer fails closed with `.typeError`. -/
def readIOWorld (st : HeapState) : Except UBError IOWorld :=
  match st.findBuffer ioWorldBufId with
  | none => .ok IOWorld.empty
  | some buf =>
    match decodeIOWorldWords buf.data.toList with
    | some w => .ok w
    | none => .error (.typeError "readIOWorld: corrupted IO world buffer")

/-- Write the updated `IOWorld` into `HeapState.buffers[ioWorldBufId]`, leaving `nextId`,
    `storageMaps`, `refCounts`, and `heapObjs` completely unchanged. -/
def writeIOWorld (st : HeapState) (w : IOWorld) : HeapState :=
  let buf : ArrayBuffer :=
    { id := ioWorldBufId, exclusive := true, data := (encodeIOWorldWords w).toArray }
  { st with buffers := buf :: st.buffers.filter (fun b => b.id != ioWorldBufId) }

/-- Construct an initial `HeapState` seeded with `w` (e.g. preset `stdin` lines). -/
def heapWithIOWorld (w : IOWorld) : HeapState :=
  writeIOWorld HeapState.empty w

/-! ## Boxed scalars, `IO.Result` (`EST.Out`), `IO.Error`, `IO.FS.Stream`, and `IO.FS.Handle` -/

/-- Decoded view of a live `EST.Out` (`IO.Result`) heap object. -/
inductive IOResultView where
  | ok    (objId : Nat) (val : Val)
  | error (objId : Nat) (err : Val)
  deriving Repr, DecidableEq, Inhabited

/-- Representation predicate: `v` in `st` is a live boxed `UInt64` object (`lean_box_uint64`,
    `lean.h:3117-3121`: `lean_alloc_ctor(0, 0, sizeof(uint64_t))`). -/
def ValRepresentsBoxedUInt64 (st : HeapState) (v : Val) (w : UInt64) : Prop :=
  ∃ objId o,
    v = .objPtr objId ∧
    st.liveHeapObj objId = .ok o ∧
    o.tag = 0 ∧
    o.objFields = [] ∧
    o.scalarFields = [.u64 w]

/-- Representation predicate: `v` in `st` is a live `EST.Out.ok` constructor (`tag = 0`,
    1 boxed `lean_obj_arg` field `val`, `scalarFields = []`, world token erased). -/
def ValRepresentsIOResultOk (st : HeapState) (v : Val) (val : Val) : Prop :=
  isLeanObjVal val = true ∧
  ∃ objId o,
    v = .objPtr objId ∧
    st.liveHeapObj objId = .ok o ∧
    o.tag = ioResultOkTag ∧
    o.objFields = [val] ∧
    o.scalarFields = []

/-- Representation predicate: `v` in `st` is a live `EST.Out.error` constructor (`tag = 1`,
    1 boxed `lean_obj_arg` field `err`, `scalarFields = []`, world token erased). -/
def ValRepresentsIOResultError (st : HeapState) (v : Val) (err : Val) : Prop :=
  isLeanObjVal err = true ∧
  ∃ objId o,
    v = .objPtr objId ∧
    st.liveHeapObj objId = .ok o ∧
    o.tag = ioResultErrorTag ∧
    o.objFields = [err] ∧
    o.scalarFields = []

/-- Representation predicate: `v` in `st` is a live `IO.Error.userError msg` constructor
    (`tag = 18`, 1 object field holding a live string object encoding `msg`). -/
def ValRepresentsIOUserError (st : HeapState) (v : Val) (msg : String) : Prop :=
  ∃ objId o strId,
    v = .objPtr objId ∧
    st.liveHeapObj objId = .ok o ∧
    o.tag = ioErrorUserTag ∧
    o.objFields = [.objPtr strId] ∧
    o.scalarFields = [] ∧
    st.readStr strId = .ok msg

/-- Representation predicate: `v` in `st` is a live `IO.FS.Stream` constructor (`tag = 0`,
    6 closure fields) whose `getLine` (idx 3) and `putStr` (idx 4) closures target
    `getLineFnId` (arity 1) and `putStrFnId` (arity 2). -/
def ValRepresentsIOStream (st : HeapState) (v : Val) (getLineFnId putStrFnId : Nat) : Prop :=
  ∃ objId o c0 c1 c2 c3 c4 c5,
    v = .objPtr objId ∧
    st.liveHeapObj objId = .ok o ∧
    o.tag = ioStreamCtorTag ∧
    o.objFields = [.objPtr c0, .objPtr c1, .objPtr c2, .objPtr c3, .objPtr c4, .objPtr c5] ∧
    o.scalarFields = [] ∧
    ValRepresentsClosure st (.objPtr c3) getLineFnId 1 [] ∧
    ValRepresentsClosure st (.objPtr c4) putStrFnId 2 []

/-- Representation predicate: `v` in `st` is a live `LeanExternal` `IO.FS.Handle` (`tag = 254`)
    with handle identifier `hid`. Disjoint from `IO.FS.Stream` (`tag = 0`). -/
def ValRepresentsIOHandle (st : HeapState) (v : Val) (hid : Nat) : Prop :=
  hid < 2 ^ 64 ∧
  ∃ objId o,
    v = .objPtr objId ∧
    st.liveHeapObj objId = .ok o ∧
    o.tag = leanExternalTag ∧
    o.objFields = [] ∧
    o.scalarFields = [.u64 hid.toUInt64]

/-- Decode a live boxed `UInt64` object (`lean_unbox_uint64`). -/
def decodeBoxedUInt64 (st : HeapState) (v : Val) : Except UBError UInt64 :=
  match v with
  | .objPtr objId =>
    match st.liveHeapObj objId with
    | .error err => .error err
    | .ok o =>
      if o.tag != 0 then
        .error (.typeError "lean_unbox_uint64: expected tag 0")
      else if !o.objFields.isEmpty then
        .error (.typeError "lean_unbox_uint64: unexpected object fields")
      else
        match o.scalarFields with
        | [.u64 w] => .ok w
        | _ => .error (.typeError "lean_unbox_uint64: expected single u64 scalar field")
  | _ => .error (.typeError "lean_unbox_uint64: expected objPtr")

/-- Decode a live `EST.Out` (`IO.Result`) heap object. -/
def decodeIOResult (st : HeapState) (v : Val) : Except UBError IOResultView :=
  match v with
  | .objPtr objId =>
    match st.liveHeapObj objId with
    | .error err => .error err
    | .ok o =>
      if o.scalarFields.isEmpty then
        match o.objFields with
        | [payload] =>
          if !isLeanObjVal payload then
            .error (.typeError "decodeIOResult: payload is not a boxed lean_obj_arg")
          else if o.tag == ioResultOkTag then
            .ok (.ok objId payload)
          else if o.tag == ioResultErrorTag then
            .ok (.error objId payload)
          else
            .error (.typeError "decodeIOResult: expected IO.Result tag 0 (ok) or 1 (error)")
        | _ => .error (.typeError "decodeIOResult: IO.Result must have exactly 1 object field")
      else
        .error (.typeError "decodeIOResult: IO.Result must have no scalar fields")
  | _ => .error (.typeError "decodeIOResult: expected objPtr")

/-- Decode a live `IO.Error.userError msg` object into its message `String`. -/
def decodeIOUserError (st : HeapState) (v : Val) : Except UBError String :=
  match v with
  | .objPtr objId =>
    match st.liveHeapObj objId with
    | .error err => .error err
    | .ok o =>
      if o.tag != ioErrorUserTag then
        .error (.typeError "decodeIOUserError: expected IO.Error.userError (tag 18)")
      else if !o.scalarFields.isEmpty then
        .error (.typeError "decodeIOUserError: unexpected scalar fields")
      else
        match o.objFields with
        | [.objPtr strId] => st.readStr strId
        | _ => .error (.typeError "decodeIOUserError: expected single string objPtr field")
  | _ => .error (.typeError "decodeIOUserError: expected objPtr")

/-- Decode a live `LeanExternal` `IO.FS.Handle` object to its handle ID.
    Rejects `IO.FS.Stream` (`tag = 0`) fail-closed with `.typeError`. -/
def decodeIOHandle (st : HeapState) (v : Val) : Except UBError Nat :=
  match v with
  | .objPtr objId =>
    match st.liveHeapObj objId with
    | .error err => .error err
    | .ok o =>
      if o.tag != leanExternalTag then
        .error (.typeError "decodeIOHandle: expected LeanExternal (tag 254)")
      else if !o.objFields.isEmpty then
        .error (.typeError "decodeIOHandle: unexpected object fields")
      else
        match o.scalarFields with
        | [.u64 hidW] => .ok hidW.toNat
        | _ => .error (.typeError "decodeIOHandle: expected single u64 handle id")
  | _ => .error (.typeError "decodeIOHandle: expected objPtr")

/-- Allocate an `EST.Out.ok` constructor (`lean_alloc_ctor(0, 1, 0)`), rejecting unboxed scalars. -/
def allocIOResultOk (st : HeapState) (a : Val) : Except UBError (Nat × HeapState) :=
  if !isLeanObjVal a then
    .error (.typeError "lean_io_result_mk_ok: payload is not a boxed lean_obj_arg")
  else
    .ok (st.allocHeapCtor ioResultOkTag [a] [])

/-- Allocate an `EST.Out.error` constructor (`lean_alloc_ctor(1, 1, 0)`), rejecting unboxed scalars. -/
def allocIOResultError (st : HeapState) (e : Val) : Except UBError (Nat × HeapState) :=
  if !isLeanObjVal e then
    .error (.typeError "lean_io_result_mk_error: error is not a boxed lean_obj_arg")
  else
    .ok (st.allocHeapCtor ioResultErrorTag [e] [])

/-- Allocate a `LeanExternal` `IO.FS.Handle` object (`rc = 1`, `tag = 254`). -/
def allocIOHandle (st : HeapState) (hid : Nat) : Nat × HeapState :=
  st.allocHeapCtor leanExternalTag [] [.u64 hid.toUInt64]

/-- Allocate a 6-field `IO.FS.Stream` constructor (`tag = 0`, `Init/System/IO.lean:701`) populated
    with 6 fresh `LeanClosure` (`tag = 245`, `rc = 1`, `objFields = []`) method objects. -/
def allocIOStream (st : HeapState) (getLineFnId putStrFnId : Nat) : Nat × HeapState :=
  let (c0, st1) := st.allocHeapCtor leanClosureTag [] (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  let (c1, st2) := st1.allocHeapCtor leanClosureTag [] (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  let (c2, st3) := st2.allocHeapCtor leanClosureTag [] (encodeClosureScalars ioStreamUnsupported2FnId 2 0)
  let (c3, st4) := st3.allocHeapCtor leanClosureTag [] (encodeClosureScalars getLineFnId 1 0)
  let (c4, st5) := st4.allocHeapCtor leanClosureTag [] (encodeClosureScalars putStrFnId 2 0)
  let (c5, st6) := st5.allocHeapCtor leanClosureTag [] (encodeClosureScalars ioStreamUnsupported1FnId 1 0)
  st6.allocHeapCtor ioStreamCtorTag
    [.objPtr c0, .objPtr c1, .objPtr c2, .objPtr c3, .objPtr c4, .objPtr c5] []

/-! ## World-token signature erasure & `___boxed` wrapper (CC2, `docs/H3_RUNTIME_OBJECTS.md` §2.4) -/

/-- Parameter kind in a logical `IO` / `EStateM` function signature before world-token erasure. -/
inductive IOParamKind where
  | value (ty : LNIRType)
  | realWorld
  deriving Repr, BEq, Inhabited

/-- Erase every `IO.RealWorld` (`Void IO.RealWorld`) parameter from a native IO signature (CC2). -/
def eraseWorldParams (ps : List IOParamKind) : List LNIRType :=
  ps.filterMap fun
    | .value ty => some ty
    | .realWorld => none

/-- Logical arity of an `IO` / `EStateM` function before world-token erasure. -/
def ioLogicalArity (ps : List IOParamKind) : Nat := ps.length

/-- Native arity after erasing `RealWorld` parameters. -/
def ioNativeArity (ps : List IOParamKind) : Nat := (eraseWorldParams ps).length

/-- Number of erased `RealWorld` parameters in `ps`. -/
def ioWorldParamCount (ps : List IOParamKind) : Nat :=
  (ps.filter fun | .realWorld => true | .value _ => false).length

/-- Canonical `IO` function signature: `k` value arguments plus 1 trailing linear `RealWorld`. -/
def ioFnSig (valTys : List LNIRType) : List IOParamKind :=
  valTys.map .value ++ [.realWorld]

/-- Construct the `___boxed` wrapper for a native `IO` function (CC2,
    `docs/H3_RUNTIME_OBJECTS.md` §2.4): accepts `valArgs ++ [worldTok]` where `worldTok` is an
    erased world token (`ioWorldTokenVal = lean_box(0)` or `.unit`), discards the trailing world
    token without modifying heap RC, and delegates directly to `nativeSem valArgs st`. -/
def mkIOBoxedWrapper (nativeSem : FnSem) : FnSem := fun args st =>
  match args.reverse with
  | worldTok :: revValArgs =>
    if worldTok == ioWorldTokenVal || worldTok == .unit then
      nativeSem revValArgs.reverse st
    else
      .error (.typeError "mkIOBoxedWrapper: trailing world token must be lean_box(0) or unit")
  | [] => .error (.typeError "mkIOBoxedWrapper: missing trailing erased world token")

/-! ## `IO.FS.Stream` closure method implementations & `ioStreamFnTable` -/

/-- Boxed `FS.Stream.putStr` method (`arity = 2`: owned `String` + erased world token).
    Follows CC1 + CC2: validates trailing world token, reads UTF-8 string, consumes owned
    string argument (`decRefVal`), updates `IOWorld`, and returns fresh `EST.Out.ok ()`. -/
def rtStreamPutStr (ch : IOChannel) : FnSem :=
  mkIOBoxedWrapper fun args st =>
    match args with
    | [sVal] =>
      match strArg st sVal, readIOWorld st with
      | .ok s, .ok w =>
        match decRefVal st sVal with
        | .error err => .error err
        | .ok st1 =>
          let st2 := writeIOWorld st1 (w.appendOut ch s)
          let (resId, st3) := st2.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []
          .ok (.objPtr resId, st3)
      | .error err, _ => .error err
      | .ok _, .error err => .error err
    | _ => .error (.typeError "FS.Stream.putStr expects 1 string argument (+ erased world token)")

/-- Boxed `FS.Stream.getLine` method (`arity = 1`: erased world token).
    Follows CC2: validates trailing world token, pops next line from `world.stdin`
    (or `""` on EOF), allocates fresh `String`, and returns fresh `EST.Out.ok line`. -/
def rtStreamGetLine : FnSem :=
  mkIOBoxedWrapper fun args st =>
    match args with
    | [] =>
      match readIOWorld st with
      | .ok w =>
        let (line, w') := w.popIn
        let st1 := writeIOWorld st w'
        let (strId, st2) := st1.allocStr line
        let (resId, st3) := st2.allocHeapCtor ioResultOkTag [.objPtr strId] []
        .ok (.objPtr resId, st3)
      | .error err => .error err
    | _ => .error (.typeError "FS.Stream.getLine expects 0 value arguments (+ erased world token)")

/-- Closed `ClosureFnTable` backing standard `IO.FS.Stream` method closures (`stdout.putStr`,
    `stderr.putStr`, `stdin.getLine`); all other stream methods (`flush`, `read`, `write`, `isTty`,
    `stdout.getLine`, `stdin.putStr`) fail closed with `.unsupportedCall`. -/
def ioStreamFnTable : ClosureFnTable := fun funId =>
  if funId == ioStdoutPutStrFnId then
    some ⟨ioStdoutPutStrFnId, "lean_native_rt_stdout_put_str", 2, rtStreamPutStr .stdout⟩
  else if funId == ioStderrPutStrFnId then
    some ⟨ioStderrPutStrFnId, "lean_native_rt_stderr_put_str", 2, rtStreamPutStr .stderr⟩
  else if funId == ioStdinGetLineFnId then
    some ⟨ioStdinGetLineFnId, "lean_native_rt_stdin_get_line", 1, rtStreamGetLine⟩
  else if funId == ioStreamUnsupported1FnId then
    some ⟨ioStreamUnsupported1FnId, "lean_native_rt_stream_unsupported_1", 1,
      fun _ _ => .error (.unsupportedCall "IO.FS.Stream.method")⟩
  else if funId == ioStreamUnsupported2FnId then
    some ⟨ioStreamUnsupported2FnId, "lean_native_rt_stream_unsupported_2", 2,
      fun _ _ => .error (.unsupportedCall "IO.FS.Stream.method")⟩
  else
    none

/-! ## Runtime entry semantics for the 21 `IORtSym` `lean.h` / `libleanshared` primitives -/

/-- `lean_box(size_t n)` (`lean.h:349`): returns tagged immediate `(n << 1) | 1` for `n < 2^63`. -/
def rtBox : FnSem := fun args st =>
  match args with
  | [.u64 w] =>
    if w.toNat < 2 ^ 63 then
      .ok (.u64 (tagSmallWord w.toNat), st)
    else
      .error (.arithmeticOverflow "lean_box: scalar exceeds 63-bit tagged immediate range")
  | _ => .error (.typeError "lean_box expects 1 u64/usize argument")

/-- `lean_unbox(b_lean_obj_arg o)` (`lean.h:350`): unboxes a tagged immediate `(o >> 1)`. -/
def rtUnbox : FnSem := fun args st =>
  match args with
  | [.u64 tagged] =>
    if (tagged &&& 1) == 1 then
      .ok (.u64 (UInt64.ofNat (untagSmallWord tagged)), st)
    else
      .error (.typeError "lean_unbox: expected tagged immediate scalar (low bit 1)")
  | _ => .error (.typeError "lean_unbox expects 1 tagged scalar argument")

/-- `lean_box_uint64(uint64_t v)` (`lean.h:3117-3121`): allocates `lean_alloc_ctor(0, 0, 8)`
    storing `v` in scalar field 0 (`rc = 1`). -/
def rtBoxUInt64 : FnSem := fun args st =>
  match args with
  | [.u64 w] =>
    let (objId, st') := st.allocHeapCtor 0 [] [.u64 w]
    .ok (.objPtr objId, st')
  | _ => .error (.typeError "lean_box_uint64 expects 1 u64 argument")

/-- `lean_unbox_uint64(b_lean_obj_arg o)` (`lean.h:3123-3125`): borrows boxed `UInt64` object
    and returns scalar field 0. -/
def rtUnboxUInt64 : FnSem := fun args st =>
  match args with
  | [v] =>
    match decodeBoxedUInt64 st v with
    | .ok w => .ok (.u64 w, st)
    | .error err => .error err
  | _ => .error (.typeError "lean_unbox_uint64 expects 1 boxed UInt64 argument")

/-- `lean_io_mk_world()` (`lean.h:3168`): returns `lean_box(0)`. -/
def rtIOMkWorld : FnSem := fun args st =>
  match args with
  | [] => .ok (ioWorldTokenVal, st)
  | _ => .error (.typeError "lean_io_mk_world expects 0 arguments")

/-- `lean_void_mk(lean_obj_arg a)` (`lean.h:3170-3173`): `lean_dec(a); return lean_box(0);`. -/
def rtVoidMk : FnSem := fun args st =>
  match args with
  | [a] =>
    match decRefVal st a with
    | .ok st' => .ok (ioWorldTokenVal, st')
    | .error err => .error err
  | _ => .error (.typeError "lean_void_mk expects 1 argument")

/-- `lean_io_result_mk_ok(lean_obj_arg a)` (`lean.h:3190-3194`): `lean_alloc_ctor(0, 1, 0)`. -/
def rtIOResultMkOk : FnSem := fun args st =>
  match args with
  | [a] =>
    match allocIOResultOk st a with
    | .ok (id, st') => .ok (.objPtr id, st')
    | .error err => .error err
  | _ => .error (.typeError "lean_io_result_mk_ok expects 1 argument")

/-- `lean_io_result_mk_error(lean_obj_arg e)` (`lean.h:3195-3199`): `lean_alloc_ctor(1, 1, 0)`. -/
def rtIOResultMkError : FnSem := fun args st =>
  match args with
  | [e] =>
    match allocIOResultError st e with
    | .ok (id, st') => .ok (.objPtr id, st')
    | .error err => .error err
  | _ => .error (.typeError "lean_io_result_mk_error expects 1 argument")

/-- `lean_io_result_is_ok(b_lean_obj_arg r)` (`lean.h:3175`): `lean_ptr_tag(r) == 0`. -/
def rtIOResultIsOk : FnSem := fun args st =>
  match args with
  | [r] =>
    match decodeIOResult st r with
    | .ok (.ok _ _) => .ok (.bool true, st)
    | .ok (.error _ _) => .ok (.bool false, st)
    | .error err => .error err
  | _ => .error (.typeError "lean_io_result_is_ok expects 1 argument")

/-- `lean_io_result_is_error(b_lean_obj_arg r)` (`lean.h:3176`): `lean_ptr_tag(r) == 1`. -/
def rtIOResultIsError : FnSem := fun args st =>
  match args with
  | [r] =>
    match decodeIOResult st r with
    | .ok (.ok _ _) => .ok (.bool false, st)
    | .ok (.error _ _) => .ok (.bool true, st)
    | .error err => .error err
  | _ => .error (.typeError "lean_io_result_is_error expects 1 argument")

/-- `lean_io_result_get_value(b_lean_obj_arg r)` (`lean.h:3177`): borrowed field 0 of ok result. -/
def rtIOResultGetValue : FnSem := fun args st =>
  match args with
  | [r] =>
    match decodeIOResult st r with
    | .ok (.ok _ val) => .ok (val, st)
    | .ok (.error _ _) => .error (.typeError "lean_io_result_get_value: result is error")
    | .error err => .error err
  | _ => .error (.typeError "lean_io_result_get_value expects 1 argument")

/-- `lean_io_result_get_error(b_lean_obj_arg r)` (`lean.h:3178`): borrowed field 0 of error result. -/
def rtIOResultGetError : FnSem := fun args st =>
  match args with
  | [r] =>
    match decodeIOResult st r with
    | .ok (.error _ errVal) => .ok (errVal, st)
    | .ok (.ok _ _) => .error (.typeError "lean_io_result_get_error: result is ok")
    | .error err => .error err
  | _ => .error (.typeError "lean_io_result_get_error expects 1 argument")

/-- `lean_io_result_take_value(lean_obj_arg r)` (`lean.h:3180-3186`):
    asserts `is_ok(r)`, extracts `v = ctor_get(r, 0)`, increments `v`, decrements `r`, returns `v`. -/
def rtIOResultTakeValue : FnSem := fun args st =>
  match args with
  | [r] =>
    match decodeIOResult st r with
    | .ok (.ok objId val) =>
      match incRefVal st val with
      | .error err => .error err
      | .ok st1 =>
        match st1.decRefObj objId 1 with
        | .error err => .error err
        | .ok st2 => .ok (val, st2)
    | .ok (.error _ _) => .error (.typeError "lean_io_result_take_value: result is error")
    | .error err => .error err
  | _ => .error (.typeError "lean_io_result_take_value expects 1 argument")

/-- `lean_io_result_show_error(b_lean_obj_arg r)` (`lean.h:3188`, `src/runtime/io.cpp`):
    borrows an error `IO.Result`, decodes its `IO.Error.userError`, appends
    `"uncaught exception: " ++ msg` to `world.stderr`, and records `.showError` in `world.trace`. -/
def rtIOResultShowError : FnSem := fun args st =>
  match args with
  | [r] =>
    match decodeIOResult st r with
    | .ok (.error _ errVal) =>
      match decodeIOUserError st errVal, readIOWorld st with
      | .ok msg, .ok w => .ok (.unit, writeIOWorld st (w.recordShowError msg))
      | .error err, _ => .error err
      | .ok _, .error err => .error err
    | .ok (.ok _ _) => .error (.typeError "lean_io_result_show_error: result is ok")
    | .error err => .error err
  | _ => .error (.typeError "lean_io_result_show_error expects 1 argument")

/-- `lean_io_mark_end_initialization()` (`lean.h:3189`): marks initialization complete in `IOWorld`. -/
def rtIOMarkEndInit : FnSem := fun args st =>
  match args with
  | [] =>
    match readIOWorld st with
    | .ok w => .ok (.unit, writeIOWorld st w.markEndInit)
    | .error err => .error err
  | _ => .error (.typeError "lean_io_mark_end_initialization expects 0 arguments")

/-- `lean_mk_io_user_error(lean_obj_arg str)` (`lean.h:3225`, `Init/System/IOError.lean:150`):
    validates `str` as a live string object and allocates `IO.Error.userError str` (`tag = 18`). -/
def rtMkIOUserError : FnSem := fun args st =>
  match args with
  | [.objPtr strId] =>
    match st.readStr strId with
    | .ok _ =>
      let (errId, st') := st.allocHeapCtor ioErrorUserTag [.objPtr strId] []
      .ok (.objPtr errId, st')
    | .error err => .error err
  | _ => .error (.typeError "lean_mk_io_user_error expects 1 string objPtr argument")

/-- `lean_get_stdout()` (`Init/System/IO.lean:748`): returns an owned `IO.FS.Stream` structure
    of closures (field 4 = `stdout.putStr`). -/
def rtGetStdout : FnSem := fun args st =>
  match args with
  | [] =>
    let (streamId, st') := allocIOStream st ioStreamUnsupported1FnId ioStdoutPutStrFnId
    .ok (.objPtr streamId, st')
  | _ => .error (.typeError "lean_get_stdout expects 0 arguments")

/-- `lean_get_stderr()` (`Init/System/IO.lean:754`): returns an owned `IO.FS.Stream` structure
    of closures (field 4 = `stderr.putStr`). -/
def rtGetStderr : FnSem := fun args st =>
  match args with
  | [] =>
    let (streamId, st') := allocIOStream st ioStreamUnsupported1FnId ioStderrPutStrFnId
    .ok (.objPtr streamId, st')
  | _ => .error (.typeError "lean_get_stderr expects 0 arguments")

/-- `lean_get_stdin()` (`Init/System/IO.lean:742`): returns an owned `IO.FS.Stream` structure
    of closures (field 3 = `stdin.getLine`). -/
def rtGetStdin : FnSem := fun args st =>
  match args with
  | [] =>
    let (streamId, st') := allocIOStream st ioStdinGetLineFnId ioStreamUnsupported2FnId
    .ok (.objPtr streamId, st')
  | _ => .error (.typeError "lean_get_stdin expects 0 arguments")

/-- `lean_io_prim_handle_put_str(b_lean_obj_arg h, b_lean_obj_arg s)` (`Init/System/IO.lean:869`):
    operates strictly on `LeanExternal` (`tag = 254`) `IO.FS.Handle` objects (rejecting
    `IO.FS.Stream` with `.typeError`). Writes `s` to stdout/stderr in `IOWorld` and returns
    `EST.Out.ok ()`; any non-stdout/stderr handle fails closed with `.unsupportedCall`. -/
def rtIOPrimHandlePutStr : FnSem := fun args st =>
  match args with
  | [hVal, sVal] =>
    match decodeIOHandle st hVal, strArg st sVal, readIOWorld st with
    | .ok hid, .ok s, .ok w =>
      if hid == ioStdoutHandleId then
        let st1 := writeIOWorld st (w.appendOut .stdout s)
        let (resId, st2) := st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []
        .ok (.objPtr resId, st2)
      else if hid == ioStderrHandleId then
        let st1 := writeIOWorld st (w.appendOut .stderr s)
        let (resId, st2) := st1.allocHeapCtor ioResultOkTag [ioWorldTokenVal] []
        .ok (.objPtr resId, st2)
      else
        .error (.unsupportedCall "lean_io_prim_handle_put_str")
    | .error err, _, _ => .error err
    | .ok _, .error err, _ => .error err
    | .ok _, .ok _, .error err => .error err
  | _ => .error (.typeError "lean_io_prim_handle_put_str expects 2 arguments (handle, string)")

/-- `lean_io_prim_handle_get_line(b_lean_obj_arg h)` (`Init/System/IO.lean:862`):
    operates strictly on `LeanExternal` (`tag = 254`) `IO.FS.Handle` objects (rejecting
    `IO.FS.Stream` with `.typeError`). Pops the next line from `world.stdin` (or `""` on EOF),
    allocates a fresh string object, and returns `EST.Out.ok line`; any non-stdin handle fails
    closed with `.unsupportedCall`. -/
def rtIOPrimHandleGetLine : FnSem := fun args st =>
  match args with
  | [hVal] =>
    match decodeIOHandle st hVal, readIOWorld st with
    | .ok hid, .ok w =>
      if hid == ioStdinHandleId then
        let (line, w') := w.popIn
        let st1 := writeIOWorld st w'
        let (strId, st2) := st1.allocStr line
        let (resId, st3) := st2.allocHeapCtor ioResultOkTag [.objPtr strId] []
        .ok (.objPtr resId, st3)
      else
        .error (.unsupportedCall "lean_io_prim_handle_get_line")
    | .error err, _ => .error err
    | .ok _, .error err => .error err
  | _ => .error (.typeError "lean_io_prim_handle_get_line expects 1 argument (handle)")

/-! ## Closed H3.3 Step 2 `IORtSym` enumeration & `RuntimeTable` integration -/

/-- Closed enumeration of the 21 H3.3 Step 2 IO / `EStateM` + scalar-boxing `lean.h` &
    `libleanshared` entries. -/
inductive IORtSym where
  | box
  | unbox
  | boxUInt64
  | unboxUInt64
  | ioMkWorld
  | voidMk
  | ioResultMkOk
  | ioResultMkError
  | ioResultIsOk
  | ioResultIsError
  | ioResultGetValue
  | ioResultGetError
  | ioResultTakeValue
  | ioResultShowError
  | ioMarkEndInit
  | mkIoUserError
  | getStdout
  | getStderr
  | getStdin
  | ioPrimHandlePutStr
  | ioPrimHandleGetLine
  deriving Repr, DecidableEq, Inhabited

namespace IORtSym

/-- The `lean.h` / `libleanshared` name without its `lean_` prefix. -/
def stem : IORtSym → String
  | .box                 => "box"
  | .unbox               => "unbox"
  | .boxUInt64           => "box_uint64"
  | .unboxUInt64         => "unbox_uint64"
  | .ioMkWorld           => "io_mk_world"
  | .voidMk              => "void_mk"
  | .ioResultMkOk        => "io_result_mk_ok"
  | .ioResultMkError     => "io_result_mk_error"
  | .ioResultIsOk        => "io_result_is_ok"
  | .ioResultIsError     => "io_result_is_error"
  | .ioResultGetValue    => "io_result_get_value"
  | .ioResultGetError    => "io_result_get_error"
  | .ioResultTakeValue   => "io_result_take_value"
  | .ioResultShowError   => "io_result_show_error"
  | .ioMarkEndInit       => "io_mark_end_initialization"
  | .mkIoUserError       => "mk_io_user_error"
  | .getStdout           => "get_stdout"
  | .getStderr           => "get_stderr"
  | .getStdin            => "get_stdin"
  | .ioPrimHandlePutStr  => "io_prim_handle_put_str"
  | .ioPrimHandleGetLine => "io_prim_handle_get_line"

/-- The exact `lean.h` / `libleanshared` symbol name, e.g. `lean_io_result_mk_ok`. -/
def sym (r : IORtSym) : String := "lean_" ++ r.stem

/-- Linkable shim forwarder symbol: `lean_<stem>` ↦ `lean_native_rt_<stem>`. -/
def shim (r : IORtSym) : String := "lean_native_rt_" ++ r.stem

/-- Exact `lean.h` (`v4.36.0`) / `Init/System/IO.lean` ABI signature of each IO entry. -/
def sig : IORtSym → AbiSig
  | .box                 => ⟨[.scalar .usize], .owned⟩
  | .unbox               => ⟨[.borrowed], .scalar .usize⟩
  | .boxUInt64           => ⟨[.scalar .u64], .owned⟩
  | .unboxUInt64         => ⟨[.borrowed], .scalar .u64⟩
  | .ioMkWorld           => ⟨[], .owned⟩
  | .voidMk              => ⟨[.owned], .owned⟩
  | .ioResultMkOk        => ⟨[.owned], .owned⟩
  | .ioResultMkError     => ⟨[.owned], .owned⟩
  | .ioResultIsOk        => ⟨[.borrowed], .scalar .bool⟩
  | .ioResultIsError     => ⟨[.borrowed], .scalar .bool⟩
  | .ioResultGetValue    => ⟨[.borrowed], .borrowed⟩
  | .ioResultGetError    => ⟨[.borrowed], .borrowed⟩
  | .ioResultTakeValue   => ⟨[.owned], .owned⟩
  | .ioResultShowError   => ⟨[.borrowed], .void⟩
  | .ioMarkEndInit       => ⟨[], .void⟩
  | .mkIoUserError       => ⟨[.owned], .owned⟩
  | .getStdout           => ⟨[], .owned⟩
  | .getStderr           => ⟨[], .owned⟩
  | .getStdin            => ⟨[], .owned⟩
  | .ioPrimHandlePutStr  => ⟨[.borrowed, .borrowed], .owned⟩
  | .ioPrimHandleGetLine => ⟨[.borrowed], .owned⟩

/-- Complete list of all 21 H3.3 Step 2 IO runtime entries in emission order. -/
def all : List IORtSym :=
  [ .box, .unbox, .boxUInt64, .unboxUInt64
  , .ioMkWorld, .voidMk
  , .ioResultMkOk, .ioResultMkError
  , .ioResultIsOk, .ioResultIsError
  , .ioResultGetValue, .ioResultGetError, .ioResultTakeValue
  , .ioResultShowError, .ioMarkEndInit
  , .mkIoUserError
  , .getStdout, .getStderr, .getStdin
  , .ioPrimHandlePutStr, .ioPrimHandleGetLine ]

/-- Lookup an `IORtSym` by its `lean.h` symbol name. -/
def ofSym? (s : String) : Option IORtSym :=
  all.find? (·.sym == s)

/-- Reference semantics of an `IORtSym` entry. -/
def sem : IORtSym → FnSem
  | .box                 => rtBox
  | .unbox               => rtUnbox
  | .boxUInt64           => rtBoxUInt64
  | .unboxUInt64         => rtUnboxUInt64
  | .ioMkWorld           => rtIOMkWorld
  | .voidMk              => rtVoidMk
  | .ioResultMkOk        => rtIOResultMkOk
  | .ioResultMkError     => rtIOResultMkError
  | .ioResultIsOk        => rtIOResultIsOk
  | .ioResultIsError     => rtIOResultIsError
  | .ioResultGetValue    => rtIOResultGetValue
  | .ioResultGetError    => rtIOResultGetError
  | .ioResultTakeValue   => rtIOResultTakeValue
  | .ioResultShowError   => rtIOResultShowError
  | .ioMarkEndInit       => rtIOMarkEndInit
  | .mkIoUserError       => rtMkIOUserError
  | .getStdout           => rtGetStdout
  | .getStderr           => rtGetStderr
  | .getStdin            => rtGetStdin
  | .ioPrimHandlePutStr  => rtIOPrimHandlePutStr
  | .ioPrimHandleGetLine => rtIOPrimHandleGetLine

/-- Full `RuntimeEntry` record compatible with `RuntimeTable.lean`. -/
def entry (r : IORtSym) : RuntimeEntry :=
  ⟨r.sym, r.shim, r.sig, r.sem⟩

/-- C shim prototype head matching `CShim.lean`. -/
def cHead (r : IORtSym) : String :=
  s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

/-- Forwarded `lean.h` call matching `CShim.lean`. -/
def cCall (r : IORtSym) : String :=
  s!"{r.sym}({cArgs r.sig.args.length})"

/-- One-line C shim forwarder definition matching `CShim.lean`. -/
def cDef (r : IORtSym) : String :=
  match r.sig.ret with
  | .void => s!"{r.cHead} \{ {r.cCall}; }"
  | _ => s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py`. -/
def json (r : IORtSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], " ++
    s!"\"ret\": {q r.sig.ret.cName}}"

end IORtSym

/-! ## Hex codec for IO string literals in `ioRuntimeTableFull` -/

/-- Prefix for IO string-literal constant-pool runtime symbols. -/
def ioStrLitPrefix : String := "lean_native_rt_io_str_lit_"

/-- Lowercase hex character for nibble `0..15`. -/
def ioHexNibbleChar : Nat → Char
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

/-- Parse a lowercase hex character `'0'..'9'` / `'a'..'f'` to its nibble `0..15`. -/
def ioParseHexNibble? : Char → Option Nat
  | '0' => some 0  | '1' => some 1  | '2' => some 2  | '3' => some 3
  | '4' => some 4  | '5' => some 5  | '6' => some 6  | '7' => some 7
  | '8' => some 8  | '9' => some 9  | 'a' => some 10 | 'b' => some 11
  | 'c' => some 12 | 'd' => some 13 | 'e' => some 14 | 'f' => some 15
  | _   => none

/-- Hex-encode a list of bytes (2 chars per byte). -/
def ioEncodeHexBytes : List UInt8 → List Char
  | [] => []
  | b :: rest => ioHexNibbleChar (b.toNat / 16) :: ioHexNibbleChar (b.toNat % 16) :: ioEncodeHexBytes rest

/-- Decode a hex-encoded byte list. -/
def ioDecodeHexBytes? : List Char → Option (List UInt8)
  | [] => some []
  | hi :: lo :: rest =>
    match ioParseHexNibble? hi, ioParseHexNibble? lo, ioDecodeHexBytes? rest with
    | some h, some l, some bs => some (UInt8.ofNat (h * 16 + l) :: bs)
    | _, _, _ => none
  | [_] => none

/-- Deterministic runtime symbol for a UTF-8 string literal in lowered IO code. -/
def ioStrLitSym (s : String) : String :=
  ioStrLitPrefix ++ String.ofList (ioEncodeHexBytes s.toByteArray.data.toList)

/-- Decode an `ioStrLitSym` back to its UTF-8 `String` payload. -/
def decodeIOStrLitSym? (sym : String) : Option String :=
  match stripPrefixChars ioStrLitPrefix.toList sym.toList with
  | some rest => (ioDecodeHexBytes? rest).bind fun bs => String.fromUTF8? ⟨bs.toArray⟩
  | none => none

/-- Constant-pool runtime entry for an IO string literal: allocates a fresh `rc = 1` string. -/
def ioStrLitEntry? (s : String) : Option RuntimeEntry :=
  match decodeIOStrLitSym? s with
  | some str =>
    some
      { sym := s
        shim := s
        sig := ⟨[], .owned⟩
        sem := fun args st =>
          match args with
          | [] => .ok (strLitSem str st)
          | _ => .error (.typeError s!"{s} expects 0 arguments") }
  | none => none

/-- Closed `RuntimeTable` of the 21 H3.3 Step 2 IO + scalar-boxing runtime entries. -/
def ioRuntimeTable : RuntimeTable :=
  fun s => (IORtSym.ofSym? s).map IORtSym.entry

/-- Decidable membership in `ioRuntimeTable`. -/
def inIORuntimeTable (s : String) : Bool :=
  (IORtSym.ofSym? s).isSome

/-- Combined H3.3 Step 2 + H3.3 Step 1 (`IO.FS.Stream` closure dispatch) + H3.2-0 `RuntimeTable`:
    - `ioRuntimeTable` overrides the 6 H3.2-0 stubs (`box`, `unbox`, `box_uint64`, `unbox_uint64`,
      `io_mk_world`, `io_result_mk_ok`) and adds the remaining 15 IO primitives;
    - `ioStrLitEntry?` serves UTF-8 string literals;
    - `closureRuntimeTable 2 ioStreamFnTable` serves `lean_apply_1` / `lean_apply_2` for
      `IO.FS.Stream` method closures (`stdout.putStr`, `stderr.putStr`, `stdin.getLine`);
    - `leanRuntimeTable` preserves all remaining H3.2-0 base entries without shadowing. -/
def ioRuntimeTableFull : RuntimeTable :=
  fun s =>
    ioRuntimeTable s <|>
    ioStrLitEntry? s <|>
    closureRuntimeTable 2 ioStreamFnTable s <|>
    leanRuntimeTable s

end LeanNative.Runtime
