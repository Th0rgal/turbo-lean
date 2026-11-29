import LeanNative.Runtime.String
import LeanNative.Runtime.ClosureRuntime

/-!
# H3.3 Step 2: `IO` / `EStateM` World-Token Erasure & Runtime Model (`IORuntime.lean`)

Formal model of Lean 4's `IO` / `EST` (`EStateM IO.Error IO.RealWorld`) runtime objects,
linear `RealWorld` token erasure, and standard-stream primitives (`include/lean/lean.h`,
v4.35.0, lines 112, 3168–3199, 3225; `Init/System/ST.lean:68–95`; `Init/System/IOError.lean:24–150`;
`Init/System/IO.lean:742–869`; `docs/H3_RUNTIME_OBJECTS.md` §2.4 CC2, §3.6) directly over
`LeanNative.Semantics.Val` and `LeanNative.Semantics.HeapState`:

* **`IO.Result` (`EST.Out` / `EStateM.Result`) layout**:
  - `EST.Out.ok a w` (`tag = 0`, `ioResultOkTag`) lowers to `lean_io_result_mk_ok(a)`:
    `lean_alloc_ctor(0, 1, 0)` with `objFields = [a]` and `scalarFields = []` (world erased).
  - `EST.Out.error e w` (`tag = 1`, `ioResultErrorTag`) lowers to `lean_io_result_mk_error(e)`:
    `lean_alloc_ctor(1, 1, 0)` with `objFields = [e]` and `scalarFields = []` (world erased).
  - `IO.Error.userError msg` (`tag = 18`, `ioErrorUserTag`, `Init/System/IOError.lean:140`)
    lowers to `lean_mk_io_user_error(msg)`: `lean_alloc_ctor(18, 1, 0)` with `objFields = [msg]`.
* **Linear `RealWorld` token erasure (`lean_box(0)`, CC2)**:
  - `lean_io_mk_world()` returns `ioWorldTokenVal := .u64 (tagSmallWord 0)` (`lean_box(0)`),
    a non-owning tagged immediate (`Val.owns = false`, `Val.wfField = true`).
  - `lean_void_mk(a)` decrements `a` and returns `ioWorldTokenVal`.
  - Native `IO` functions erase `IO.RealWorld` from their parameter list (`eraseWorldParams`),
    while `___boxed` wrappers (`mkIOBoxedWrapper`, CC2) accept and ignore the trailing erased
    world token for uniform closure invocation via `lean_apply_*`.
* **Linear `IOWorld` channel in `HeapState`**:
  - Tracks `stdout`, `stderr`, `stdin`, ordered `trace : List IOEvent`, and `initialized : Bool`
    in a reserved `ArrayBuffer` (`ioWorldBufId := 0`), completely disjoint from `heapObjs`
    (`allocHeapCtor` allocates IDs `≥ 1` and never touches `buffers`), so existing `evalExprRt`
    and `evalCodeRt` from `NatLowering.lean` thread IO effects with zero duplication.
* **Closed `IORtSym` enumeration (17 entries)**:
  - Exact `lean.h` v4.35.0 & `libleanshared` ABI signatures for `lean_io_mk_world`, `lean_void_mk`,
    `lean_io_result_{mk_ok,mk_error,is_ok,is_error,get_value,get_error,take_value,show_error}`,
    `lean_io_mark_end_initialization`, `lean_mk_io_user_error`, `lean_get_{stdout,stderr,stdin}`,
    `lean_io_prim_handle_{put_str,get_line}`.
  - Non-standard handles (anything other than stdout/stderr for `put_str` or stdin for `get_line`)
    are fail-closed `.unsupportedCall` per `docs/H3_RUNTIME_OBJECTS.md` §3.6.

All proofs live in `LeanNative.Proofs.H3.IOSoundness` so `audit-spec --policy strict-proofs`
sees zero `inductive`, `structure`, or spec `def` declarations inside `Proofs/`.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## `lean.h` (`v4.35.0`) IO ABI constants -/

/-- `EST.Out.ok` / `EStateM.Result.ok` constructor tag (`lean.h:3175, 3191`). -/
def ioResultOkTag : Nat := 0

/-- `EST.Out.error` / `EStateM.Result.error` constructor tag (`lean.h:3176, 3196`). -/
def ioResultErrorTag : Nat := 1

/-- `IO.Error.userError` constructor tag (`Init/System/IOError.lean:140`, constructor index 18). -/
def ioErrorUserTag : Nat := 18

/-- `LeanExternal` (`lean.h:112`): heap object tag for external handle objects (`IO.FS.Handle`). -/
def leanExternalTag : Nat := 254

/-- Erased `IO.RealWorld` / `Void` / `Unit` runtime token: `lean_box(0)` (`lean.h:3168`). -/
def ioWorldTokenVal : Val := .u64 (tagSmallWord 0)

/-- Reserved `HeapState.buffers` ID for the ambient `IOWorld` state (`0`, disjoint from all
    allocated object/buffer IDs which start at `nextId + 1 ≥ 1`). -/
def ioWorldBufId : Nat := 0

/-- Standard handle identifiers stored in `LeanExternal` handle objects. -/
def ioStdinHandleId  : Nat := 0
def ioStdoutHandleId : Nat := 1
def ioStderrHandleId : Nat := 2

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

/-- Record `lean_io_result_show_error`: prints `msg` to `stderr` and records `.showError`. -/
def recordShowError (w : IOWorld) (msg : String) : IOWorld :=
  { w with stderr := w.stderr ++ [msg], trace := w.trace ++ [.showError msg] }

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

/-! ## `IO.Result` (`EST.Out`), `IO.Error`, and `IO.FS.Handle` heap encodings -/

/-- Decoded view of a live `EST.Out` (`IO.Result`) heap object. -/
inductive IOResultView where
  | ok    (objId : Nat) (val : Val)
  | error (objId : Nat) (err : Val)
  deriving Repr, DecidableEq, Inhabited

/-- Representation predicate: `v` in `st` is a live `EST.Out.ok` constructor (`tag = 0`,
    1 object field `val`, `scalarFields = []`, world token erased). -/
def ValRepresentsIOResultOk (st : HeapState) (v : Val) (val : Val) : Prop :=
  val.wfField = true ∧
  ∃ objId o,
    v = .objPtr objId ∧
    st.liveHeapObj objId = .ok o ∧
    o.tag = ioResultOkTag ∧
    o.objFields = [val] ∧
    o.scalarFields = []

/-- Representation predicate: `v` in `st` is a live `EST.Out.error` constructor (`tag = 1`,
    1 object field `err`, `scalarFields = []`, world token erased). -/
def ValRepresentsIOResultError (st : HeapState) (v : Val) (err : Val) : Prop :=
  err.wfField = true ∧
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

/-- Representation predicate: `v` in `st` is a live `LeanExternal` handle with identifier `hid`. -/
def ValRepresentsIOHandle (st : HeapState) (v : Val) (hid : Nat) : Prop :=
  hid < 2 ^ 64 ∧
  ∃ objId o,
    v = .objPtr objId ∧
    st.liveHeapObj objId = .ok o ∧
    o.tag = leanExternalTag ∧
    o.objFields = [] ∧
    o.scalarFields = [.u64 hid.toUInt64]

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
          if !payload.wfField then
            .error (.typeError "decodeIOResult: payload violates Val.wfField")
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

/-- Decode a live `LeanExternal` handle object to its handle ID. -/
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

/-- Allocate an `EST.Out.ok` constructor (`lean_alloc_ctor(0, 1, 0)`). -/
def allocIOResultOk (st : HeapState) (a : Val) : Except UBError (Nat × HeapState) :=
  if !a.wfField then
    .error (.typeError "lean_io_result_mk_ok: payload violates Val.wfField")
  else
    .ok (st.allocHeapCtor ioResultOkTag [a] [])

/-- Allocate an `EST.Out.error` constructor (`lean_alloc_ctor(1, 1, 0)`). -/
def allocIOResultError (st : HeapState) (e : Val) : Except UBError (Nat × HeapState) :=
  if !e.wfField then
    .error (.typeError "lean_io_result_mk_error: error violates Val.wfField")
  else
    .ok (st.allocHeapCtor ioResultErrorTag [e] [])

/-- Allocate a `LeanExternal` standard stream handle (`rc = 1`). -/
def allocIOHandle (st : HeapState) (hid : Nat) : Nat × HeapState :=
  st.allocHeapCtor leanExternalTag [] [.u64 hid.toUInt64]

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

/-! ## Runtime entry semantics for the 17 `IORtSym` `lean.h` / `libleanshared` primitives -/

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

/-- `lean_io_result_show_error(b_lean_obj_arg r)` (`lean.h:3188`):
    borrows an error `IO.Result`, decodes its `IO.Error.userError`, appends the message to
    `world.stderr`, and records `.showError` in `world.trace`. -/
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

/-- `lean_get_stdout()` (`Init/System/IO.lean:748`): returns an owned stdout handle. -/
def rtGetStdout : FnSem := fun args st =>
  match args with
  | [] =>
    let (hid, st') := allocIOHandle st ioStdoutHandleId
    .ok (.objPtr hid, st')
  | _ => .error (.typeError "lean_get_stdout expects 0 arguments")

/-- `lean_get_stderr()` (`Init/System/IO.lean:754`): returns an owned stderr handle. -/
def rtGetStderr : FnSem := fun args st =>
  match args with
  | [] =>
    let (hid, st') := allocIOHandle st ioStderrHandleId
    .ok (.objPtr hid, st')
  | _ => .error (.typeError "lean_get_stderr expects 0 arguments")

/-- `lean_get_stdin()` (`Init/System/IO.lean:742`): returns an owned stdin handle. -/
def rtGetStdin : FnSem := fun args st =>
  match args with
  | [] =>
    let (hid, st') := allocIOHandle st ioStdinHandleId
    .ok (.objPtr hid, st')
  | _ => .error (.typeError "lean_get_stdin expects 0 arguments")

/-- `lean_io_prim_handle_put_str(b_lean_obj_arg h, b_lean_obj_arg s)` (`Init/System/IO.lean:869`):
    writes string `s` to stdout/stderr in `IOWorld` and returns `EST.Out.ok ()` (`lean_box(0)`).
    Any non-stdout/stderr handle fails closed with `.unsupportedCall` (`docs/H3_RUNTIME_OBJECTS.md` §3.6). -/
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
    pops the next line from `world.stdin` (or `""` on EOF), allocates a fresh string object,
    and returns `EST.Out.ok line`. Any non-stdin handle fails closed with `.unsupportedCall`. -/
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

/-- Closed enumeration of the 17 H3.3 Step 2 IO / `EStateM` `lean.h` & `libleanshared` entries. -/
inductive IORtSym where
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

/-- Exact `lean.h` (`v4.35.0`) / `Init/System/IO.lean` ABI signature of each IO entry. -/
def sig : IORtSym → AbiSig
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

/-- Complete list of all 17 H3.3 Step 2 IO runtime entries in emission order. -/
def all : List IORtSym :=
  [ .ioMkWorld, .voidMk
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

/-- Closed `RuntimeTable` of the 17 H3.3 Step 2 IO runtime entries. -/
def ioRuntimeTable : RuntimeTable :=
  fun s => (IORtSym.ofSym? s).map IORtSym.entry

/-- Decidable membership in `ioRuntimeTable`. -/
def inIORuntimeTable (s : String) : Bool :=
  (IORtSym.ofSym? s).isSome

/-- Combined H3.3 Step 2 + H3.2-0 `RuntimeTable`: IO entries override the fail-closed H3.2-0
    `io_mk_world` / `io_result_mk_ok` stubs, add the remaining 15 IO primitives and string
    literal pool entries, and preserve all other base entries without shadowing. -/
def ioRuntimeTableFull : RuntimeTable :=
  fun s => ioRuntimeTable s <|> ioStrLitEntry? s <|> leanRuntimeTable s

end LeanNative.Runtime
