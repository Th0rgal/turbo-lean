import LeanNative.Runtime.HostedIoFsRuntime

/-!
# H3.2-WAVE-B-CONTAINERS (Slice 39) `ST`-pure hosted container runtime entries

Four sibling hosted container shims — strictly `ST`-pure (NO `ST.Prim.*`, `Task`, `Promise`,
`ptrAddrUnsafe`, or `Runtime.markPersistent`):

| Lean name        | C symbol / helper      | Shim symbol                     | Kind     | C signature (pinned `v4.35.0`) |
|------------------|------------------------|---------------------------------|----------|--------------------------------|
| `String.toList`  | `lean_string_data`     | `lean_native_rt_string_data`    | `lean.h` | `lean_obj_res (lean_obj_arg)` |
| `ByteArray.mk`   | `lean_byte_array_mk`   | `lean_native_rt_byte_array_mk`  | `lean.h` | `lean_obj_res (lean_obj_arg)` |
| `ByteArray.data` | `lean_byte_array_data` | `lean_native_rt_byte_array_data`| `lean.h` | `lean_obj_res (lean_obj_arg)` |
| `ByteArray.beq`  | `lean_sarray_dec_eq`   | `lean_native_rt_sarray_dec_eq`  | derived  | `uint8_t (b_lean_obj_arg, b_lean_obj_arg)` |

Keeping `HostedIoFsSym`, `StrExtSym`, `BaStrSym`, `BaSym`, `ArrSym`, `StrSym`, `RtSym`, and all
6 protected files untouched.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Reference semantics -/

/-- Build a Lean-encoded `List Char` on `HeapState` (`[]` ↦ `0` = nullary ctor tag 0,
    `c :: tl` ↦ ctor tag 1 `[.u64 c.val.toUInt64, tl]`). -/
def allocCharList (st : HeapState) : List Char → Val × HeapState
  | [] => (.u64 0, st)
  | c :: rest =>
    let (tl, st1) := allocCharList st rest
    let (id, st2) := st1.allocHeapCtor 1 [.u64 c.val.toUInt64, tl] []
    (.objPtr id, st2)

/-- Extract byte words (`< 256`) from an `Array UInt8` element list (under Slice 38 boxed
    representation where each element is an immediate scalar word `< 256`). -/
def extractBoxedByteWords : List Val → Option (List UInt64)
  | [] => some []
  | v :: rest =>
    match baU8Arg? v, extractBoxedByteWords rest with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- `lean_string_data` (`lean.h:1460`): owned `String` → `List Char` (consumes input string). -/
def rtStringData : FnSem := fun args st =>
  match args with
  | [s] =>
    StrSym.withStr st s fun str => do
      let st1 ← decRefVal st s
      .ok (allocCharList st1 str.toList)
  | _ => .error (.typeError "lean_string_data expects 1 argument")

/-- `lean_byte_array_mk` (`lean.h:1281`): owned `Array UInt8` → `ByteArray` (consumes input array). -/
def rtByteArrayMk : FnSem := fun args st =>
  match args with
  | [a] =>
    match a with
    | .objPtr id =>
      match st.findHeapObj id with
      | none => .error (.useAfterFree id)
      | some o =>
        match o.arr? with
        | none => .error (.typeError "lean_byte_array_mk: not an Array object")
        | some (es, _) =>
          match extractBoxedByteWords es with
          | none => .error (.typeError "lean_byte_array_mk: non-byte element in Array UInt8")
          | some bs => do
            let st1 ← st.decRefObj id 1
            let (bid, st2) := allocByteSArray st1 bs.toArray
            .ok (.sarrayId bid, st2)
    | _ => .error (.typeError "lean_byte_array_mk expects an Array object")
  | _ => .error (.typeError "lean_byte_array_mk expects 1 argument")

/-- `lean_byte_array_data` (`lean.h:1282`): owned `ByteArray` → `Array UInt8` (consumes input `ByteArray`). -/
def rtByteArrayData : FnSem := fun args st =>
  match args with
  | [a] =>
    match readOwnedBytes st a with
    | .error e => .error e
    | .ok (bid, bs) => do
      let st1 ← st.decRefBuf bid 1
      let es := bs.toList.map Val.u64
      let (aid, st2) := st1.allocHeapCtor arrTag es [.u64 es.length.toUInt64]
      .ok (.objPtr aid, st2)
  | _ => .error (.typeError "lean_byte_array_data expects 1 argument")

/-- Derived `lean_native_rt_sarray_dec_eq` wrapping `static inline lean_sarray_dec_eq`
    (`lean.h:1275`): borrowed `(ByteArray, ByteArray)` → `uint8_t` (both refcounts untouched). -/
def rtSarrayDecEq : FnSem := fun args st =>
  match args with
  | [a0, a1] =>
    match readBytes st a0, readBytes st a1 with
    | .ok d0, .ok d1 => .ok (.u64 (if d0 == d1 then 1 else 0), st)
    | .error e, _ => .error e
    | _, .error e => .error e
  | _ => .error (.typeError "lean_sarray_dec_eq expects 2 arguments")

/-! ## Closed `WaveBContainersSym` enumeration -/

/-- Closed enumeration of the 4 Slice 39 (`H3.2-WAVE-B-CONTAINERS`) `ST`-pure container entries. -/
inductive WaveBContainersSym where
  | stringData
  | byteArrayMk
  | byteArrayData
  | sarrayDecEq
  deriving Repr, DecidableEq, Inhabited

/-- How a `WaveBContainersSym` shim is backed in `lean_native_rt.c` and checked by
    `scripts/h3_runtime_sig_check.py`. -/
inductive WaveBKind where
  /-- Forwarder of a `lean.h` `LEAN_EXPORT` prototype, checked via `entries`. -/
  | headerForwarder
  /-- Derived shim wrapping a `static inline` `lean.h` helper (`lean_sarray_dec_eq`), checked via
      `derived` (Condition 2). -/
  | derivedHeader
  deriving Repr, DecidableEq, Inhabited

namespace WaveBContainersSym

/-- C name without the `lean_` prefix. -/
def stem : WaveBContainersSym → String
  | .stringData    => "string_data"
  | .byteArrayMk   => "byte_array_mk"
  | .byteArrayData => "byte_array_data"
  | .sarrayDecEq   => "sarray_dec_eq"

def sym (r : WaveBContainersSym) : String := "lean_" ++ r.stem

def shim (r : WaveBContainersSym) : String := "lean_native_rt_" ++ r.stem

def kind : WaveBContainersSym → WaveBKind
  | .byteArrayMk | .byteArrayData => .headerForwarder
  | .stringData | .sarrayDecEq => .derivedHeader

/-- C prototype (pinned `v4.35.0` `lean.h`). -/
def sig : WaveBContainersSym → AbiSig
  | .stringData    => ⟨[.owned], .owned⟩
  | .byteArrayMk   => ⟨[.owned], .owned⟩
  | .byteArrayData => ⟨[.owned], .owned⟩
  | .sarrayDecEq   => ⟨[.borrowed, .borrowed], .scalar .u8⟩

/-- Reference semantics (pure, deterministic, oracle-free). -/
def sem : WaveBContainersSym → FnSem
  | .stringData    => rtStringData
  | .byteArrayMk   => rtByteArrayMk
  | .byteArrayData => rtByteArrayData
  | .sarrayDecEq   => rtSarrayDecEq

def entry (r : WaveBContainersSym) : RuntimeEntry :=
  ⟨r.sym, r.shim, r.sig, r.sem⟩

def all : List WaveBContainersSym :=
  [ .stringData, .byteArrayMk, .byteArrayData, .sarrayDecEq ]

theorem mem_all (r : WaveBContainersSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option WaveBContainersSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : WaveBContainersSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines -/

def cHead (r : WaveBContainersSym) : String :=
  s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : WaveBContainersSym) : String :=
  s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : WaveBContainersSym) : String :=
  match r with
  | .stringData =>
    -- Lean v4.36.0 removed the compiled `lean_string_data` symbol from `libleanshared.so`;
    -- walk UTF-8 codepoints backwards via `lean_string_utf8_prev` + `lean_string_utf8_get_fast`
    -- to build the exact `List Char` and consume owned `a0`.
    s!"{r.cHead} \{ lean_object *acc = lean_box(0); lean_object *pos = lean_string_utf8_byte_size(a0); " ++
      "while (lean_nat_dec_lt(lean_box(0), pos)) { lean_object *prev = lean_string_utf8_prev(a0, pos); " ++
      "lean_dec(pos); pos = prev; uint32_t ch = lean_string_utf8_get_fast(a0, pos); " ++
      "lean_object *cell = lean_alloc_ctor(1, 2, 0); lean_ctor_set(cell, 0, lean_box_uint32(ch)); " ++
      "lean_ctor_set(cell, 1, acc); acc = cell; } lean_dec(pos); lean_dec(a0); return acc; }"
  | _ => s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py`:
    - `.headerForwarder` → `entries` record (`sym`, `shim`, `args`, `ret`)
    - `.derivedHeader`   → `derived` record (`shim`, `uses`, `uses_args`, `args`, `ret`) -/
def json (r : WaveBContainersSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  match r with
  | .stringData =>
    s!"\{\"shim\": {q r.shim}, \"uses\": \"lean_string_utf8_prev\", \"uses_args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"
  | _ =>
    match r.kind with
    | .headerForwarder =>
      s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"
    | .derivedHeader =>
      s!"\{\"shim\": {q r.shim}, \"uses\": {q r.sym}, \"uses_args\": [{args}], \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"

end WaveBContainersSym

/-- The closed Slice 39 (`H3.2-WAVE-B-CONTAINERS`) runtime table. -/
def waveBContainersRuntimeTable : RuntimeTable :=
  fun s => (WaveBContainersSym.ofSym? s).map WaveBContainersSym.entry

/-- Decidable membership of all 4 Slice 39 foreign C symbols. -/
def inWaveBContainersRuntimeTable (s : String) : Bool :=
  (WaveBContainersSym.ofSym? s).isSome

/-! ## Drift-checked C shim with Slice 39 (`H3.2-WAVE-B-CONTAINERS`) -/

/-- Lines of `lean_native_rt.c`: everything through Slice 37 (`HostedIoFsSym`), plus prototypes
    and definitions for all 4 Slice 39 `ST`-pure container shims. -/
def emitShimLinesWaveBContainers : List String :=
  shimHeader ++
    (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.cExternDecl ++
    (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.cExternDecl ++
    HostedIoFsSym.all.map HostedIoFsSym.cExternDecl ++ [""] ++
    shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ CbSym.all.map (·.cHead ++ ";") ++
    PanicSym.all.map (·.cHead ++ ";") ++ ExprDataSym.all.map (·.cHead ++ ";") ++
    [panicNullaryCHead ++ ";"] ++ BaStrSym.all.map (·.cHead ++ ";") ++
    StrExtSym.all.map (·.cHead ++ ";") ++ HostedIoFsSym.all.map (·.cHead ++ ";") ++
    WaveBContainersSym.all.map (·.cHead ++ ";") ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++
    CbSym.all.map CbSym.cDef ++ PanicSym.all.map PanicSym.cDef ++ ExprDataSym.all.map ExprDataSym.cDef ++
    [panicNullaryCDef] ++ BaStrSym.all.map BaStrSym.cDef ++ StrExtSym.all.map StrExtSym.cDef ++
    HostedIoFsSym.all.map HostedIoFsSym.cDef ++ WaveBContainersSym.all.map WaveBContainersSym.cDef ++
    shimFooter

def emitShimWaveBContainers : String := "\n".intercalate emitShimLinesWaveBContainers ++ "\n"

/-- The `sig` export with every family up to Slice 39 (`H3.2-WAVE-B-CONTAINERS`):
    `lean_string_data`, `lean_byte_array_mk`, `lean_byte_array_data` enter `entries`;
    `lean_native_rt_sarray_dec_eq` (wrapping `static inline lean_sarray_dec_eq`) enters `derived`. -/
def emitTableJsonWaveBContainers : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json ++ (CbSym.all.filter (!·.isDerived)).map CbSym.json ++
      PanicSym.all.map PanicSym.json ++
      (BaStrSym.all.filter (·.kind == .headerForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .headerForwarder)).map StrExtSym.json ++
      (WaveBContainersSym.all.filter (·.kind == .headerForwarder)).map WaveBContainersSym.json) ++
    "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json ++
      (CbSym.all.filter (·.isDerived)).map CbSym.json ++ ExprDataSym.all.map ExprDataSym.json ++
      [panicNullaryJson] ++
      (BaStrSym.all.filter (·.kind == .derivedHeader)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .derivedBorrowHeader)).map StrExtSym.json ++
      (WaveBContainersSym.all.filter (·.kind == .derivedHeader)).map WaveBContainersSym.json) ++
    "\n], \"exported_forwarders\": [\n  " ++
    ",\n  ".intercalate (
      (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.json ++
      HostedIoFsSym.all.map HostedIoFsSym.json) ++
    "\n]}\n"

/-- Every Slice 39 shim definition is emitted. -/
theorem emitShimWaveBContainers_defs (r : WaveBContainersSym) :
    r.cDef ∈ emitShimLinesWaveBContainers := by
  cases r <;> simp [emitShimLinesWaveBContainers, WaveBContainersSym.all]

/-- Earlier Slice 37 (`HostedIoFsSym`) definitions remain emitted. -/
theorem emitShimWaveBContainers_hostedIoFs_defs (r : HostedIoFsSym) :
    r.cDef ∈ emitShimLinesWaveBContainers := by
  cases r <;> simp [emitShimLinesWaveBContainers, HostedIoFsSym.all]

#guard WaveBContainersSym.all.length == 4
#guard WaveBContainersSym.all.all fun r => inWaveBContainersRuntimeTable r.sym
#guard !inWaveBContainersRuntimeTable "lean_st_mk_ref"
#guard !inWaveBContainersRuntimeTable "lean_st_ref_get"
#guard !inWaveBContainersRuntimeTable "lean_io_as_task"
#guard !inWaveBContainersRuntimeTable "lean_io_promise_new"
#guard !inWaveBContainersRuntimeTable "lean_ptr_addr"
#guard !inWaveBContainersRuntimeTable "lean_mark_persistent"
#guard WaveBContainersSym.cDef .stringData ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_string_data(lean_obj_arg a0) { lean_object *acc = lean_box(0); lean_object *pos = lean_string_utf8_byte_size(a0); while (lean_nat_dec_lt(lean_box(0), pos)) { lean_object *prev = lean_string_utf8_prev(a0, pos); lean_dec(pos); pos = prev; uint32_t ch = lean_string_utf8_get_fast(a0, pos); lean_object *cell = lean_alloc_ctor(1, 2, 0); lean_ctor_set(cell, 0, lean_box_uint32(ch)); lean_ctor_set(cell, 1, acc); acc = cell; } lean_dec(pos); lean_dec(a0); return acc; }"
#guard WaveBContainersSym.cDef .byteArrayMk ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_mk(lean_obj_arg a0) { return lean_byte_array_mk(a0); }"
#guard WaveBContainersSym.cDef .byteArrayData ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_data(lean_obj_arg a0) { return lean_byte_array_data(a0); }"
#guard WaveBContainersSym.cDef .sarrayDecEq ==
  "LEAN_EXPORT uint8_t lean_native_rt_sarray_dec_eq(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_sarray_dec_eq(a0, a1); }"

end LeanNative.Runtime
