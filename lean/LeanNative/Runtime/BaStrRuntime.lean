import LeanNative.Runtime.ExprDataRuntime

/-!
# H3.2-BA-STR-PTR (Slice 33) `ByteArray` / `String` runtime entries (`docs/H3_RUNTIME_OBJECTS.md`)

Nine hosted `ByteArray` and `String` runtime shims (zero allocator clashes: every heap return is a
`ByteArray` (`m_tag = 248`) or `String` (`m_tag = 249`), both strictly above `LeanMaxCtorTag = 243`
and released safely through `@lean_dec_ref_cold`):

| Lean name(s)                             | C symbol                           | Kind     | C signature (pinned `v4.35.0`) |
|------------------------------------------|------------------------------------|----------|--------------------------------|
| `ByteArray.push`                         | `lean_byte_array_push`             | `lean.h` | `lean_obj_res (lean_obj_arg, uint8_t)` |
| `String.toUTF8`                          | `lean_string_to_utf8`              | exported | `lean_obj_res (lean_obj_arg)` (v4.36.0) |
| `ByteArray.copySlice`                    | `lean_byte_array_copy_slice`       | exported | `lean_obj_res (b_lean_obj_arg, lean_obj_arg ×4, uint8_t)` |
| `ByteArray.validateUTF8`                 | `lean_string_validate_utf8`        | exported | `uint8_t (b_lean_obj_arg)` |
| `String.ofByteArray`                     | `lean_string_from_utf8_unchecked`  | exported | `lean_obj_res (lean_obj_arg)` (drops trailing erased proof) |
| `ByteArray.set!`                         | `lean_byte_array_set`              | `lean.h` | `lean_obj_res (lean_obj_arg, b_lean_obj_arg, uint8_t)` |
| `String.decodeChar`, `String.Pos.Raw.get'` | `lean_string_utf8_get_fast`       | `lean.h` | `uint32_t (b_lean_obj_arg, b_lean_obj_arg)` (drops trailing erased proof) |
| `String.Pos.next`, `String.Pos.Raw.next'`  | `lean_string_utf8_next_fast`      | `lean.h` | `lean_obj_res (b_lean_obj_arg, b_lean_obj_arg)` (drops trailing erased proof) |
| `ByteArray.isEmpty`                      | (derived from `lean_sarray_size`)  | derived  | `uint8_t (b_lean_obj_arg)`: `lean_sarray_size(a0) == 0 ? 1 : 0` |

This is a sibling family of `BaSym` (H3.2-BA) and `StrSym` (H3.2-S1): those tables and their
theorems (`ba_pure`, etc.) stay unchanged. `ptrAddrUnsafe` remains excluded by standing H3 policy;
`String.toList` and `Array.get!Internal` remain deferred.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Buffer and scalar helpers -/

/-- Allocate a fresh `rc = 1` exclusive byte buffer with contents `bs`. -/
def allocByteSArray (st : HeapState) (bs : Array UInt64) : Nat × HeapState :=
  let bufId := st.nextId + 1
  (bufId, { st with
    nextId := bufId
    buffers := { id := bufId, exclusive := true, data := bs } :: st.buffers.filter (fun b => b.id != bufId)
    refCounts := st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId) })

/-- Update byte buffer `id` in place when exclusive (`rc = 1`), otherwise allocate a fresh buffer
    (`lean_sarray_ensure_exclusive`). -/
def updateByteSArray (st : HeapState) (id : Nat) (bs : Array UInt64) : Nat × HeapState :=
  match st.findBuffer id with
  | some buf =>
    if buf.exclusive then
      (id, { st with
        buffers := { id := id, exclusive := true, data := bs } :: st.buffers.filter (fun b => b.id != id) })
    else allocByteSArray st bs
  | none => allocByteSArray st bs

/-- Read an owned `ByteArray` argument: live buffer ID and verified byte data. -/
def readOwnedBytes (st : HeapState) : Val → Except UBError (Nat × Array UInt64)
  | .sarrayId b =>
    match st.findBuffer b with
    | none => .error (.useAfterFree b)
    | some buf =>
      if byteBufWF buf then .ok (b, buf.data)
      else .error (.typeError "ByteArray: not a byte buffer")
  | _ => .error (.typeError "ByteArray: not a scalar array")

/-- Decode a `uint8_t` scalar argument (`< 256`). -/
def baU8Arg? : Val → Option UInt64
  | .u64 w => if w < 256 then some w else none
  | _ => none

/-- Decode a `uint8_t` Boolean flag argument (`0`/`1` or `.bool`). -/
def baBoolArg? : Val → Option Bool
  | .u64 w => if w == 0 then some false else if w == 1 then some true else none
  | .bool b => some b
  | _ => none

/-- Convert verified byte words (`< 256`) to a `ByteArray`. -/
def wordsToByteArray (bs : Array UInt64) : ByteArray :=
  ⟨bs.map (·.toUInt8)⟩

/-- Convert a `ByteArray` to byte words (`< 256`). -/
def byteArrayToWords (ba : ByteArray) : Array UInt64 :=
  ba.data.map (·.toUInt64)

/-! ## Reference semantics -/

/-- `lean_byte_array_push` (`lean.h:1310`): owned `ByteArray`, `uint8_t` -> `ByteArray`. -/
def rtByteArrayPush : FnSem := fun args st =>
  match args with
  | [a, b] =>
    match readOwnedBytes st a, baU8Arg? b with
    | .ok (bid, d), some bv =>
      let (id', st') := updateByteSArray st bid (d.push bv)
      .ok (.sarrayId id', st')
    | .error e, _ => .error e
    | _, none => .error (.typeError "lean_byte_array_push: byte argument exceeds uint8_t")
  | _ => .error (.typeError "lean_byte_array_push expects 2 arguments")

/-- `lean_string_to_utf8` (exported `libleanshared`): owned `String` (v4.36.0 `object.cpp:2109`
    takes `obj_arg` and calls `lean_dec(s)`) -> fresh `ByteArray` containing the UTF-8 bytes
    without the trailing NUL terminator. -/
def rtStringToUtf8 : FnSem := fun args st =>
  match args with
  | [s] =>
    StrSym.withStr st s fun str =>
      let (id', st') := allocByteSArray st (byteArrayToWords str.toByteArray)
      .ok (.sarrayId id', st')
  | _ => .error (.typeError "lean_string_to_utf8 expects 1 argument")

/-- `lean_byte_array_copy_slice` (exported `libleanshared`): borrowed `src`, owned `srcOff`,
    owned `dest`, owned `destOff`, owned `len`, `uint8_t exact` -> `ByteArray`. -/
def rtByteArrayCopySlice (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [src, srcOff, dest, destOff, len, exact] =>
    match readBytes st src, readOwnedBytes st dest,
          idxOf arch srcOff, idxOf arch destOff, idxOf arch len, baBoolArg? exact with
    | .ok sData, .ok (did, dData), some so, some doff, some ln, some ex =>
      let outBa := ByteArray.copySlice (wordsToByteArray sData) so (wordsToByteArray dData) doff ln ex
      let (id', st') := updateByteSArray st did (byteArrayToWords outBa)
      .ok (.sarrayId id', st')
    | .error e, _, _, _, _, _ => .error e
    | _, .error e, _, _, _, _ => .error e
    | _, _, none, _, _, _ => .error (.typeError "lean_byte_array_copy_slice: non-scalar srcOff")
    | _, _, _, none, _, _ => .error (.typeError "lean_byte_array_copy_slice: non-scalar destOff")
    | _, _, _, _, none, _ => .error (.typeError "lean_byte_array_copy_slice: non-scalar len")
    | _, _, _, _, _, none => .error (.typeError "lean_byte_array_copy_slice: exact flag is not 0/1")
  | _ => .error (.typeError "lean_byte_array_copy_slice expects 6 arguments")

/-- `lean_string_validate_utf8` (exported `libleanshared`): borrowed `ByteArray` -> `uint8_t` (0/1). -/
def rtStringValidateUtf8 : FnSem := fun args st =>
  match args with
  | [a] =>
    (readBytes st a).map fun d =>
      (.u64 (if (wordsToByteArray d).validateUTF8 then 1 else 0), st)
  | _ => .error (.typeError "lean_string_validate_utf8 expects 1 argument")

/-- `lean_string_from_utf8_unchecked` (exported `libleanshared`): owned valid-UTF-8 `ByteArray`
    -> `String` (fails closed on invalid UTF-8, matching the erased proof precondition). -/
def rtStringFromUtf8Unchecked : FnSem := fun args st =>
  match args with
  | [a] =>
    match readOwnedBytes st a with
    | .ok (_, d) =>
      match String.fromUTF8? (wordsToByteArray d) with
      | some s =>
        let (sid, st') := st.allocStr s
        .ok (.objPtr sid, st')
      | none => .error (.typeError "lean_string_from_utf8_unchecked: invalid UTF-8 bytes")
    | .error e => .error e
  | _ => .error (.typeError "lean_string_from_utf8_unchecked expects 1 argument")

/-- `lean_byte_array_set` (`lean.h:1319`): owned `ByteArray`, borrowed `Nat`, `uint8_t` -> `ByteArray`.
    An out-of-bounds scalar index returns `a` unchanged; a non-scalar `Nat` index fails closed
    (only scalar indices are within `idxOf` range). -/
def rtByteArraySet (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [a, i, b] =>
    match readOwnedBytes st a, idxOf arch i, baU8Arg? b with
    | .ok (bid, d), some idx, some bv =>
      if idx < d.size then
        let (id', st') := updateByteSArray st bid (d.set! idx bv)
        .ok (.sarrayId id', st')
      else
        .ok (.sarrayId bid, st)
    | .error e, _, _ => .error e
    | _, none, _ => .error (.typeError "lean_byte_array_set: non-scalar index")
    | _, _, none => .error (.typeError "lean_byte_array_set: byte argument exceeds uint8_t")
  | _ => .error (.typeError "lean_byte_array_set expects 3 arguments")

/-- `lean_string_utf8_get_fast` (`lean.h:1463`): borrowed `String`, borrowed `Nat` -> `uint32_t`
    Unicode scalar at byte offset `idx` (fails closed when `idx >= utf8ByteSize`). -/
def rtStringUtf8GetFast (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [s, i] =>
    StrSym.withStr st s fun str =>
      match idxOf arch i with
      | some idx =>
        if idx < str.utf8ByteSize then
          .ok (.u64 (String.Pos.Raw.get str ⟨idx⟩).val.toUInt64, st)
        else .error (.outOfBounds idx str.utf8ByteSize)
      | none => .error (.typeError "lean_string_utf8_get_fast: non-scalar index")
  | _ => .error (.typeError "lean_string_utf8_get_fast expects 2 arguments")

/-- `lean_string_utf8_next_fast` (`lean.h:1481`): borrowed `String`, borrowed `Nat` -> boxed
    small `Nat` byte offset of the next Unicode scalar (fails closed when `idx >= utf8ByteSize`
    or result exceeds `maxSmallNat arch`). -/
def rtStringUtf8NextFast (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [s, i] =>
    StrSym.withStr st s fun str =>
      match idxOf arch i with
      | some idx =>
        if idx < str.utf8ByteSize then
          (boxSize arch (String.Pos.Raw.next str ⟨idx⟩).byteIdx).map (·, st)
        else .error (.outOfBounds idx str.utf8ByteSize)
      | none => .error (.typeError "lean_string_utf8_next_fast: non-scalar index")
  | _ => .error (.typeError "lean_string_utf8_next_fast expects 2 arguments")

/-- Derived hosted `ByteArray.isEmpty`: borrowed `ByteArray` -> `uint8_t` (`1` iff size is `0`,
    never comparing a boxed `Nat` against raw `0`). -/
def rtByteArrayIsEmpty : FnSem := fun args st =>
  match args with
  | [a] =>
    (readBytes st a).map fun d => (.u64 (if d.size == 0 then 1 else 0), st)
  | _ => .error (.typeError "lean_native_rt_byte_array_is_empty expects 1 argument")

/-! ## Closed `BaStrSym` enumeration -/

/-- Closed enumeration of the nine Slice 33 (`H3.2-BA-STR-PTR`) entries. -/
inductive BaStrSym where
  | byteArrayPush
  | stringToUtf8
  | byteArrayCopySlice
  | stringValidateUtf8
  | stringFromUtf8Unchecked
  | byteArraySet
  | stringUtf8GetFast
  | stringUtf8NextFast
  | byteArrayIsEmpty
  deriving Repr, DecidableEq, Inhabited

/-- How a `BaStrSym` shim is backed in `lean_native_rt.c` and checked by `h3_runtime_sig_check.py`. -/
inductive BaStrKind where
  /-- Forwarder of a `lean.h` prototype (`LEAN_EXPORT` or `static inline`), checked via `entries`. -/
  | headerForwarder
  /-- Direct forwarder of an exported `libleanshared.so` symbol with no `lean.h` prototype. -/
  | exportedForwarder
  /-- Derived shim built from a `lean.h` helper (`lean_sarray_size`), checked via `derived`. -/
  | derivedHeader
  deriving Repr, DecidableEq, Inhabited

namespace BaStrSym

/-- C name without the `lean_` prefix. -/
def stem : BaStrSym → String
  | .byteArrayPush => "byte_array_push"
  | .stringToUtf8 => "string_to_utf8"
  | .byteArrayCopySlice => "byte_array_copy_slice"
  | .stringValidateUtf8 => "string_validate_utf8"
  | .stringFromUtf8Unchecked => "string_from_utf8_unchecked"
  | .byteArraySet => "byte_array_set"
  | .stringUtf8GetFast => "string_utf8_get_fast"
  | .stringUtf8NextFast => "string_utf8_next_fast"
  | .byteArrayIsEmpty => "byte_array_is_empty"

def sym (r : BaStrSym) : String := "lean_" ++ r.stem

def shim (r : BaStrSym) : String := "lean_native_rt_" ++ r.stem

def kind : BaStrSym → BaStrKind
  | .byteArrayPush | .byteArraySet | .stringUtf8GetFast | .stringUtf8NextFast => .headerForwarder
  | .stringToUtf8 | .byteArrayCopySlice | .stringValidateUtf8 | .stringFromUtf8Unchecked => .exportedForwarder
  | .byteArrayIsEmpty => .derivedHeader

/-- C prototype (pinned `v4.36.0`: `lean_string_to_utf8` takes owned `lean_obj_arg`). -/
def sig : BaStrSym → AbiSig
  | .byteArrayPush => ⟨[.owned, .scalar .u8], .owned⟩
  | .stringToUtf8 => ⟨[.owned], .owned⟩
  | .byteArrayCopySlice => ⟨[.borrowed, .owned, .owned, .owned, .owned, .scalar .u8], .owned⟩
  | .stringValidateUtf8 => ⟨[.borrowed], .scalar .u8⟩
  | .stringFromUtf8Unchecked => ⟨[.owned], .owned⟩
  | .byteArraySet => ⟨[.owned, .borrowed, .scalar .u8], .owned⟩
  | .stringUtf8GetFast => ⟨[.borrowed, .borrowed], .scalar .u32⟩
  | .stringUtf8NextFast => ⟨[.borrowed, .borrowed], .owned⟩
  | .byteArrayIsEmpty => ⟨[.borrowed], .scalar .u8⟩

/-- Reference semantics. -/
def sem (arch : TargetArch) : BaStrSym → FnSem
  | .byteArrayPush => rtByteArrayPush
  | .stringToUtf8 => rtStringToUtf8
  | .byteArrayCopySlice => rtByteArrayCopySlice arch
  | .stringValidateUtf8 => rtStringValidateUtf8
  | .stringFromUtf8Unchecked => rtStringFromUtf8Unchecked
  | .byteArraySet => rtByteArraySet arch
  | .stringUtf8GetFast => rtStringUtf8GetFast arch
  | .stringUtf8NextFast => rtStringUtf8NextFast arch
  | .byteArrayIsEmpty => rtByteArrayIsEmpty

def entry (arch : TargetArch) (r : BaStrSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem arch⟩

def all : List BaStrSym :=
  [ .byteArrayPush, .stringToUtf8, .byteArrayCopySlice, .stringValidateUtf8
  , .stringFromUtf8Unchecked, .byteArraySet, .stringUtf8GetFast, .stringUtf8NextFast
  , .byteArrayIsEmpty ]

theorem mem_all (r : BaStrSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option BaStrSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : BaStrSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines -/

/-- Forward declaration of an exported `libleanshared` symbol that has no prototype in `lean.h`. -/
def cExternDecl (r : BaStrSym) : String :=
  s!"extern {r.sig.ret.cName} {r.sym}({cParams r.sig.args});"

def cHead (r : BaStrSym) : String :=
  s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : BaStrSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

/-- Shim definition: direct forwarder for `headerForwarder`/`exportedForwarder`, or
    `lean_sarray_size(a0) == 0 ? 1 : 0` for the derived `byte_array_is_empty` shim. -/
def cDef (r : BaStrSym) : String :=
  match r.kind with
  | .derivedHeader => s!"{r.cHead} \{ return lean_sarray_size(a0) == 0 ? 1 : 0; }"
  | _ => s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py`. -/
def json (r : BaStrSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  match r.kind with
  | .derivedHeader =>
    s!"\{\"shim\": {q r.shim}, \"uses\": \"lean_sarray_size\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
      s!"\"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"
  | _ =>
    s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"

end BaStrSym

/-- The closed Slice 33 (`H3.2-BA-STR-PTR`) runtime table. -/
def baStrRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (BaStrSym.ofSym? s).map (·.entry arch)

/-- Decidable membership of a real `extern` C symbol (the derived `byte_array_is_empty` entry
    is a `leanBody` constant and has no C symbol in the runtime table). -/
def inBaStrRuntimeTable (s : String) : Bool :=
  match BaStrSym.ofSym? s with
  | some r => r.kind != .derivedHeader
  | none => false

/-! ## Drift-checked C shim with Slice 33 (`H3.2-BA-STR-PTR`) -/

/-- Lines of `lean_native_rt.c`: everything through H3.2-EXPRDATA / H3.2-PANIC-DEFAULTS, plus
    forward declarations for exported-only `libleanshared` symbols and all 9 Slice 33 shims. -/
def emitShimLinesBaStr : List String :=
  shimHeader ++
    (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.cExternDecl ++ [""] ++
    shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ CbSym.all.map (·.cHead ++ ";") ++
    PanicSym.all.map (·.cHead ++ ";") ++ ExprDataSym.all.map (·.cHead ++ ";") ++
    [panicNullaryCHead ++ ";"] ++ BaStrSym.all.map (·.cHead ++ ";") ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++
    CbSym.all.map CbSym.cDef ++ PanicSym.all.map PanicSym.cDef ++ ExprDataSym.all.map ExprDataSym.cDef ++
    [panicNullaryCDef] ++ BaStrSym.all.map BaStrSym.cDef ++ shimFooter

def emitShimBaStr : String := "\n".intercalate emitShimLinesBaStr ++ "\n"

/-- The `sig` export with every family up to Slice 33 (`H3.2-BA-STR-PTR`):
    - `entries`: includes the 4 `lean.h` forwarders (`byte_array_push`, `byte_array_set`,
      `string_utf8_get_fast`, `string_utf8_next_fast`);
    - `derived`: includes `lean_native_rt_byte_array_is_empty` (built from `lean_sarray_size`);
    - `exported_forwarders`: the 4 direct exported `libleanshared.so` forwarders checked via
      `nm` (defined in `lean_native_rt.o`), `nm -D` (exported `T` in `libleanshared.so`), and the
      live C ABI probe. -/
def emitTableJsonBaStr : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json ++ (CbSym.all.filter (!·.isDerived)).map CbSym.json ++
      PanicSym.all.map PanicSym.json ++
      (BaStrSym.all.filter (·.kind == .headerForwarder)).map BaStrSym.json) ++
    "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json ++
      (CbSym.all.filter (·.isDerived)).map CbSym.json ++ ExprDataSym.all.map ExprDataSym.json ++
      [panicNullaryJson] ++
      (BaStrSym.all.filter (·.kind == .derivedHeader)).map BaStrSym.json) ++
    "\n], \"exported_forwarders\": [\n  " ++
    ",\n  ".intercalate ((BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.json) ++
    "\n]}\n"

/-- Every Slice 33 shim definition is emitted. -/
theorem emitShimBaStr_defs (r : BaStrSym) : r.cDef ∈ emitShimLinesBaStr := by
  cases r <;> simp [emitShimLinesBaStr, BaStrSym.all]

/-- Every exported-only `libleanshared` forwarder has its `extern` prototype emitted. -/
theorem emitShimBaStr_extern_decls (r : BaStrSym) (h : r.kind = .exportedForwarder) :
    r.cExternDecl ∈ emitShimLinesBaStr := by
  cases r <;> simp_all [emitShimLinesBaStr, BaStrSym.all, BaStrSym.kind]

/-- Earlier H3.2-EXPRDATA and H3.2-PANIC-DEFAULTS definitions remain emitted. -/
theorem emitShimBaStr_exprdata_defs (r : ExprDataSym) : r.cDef ∈ emitShimLinesBaStr := by
  cases r <;> simp [emitShimLinesBaStr, ExprDataSym.all]

theorem emitShimBaStr_panic_nullary_def : panicNullaryCDef ∈ emitShimLinesBaStr := by
  simp [emitShimLinesBaStr]

#guard inBaStrRuntimeTable "lean_byte_array_push" && inBaStrRuntimeTable "lean_string_to_utf8"
#guard inBaStrRuntimeTable "lean_byte_array_copy_slice" && inBaStrRuntimeTable "lean_string_validate_utf8"
#guard inBaStrRuntimeTable "lean_string_from_utf8_unchecked" && inBaStrRuntimeTable "lean_byte_array_set"
#guard inBaStrRuntimeTable "lean_string_utf8_get_fast" && inBaStrRuntimeTable "lean_string_utf8_next_fast"
#guard !inBaStrRuntimeTable "lean_byte_array_is_empty" && !inBaStrRuntimeTable "lean_ptr_addr"
#guard BaStrSym.cDef .byteArrayIsEmpty ==
  "LEAN_EXPORT uint8_t lean_native_rt_byte_array_is_empty(b_lean_obj_arg a0) { return lean_sarray_size(a0) == 0 ? 1 : 0; }"

end LeanNative.Runtime
