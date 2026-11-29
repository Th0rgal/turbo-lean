import LeanNative.Runtime.CShim
import LeanNative.Semantics.Eval

/-!
# H3.2-S1 `String` runtime entries (`docs/H3_RUNTIME_OBJECTS.md` §3.2)

Carry, compare and build for `String`: the `lean_string_{append,push,length,utf8_byte_size,
dec_eq,dec_lt,hash}` entries, string literals (static emit), and `String` fields in ctors.

**Representation.** A string value is `.objPtr id` of a heap object with the `lean.h` string tag
(`LeanString = 249`), no object fields and one scalar payload slot. The §2.1 plan adds
`ObjKind.string` and `Val.str` to `Value.lean`; this leaf keeps to its own files, so the
payload is the non-owning byte tuple `encodeStr s = .tuple [.u64 b₀, …]` of the UTF-8 encoding
of `s`. `decodeStr` reads it back and re-validates UTF-8 (`String.fromUTF8?`), so a corrupted
payload is a `.typeError`, never a string. `decodeStr_encodeStr` makes the encoding exact. The
payload owns nothing (`encodeStr_owns`), so `decRefValsFuel` frees a string without new code (K1).

**Entries** (`StrSym`). `sig` is the `lean.h` prototype (`lean.h:1456-1505`); `sem` is the
`Init` definition on decoded payloads. `append`/`push` consume their first argument: at
`rc = 1` the payload is updated in place and the same pointer is returned; at `rc > 1` the
source is decremented once and a fresh `rc = 1` object is allocated (R3, mirroring the
exclusivity test of `lean_string_append` without trusting it). `length`/`utf8_byte_size` return
the boxed small `Nat` (`lean_box`), modelled as `.u64` and fail-closed at `≥ 2^63`.
`lean_string_hash` is the opaque oracle `StrOracle.hashStr` (R6).

**Table and evaluation.** `stringRuntimeTable o` is the closed lookup for the entries,
`withStrings o rt` extends any table with it (disjoint from `leanRuntimeTable`,
`strSym_not_rtSym`), and `evalExprRt` is the R1 call rule (`.call f args _ true` runs
`(rt f).sem`, otherwise `evalExpr`). `lowerStrCall` is the lowering of a string `Init` call.

**Literals.** A literal evaluates to a fresh `rc = 1` object (K4). `emitStrLiteral` emits the
persistent static `lean_string_object` of the probe (`m_rc = 0`, `m_tag = 249`), with size and
length from `utf8Layout`.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Payload -/

/-- `lean.h` `LeanString`: the `m_tag` of a string object. -/
def strTag : Nat := 249

/-- Non-owning payload of a string object: its UTF-8 bytes. -/
def encodeStr (s : String) : Val := .tuple (s.toByteArray.data.toList.map fun b => .u64 b.toUInt64)

/-- One payload byte. -/
def decodeByte : Val → Option UInt8
  | .u64 x => if x < 256 then some x.toUInt8 else none
  | _ => none

/-- Read a payload back, re-validating UTF-8. -/
def decodeStr : Val → Option String
  | .tuple vs => vs.mapM decodeByte >>= fun bs => String.fromUTF8? ⟨bs.toArray⟩
  | _ => none

/-- `(m_size - 1, m_length)` of the runtime object: UTF-8 byte size and code point count. -/
def utf8Layout (s : String) : Nat × Nat := (s.utf8ByteSize, s.length)

/-! ## Heap operations -/

/-- The string of a well-formed string object (tag `249`, no object fields, one valid payload). -/
def _root_.LeanNative.Semantics.HeapObj.str? (o : HeapObj) : Option String :=
  if o.tag = strTag ∧ o.objFields = [] then
    match o.scalarFields with
    | [p] => decodeStr p
    | _ => none
  else none

end LeanNative.Runtime

namespace LeanNative.Semantics.HeapState

open LeanNative.Runtime

/-- Allocate a fresh `rc = 1` string object. -/
def allocStr (st : HeapState) (s : String) : Nat × HeapState :=
  st.allocHeapCtor strTag [] [encodeStr s]

/-- The string held by live object `id`; `.typeError` if it is not a well-formed string object. -/
def readStr (st : HeapState) (id : Nat) : Except UBError String :=
  if st.getObjRefCount id = 0 then .error (.useAfterFree id)
  else match st.findHeapObj id with
    | none => .error (.useAfterFree id)
    | some o => match o.str? with
      | some s => .ok s
      | none => .error (.typeError "expected a well-formed string object")

/-- Overwrite the payload of string object `id` (used only at `rc = 1`, by `consumeStr`). -/
def writeStr (st : HeapState) (id : Nat) (s : String) : HeapState :=
  { st with heapObjs := st.heapObjs.map fun o =>
      if o.id == id then { o with scalarFields := [encodeStr s] } else o }

end LeanNative.Semantics.HeapState

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- A borrowed string argument. -/
def strArg (st : HeapState) : Val → Except UBError String
  | .objPtr id => st.readStr id
  | _ => .error (.typeError "string runtime entry expects a string object")

/-- `lean_box` of a `Nat` result: a small nat only (`LEAN_MAX_SMALL_NAT` on 64-bit). -/
def boxSmallNat (n : Nat) : Except UBError Val :=
  if n < 2 ^ 63 then .ok (.u64 n.toUInt64) else .error (.arithmeticOverflow "string size exceeds small nat")

/-- Consume the owned string `a` (holding `s`) and return `u` (R3): in place at `rc = 1`,
otherwise decrement `a` once and allocate a fresh object. -/
def consumeStr (st : HeapState) (a : Nat) (u : String) : Except UBError (Val × HeapState) :=
  let rc := st.getObjRefCount a
  if rc = 1 then .ok (.objPtr a, st.writeStr a u)
  else
    let (id, st') := (st.setObjRc a (rc - 1)).allocStr u
    .ok (.objPtr id, st')

/-! ## Entries -/

/-- Opaque runtime oracles (R6): only determinism is relied on. -/
structure StrOracle where
  hashStr : String → UInt64

/-- Closed enumeration of the H3.2-S1 string entries. -/
inductive StrSym where
  | append | push | length | utf8ByteSize | decEq | decLt | hash
  deriving Repr, DecidableEq, Inhabited

namespace StrSym

/-- `lean.h` name without the `lean_` prefix. -/
def stem : StrSym → String
  | .append => "string_append" | .push => "string_push" | .length => "string_length"
  | .utf8ByteSize => "string_utf8_byte_size" | .decEq => "string_dec_eq"
  | .decLt => "string_dec_lt" | .hash => "string_hash"

def sym (r : StrSym) : String := "lean_" ++ r.stem

def shim (r : StrSym) : String := "lean_native_rt_" ++ r.stem

/-- `lean.h` prototype (pinned `v4.35.0`). -/
def sig : StrSym → AbiSig
  | .append => ⟨[.owned, .borrowed], .owned⟩
  | .push => ⟨[.owned, .scalar .u32], .owned⟩
  | .length | .utf8ByteSize => ⟨[.borrowed], .owned⟩
  | .decEq | .decLt => ⟨[.borrowed, .borrowed], .scalar .u8⟩
  | .hash => ⟨[.borrowed], .scalar .u64⟩

/-- LNIR result type of the lowered call. -/
def retTy : StrSym → LNIRType
  | .append | .push => .objPtr
  | .length | .utf8ByteSize => .taggedPtr
  | .decEq | .decLt => .i1
  | .hash => .i64

/-- Continue with the string of a borrowed argument (errors propagate). -/
def withStr (st : HeapState) (v : Val) (k : String → Except UBError (Val × HeapState)) :
    Except UBError (Val × HeapState) :=
  match strArg st v with
  | .ok s => k s
  | .error e => .error e

/-- Reference semantics: the `Init` definition on decoded payloads. -/
def sem (o : StrOracle) : StrSym → FnSem
  | .append, [.objPtr a, b], st =>
    withStr st (.objPtr a) fun s => withStr st b fun t => consumeStr st a (s ++ t)
  | .push, [.objPtr a, .u64 c], st =>
    withStr st (.objPtr a) fun s =>
      if h : c.toNat.isValidChar then consumeStr st a (s.push (Char.ofNatAux c.toNat h))
      else .error (.typeError "lean_string_push: not a Unicode scalar value")
  | .length, [a], st => withStr st a fun s => (boxSmallNat s.length).map (·, st)
  | .utf8ByteSize, [a], st => withStr st a fun s => (boxSmallNat s.utf8ByteSize).map (·, st)
  | .decEq, [a, b], st => withStr st a fun s => withStr st b fun t => .ok (.bool (decide (s = t)), st)
  | .decLt, [a, b], st => withStr st a fun s => withStr st b fun t => .ok (.bool (decide (s < t)), st)
  | .hash, [a], st => withStr st a fun s => .ok (.u64 (o.hashStr s), st)
  | r, _, _ => .error (.typeError s!"{r.sym}: bad arguments")

def entry (o : StrOracle) (r : StrSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem o⟩

def all : List StrSym := [.append, .push, .length, .utf8ByteSize, .decEq, .decLt, .hash]

theorem mem_all (r : StrSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option StrSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : StrSym) : ofSym? r.sym = some r := by cases r <;> decide

theorem ofSym?_eq_some {s : String} {r : StrSym} (h : ofSym? s = some r) : r.sym = s := by
  simpa using List.find?_some h

/-! ### C shim lines (same forwarder shape as `RtSym.cDef`) -/

def cHead (r : StrSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : StrSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : StrSym) : String := s!"{r.cHead} \{ return {r.cCall}; }"

end StrSym

/-- The closed string table (R1). -/
def stringRuntimeTable (o : StrOracle) : RuntimeTable := fun s => (StrSym.ofSym? s).map (·.entry o)

/-- `rt` extended with the string entries (string entries first; the names are disjoint). -/
def withStrings (o : StrOracle) (rt : RuntimeTable) : RuntimeTable :=
  fun s => (stringRuntimeTable o s).or (rt s)

/-- R1: an extern call runs its table entry; everything else is `evalExpr`. -/
def evalExprRt (rt : RuntimeTable) (env : VarEnv) (st : HeapState) (e : LNIRExpr)
    (funcs : FuncTable := fun _ => none) : Except UBError (Val × HeapState) :=
  match e with
  | .call f args _ true =>
    match evalVarList env args with
    | .ok vals => match rt f with
      | some en => en.sem vals st
      | none => .error (.unsupportedCall f)
    | .error err => .error err
  | e => evalExpr env st e funcs

/-- Lowering of a string `Init` call to its runtime entry (R2: `isExtern` only for table names). -/
def lowerStrCall (r : StrSym) (args : List VarId) : LNIRExpr := .call r.sym args r.retTy true

/-- Semantics of a string literal: a fresh `rc = 1` object (K4). -/
def strLitSem (s : String) (st : HeapState) : Val × HeapState :=
  let (id, st') := st.allocStr s
  (.objPtr id, st')

/-! ## Static literal emission -/

private def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- `\xNN` escape of one byte (always escaped: no C trigraph or hex-continuation hazards). -/
def cByteEscape (b : UInt8) : String :=
  String.ofList ['\\', 'x', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-- The persistent static string object of a literal, in the layout `lean -c` emits
(`m_size` and `m_capacity` count the `'\0'` terminator). -/
def emitStrLiteral (name : String) (s : String) : String :=
  let (size, len) := utf8Layout s
  let data := String.join (s.toByteArray.data.toList.map cByteEscape)
  s!"static const lean_string_object {name}_value = \{.m_header = \{.m_rc = 0, .m_cs_sz = 0, " ++
    s!".m_other = 0, .m_tag = {strTag}}, .m_size = {size + 1}, .m_capacity = {size + 1}, " ++
    s!".m_length = {len}, .m_data = \"{data}\"};"

end LeanNative.Runtime
