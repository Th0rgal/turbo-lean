import LeanNative.Runtime.ArrayRuntime

/-!
# H3.2-BA `ByteArray` read entries (`docs/H3_RUNTIME_OBJECTS.md` §6.2)

Four read-only `ByteArray` operations, each a forwarder of one static inline `lean.h` helper of the
pinned `v4.36.0` toolchain (`Init/Data/ByteArray/Basic.lean` `@[extern]` names):

| Lean name         | `lean.h` helper         | prototype                                 |
|-------------------|-------------------------|-------------------------------------------|
| `ByteArray.size`  | `lean_byte_array_size`  | `lean_obj_res (b_lean_obj_arg)` (`lean_box(m_size)`) |
| `ByteArray.get`   | `lean_byte_array_fget`  | `uint8_t (b_lean_obj_arg, b_lean_obj_arg)` |
| `ByteArray.uget`  | `lean_byte_array_uget`  | `uint8_t (b_lean_obj_arg, size_t)`        |
| `ByteArray.usize` | `lean_sarray_size`      | `size_t (b_lean_obj_arg)`                 |

`ByteArray.get` is `lean_byte_array_fget` (the proof-indexed read). `lean_byte_array_get` is `get!`
(index clamp, `0` out of bounds) and is not admitted. The proof argument of `get`/`uget` is erased
and dropped (`erasedDropCallees`).

**Representation.** A `ByteArray` value is `.sarrayId b` of a live `ArrayBuffer` (no new heap
state). `readBytes` fails closed on a freed buffer (`useAfterFree`), on a non-`sarrayId` value and
on a buffer that is not a byte buffer (`byteBufWF`: every element `< 256`, so a `FloatArray` word
buffer is a `typeError`). Every argument is borrowed: the heap state is returned unchanged.

**Indices.** `get` takes a tagged small `Nat` (`idxOf`, arch-validated; a big `Nat` object is a
`typeError`); `uget` a raw `size_t` (`rawIdx`). Out of bounds is `outOfBounds` (the C helpers
assert; the source has a proof).

**Results.** `size` is `lean_box(m_size)` (`boxSize`, fail-closed above `LEAN_MAX_SMALL_NAT`);
`usize` the raw `size_t` (`rawSize`); `get`/`uget` the byte as `.u64` (`< 256` by `byteBufWF`).
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- A byte buffer: every element is a byte. -/
def byteBufWF (buf : ArrayBuffer) : Bool := buf.data.all (· < 256)

/-- The bytes of a borrowed `ByteArray` argument (fail-closed). -/
def readBytes (st : HeapState) : Val → Except UBError (Array UInt64)
  | .sarrayId b =>
    match st.findBuffer b with
    | none => .error (.useAfterFree b)
    | some buf => if byteBufWF buf then .ok buf.data else .error (.typeError "ByteArray: not a byte buffer")
  | _ => .error (.typeError "ByteArray: not a scalar array")

/-- Closed enumeration of the H3.2-BA `ByteArray` read entries. -/
inductive BaSym where
  | size | fget | uget | usize
  deriving Repr, DecidableEq, Inhabited

namespace BaSym

/-- `lean.h` name without the `lean_` prefix. -/
def stem : BaSym → String
  | .size => "byte_array_size" | .fget => "byte_array_fget"
  | .uget => "byte_array_uget" | .usize => "sarray_size"

def sym (r : BaSym) : String := "lean_" ++ r.stem

def shim (r : BaSym) : String := "lean_native_rt_" ++ r.stem

/-- `lean.h` prototype (pinned `v4.35.0`): every object argument is borrowed. -/
def sig : BaSym → AbiSig
  | .size => ⟨[.borrowed], .owned⟩
  | .fget => ⟨[.borrowed, .borrowed], .scalar .u8⟩
  | .uget => ⟨[.borrowed, .scalar .usize], .scalar .u8⟩
  | .usize => ⟨[.borrowed], .scalar .usize⟩

/-- The result of an entry, given the byte reader of its borrowed array argument. -/
def value (arch : TargetArch) (bytes : Val → Except UBError (Array UInt64)) : BaSym → List Val → Except UBError Val
  | .size, [a] => (bytes a).bind fun d => boxSize arch d.size
  | .fget, [a, i] => (bytes a).bind fun d =>
    match idxOf arch i with
    | some n => if h : n < d.size then .ok (.u64 d[n]) else .error (.outOfBounds n d.size)
    | none => .error (.typeError "lean_byte_array_fget: non-scalar index")
  | .uget, [a, i] => (bytes a).bind fun d =>
    match rawIdx i with
    | some n => if h : n < d.size then .ok (.u64 d[n]) else .error (.outOfBounds n d.size)
    | none => .error (.typeError "lean_byte_array_uget: non-size_t index")
  | .usize, [a] => (bytes a).bind fun d => rawSize arch d.size
  | r, _ => .error (.typeError s!"{r.sym}: bad arguments")

/-- Reference semantics: every argument is borrowed, so the heap state is returned unchanged. -/
def sem (arch : TargetArch) (r : BaSym) (args : List Val) (st : HeapState) : Except UBError (Val × HeapState) :=
  (r.value arch (readBytes st) args).map (·, st)

def entry (arch : TargetArch) (r : BaSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem arch⟩

def all : List BaSym := [.size, .fget, .uget, .usize]

theorem mem_all (r : BaSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option BaSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : BaSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines (same forwarder shape as `RtSym.cDef`) -/

def cHead (r : BaSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : BaSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : BaSym) : String := s!"{r.cHead} \{ return {r.cCall}; }"

end BaSym

/-- The closed `ByteArray` read table (R1). -/
def byteArrayRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (BaSym.ofSym? s).map (·.entry arch)

/-- Closed classification table from `Init` LCNF constant names to `BaSym`. -/
def baLCNFTable : List (Lean.Name × BaSym) :=
  [ (``ByteArray.size,  .size)
  , (``ByteArray.get,   .fget)
  , (``ByteArray.uget,  .uget)
  , (``ByteArray.usize, .usize)
  ]

/-- Look up the `BaSym` of an `Init` LCNF constant (`none` = fail-closed). -/
def baSymOfLCNFName? (n : Lean.Name) : Option BaSym :=
  (baLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Non-extern shim symbol of an admitted `ByteArray` read (`none` = fail-closed). -/
def baRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  (baSymOfLCNFName? n).map BaSym.shim

/-- Reference semantics of an admitted `ByteArray` read, on its runtime arguments only. -/
def baRuntimeCalleeSem? (arch : TargetArch) (n : Lean.Name) : Option FnSem :=
  (baSymOfLCNFName? n).map (BaSym.sem arch)

/-- The `lean.h` arity of an admitted `ByteArray` read (`none` = not admitted). -/
def baRuntimeArity? (n : Lean.Name) : Option Nat :=
  (baSymOfLCNFName? n).map (·.sig.args.length)

/-- Arity gate: an admitted call passes exactly its `lean.h` arity in runtime arguments. -/
def baCallArityOk (n : Lean.Name) (runtimeArgs : Nat) : Bool :=
  match baRuntimeArity? n with
  | some k => runtimeArgs == k
  | none => true

/-- LNIR call table of the `ByteArray` read shims. -/
def baBridgeFuncTable (arch : TargetArch) : String → Option FnSem := fun s =>
  (BaSym.all.find? (·.shim == s)).map (BaSym.sem arch)

end LeanNative.Runtime
