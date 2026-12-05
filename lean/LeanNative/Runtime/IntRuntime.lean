import LeanNative.Runtime.NatRuntime

/-!
# H3.2-INT arbitrary-precision `Int` entries (`docs/H3_RUNTIME_OBJECTS.md` §6.3)

Six `Int` operations, each a forwarder of one static inline `lean.h` helper of the pinned
`v4.36.0` toolchain:

| Lean name    | `lean.h` helper    | prototype                                        |
|--------------|--------------------|--------------------------------------------------|
| `Int.ofNat`  | `lean_nat_to_int`  | `lean_obj_res (lean_obj_arg)` (`lean.h:1879`)    |
| `Int.add`    | `lean_int_add`     | `lean_obj_res (b_lean_obj_arg, b_lean_obj_arg)`  |
| `Int.sub`    | `lean_int_sub`     | `lean_obj_res (b_lean_obj_arg, b_lean_obj_arg)`  |
| `Int.decEq`  | `lean_int_dec_eq`  | `uint8_t (b_lean_obj_arg, b_lean_obj_arg)`       |
| `Int.decLt`  | `lean_int_dec_lt`  | `uint8_t (b_lean_obj_arg, b_lean_obj_arg)`       |
| `Int.decLe`  | `lean_int_dec_le`  | `uint8_t (b_lean_obj_arg, b_lean_obj_arg)`       |

**Small `Int`.** `LEAN_MIN_SMALL_INT ≤ i ≤ LEAN_MAX_SMALL_INT` (`lean.h:1826-1827`): `[-2^31, 2^31)`
on LP64, `[-2^30, 2^30)` on ILP32 (`intHalf`). The word is `lean_box((unsigned)i)`: the payload
`i mod intPayloadMod` (`2^32` / `2^31`) tagged as a small `Nat`, zero-extended (`-1 ↦ 0x1_FFFF_FFFF`
on LP64). It is a tagged scalar, so `inc`/`dec` on it is a no-op.

**Big `Int`.** A live `LeanMPZ` object (tag `250`, no object fields). A non-negative value has the
same canonical `.u64` limbs as a big `Nat` (`intMPZFields`); a negative one is `.bool true` (the
sign) followed by the limbs of its magnitude, so `decodeNat` rejects it (its scalar fields are not
all limbs). A big value is never in the small range (`decodeInt` checks it).

**Ownership.** `Int.ofNat` consumes its argument: a small `Nat` word inside the small-`Int` range is
returned unchanged, a larger small `Nat` (`[intHalf, maxSmallNat]`) is boxed into a fresh `LeanMPZ`
(`lean_big_size_t_to_int`), and a big `Nat` object is returned as the same pointer (its reference is
transferred). The other five borrow both arguments and leave the heap unchanged, except that
`add`/`sub` allocate their result when it is big.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- `-LEAN_MIN_SMALL_INT`: `2^31` on LP64, `2^30` on ILP32. -/
def intHalf (arch : TargetArch) : Nat :=
  if arch.isILP32 then 1073741824 else 2147483648

/-- Modulus of the `(unsigned)` payload: `2^32` on LP64, `2^31` on ILP32 (the tagged word is then
    `< 2^33` / `< 2^32`). -/
def intPayloadMod (arch : TargetArch) : Nat := 2 * intHalf arch

/-- Small-`Int` range: `-intHalf ≤ i < intHalf`. -/
def isSmallInt (arch : TargetArch) (i : Int) : Bool :=
  decide (-(intHalf arch : Int) ≤ i ∧ i < intHalf arch)

/-- The `(unsigned)` payload of a small `Int`. -/
def intPayload (arch : TargetArch) (i : Int) : Nat :=
  (i % (intPayloadMod arch : Int)).toNat

/-- The signed value of a payload (`(int)(unsigned)p`). -/
def intOfPayload (arch : TargetArch) (p : Nat) : Int :=
  if p < intHalf arch then (p : Int) else (p : Int) - intPayloadMod arch

/-- `lean_box((unsigned)i)` of a small `Int`. -/
def intSmallWord (arch : TargetArch) (i : Int) : UInt64 :=
  tagSmallWord (intPayload arch i)

/-- Scalar fields of a big `Int`'s `LeanMPZ` cell: the limbs of `i` when `i ≥ 0`, else the sign
    flag `.bool true` followed by the limbs of `|i|`. -/
def intMPZFields (i : Int) : List Val :=
  if 0 ≤ i then (natToLimbs i.toNat).map Val.u64
  else .bool true :: (natToLimbs i.natAbs).map Val.u64

/-- Core H3.2-INT representation invariant: `v` in heap `st` represents `i` on `arch`. -/
def ValRepresentsInt (arch : TargetArch) (st : HeapState) (v : Val) (i : Int) : Prop :=
  if isSmallInt arch i then
    v = .u64 (intSmallWord arch i)
  else
    ∃ objId o,
      v = .objPtr objId ∧
      st.liveHeapObj objId = .ok o ∧
      o.tag = leanMPZTag ∧
      o.objFields = [] ∧
      o.scalarFields = intMPZFields i

/-- Encode `i`: a tagged word in the small range, else a fresh canonical `LeanMPZ` cell. -/
def encodeInt (arch : TargetArch) (st : HeapState) (i : Int) : Val × HeapState :=
  if isSmallInt arch i then
    (.u64 (intSmallWord arch i), st)
  else
    let (objId, st') := st.allocHeapCtor leanMPZTag [] (intMPZFields i)
    (.objPtr objId, st')

/-- Decode the scalar fields of a big `Int`'s `LeanMPZ` cell (fail-closed: non-canonical limbs, a
    value in the small range, or a malformed sign are errors). -/
def decodeMPZInt (arch : TargetArch) (fs : List Val) : Except UBError Int :=
  match fs with
  | .bool true :: rest =>
    match extractLimbs? rest with
    | some ls =>
      if canonicalLimbsBool ls && decide (intHalf arch < limbsToNat ls) then .ok (-(limbsToNat ls : Int))
      else .error (.typeError "decodeInt: non-canonical negative LeanMPZ")
    | none => .error (.typeError "decodeInt: LeanMPZ magnitude must be u64 limbs")
  | _ =>
    match extractLimbs? fs with
    | some ls =>
      if canonicalLimbsBool ls && decide (intHalf arch ≤ limbsToNat ls) then .ok (limbsToNat ls : Int)
      else .error (.typeError "decodeInt: non-canonical non-negative LeanMPZ")
    | none => .error (.typeError "decodeInt: LeanMPZ scalarFields must be u64 limbs")

/-- Decode a runtime `Val` in `st` to its `Int`, rejecting malformed words and objects. -/
def decodeInt (arch : TargetArch) (st : HeapState) : Val → Except UBError Int
  | .u64 w =>
    if isTaggedScalarWord w && decide (untagSmallWord w < intPayloadMod arch) then
      .ok (intOfPayload arch (untagSmallWord w))
    else .error (.typeError "decodeInt: invalid tagged small-Int word")
  | .objPtr objId =>
    match st.liveHeapObj objId with
    | .error e => .error e
    | .ok o =>
      if o.tag != leanMPZTag then .error (.typeError "decodeInt: heap object is not LeanMPZ")
      else if !o.objFields.isEmpty then .error (.typeError "decodeInt: LeanMPZ object must have no objFields")
      else decodeMPZInt arch o.scalarFields
  | _ => .error (.typeError "decodeInt: expected tagged scalar or LeanMPZ objPtr")

/-! ## `lean_*int*` reference semantics -/

/-- `lean_nat_to_int` (`lean.h:1879-1889`), owned argument: a small `Nat` at most
    `LEAN_MAX_SMALL_INT` is returned as is, a larger small `Nat` is boxed
    (`lean_big_size_t_to_int`), and a big `Nat` object is returned as the same pointer. -/
def rtIntOfNat (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v] =>
    match decodeNat arch st v with
    | .error e => .error e
    | .ok n =>
      match v with
      | .u64 _ => .ok (encodeInt arch st n)
      | _ => .ok (v, st)
  | _ => .error (.typeError "lean_nat_to_int expects 1 argument")

/-- Shared shape of `lean_int_add` / `lean_int_sub` (`lean.h:1906-1920`): both arguments borrowed,
    the scalar fast path (`lean_int64_to_int`) and the `lean_int_big_*` slow path both return the
    normalised `Int` (tagged when small, a fresh `LeanMPZ` otherwise). -/
def rtIntBin (arch : TargetArch) (name : String) (f : Int → Int → Int) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match decodeInt arch st v1, decodeInt arch st v2 with
    | .ok a, .ok b => .ok (encodeInt arch st (f a b))
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error (.typeError s!"{name} expects 2 arguments")

/-- Shared shape of `lean_int_dec_eq` / `_lt` / `_le` (`lean.h:2124-2128`): borrowed, heap unchanged. -/
def rtIntCmp (arch : TargetArch) (name : String) (f : Int → Int → Bool) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match decodeInt arch st v1, decodeInt arch st v2 with
    | .ok a, .ok b => .ok (.bool (f a b), st)
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error (.typeError s!"{name} expects 2 arguments")

/-! ## Closed `IntSym` enumeration -/

/-- Closed enumeration of the six H3.2-INT entries. -/
inductive IntSym where
  | natToInt | add | sub | decEq | decLt | decLe
  deriving Repr, DecidableEq, Inhabited

namespace IntSym

/-- `lean.h` name without the `lean_` prefix. -/
def stem : IntSym → String
  | .natToInt => "nat_to_int" | .add => "int_add" | .sub => "int_sub"
  | .decEq => "int_dec_eq" | .decLt => "int_dec_lt" | .decLe => "int_dec_le"

def sym (r : IntSym) : String := "lean_" ++ r.stem

def shim (r : IntSym) : String := "lean_native_rt_" ++ r.stem

/-- `lean.h` prototype (pinned `v4.36.0`): `ofNat` consumes its argument, the others borrow. -/
def sig : IntSym → AbiSig
  | .natToInt => ⟨[.owned], .owned⟩
  | .add | .sub => ⟨[.borrowed, .borrowed], .owned⟩
  | .decEq | .decLt | .decLe => ⟨[.borrowed, .borrowed], .scalar .u8⟩

/-- Reference semantics. -/
def sem (arch : TargetArch) : IntSym → FnSem
  | .natToInt => rtIntOfNat arch
  | .add => rtIntBin arch "lean_int_add" (· + ·)
  | .sub => rtIntBin arch "lean_int_sub" (· - ·)
  | .decEq => rtIntCmp arch "lean_int_dec_eq" (fun a b => decide (a = b))
  | .decLt => rtIntCmp arch "lean_int_dec_lt" (fun a b => decide (a < b))
  | .decLe => rtIntCmp arch "lean_int_dec_le" (fun a b => decide (a ≤ b))

def entry (arch : TargetArch) (r : IntSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem arch⟩

def all : List IntSym := [.natToInt, .add, .sub, .decEq, .decLt, .decLe]

theorem mem_all (r : IntSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option IntSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : IntSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines (same forwarder shape as `RtSym.cDef`) -/

def cHead (r : IntSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : IntSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : IntSym) : String := s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py`. -/
def json (r : IntSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"

end IntSym

/-- The closed `Int` table (R1). -/
def intRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (IntSym.ofSym? s).map (·.entry arch)

/-- Decidable membership in `intRuntimeTable`. -/
def inIntRuntimeTable (s : String) : Bool := (IntSym.ofSym? s).isSome

/-! ## Drift-checked C shim with the `Int` forwarders

`CShim` sits below `NatRuntime` in the import graph, so the six `Int` forwarders are appended here:
`scripts/h3_runtime_table.lean` emits `emitShimInt` / `emitTableJsonInt`, and
`scripts/h3_runtime_sig_check.py` checks every entry against `lean.h` and the committed
`crates/turbo-lean/runtime/lean_native_rt.c` byte for byte. -/

/-- Lines of `lean_native_rt.c`: the base table, `ptr_eq`, then one forwarder per `IntSym`. -/
def emitShimLinesInt : List String :=
  shimHeader ++ shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ shimFooter

def emitShimInt : String := "\n".intercalate emitShimLinesInt ++ "\n"

/-- The `sig` export with the `Int` entries appended. -/
def emitTableJsonInt : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json) ++ "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++ "\n]}\n"

/-- The extended shim keeps every base line and adds exactly the six `Int` forwarders. -/
theorem emitShimInt_defs (r : IntSym) : r.cDef ∈ emitShimLinesInt := by
  cases r <;> simp [emitShimLinesInt, IntSym.all]

end LeanNative.Runtime
