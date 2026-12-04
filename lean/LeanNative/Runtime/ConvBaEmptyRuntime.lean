import LeanNative.Runtime.ReprNameRuntime
import LeanNative.Runtime.ByteArrayRuntime

/-!
# H3.2-CONV-BA-EMPTY runtime entries (`docs/H3_RUNTIME_OBJECTS.md` §H3.2-CONV-BA-EMPTY)

Three leaf `@[extern]` constants of the pinned `v4.35.0` `Init`, each a non-extern forwarder
`lean_native_rt_<stem>`, and one derived shim for the `leanBody` constant `ByteArray.empty`:

| Lean name                     | C symbol                   | prototype                                                  |
|-------------------------------|----------------------------|------------------------------------------------------------|
| `UInt8.toNat`                 | `lean_uint8_to_nat`        | `lean_obj_res (uint8_t)` (`lean.h:2157`)                   |
| `UInt32.toNat`                | `lean_uint32_to_nat`       | `lean_obj_res (uint32_t)` (`lean.h:2232`)                  |
| `ByteArray.emptyWithCapacity` | `lean_mk_empty_byte_array` | `lean_obj_res (b_lean_obj_arg)` (`lean.h:1285`)            |
| `ByteArray.empty`             | (derived)                  | `lean_obj_res (void)`: `lean_mk_empty_byte_array(lean_box(0))` |

This is a sibling family of `NatConvSym` (H3.2-N2) and `BaSym` (H3.2-BA): those tables, and the
heap-purity theorem `ba_pure` of every `BaSym` entry, are unchanged.

**`ByteArray.empty`.** Its pinned impure body is `let _x.1 := 0; ByteArray.emptyWithCapacity _x.1`
(a `leanBody` constant). A library copy cannot lower, because a copied declaration may not return
a `ByteArray` (`.sarray .i8` is not a Stage-1B return type). The constant is therefore served by a
derived shim with the same body, `lean_mk_empty_byte_array(lean_box(0))`, admitted only for a
`leanBody` reason and a parameterless impure signature; `Tests/H3ConvBaEmptyTests.lean` pins the
`Init` body.

**`*_to_nat`.** `lean_uint{8,32}_to_nat(a)` is `lean_usize_to_nat((size_t)a)`. The zero-extended
value is below `2^32 ≤ 2^w`, so it is `encodeNat arch a`: a tagged small `Nat` on LP64 (and on
ILP32 below `2^31`), a fresh `LeanMPZ` above `maxSmallNat arch`. An argument word that is not a
value of the C parameter type (`≥ 2^8`, resp. `≥ 2^32`) is a `typeError` (fail-closed).

**`lean_mk_empty_byte_array`.** The capacity is borrowed; a non-scalar capacity makes the C
function panic (`lean_internal_panic_out_of_memory`), which the model reports as a `typeError`.
A scalar capacity allocates a fresh `rc = 1` scalar array (`exclusive := true`, no bytes): the
capacity is not observable through any admitted `ByteArray` operation, so the model keeps only
the (empty) contents.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## `lean_uint8_to_nat` / `lean_uint32_to_nat` -/

/-- `lean_uint<bits>_to_nat` (`lean.h:2157,2232`): box the zero-extended value. -/
def rtUIntToNat (arch : TargetArch) (bits : Nat) (name : String) : FnSem := fun args st =>
  match args with
  | [.u64 w] =>
    if w.toNat < 2 ^ bits then .ok (encodeNat arch st w.toNat)
    else .error (.typeError s!"{name}: argument exceeds uint{bits}_t")
  | _ => .error (.typeError s!"{name} expects one uint{bits}_t argument")

/-! ## `lean_mk_empty_byte_array` -/

/-- Allocate a fresh `rc = 1` scalar array buffer with no elements (`lean_alloc_sarray(1, 0, c)`). -/
def allocEmptySArray (st : HeapState) : Nat × HeapState :=
  let bufId := st.nextId + 1
  (bufId, { st with
    nextId := bufId
    buffers := { id := bufId, exclusive := true, data := #[] } :: st.buffers.filter (fun b => b.id != bufId)
    refCounts := st.refCounts.filter (fun (isObj, id, _) => isObj || id != bufId) })

/-- `lean_mk_empty_byte_array` (`lean.h:1285`): borrowed tagged capacity, fresh empty byte array. -/
def rtMkEmptyByteArray (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [c] =>
    match idxOf arch c with
    | some _ => let (b, st') := allocEmptySArray st; .ok (.sarrayId b, st')
    | none => .error (.typeError "lean_mk_empty_byte_array: non-scalar capacity")
  | _ => .error (.typeError "lean_mk_empty_byte_array expects 1 argument")

/-- `ByteArray.empty` (`Init/Prelude.lean`): `ByteArray.emptyWithCapacity 0`, no argument. -/
def rtByteArrayEmpty (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [] => rtMkEmptyByteArray arch [.u64 (tagSmallWord 0)] st
  | _ => .error (.typeError "lean_native_rt_byte_array_empty expects no argument")

/-! ## Closed `CbSym` enumeration -/

/-- Closed enumeration of the four H3.2-CONV-BA-EMPTY entries. -/
inductive CbSym where
  | uint8ToNat | uint32ToNat | mkEmptyByteArray | byteArrayEmpty
  deriving Repr, DecidableEq, Inhabited

namespace CbSym

/-- C name without the `lean_` prefix. -/
def stem : CbSym → String
  | .uint8ToNat => "uint8_to_nat" | .uint32ToNat => "uint32_to_nat"
  | .mkEmptyByteArray => "mk_empty_byte_array" | .byteArrayEmpty => "byte_array_empty"

def sym (r : CbSym) : String := "lean_" ++ r.stem

def shim (r : CbSym) : String := "lean_native_rt_" ++ r.stem

/-- C prototype (pinned `v4.35.0`): the conversions take an unboxed scalar, the constructor borrows
    its capacity, the derived `byte_array_empty` takes nothing; all return a fresh owned object (or
    a tagged scalar). -/
def sig : CbSym → AbiSig
  | .uint8ToNat => ⟨[.scalar .u8], .owned⟩
  | .uint32ToNat => ⟨[.scalar .u32], .owned⟩
  | .mkEmptyByteArray => ⟨[.borrowed], .owned⟩
  | .byteArrayEmpty => ⟨[], .owned⟩

/-- Reference semantics. -/
def sem (arch : TargetArch) : CbSym → FnSem
  | .uint8ToNat => rtUIntToNat arch 8 "lean_uint8_to_nat"
  | .uint32ToNat => rtUIntToNat arch 32 "lean_uint32_to_nat"
  | .mkEmptyByteArray => rtMkEmptyByteArray arch
  | .byteArrayEmpty => rtByteArrayEmpty arch

/-- `byte_array_empty` has no `lean.h` symbol: its shim is derived from `lean_mk_empty_byte_array`. -/
def isDerived : CbSym → Bool
  | .byteArrayEmpty => true
  | _ => false

def entry (arch : TargetArch) (r : CbSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem arch⟩

def all : List CbSym := [.uint8ToNat, .uint32ToNat, .mkEmptyByteArray, .byteArrayEmpty]

theorem mem_all (r : CbSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option CbSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : CbSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines -/

def cHead (r : CbSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : CbSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

/-- A forwarder, or the `lean_mk_empty_byte_array(lean_box(0))` body of the derived shim. -/
def cDef (r : CbSym) : String :=
  if r.isDerived then s!"{r.cHead} \{ return lean_mk_empty_byte_array(lean_box(0)); }"
  else s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py` (`entries` for a forwarder, `derived`
    with `uses: lean_mk_empty_byte_array` for `byte_array_empty`). -/
def json (r : CbSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  if r.isDerived then
    s!"\{\"shim\": {q r.shim}, \"uses\": \"lean_mk_empty_byte_array\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
      s!"\"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"
  else s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"

end CbSym

/-- The closed H3.2-CONV-BA-EMPTY table. -/
def convBaEmptyRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (CbSym.ofSym? s).map (·.entry arch)

/-- Decidable membership of a real `lean.h` symbol (the derived entry has none). -/
def inConvBaEmptyRuntimeTable (s : String) : Bool :=
  match CbSym.ofSym? s with
  | some r => !r.isDerived
  | none => false

/-! ## Drift-checked C shim with the H3.2-CONV-BA-EMPTY forwarders -/

/-- Lines of `lean_native_rt.c`: the H3.2-REPR-NAME shim, then one forwarder per `CbSym`. -/
def emitShimLinesCb : List String :=
  shimHeader ++ shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ CbSym.all.map (·.cHead ++ ";") ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++
    CbSym.all.map CbSym.cDef ++ shimFooter

def emitShimCb : String := "\n".intercalate emitShimLinesCb ++ "\n"

/-- The `sig` export with the `Int`, H3.2-REPR-NAME and H3.2-CONV-BA-EMPTY entries. -/
def emitTableJsonCb : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json ++ (CbSym.all.filter (!·.isDerived)).map CbSym.json) ++
    "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json ++
      (CbSym.all.filter (·.isDerived)).map CbSym.json) ++ "\n]}\n"

/-- Every H3.2-CONV-BA-EMPTY shim definition is emitted. -/
theorem emitShimCb_defs (r : CbSym) : r.cDef ∈ emitShimLinesCb := by
  cases r <;> simp [emitShimLinesCb, CbSym.all]

/-- The H3.2-REPR-NAME shim definitions are kept. -/
theorem emitShimCb_rn_defs (r : RnSym) : r.cDef ∈ emitShimLinesCb := by
  cases r <;> simp [emitShimLinesCb, RnSym.all]

#guard CbSym.cDef .uint8ToNat ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_uint8_to_nat(uint8_t a0) { return lean_uint8_to_nat(a0); }"
#guard CbSym.cDef .byteArrayEmpty ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_byte_array_empty(void) { return lean_mk_empty_byte_array(lean_box(0)); }"
#guard !inConvBaEmptyRuntimeTable "lean_byte_array_empty" && inConvBaEmptyRuntimeTable "lean_uint8_to_nat"
#guard CbSym.cDef .mkEmptyByteArray ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_mk_empty_byte_array(b_lean_obj_arg a0) { return lean_mk_empty_byte_array(a0); }"

end LeanNative.Runtime
