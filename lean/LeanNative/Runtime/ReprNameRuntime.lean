import LeanNative.Runtime.IntRuntime
import LeanNative.Runtime.String
import LeanNative.Runtime.ArrayRuntime

/-!
# H3.2-REPR-NAME runtime entries (`docs/H3_RUNTIME_OBJECTS.md` §H3.2-REPR-NAME)

Five leaf `@[extern]` constants of the pinned `v4.35.0` `Init`, each a non-extern forwarder
`lean_native_rt_<stem>`:

| Lean name                     | C symbol                     | prototype                                              |
|-------------------------------|------------------------------|--------------------------------------------------------|
| `Nat.pow`                     | `lean_nat_pow`               | `lean_obj_res (b_lean_obj_arg, b_lean_obj_arg)` (`lean.h:1806`) |
| `String.ofList`               | `lean_string_mk`             | `lean_obj_res (lean_obj_arg)` (`lean.h:1459`)          |
| `USize.repr`                  | `lean_string_of_usize`       | `lean_obj_res (size_t)` (`lean.h:1506`)                |
| `Lean.Name.beq`               | `lean_name_eq`               | `uint8_t (b_lean_obj_arg, b_lean_obj_arg)` (`lean.h:3239`) |
| `System.Platform.getNumBits`  | `lean_system_platform_nbits` | not in `lean.h` (derived shim, see below)              |

**Ownership.** `Nat.pow` borrows *both* arguments (`@& Nat` twice in `Init/Prelude.lean`; `lean.h`
agrees), so the heap is unchanged except for a fresh big result. `String.ofList` consumes its
`List Char`. `USize.repr` takes an unboxed `size_t`. `Lean.Name.beq` borrows both names.

**`Nat.pow`.** `lean_nat_pow` computes `a ^ b` for an exponent `< 2^32`; for a larger exponent it
returns `0`/`1` for a base `0`/`1` and panics otherwise. `rtNatPow` is that, failing closed
(`arithmeticOverflow`) where the C function panics.

**`String.ofList`.** The LNIR encoding of a boxed `Char` is its code point word (boxing is the
identity on scalars), so each list head must be a `.u64` Unicode scalar value. The list is consumed
with `consumeListFuel` (the `lean_array_mk` walk: exclusive cells are freed, shared ones
decremented) and a fresh string object is allocated.

**`System.Platform.getNumBits`.** `lean_system_platform_nbits` is exported by `libleanshared` but
has no `lean.h` prototype. Impure LCNF passes its `Unit` argument (it is not erased: the parameter
has type `tagged`), and the compiled body ignores it and returns `lean_box(64)` on LP64
(`mov $0x81, %eax; ret`). The shim is therefore *derived* from `lean_box`:
`lean_box(sizeof(void *) * 8)`, i.e. `32` on ILP32 and `64` on LP64 (`wordBits`). The ABI probe
of `scripts/h3_runtime_sig_check.py` checks it against the real symbol.

**`Lean.Name.beq`.** `Name.anonymous` is the nullary constructor word `.u64 0`; `Name.str p s` is a
heap cell (tag `1`, object fields `[p, s]`, one `u64` hash scalar) and `Name.num p i` a cell (tag
`2`, object fields `[p, i]`, one hash). `rtNameEq` decodes both names (fuel-bounded, fail-closed)
and returns the `uint8_t` of structural equality, i.e. `Lean.Name.beq`. The C fast paths (pointer
equality, hash mismatch) agree with it under the `Name` hash invariant maintained by the `Name`
constructors (trusted correspondence).
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## `lean_nat_pow` -/

/-- `lean_nat_pow` computes in place only for an exponent below `2^32`. -/
def natPowExpLimit : Nat := 2 ^ 32

/-- The `Nat` result of `lean_nat_pow a b` (`none`: the C function panics). -/
def natPowResult? (a b : Nat) : Option Nat :=
  if b < natPowExpLimit then some (a ^ b)
  else if a ≤ 1 then some a
  else none

/-- `lean_nat_pow` (`lean.h:1806`): both arguments borrowed, the heap is unchanged except for a
    fresh `LeanMPZ` result when it is big. -/
def rtNatPow (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match decodeNat arch st v1, decodeNat arch st v2 with
    | .ok a, .ok b =>
      match natPowResult? a b with
      | some r => .ok (encodeNat arch st r)
      | none => .error (.arithmeticOverflow "lean_nat_pow: exponent too big")
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_pow expects 2 arguments")

/-! ## `lean_string_mk` -/

/-- A list head holding a boxed `Char`: its Unicode scalar value. -/
def charOfVal? : Val → Option Char
  | .u64 w => if h : w.toNat.isValidChar then some (Char.ofNatAux w.toNat h) else none
  | _ => none

/-- `lean_string_mk` (`lean.h:1459`): consumes an owned `List Char` and allocates a fresh string. -/
def rtStringMk : FnSem := fun args st =>
  match args with
  | [lst] =>
    match consumeListFuel (st.heapObjs.length + 1) st lst [] with
    | .ok (es, st₁) =>
      match es.mapM charOfVal? with
      | some cs =>
        let (id, st₂) := st₁.allocStr (String.ofList cs)
        .ok (.objPtr id, st₂)
      | none => .error (.typeError "lean_string_mk: list element is not a Char")
    | .error e => .error e
  | _ => .error (.typeError "lean_string_mk expects 1 argument")

/-! ## `lean_string_of_usize` -/

/-- `lean_string_of_usize` (`lean.h:1506`): the decimal string of an unboxed `size_t`. -/
def rtStringOfUSize (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [.u64 w] =>
    if w.toNat < sizeMod arch then
      let (id, st') := st.allocStr (Nat.repr w.toNat)
      .ok (.objPtr id, st')
    else .error (.typeError "lean_string_of_usize: value exceeds size_t")
  | _ => .error (.typeError "lean_string_of_usize expects one size_t argument")

/-! ## `lean_system_platform_nbits` -/

/-- `System.Platform.getNumBits ()`: `lean_box(sizeof(void *) * 8)`; the `Unit` argument is the
    nullary constructor word `.u64 0` (or `.unit`). -/
def rtPlatformNBits (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [.u64 w] =>
    if w = 0 then .ok (.u64 (tagSmallWord (wordBits arch)), st)
    else .error (.typeError "lean_system_platform_nbits expects the Unit argument")
  | [.unit] => .ok (.u64 (tagSmallWord (wordBits arch)), st)
  | _ => .error (.typeError "lean_system_platform_nbits expects the Unit argument")

/-! ## `lean_name_eq` -/

/-- `Name.str` constructor tag. -/
def nameStrTag : Nat := 1

/-- `Name.num` constructor tag. -/
def nameNumTag : Nat := 2

/-- Decode a borrowed `Lean.Name` (fuel-bounded structural walk, fail-closed on any malformed
    cell). -/
def decodeNameFuel (arch : TargetArch) (st : HeapState) : Nat → Val → Except UBError Lean.Name
  | 0, _ => .error (.typeError "lean_name_eq: name too deep")
  | _ + 1, .u64 w =>
    if w = 0 then .ok .anonymous else .error (.typeError "lean_name_eq: bad nullary Name word")
  | fuel + 1, .objPtr id =>
    match st.liveHeapObj id with
    | .error e => .error e
    | .ok o =>
      match o.objFields, o.scalarFields with
      | [p, s], [.u64 _] =>
        if o.tag = nameStrTag then
          match decodeNameFuel arch st fuel p, s with
          | .ok pre, .objPtr sid =>
            match st.readStr sid with
            | .ok str => .ok (.str pre str)
            | .error e => .error e
          | .ok _, _ => .error (.typeError "lean_name_eq: Name.str field is not a string")
          | .error e, _ => .error e
        else if o.tag = nameNumTag then
          match decodeNameFuel arch st fuel p, decodeNat arch st s with
          | .ok pre, .ok i => .ok (.num pre i)
          | .error e, _ => .error e
          | .ok _, .error e => .error e
        else .error (.typeError "lean_name_eq: heap object is not a Name")
      | _, _ => .error (.typeError "lean_name_eq: malformed Name cell")
  | _ + 1, _ => .error (.typeError "lean_name_eq: expected a Name")

/-- Decode a borrowed `Lean.Name` with fuel bounded by the heap size. -/
def decodeName (arch : TargetArch) (st : HeapState) (v : Val) : Except UBError Lean.Name :=
  decodeNameFuel arch st (st.heapObjs.length + 1) v

/-- A `uint8_t` boolean result (`0`/`1`). -/
def rnU8Bool (b : Bool) : Val := .u64 (if b then 1 else 0)

/-- `lean_name_eq` (`lean.h:3239`): both borrowed, heap unchanged, `Lean.Name.beq` of the decoded
    names. -/
def rtNameEq (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match decodeName arch st v1, decodeName arch st v2 with
    | .ok n1, .ok n2 => .ok (rnU8Bool (Lean.Name.beq n1 n2), st)
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_name_eq expects 2 arguments")

/-! ## Closed `RnSym` enumeration -/

/-- Closed enumeration of the five H3.2-REPR-NAME entries. -/
inductive RnSym where
  | natPow | stringMk | stringOfUSize | nameEq | platformNBits
  deriving Repr, DecidableEq, Inhabited

namespace RnSym

/-- C name without the `lean_` prefix. -/
def stem : RnSym → String
  | .natPow => "nat_pow" | .stringMk => "string_mk" | .stringOfUSize => "string_of_usize"
  | .nameEq => "name_eq" | .platformNBits => "system_platform_nbits"

def sym (r : RnSym) : String := "lean_" ++ r.stem

def shim (r : RnSym) : String := "lean_native_rt_" ++ r.stem

/-- C prototype (pinned `v4.35.0`): `Nat.pow` and `Name.beq` borrow both arguments, `String.ofList`
    consumes its list, `USize.repr` takes a `size_t`, `getNumBits` takes its owned `Unit`. -/
def sig : RnSym → AbiSig
  | .natPow => ⟨[.borrowed, .borrowed], .owned⟩
  | .stringMk => ⟨[.owned], .owned⟩
  | .stringOfUSize => ⟨[.scalar .usize], .owned⟩
  | .nameEq => ⟨[.borrowed, .borrowed], .scalar .u8⟩
  | .platformNBits => ⟨[.owned], .owned⟩

/-- Reference semantics. -/
def sem (arch : TargetArch) : RnSym → FnSem
  | .natPow => rtNatPow arch
  | .stringMk => rtStringMk
  | .stringOfUSize => rtStringOfUSize arch
  | .nameEq => rtNameEq arch
  | .platformNBits => rtPlatformNBits arch

/-- `getNumBits` has no `lean.h` prototype: its shim is derived from `lean_box`. -/
def isDerived : RnSym → Bool
  | .platformNBits => true
  | _ => false

def entry (arch : TargetArch) (r : RnSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem arch⟩

def all : List RnSym := [.natPow, .stringMk, .stringOfUSize, .nameEq, .platformNBits]

theorem mem_all (r : RnSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option RnSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : RnSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines -/

def cHead (r : RnSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : RnSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

/-- A forwarder (same shape as `RtSym.cDef`), or the `lean_box` body of the derived `nbits` shim. -/
def cDef (r : RnSym) : String :=
  if r.isDerived then s!"{r.cHead} \{ (void)a0; return lean_box(sizeof(void *) * 8); }"
  else s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py` (`entries` for a forwarder, `derived`
    with `uses: lean_box` for `nbits`). -/
def json (r : RnSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  if r.isDerived then
    s!"\{\"shim\": {q r.shim}, \"uses\": \"lean_box\", \"uses_args\": [\"size_t\"], " ++
      s!"\"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"
  else s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"

end RnSym

/-- The closed H3.2-REPR-NAME table (R1). -/
def reprNameRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (RnSym.ofSym? s).map (·.entry arch)

/-- Decidable membership in `reprNameRuntimeTable`. -/
def inReprNameRuntimeTable (s : String) : Bool := (RnSym.ofSym? s).isSome

/-! ## Drift-checked C shim with the `Int` and H3.2-REPR-NAME forwarders -/

/-- Lines of `lean_native_rt.c`: the `Int` shim, then one shim per `RnSym`. -/
def emitShimLinesRn : List String :=
  shimHeader ++ shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++ shimFooter

def emitShimRn : String := "\n".intercalate emitShimLinesRn ++ "\n"

/-- The `sig` export with the `Int` and H3.2-REPR-NAME entries (the derived `nbits` shim under
    `derived`). -/
def emitTableJsonRn : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json) ++ "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json) ++ "\n]}\n"

/-- Every `Int` and H3.2-REPR-NAME shim definition is emitted. -/
theorem emitShimRn_defs (r : RnSym) : r.cDef ∈ emitShimLinesRn := by
  cases r <;> simp [emitShimLinesRn, RnSym.all]

theorem emitShimRn_int_defs (r : IntSym) : r.cDef ∈ emitShimLinesRn := by
  cases r <;> simp [emitShimLinesRn, IntSym.all]

#guard RnSym.cDef .natPow ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_pow(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_pow(a0, a1); }"
#guard RnSym.cDef .platformNBits ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_system_platform_nbits(lean_obj_arg a0) { (void)a0; return lean_box(sizeof(void *) * 8); }"

end LeanNative.Runtime
