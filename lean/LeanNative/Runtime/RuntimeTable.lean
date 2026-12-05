import LeanNative.Semantics.Value

/-!
# H3.2-0 closed `RuntimeTable` (`docs/H3_RUNTIME_OBJECTS.md` §2.2, §4.1)

The single, closed registry of Lean runtime ABI entry points that LNIR may call as externs.

* `RtSym` enumerates every entry; `RtSym.all` is complete (`RtSym.mem_all`) and has
  pairwise-distinct `lean.h` names (`RtSym.all_sym_nodup`).
* `leanRuntimeTable : RuntimeTable` is the decidable lookup (R1/R2). Every hit comes from
  the enumeration (`leanRuntimeTable_closed`) and every entry is found
  under its own name (`leanRuntimeTable_sym`).
* `sig` is the `lean.h` prototype: `lean_obj_arg` = `owned`, `b_lean_obj_arg` = `borrowed`,
  `u_lean_obj_arg` = `unique`, C scalars = `scalar`. It is mechanically re-checked against
  the pinned `lean.h` (R4, `scripts/h3_runtime_shim_check.sh`).
* `shim` is the linkable `lean_native_rt_*` forwarder emitted by `LeanNative.Runtime.CShim`
  (R5): the `static inline` `lean.h` helpers have no symbol of their own.

H3.2-0 is a substrate leaf. No entry has a proved reference semantics yet, so every `sem` is
fail-closed (`.unsupportedCall`, `leanRuntimeTable_sem_failClosed`): family leaves (N1, S1, A1,
C1, IO1) replace one `sem` at a time together with its `rt_respects_sig` obligation.
-/

namespace LeanNative.Runtime

open LeanNative.Semantics

/-- C scalar types that appear in the `lean.h` ABI helpers. -/
inductive CScalar where
  | u8 | u16 | u32 | u64 | usize | uint | bool | voidPtr
  deriving Repr, DecidableEq, Inhabited

/-- C spelling of a scalar type. -/
def CScalar.cName : CScalar → String
  | .u8 => "uint8_t" | .u16 => "uint16_t" | .u32 => "uint32_t" | .u64 => "uint64_t"
  | .usize => "size_t" | .uint => "unsigned" | .bool => "bool" | .voidPtr => "void *"

/-- Argument passing mode (R3): ownership of object arguments, or an unboxed scalar. -/
inductive ArgMode where
  | owned
  | borrowed
  | unique
  | scalar (ty : CScalar)
  deriving Repr, DecidableEq, Inhabited

/-- Result mode: a fresh owned reference, a borrowed field, a scalar, or nothing. -/
inductive RetMode where
  | owned
  | borrowed
  | scalar (ty : CScalar)
  | void
  deriving Repr, DecidableEq, Inhabited

/-- C spelling of an argument type (the `lean.h` typedef that encodes its ownership). -/
def ArgMode.cName : ArgMode → String
  | .owned => "lean_obj_arg" | .borrowed => "b_lean_obj_arg"
  | .unique => "u_lean_obj_arg" | .scalar t => t.cName

/-- C spelling of a result type. -/
def RetMode.cName : RetMode → String
  | .owned => "lean_obj_res" | .borrowed => "b_lean_obj_res"
  | .scalar t => t.cName | .void => "void"

/-- ABI signature of one runtime entry: argument modes and result mode. -/
structure AbiSig where
  args : List ArgMode
  ret : RetMode
  deriving Repr, DecidableEq, Inhabited

/-- Reference semantics of one Lean runtime entry point (§2.2). -/
structure RuntimeEntry where
  /-- The `lean.h` / `Init` `@[extern]` name, e.g. `lean_box`. -/
  sym : String
  /-- Linkable forwarder symbol the LLVM backend calls, e.g. `lean_native_rt_box`. -/
  shim : String
  sig : AbiSig
  sem : FnSem

/-- A runtime table maps an extern name to its entry (`none` = `Unsupported`). -/
abbrev RuntimeTable := String → Option RuntimeEntry

/-- The empty table: every extern call is refused, exactly as `evalExpr` does today. -/
def RuntimeTable.empty : RuntimeTable := fun _ => none

/-- Closed enumeration of the runtime entries admitted by H3.2-0. -/
inductive RtSym where
  | box | unbox | isScalar | boxUInt32 | unboxUInt32 | boxUInt64 | unboxUInt64
  | boxUSize | unboxUSize
  | inc | dec | incRef | decRef | isExclusive
  | objTag | allocCtor | ctorNumObjs | ctorGet | ctorSet | ctorSetTag
  | ctorGetUInt8 | ctorSetUInt8 | ctorGetUInt64 | ctorSetUInt64
  | allocClosure | closureSet | ioMkWorld | ioResultMkOk
  deriving Repr, DecidableEq, Inhabited

namespace RtSym

/-- The `lean.h` name of the entry without its `lean_` prefix. -/
def stem : RtSym → String
  | .box => "box" | .unbox => "unbox" | .isScalar => "is_scalar"
  | .boxUInt32 => "box_uint32" | .unboxUInt32 => "unbox_uint32"
  | .boxUInt64 => "box_uint64" | .unboxUInt64 => "unbox_uint64"
  | .boxUSize => "box_usize" | .unboxUSize => "unbox_usize"
  | .inc => "inc" | .dec => "dec" | .incRef => "inc_ref" | .decRef => "dec_ref"
  | .isExclusive => "is_exclusive" | .objTag => "obj_tag"
  | .allocCtor => "alloc_ctor" | .ctorNumObjs => "ctor_num_objs"
  | .ctorGet => "ctor_get" | .ctorSet => "ctor_set" | .ctorSetTag => "ctor_set_tag"
  | .ctorGetUInt8 => "ctor_get_uint8" | .ctorSetUInt8 => "ctor_set_uint8"
  | .ctorGetUInt64 => "ctor_get_uint64" | .ctorSetUInt64 => "ctor_set_uint64"
  | .allocClosure => "alloc_closure" | .closureSet => "closure_set"
  | .ioMkWorld => "io_mk_world" | .ioResultMkOk => "io_result_mk_ok"

/-- The `lean.h` name of the entry, e.g. `lean_box`. -/
def sym (r : RtSym) : String := "lean_" ++ r.stem

/-- Shim symbol: `lean_<x>` ↦ `lean_native_rt_<x>` (R5). -/
def shim (r : RtSym) : String := "lean_native_rt_" ++ r.stem

/-- `lean.h` prototype of the entry (pinned `v4.36.0`, checked by R4). -/
def sig : RtSym → AbiSig
  | .box => ⟨[.scalar .usize], .owned⟩
  | .unbox => ⟨[.borrowed], .scalar .usize⟩
  | .isScalar => ⟨[.borrowed], .scalar .u8⟩
  | .boxUInt32 => ⟨[.scalar .u32], .owned⟩
  | .unboxUInt32 => ⟨[.borrowed], .scalar .uint⟩
  | .boxUInt64 => ⟨[.scalar .u64], .owned⟩
  | .unboxUInt64 => ⟨[.borrowed], .scalar .u64⟩
  | .boxUSize => ⟨[.scalar .usize], .owned⟩
  | .unboxUSize => ⟨[.borrowed], .scalar .usize⟩
  | .inc | .incRef => ⟨[.borrowed], .void⟩
  | .dec | .decRef => ⟨[.owned], .void⟩
  | .isExclusive => ⟨[.borrowed], .scalar .bool⟩
  | .objTag | .ctorNumObjs => ⟨[.borrowed], .scalar .uint⟩
  | .allocCtor => ⟨[.scalar .uint, .scalar .uint, .scalar .uint], .owned⟩
  | .ctorGet => ⟨[.borrowed, .scalar .uint], .borrowed⟩
  | .ctorSet => ⟨[.borrowed, .scalar .uint, .owned], .void⟩
  | .ctorSetTag => ⟨[.borrowed, .scalar .u8], .void⟩
  | .ctorGetUInt8 => ⟨[.borrowed, .scalar .uint], .scalar .u8⟩
  | .ctorSetUInt8 => ⟨[.borrowed, .scalar .uint, .scalar .u8], .void⟩
  | .ctorGetUInt64 => ⟨[.borrowed, .scalar .uint], .scalar .u64⟩
  | .ctorSetUInt64 => ⟨[.borrowed, .scalar .uint, .scalar .u64], .void⟩
  | .allocClosure => ⟨[.scalar .voidPtr, .scalar .uint, .scalar .uint], .owned⟩
  | .closureSet => ⟨[.unique, .scalar .uint, .owned], .void⟩
  | .ioMkWorld => ⟨[], .owned⟩
  | .ioResultMkOk => ⟨[.owned], .owned⟩

/-- Every entry, in emission order. -/
def all : List RtSym :=
  [.box, .unbox, .isScalar, .boxUInt32, .unboxUInt32, .boxUInt64, .unboxUInt64,
   .boxUSize, .unboxUSize, .inc, .dec, .incRef, .decRef, .isExclusive,
   .objTag, .allocCtor, .ctorNumObjs, .ctorGet, .ctorSet, .ctorSetTag,
   .ctorGetUInt8, .ctorSetUInt8, .ctorGetUInt64, .ctorSetUInt64,
   .allocClosure, .closureSet, .ioMkWorld, .ioResultMkOk]

/-- Fail-closed reference semantics for H3.2-0 (no entry is proved yet). -/
def sem (r : RtSym) : FnSem := fun _ _ => .error (.unsupportedCall r.sym)

/-- The table entry of a symbol. -/
def entry (r : RtSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem⟩

/-- `all` is a complete enumeration of `RtSym`. -/
theorem mem_all (r : RtSym) : r ∈ all := by cases r <;> decide

/-- The `lean.h` names are pairwise distinct, so lookup by name is unambiguous. -/
theorem all_sym_nodup : (all.map sym).Nodup := by decide

/-- Lookup of an `RtSym` by its `lean.h` name. -/
def ofSym? (s : String) : Option RtSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : RtSym) : ofSym? r.sym = some r := by cases r <;> decide

theorem ofSym?_eq_some {s : String} {r : RtSym} (h : ofSym? s = some r) : r.sym = s := by
  simpa using List.find?_some h

/-- `sym` is injective, so lookup by name is unambiguous. -/
theorem sym_injective {r s : RtSym} (h : r.sym = s.sym) : r = s :=
  Option.some.inj ((ofSym?_sym r).symm.trans (h ▸ ofSym?_sym s))

end RtSym

/-- The closed H3.2-0 runtime table (R1). -/
def leanRuntimeTable : RuntimeTable := fun s => (RtSym.ofSym? s).map RtSym.entry

/-- Decidable membership used by the lowerer before emitting `isExtern := true` (R2). -/
def inRuntimeTable (s : String) : Bool := (leanRuntimeTable s).isSome

/-- Completeness: every enumerated entry is found under its own name. -/
@[simp] theorem leanRuntimeTable_sym (r : RtSym) : leanRuntimeTable r.sym = some r.entry := by
  simp [leanRuntimeTable, RtSym.ofSym?_sym]

/-- Closure: every hit is an enumerated entry, registered under its own name. -/
theorem leanRuntimeTable_closed {s : String} {e : RuntimeEntry} (h : leanRuntimeTable s = some e) :
    ∃ r : RtSym, r.entry = e ∧ r.sym = s := by
  simp only [leanRuntimeTable, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rfl, RtSym.ofSym?_eq_some hr⟩

/-- Every hit is keyed by its own `sym`: a lookup never returns another entry's record. -/
theorem leanRuntimeTable_key {s : String} {e : RuntimeEntry} (h : leanRuntimeTable s = some e) :
    e.sym = s := by
  obtain ⟨r, rfl, hs⟩ := leanRuntimeTable_closed h
  exact hs

/-- R2 membership is exactly "is the `lean.h` name of an enumerated entry". -/
theorem inRuntimeTable_iff (s : String) : inRuntimeTable s = true ↔ ∃ r : RtSym, r.sym = s := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨r, -, hs⟩ := leanRuntimeTable_closed he
    exact ⟨r, hs⟩
  · rintro ⟨r, rfl⟩
    simp [inRuntimeTable]

/-- Every hit is `lean_<stem>` and its shim is `lean_native_rt_<stem>` for the same stem. -/
theorem leanRuntimeTable_shim {s : String} {e : RuntimeEntry} (h : leanRuntimeTable s = some e) :
    ∃ t, s = "lean_" ++ t ∧ e.shim = "lean_native_rt_" ++ t := by
  obtain ⟨r, rfl, rfl⟩ := leanRuntimeTable_closed h
  exact ⟨r.stem, rfl, rfl⟩

/-- H3.2-0 entries are fail-closed: evaluation through the table still refuses the call. -/
theorem leanRuntimeTable_sem_failClosed {s : String} {e : RuntimeEntry}
    (h : leanRuntimeTable s = some e) (args : List Val) (st : HeapState) :
    e.sem args st = .error (.unsupportedCall s) := by
  obtain ⟨r, rfl, rfl⟩ := leanRuntimeTable_closed h
  rfl

/-- Names outside the enumeration (e.g. an arbitrary `@[extern]` symbol) are `Unsupported`. -/
theorem leanRuntimeTable_none {s : String} (h : ∀ r : RtSym, r.sym ≠ s) :
    leanRuntimeTable s = none := by
  cases hs : leanRuntimeTable s with
  | none => rfl
  | some e => exact absurd (leanRuntimeTable_closed hs) fun ⟨r, _, hr⟩ => h r hr

/-- `RuntimeTable.empty` refuses everything (the H1 behaviour at the empty table). -/
@[simp] theorem RuntimeTable.empty_apply (s : String) : RuntimeTable.empty s = none := rfl

/-- R3 for H3.2-0: the only object-argument modes are the three `lean.h` ownership typedefs,
and every `unique` argument is the closure being initialised (`lean_closure_set`). -/
theorem unique_only_closureSet (r : RtSym) (h : .unique ∈ r.sig.args) : r = .closureSet := by
  cases r <;> simp_all [RtSym.sig]

/-- Every consuming RC entry (`dec`, `dec_ref`) takes exactly one owned argument and returns
nothing; every non-consuming one (`inc`, `inc_ref`) borrows. -/
theorem rc_sigs :
    RtSym.dec.sig = ⟨[.owned], .void⟩ ∧ RtSym.decRef.sig = ⟨[.owned], .void⟩ ∧
      RtSym.inc.sig = ⟨[.borrowed], .void⟩ ∧ RtSym.incRef.sig = ⟨[.borrowed], .void⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

end LeanNative.Runtime
