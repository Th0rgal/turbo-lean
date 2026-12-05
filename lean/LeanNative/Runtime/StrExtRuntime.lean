import LeanNative.Runtime.BaStrRuntime
import LeanNative.Runtime.StringPos

/-!
# H3.2-STR-BASEIO-C12 (Slice 35) extended String / BaseIO / Nat / Array / Expr runtime entries

Twenty sibling runtime shims across two groups (zero allocator clashes, keeping `StrSym`, `BaSym`,
`ArrSym`, `ExprDataSym`, and `BaStrSym` untouched):

1. **Thirteen direct exported `libleanshared` forwarders** (7 with `lean.h` prototypes, 6 exported-only):
   - `String.Internal.isEmpty` → `lean_string_isempty(lean_obj_arg) → uint8_t` (owned!)
   - `String.Internal.foldl` → `lean_string_foldl(lean_obj_arg, lean_obj_arg, lean_obj_arg) → lean_obj_res`
   - `String.extract` → `lean_string_utf8_extract_fast(b_lean_obj_arg × 3) → lean_obj_res`
   - `String.Pos.Raw.extract` → `lean_string_utf8_extract(b_lean_obj_arg × 3) → lean_obj_res`
   - `String.Pos.Raw.get` → `lean_string_utf8_get(b_lean_obj_arg × 2) → uint32_t`
   - `String.Pos.Raw.next` → `lean_string_utf8_next(b_lean_obj_arg × 2) → lean_obj_res` (`.taggedPtr`)
   - `String.Pos.Raw.set` → `lean_string_utf8_set(lean_obj_arg, b_lean_obj_arg, uint32_t) → lean_obj_res`
   - `String.Slice.Pattern.Internal.memcmpStr` → `lean_string_memcmp(b_lean_obj_arg × 5) → uint8_t` (drops 2 trailing erased proofs)
   - `String.compare` → `lean_string_compare(b_lean_obj_arg × 2) → uint8_t` (`0`/`1`/`2`)
   - `Nat.gcd` → `lean_nat_gcd(b_lean_obj_arg × 2) → lean_obj_res`
   - `IO.monoMsNow` → `lean_io_mono_ms_now(void) → lean_obj_res` (hosted-only, drops erased `lcVoid`)
   - `IO.monoNanosNow` → `lean_io_mono_nanos_now(void) → lean_obj_res` (hosted-only, drops erased `lcVoid`)
   - `System.Platform.Internal.getHardwareConcurrency` → `lean_internal_get_hardware_concurrency(lean_obj_arg) → uint32_t` (hosted-only)

2. **Seven `static inline` `lean.h` shims**:
   - `String.Pos.Raw.atEnd` → `lean_string_utf8_at_end(b_lean_obj_arg × 2) → uint8_t`
   - `String.getUTF8Byte` → `lean_string_get_byte_fast(b_lean_obj_arg × 2) → uint8_t` (drops trailing erased proof)
   - `Lean.Expr.data` → `lean_native_rt_expr_data(b_lean_obj_arg) → uint64_t` (calls `lean_expr_data`, which reads `lean_ctor_get_uint64` without decrementing despite its `lean_obj_arg` typedef in `lean.h:3426`)
   - `ByteArray.get!` → `lean_byte_array_get(b_lean_obj_arg × 2) → uint8_t` (hosted-only, `!sliceInScope`)
   - `Array.get!Internal` → `lean_array_get(b_lean_obj_arg × 3) → lean_obj_res` (drops leading erased `α`; gated by `checkPanicDefaultsM` + `!codeUnboxes`)
   - `Char.ofNatAux` → `lean_uint32_of_nat(b_lean_obj_arg) → uint32_t` (drops trailing erased proof)
   - `UInt32.ofBitVec` → `lean_uint32_of_nat_mk(lean_obj_arg) → uint32_t` (owned — consumes arg)
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Oracle for OS-dependent / higher-order Slice 35 entries -/

/-- Oracle for the four non-first-order / OS-dependent Slice 35 entries (`IO.monoMsNow`,
    `IO.monoNanosNow`, `getHardwareConcurrency`, and `String.Internal.foldl`). -/
structure StrExtOracle where
  monoMsNow           : Nat := 0
  monoNanosNow        : Nat := 0
  hardwareConcurrency : UInt32 := 1
  foldlStr            : Val → Val → String → HeapState → Except UBError (Val × HeapState) :=
    fun f init _ st => do
      let st1 ← decRefVal st f
      return (init, st1)

instance : Inhabited StrExtOracle := ⟨{}⟩

/-! ## Reference semantics -/

/-- `lean_string_isempty`: owned `String` → `uint8_t` (`1` iff empty, consumes `s`). -/
def rtStringIsEmpty : FnSem := fun args st =>
  match args with
  | [s] =>
    StrSym.withStr st s fun str =>
      (decRefVal st s).map fun st' => (.u64 (if str.isEmpty then 1 else 0), st')
  | _ => .error (.typeError "lean_string_isempty expects 1 argument")

/-- `lean_string_foldl`: 3 owned args `(f, init, s)` → owned `String` (consumes `s`, delegates
    higher-order fold to `o.foldlStr`). -/
def rtStringFoldl (o : StrExtOracle) : FnSem := fun args st =>
  match args with
  | [f, init, s] =>
    StrSym.withStr st s fun str => do
      let st1 ← decRefVal st s
      o.foldlStr f init str st1
  | _ => .error (.typeError "lean_string_foldl expects 3 arguments")

/-- `lean_string_utf8_set` (`lean.h:1490`): owned `String`, borrowed `Nat`, `uint32_t` → `String`. -/
def rtStringUtf8Set (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [s, i, c] =>
    StrSym.withStr st s fun str =>
      match posOf arch i, charOfVal? c with
      | some idx, some ch =>
        (decRefVal st s).map fun st1 =>
          let (id', st2) := st1.allocStr (String.Pos.Raw.set str ⟨idx⟩ ch)
          (.objPtr id', st2)
      | none, _ =>
        -- Non-scalar (huge) position is past the end: string is unchanged (ownership passes through).
        .ok (s, st)
      | _, none => .error (.typeError "lean_string_utf8_set: invalid Unicode scalar")
  | _ => .error (.typeError "lean_string_utf8_set expects 3 arguments")

/-- `lean_string_memcmp` (`lean.h:1507`): 5 borrowed args `(s1, s2, ls, rs, len)` → `uint8_t` (`0`/`1`). -/
def rtStringMemcmp (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [s1, s2, ls, rs, len] =>
    StrSym.withStr st s1 fun str1 =>
      StrSym.withStr st s2 fun str2 =>
        match idxOf arch ls, idxOf arch rs, idxOf arch len with
        | some l, some r, some n =>
          let b1 := str1.toByteArray
          let b2 := str2.toByteArray
          if l + n ≤ b1.size && r + n ≤ b2.size then
            let eq := (List.range n).all fun k => b1.get! (l + k) == b2.get! (r + k)
            .ok (.u64 (if eq then 1 else 0), st)
          else .error (.outOfBounds (max (l + n) (r + n)) (min b1.size b2.size))
        | _, _, _ => .error (.typeError "lean_string_memcmp: non-scalar offset/length")
  | _ => .error (.typeError "lean_string_memcmp expects 5 arguments")

/-- `lean_string_compare` (`lean.h:1502`): 2 borrowed `String`s → `uint8_t` (`0` lt / `1` eq / `2` gt). -/
def rtStringCompare : FnSem := fun args st =>
  match args with
  | [s1, s2] =>
    StrSym.withStr st s1 fun str1 =>
      StrSym.withStr st s2 fun str2 =>
        let code : UInt64 := match compare str1 str2 with
          | .lt => 0
          | .eq => 1
          | .gt => 2
        .ok (.u64 code, st)
  | _ => .error (.typeError "lean_string_compare expects 2 arguments")

/-- `lean_nat_gcd` (`lean.h:1808`): 2 borrowed `Nat`s → owned `Nat`. -/
def rtNatGcd (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v1, v2] =>
    match decodeNat arch st v1, decodeNat arch st v2 with
    | .ok a, .ok b => .ok (encodeNat arch st (Nat.gcd a b))
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error (.typeError "lean_nat_gcd expects 2 arguments")

/-- `lean_io_mono_ms_now`: 0 args → owned `Nat` from oracle. -/
def rtIoMonoMsNow (arch : TargetArch) (o : StrExtOracle) : FnSem := fun args st =>
  match args with
  | [] => .ok (encodeNat arch st o.monoMsNow)
  | _ => .error (.typeError "lean_io_mono_ms_now expects 0 arguments")

/-- `lean_io_mono_nanos_now`: 0 args → owned `Nat` from oracle. -/
def rtIoMonoNanosNow (arch : TargetArch) (o : StrExtOracle) : FnSem := fun args st =>
  match args with
  | [] => .ok (encodeNat arch st o.monoNanosNow)
  | _ => .error (.typeError "lean_io_mono_nanos_now expects 0 arguments")

/-- `lean_internal_get_hardware_concurrency`: unit arg → `uint32_t` from oracle. -/
def rtGetHardwareConcurrency (o : StrExtOracle) : FnSem := fun args st =>
  match args with
  | [_] => .ok (.u64 o.hardwareConcurrency.toUInt64, st)
  | _ => .error (.typeError "lean_internal_get_hardware_concurrency expects 1 argument")

/-- `lean_string_utf8_at_end` (`lean.h:1491`): borrowed `String`, borrowed `Nat` → `uint8_t`.
    A non-scalar (big) `Nat` is strictly past the end (`1`), matching `!lean_is_scalar(i)`. -/
def rtStringUtf8AtEnd (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [s, i] =>
    StrSym.withStr st s fun str =>
      let atEnd : Bool := match posOf arch i with
        | some idx => decide (idx ≥ str.utf8ByteSize)
        | none => true
      .ok (.u64 (if atEnd then 1 else 0), st)
  | _ => .error (.typeError "lean_string_utf8_at_end expects 2 arguments")

/-- `lean_string_get_byte_fast` (`lean.h:1470`): borrowed `String`, small `Nat` (`< utf8ByteSize`)
    → `uint8_t` (fails closed on out-of-bounds or non-scalar index). -/
def rtStringGetByteFast (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [s, i] =>
    StrSym.withStr st s fun str =>
      match idxOf arch i with
      | some idx =>
        if idx < str.utf8ByteSize then
          .ok (.u64 (str.toByteArray.get! idx).toUInt64, st)
        else .error (.outOfBounds idx str.utf8ByteSize)
      | none => .error (.typeError "lean_string_get_byte_fast: non-scalar index")
  | _ => .error (.typeError "lean_string_get_byte_fast expects 2 arguments")

/-- `lean_expr_data` (`lean.h:3426`): borrowed `Lean.Expr` constructor → `uint64_t` data slot
    (stored immediately after object fields; does NOT mutate refcount). -/
def rtExprData : FnSem := fun args st =>
  match args with
  | [.objPtr id] =>
    match st.findHeapObj id with
    | none => .error (.useAfterFree id)
    | some o =>
      match o.scalarFields with
      | .u64 d :: _ => .ok (.u64 d, st)
      | _ => .error (.typeError "lean_expr_data: missing uint64 data field")
  | [_] => .error (.typeError "lean_expr_data: expected heap constructor object")
  | _ => .error (.typeError "lean_expr_data expects 1 argument")

/-- `lean_byte_array_get` (`lean.h:1297`): borrowed `ByteArray`, borrowed `Nat` → `uint8_t`
    (returns `0` on out-of-bounds or non-scalar index, matching `lean.h`). -/
def rtByteArrayGet (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [a, i] =>
    (readBytes st a).map fun d =>
      match idxOf arch i with
      | some idx =>
        if h : idx < d.size then (.u64 d[idx], st) else (.u64 0, st)
      | none => (.u64 0, st)
  | _ => .error (.typeError "lean_byte_array_get expects 2 arguments")

/-- `lean_array_get` (`lean.h:1090`): 3 borrowed args `(def_val, a, i)` → owned `lean_obj_res`.
    In-bounds returns `elem` with `lean_inc`; OOB or non-scalar index verifies `panicDefaultOk d`
    and returns `d` with `lean_inc` (matching `lean_inc(def_val); lean_array_get_panic(def_val)`). -/
def rtArrayGet (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [d, .objPtr a, i] =>
    withArr st a fun es _ =>
      match idxOf arch i with
      | some n =>
        if n < es.length then
          (incRefVal st (es.getD n .unit)).map (es.getD n .unit, ·)
        else if panicDefaultOk d then
          (incRefVal st d).map (d, ·)
        else .error (.typeError "lean_array_get: panic default is not a tobj")
      | none =>
        if panicDefaultOk d then (incRefVal st d).map (d, ·)
        else .error (.typeError "lean_array_get: panic default is not a tobj")
  | _ => .error (.typeError "lean_array_get expects 3 arguments")

/-- `lean_uint32_of_nat` (`lean.h:2229`): borrowed `Nat` → `uint32_t` (`n % 2^32`, no RC change). -/
def rtUInt32OfNat (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [a] =>
    (decodeNat arch st a).map fun n => (.u64 (n % (2 ^ 32)).toUInt64, st)
  | _ => .error (.typeError "lean_uint32_of_nat expects 1 argument")

/-- `lean_uint32_of_nat_mk` (`lean.h:2231`): **owned** `Nat` → `uint32_t` (`n % 2^32`, consumes `a`). -/
def rtUInt32OfNatMk (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [a] =>
    match decodeNat arch st a with
    | .ok n => (decRefVal st a).map fun st' => (.u64 (n % (2 ^ 32)).toUInt64, st')
    | .error e => .error e
  | _ => .error (.typeError "lean_uint32_of_nat_mk expects 1 argument")

/-! ## Closed `StrExtSym` enumeration -/

/-- Closed enumeration of the 20 Slice 35 (`H3.2-STR-BASEIO-C12`) entries. -/
inductive StrExtSym where
  | stringIsEmpty
  | stringFoldl
  | stringUtf8ExtractFast
  | stringUtf8Extract
  | stringUtf8Get
  | stringUtf8Next
  | stringUtf8Set
  | stringMemcmp
  | stringCompare
  | natGcd
  | ioMonoMsNow
  | ioMonoNanosNow
  | getHardwareConcurrency
  | stringUtf8AtEnd
  | stringGetByteFast
  | exprData
  | byteArrayGet
  | arrayGet
  | uint32OfNat
  | uint32OfNatMk
  deriving Repr, DecidableEq, Inhabited

/-- How a `StrExtSym` shim is backed in `lean_native_rt.c` and checked by `h3_runtime_sig_check.py`. -/
inductive StrExtKind where
  /-- Forwarder of a `lean.h` prototype (`LEAN_EXPORT` or `static inline`), checked via `entries`. -/
  | headerForwarder
  /-- Direct forwarder of an exported `libleanshared.so` symbol with no `lean.h` prototype. -/
  | exportedForwarder
  /-- Derived borrowed forwarder of a `lean.h` inline whose header typedef says `lean_obj_arg`
      even though its body strictly borrows (`lean_expr_data` at `lean.h:3426`). Checked via `derived`. -/
  | derivedBorrowHeader
  deriving Repr, DecidableEq, Inhabited

namespace StrExtSym

/-- C name without the `lean_` prefix. -/
def stem : StrExtSym → String
  | .stringIsEmpty          => "string_isempty"
  | .stringFoldl            => "string_foldl"
  | .stringUtf8ExtractFast  => "string_utf8_extract_fast"
  | .stringUtf8Extract      => "string_utf8_extract"
  | .stringUtf8Get          => "string_utf8_get"
  | .stringUtf8Next         => "string_utf8_next"
  | .stringUtf8Set          => "string_utf8_set"
  | .stringMemcmp           => "string_memcmp"
  | .stringCompare          => "string_compare"
  | .natGcd                 => "nat_gcd"
  | .ioMonoMsNow            => "io_mono_ms_now"
  | .ioMonoNanosNow         => "io_mono_nanos_now"
  | .getHardwareConcurrency => "internal_get_hardware_concurrency"
  | .stringUtf8AtEnd        => "string_utf8_at_end"
  | .stringGetByteFast      => "string_get_byte_fast"
  | .exprData               => "expr_data"
  | .byteArrayGet           => "byte_array_get"
  | .arrayGet               => "array_get"
  | .uint32OfNat            => "uint32_of_nat"
  | .uint32OfNatMk          => "uint32_of_nat_mk"

def sym (r : StrExtSym) : String := "lean_" ++ r.stem

def shim (r : StrExtSym) : String := "lean_native_rt_" ++ r.stem

def kind : StrExtSym → StrExtKind
  | .stringIsEmpty | .stringFoldl | .stringUtf8ExtractFast
  | .ioMonoMsNow | .ioMonoNanosNow | .getHardwareConcurrency => .exportedForwarder
  | .exprData => .derivedBorrowHeader
  | _ => .headerForwarder

/-- C prototype (pinned `v4.35.0`). -/
def sig : StrExtSym → AbiSig
  | .stringIsEmpty          => ⟨[.owned], .scalar .u8⟩
  | .stringFoldl            => ⟨[.owned, .owned, .owned], .owned⟩
  | .stringUtf8ExtractFast  => ⟨[.borrowed, .borrowed, .borrowed], .owned⟩
  | .stringUtf8Extract      => ⟨[.borrowed, .borrowed, .borrowed], .owned⟩
  | .stringUtf8Get          => ⟨[.borrowed, .borrowed], .scalar .u32⟩
  | .stringUtf8Next         => ⟨[.borrowed, .borrowed], .owned⟩
  | .stringUtf8Set          => ⟨[.owned, .borrowed, .scalar .u32], .owned⟩
  | .stringMemcmp           => ⟨[.borrowed, .borrowed, .borrowed, .borrowed, .borrowed], .scalar .u8⟩
  | .stringCompare          => ⟨[.borrowed, .borrowed], .scalar .u8⟩
  | .natGcd                 => ⟨[.borrowed, .borrowed], .owned⟩
  | .ioMonoMsNow            => ⟨[], .owned⟩
  | .ioMonoNanosNow         => ⟨[], .owned⟩
  | .getHardwareConcurrency => ⟨[.owned], .scalar .u32⟩
  | .stringUtf8AtEnd        => ⟨[.borrowed, .borrowed], .scalar .u8⟩
  | .stringGetByteFast      => ⟨[.borrowed, .borrowed], .scalar .u8⟩
  | .exprData               => ⟨[.borrowed], .scalar .u64⟩
  | .byteArrayGet           => ⟨[.borrowed, .borrowed], .scalar .u8⟩
  | .arrayGet               => ⟨[.borrowed, .borrowed, .borrowed], .owned⟩
  | .uint32OfNat            => ⟨[.borrowed], .scalar .u32⟩
  | .uint32OfNatMk          => ⟨[.owned], .scalar .u32⟩

/-- Reference semantics. -/
def sem (arch : TargetArch) (o : StrExtOracle := {}) : StrExtSym → FnSem
  | .stringIsEmpty          => rtStringIsEmpty
  | .stringFoldl            => rtStringFoldl o
  | .stringUtf8ExtractFast  => PosSym.utf8Extract.sem arch
  | .stringUtf8Extract      => PosSym.utf8Extract.sem arch
  | .stringUtf8Get          => PosSym.utf8Get.sem arch
  | .stringUtf8Next         => PosSym.utf8Next.sem arch
  | .stringUtf8Set          => rtStringUtf8Set arch
  | .stringMemcmp           => rtStringMemcmp arch
  | .stringCompare          => rtStringCompare
  | .natGcd                 => rtNatGcd arch
  | .ioMonoMsNow            => rtIoMonoMsNow arch o
  | .ioMonoNanosNow         => rtIoMonoNanosNow arch o
  | .getHardwareConcurrency => rtGetHardwareConcurrency o
  | .stringUtf8AtEnd        => rtStringUtf8AtEnd arch
  | .stringGetByteFast      => rtStringGetByteFast arch
  | .exprData               => rtExprData
  | .byteArrayGet           => rtByteArrayGet arch
  | .arrayGet               => rtArrayGet arch
  | .uint32OfNat            => rtUInt32OfNat arch
  | .uint32OfNatMk          => rtUInt32OfNatMk arch

def entry (arch : TargetArch) (o : StrExtOracle := {}) (r : StrExtSym) : RuntimeEntry :=
  ⟨r.sym, r.shim, r.sig, r.sem arch o⟩

def all : List StrExtSym :=
  [ .stringIsEmpty, .stringFoldl, .stringUtf8ExtractFast, .stringUtf8Extract
  , .stringUtf8Get, .stringUtf8Next, .stringUtf8Set, .stringMemcmp
  , .stringCompare, .natGcd, .ioMonoMsNow, .ioMonoNanosNow
  , .getHardwareConcurrency, .stringUtf8AtEnd, .stringGetByteFast, .exprData
  , .byteArrayGet, .arrayGet, .uint32OfNat, .uint32OfNatMk ]

theorem mem_all (r : StrExtSym) : r ∈ all := by cases r <;> decide

def ofSym? (s : String) : Option StrExtSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : StrExtSym) : ofSym? r.sym = some r := by cases r <;> decide

/-! ### C shim lines -/

/-- Forward declaration of an exported `libleanshared` symbol with no prototype in `lean.h`. -/
def cExternDecl (r : StrExtSym) : String :=
  s!"extern {r.sig.ret.cName} {r.sym}({cParams r.sig.args});"

def cHead (r : StrExtSym) : String :=
  s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : StrExtSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : StrExtSym) : String :=
  s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py`. -/
def json (r : StrExtSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  match r.kind with
  | .derivedBorrowHeader =>
    s!"\{\"shim\": {q r.shim}, \"uses\": {q r.sym}, \"uses_args\": [\"lean_obj_arg\"], " ++
      s!"\"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"
  | _ =>
    s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], \"ret\": {q r.sig.ret.cName}}"

end StrExtSym

/-- The closed Slice 35 (`H3.2-STR-BASEIO-C12`) runtime table. -/
def strExtRuntimeTable (arch : TargetArch := .x86_64) (o : StrExtOracle := {}) : RuntimeTable :=
  fun s => (StrExtSym.ofSym? s).map (·.entry arch o)

/-- Decidable membership of all 20 Slice 35 foreign C symbols. -/
def inStrExtRuntimeTable (s : String) : Bool :=
  (StrExtSym.ofSym? s).isSome

/-! ## Drift-checked C shim with Slice 35 (`H3.2-STR-BASEIO-C12`) -/

/-- Lines of `lean_native_rt.c`: everything through Slice 33 (`BaStrSym`), plus forward
    declarations for the 6 new exported-only `libleanshared` symbols and all 20 Slice 35 shims. -/
def emitShimLinesStrExt : List String :=
  shimHeader ++
    (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.cExternDecl ++
    (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.cExternDecl ++ [""] ++
    shimProtos ++ derivedShimProtos ++ IntSym.all.map (·.cHead ++ ";") ++
    RnSym.all.map (·.cHead ++ ";") ++ CbSym.all.map (·.cHead ++ ";") ++
    PanicSym.all.map (·.cHead ++ ";") ++ ExprDataSym.all.map (·.cHead ++ ";") ++
    [panicNullaryCHead ++ ";"] ++ BaStrSym.all.map (·.cHead ++ ";") ++
    StrExtSym.all.map (·.cHead ++ ";") ++ [""] ++
    shimDefs ++ derivedShimDefs ++ IntSym.all.map IntSym.cDef ++ RnSym.all.map RnSym.cDef ++
    CbSym.all.map CbSym.cDef ++ PanicSym.all.map PanicSym.cDef ++ ExprDataSym.all.map ExprDataSym.cDef ++
    [panicNullaryCDef] ++ BaStrSym.all.map BaStrSym.cDef ++ StrExtSym.all.map StrExtSym.cDef ++
    shimFooter

def emitShimStrExt : String := "\n".intercalate emitShimLinesStrExt ++ "\n"

/-- The `sig` export with every family up to Slice 35 (`H3.2-STR-BASEIO-C12`). -/
def emitTableJsonStrExt : String :=
  "{\"schema\": \"h3-runtime-table-v1\", \"entries\": [\n  " ++
    ",\n  ".intercalate (RtSym.all.map RtSym.json ++ IntSym.all.map IntSym.json ++
      (RnSym.all.filter (!·.isDerived)).map RnSym.json ++ (CbSym.all.filter (!·.isDerived)).map CbSym.json ++
      PanicSym.all.map PanicSym.json ++
      (BaStrSym.all.filter (·.kind == .headerForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .headerForwarder)).map StrExtSym.json) ++
    "\n], \"derived\": [\n  " ++
    s!"\{\"shim\": \"{ptrEqShim}\", \"uses\": \"{ptrEqSym}\", \"uses_args\": [\"b_lean_obj_arg\"], " ++
    s!"\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint8_t\"}" ++
    ",\n  " ++ ",\n  ".intercalate ((RnSym.all.filter (·.isDerived)).map RnSym.json ++
      (CbSym.all.filter (·.isDerived)).map CbSym.json ++ ExprDataSym.all.map ExprDataSym.json ++
      [panicNullaryJson] ++
      (BaStrSym.all.filter (·.kind == .derivedHeader)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .derivedBorrowHeader)).map StrExtSym.json) ++
    "\n], \"exported_forwarders\": [\n  " ++
    ",\n  ".intercalate (
      (BaStrSym.all.filter (·.kind == .exportedForwarder)).map BaStrSym.json ++
      (StrExtSym.all.filter (·.kind == .exportedForwarder)).map StrExtSym.json) ++
    "\n]}\n"

/-- Every Slice 35 shim definition is emitted. -/
theorem emitShimStrExt_defs (r : StrExtSym) : r.cDef ∈ emitShimLinesStrExt := by
  cases r <;> simp [emitShimLinesStrExt, StrExtSym.all]

/-- Every Slice 35 exported-only forwarder has its `extern` prototype emitted. -/
theorem emitShimStrExt_extern_decls (r : StrExtSym) (h : r.kind = .exportedForwarder) :
    r.cExternDecl ∈ emitShimLinesStrExt := by
  cases r <;> simp_all [emitShimLinesStrExt, StrExtSym.all, StrExtSym.kind]

/-- Earlier Slice 33 (`BaStrSym`) definitions remain emitted. -/
theorem emitShimStrExt_bastr_defs (r : BaStrSym) : r.cDef ∈ emitShimLinesStrExt := by
  cases r <;> simp [emitShimLinesStrExt, BaStrSym.all]

#guard StrExtSym.all.length == 20
#guard StrExtSym.all.all fun r => inStrExtRuntimeTable r.sym
#guard !inStrExtRuntimeTable "lean_get_stdout" && !inStrExtRuntimeTable "lean_ptr_addr"
#guard !inStrExtRuntimeTable "lean_mark_persistent" && !inStrExtRuntimeTable "lean_string_data"
#guard StrExtSym.cDef .ioMonoMsNow ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_io_mono_ms_now(void) { return lean_io_mono_ms_now(); }"
#guard StrExtSym.cDef .exprData ==
  "LEAN_EXPORT uint64_t lean_native_rt_expr_data(b_lean_obj_arg a0) { return lean_expr_data(a0); }"
#guard StrExtSym.cDef .arrayGet ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_array_get(b_lean_obj_arg a0, b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_array_get(a0, a1, a2); }"

end LeanNative.Runtime
