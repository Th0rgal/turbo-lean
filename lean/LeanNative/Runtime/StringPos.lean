import LeanNative.Runtime.NatLowering
import LeanNative.Runtime.String

/-!
# H3.2-S2 `String.Pos.Raw` runtime entries (`docs/H3_RUNTIME_OBJECTS.md` §3.2)

The UTF-8 position entries of the pinned runtime (`v4.35.0`): `lean_string_utf8_get`
(`lean.h:1461`), `lean_string_utf8_next` (`lean.h:1479`) and `lean_string_utf8_extract`
(`lean.h:1494`).

**Representation.** A `String` value is a borrowed `.objPtr` of a byte-buffer object, decoded
with the H3.2-S1 layout (`readStr`); a `String.Pos.Raw` is a scalar word, a byte offset into
that buffer, decoded/encoded with the same arch-validated small-word codec as array indices
(`posOf`/`boxPos` mirror `ArrSym.idxOf`/`ArrSym.boxSize`).

**Entries** (`PosSym`). `sig` is the `lean.h` prototype: all three take borrowed arguments
(`b_lean_obj_arg`), `get` returns the code point as a `uint32_t` scalar and `next`/`extract`
return a fresh owned object. None of them mutates the heap or its borrowed arguments'
reference counts: `get`/`next` are pure observations and `extract` only allocates a fresh
`rc = 1` string object.

**Model** (R1, closed). `sem` is byte-for-byte the `Init` definition on the decoded payload:
`utf8Get`/`utf8Next`/`utf8Extract` mirror `String.Pos.Raw.{get,next,extract}`
(`Init/Data/String/Basic.lean:1868-1898`) with positions as plain byte offsets. Concretely:
`get` walks code points accumulating `c.utf8Size` and returns `default` at or past the end
(including *inside* a multi-byte code point, where no `Char` boundary matches); `next` is
`p + (get s p).utf8Size` (the first code-point boundary strictly after `p`; at or past the
end `get` returns `default`, so `next` is `p + 1`); `extract` with `b ≥ e` is `""`, otherwise
it scans to `b` and copies code points until the boundary `e` (a mid-code-point `e` stops
there, but `b ≥ e` is checked *before* the walk, so a shared `i = e` boundary can never
coexist with `b ≥ e` inside the copy loop). Extraction results are freshly allocated
(`allocStr`), so they never alias the source.

**Table and evaluation.** `posRuntimeTable arch` is the closed lookup, `withStringPos arch rt`
extends any table with it (S2 entries first; the names are disjoint from the substrate, S1
string and A1 array entries), evaluation reuses the R1 rule `evalExprRt` of
`LeanNative.Runtime.NatLowering`, and `lowerPosCall` is the lowering of a `String.Pos.Raw`
`Init` call.

**Mutants.** `mutantNextPlusOne` (the doc-mandated regression: `next` advances one *byte*
instead of the code-point width), `mutantGetByte` (`get` returns the raw leading byte instead
of the decoded code point) and `mutantExtractSwapBE` (`extract` swaps its bounds) are
refuted in `LeanNative.Proofs.H3.StringPosSoundness` and cross-checked by
`scripts/h3_runtime_diff.py` against the pinned C runtime.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-! ## Model of the `Init` definitions (byte offsets) -/

/-- `String.Pos.Raw.utf8GetAux` (`Init/Data/String/Basic.lean:1873`) with byte offsets:
walk `cs` accumulating the code-point width of every skipped `Char` until the offset `p`
matches a boundary. -/
def utf8GetAux : List Char → Nat → Nat → Char
  | [], _, _ => default
  | c :: cs, i, p => if i = p then c else utf8GetAux cs (i + c.utf8Size) p

/-- `String.Pos.Raw.get` (`Init/Data/String/Basic.lean:1880`): decode from byte offset `0`.
At or past the end (and inside a multi-byte code point) this is `default : Char`. -/
def utf8Get (s : String) (p : Nat) : Char := utf8GetAux s.toList 0 p

/-- `String.Pos.Raw.next` (`Init/Data/String/Basic.lean:1883`): `p + get s p`, i.e. the first
code-point boundary strictly after `p` (`p + 1` at or past the end, where `get` is
`default`). -/
def utf8Next (s : String) (p : Nat) : Nat := p + (utf8Get s p).utf8Size

/-- `String.Pos.Raw.extract.go₂` (`Init/Data/String/Basic.lean:1890`): copy code points from
offset `i` until the boundary `e`. -/
def utf8ExtractGo₂ : List Char → Nat → Nat → List Char
  | [], _, _ => []
  | c :: cs, i, e => if i = e then [] else c :: utf8ExtractGo₂ cs (i + c.utf8Size) e

/-- `String.Pos.Raw.extract.go₁` (`Init/Data/String/Basic.lean:1887`): scan code points from
offset `i` until the start boundary `b`, then copy until `e`. -/
def utf8ExtractGo₁ : List Char → Nat → Nat → Nat → List Char
  | [], _, _, _ => []
  | c :: cs, i, b, e =>
    if i = b then utf8ExtractGo₂ (c :: cs) i e else utf8ExtractGo₁ cs (i + c.utf8Size) b e

/-- `String.Pos.Raw.extract` (`Init/Data/String/Basic.lean:1868`): the substring between byte
offsets `b` (inclusive) and `e` (exclusive), empty when `b ≥ e`. -/
def utf8Extract (s : String) (b e : Nat) : String :=
  if b ≥ e then "" else String.ofList (utf8ExtractGo₁ s.toList 0 b e)

/-! ## Position codec -/

/-- Scalar position argument: a byte offset encoded as an arch-validated tagged small word
(the same codec as the array index `ArrSym.idxOf`). -/
def posOf (arch : TargetArch) : Val → Option Nat
  | .u64 w => if isValidSmallWordBool arch w then some (untagSmallWord w) else none
  | _ => none

/-- Result position: a boxed tagged small word (the same codec as `ArrSym.boxSize`). -/
def boxPos (arch : TargetArch) (n : Nat) : Except UBError Val :=
  if n ≤ maxSmallNat arch then .ok (.u64 (tagSmallWord n))
  else .error (.arithmeticOverflow "string position exceeds small nat")

/-! ## Entries -/

/-- Closed enumeration of the H3.2-S2 `String.Pos.Raw` entries. -/
inductive PosSym where
  | utf8Get | utf8Next | utf8Extract
  deriving Repr, DecidableEq, Inhabited

namespace PosSym

/-- `lean.h` name without the `lean_` prefix. -/
def stem : PosSym → String
  | .utf8Get => "string_utf8_get" | .utf8Next => "string_utf8_next"
  | .utf8Extract => "string_utf8_extract"

def sym (r : PosSym) : String := "lean_" ++ r.stem

def shim (r : PosSym) : String := "lean_native_rt_" ++ r.stem

/-- `lean.h` prototype (pinned `v4.35.0`).
Note: `lean_string_utf8_get` returns `uint32_t` (the code point); `next` and `extract`
return fresh `lean_obj_res`. -/
def sig : PosSym → AbiSig
  | .utf8Get => ⟨[.borrowed, .borrowed], .scalar .u32⟩
  | .utf8Next => ⟨[.borrowed, .borrowed], .owned⟩
  | .utf8Extract => ⟨[.borrowed, .borrowed, .borrowed], .owned⟩

/-- LNIR result type of the lowered call. -/
def retTy : PosSym → LNIRType
  | .utf8Get => .i32
  | .utf8Next => .taggedPtr
  | .utf8Extract => .objPtr

/-- Reference semantics: the `lean.h` / `string.cpp` bodies on the heap model, byte-for-byte
the `Init` `String.Pos.Raw` definitions on the decoded payload. All arguments are borrowed
and none of the entries mutates the heap: `get`/`next` are pure observations, `extract`
allocates a fresh string object. -/
def sem (arch : TargetArch) : PosSym → FnSem
  | .utf8Get, [.objPtr a, i], st => StrSym.withStr st (.objPtr a) fun s =>
    match posOf arch i with
    | some p => .ok (.u64 (LeanNative.Runtime.utf8Get s p).val.toUInt64, st)
    | none => .error (.typeError "lean_string_utf8_get: non-scalar position")
  | .utf8Next, [.objPtr a, i], st => StrSym.withStr st (.objPtr a) fun s =>
    match posOf arch i with
    | some p => (boxPos arch (LeanNative.Runtime.utf8Next s p)).map (·, st)
    | none => .error (.typeError "lean_string_utf8_next: non-scalar position")
  | .utf8Extract, [.objPtr a, b, e], st => StrSym.withStr st (.objPtr a) fun s =>
    match posOf arch b, posOf arch e with
    | some bv, some ev =>
      let (id, st') := st.allocStr (LeanNative.Runtime.utf8Extract s bv ev)
      .ok (.objPtr id, st')
    | _, _ => .error (.typeError "lean_string_utf8_extract: non-scalar position")
  | r, _, _ => .error (.typeError s!"{r.sym}: bad arguments")

def entry (arch : TargetArch) (r : PosSym) : RuntimeEntry := ⟨r.sym, r.shim, r.sig, r.sem arch⟩

def all : List PosSym := [.utf8Get, .utf8Next, .utf8Extract]

def ofSym? (s : String) : Option PosSym := all.find? (·.sym == s)

theorem ofSym?_sym (r : PosSym) : ofSym? r.sym = some r := by cases r <;> decide

theorem ofSym?_eq_some {s : String} {r : PosSym} (h : ofSym? s = some r) : r.sym = s := by
  simpa using List.find?_some h

/-! ### C shim lines (same forwarder shape as `RtSym.cDef`) -/

def cHead (r : PosSym) : String := s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

def cCall (r : PosSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

def cDef (r : PosSym) : String := s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record of one entry for the R4 signature check (`scripts/h3_runtime_sig_check.py`). -/
def json (r : PosSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], " ++
    s!"\"ret\": {q r.sig.ret.cName}}"

end PosSym

/-- The closed position table (R1). -/
def posRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (PosSym.ofSym? s).map (·.entry arch)

/-- `rt` extended with the position entries (S2 entries first; the names are disjoint). -/
def withStringPos (arch : TargetArch) (rt : RuntimeTable) : RuntimeTable :=
  fun s => (posRuntimeTable arch s).or (rt s)

/-- Lowering of a `String.Pos.Raw` `Init` call to its runtime entry (R2: `isExtern` only for
table names). -/
def lowerPosCall (r : PosSym) (args : List VarId) : LNIRExpr := .call r.sym args r.retTy true

/-! ## Observations and seeded mutants -/

/-- The scalar (unboxed) result after a runtime step, for differential checks. -/
def scalarAfter (r : Except UBError (Val × HeapState)) : Option UInt64 :=
  match r with
  | .ok (.u64 w, _) => some w
  | _ => none

/-- The string buffer of `id` after a runtime step, for differential checks. -/
def strAfter (r : Except UBError (Val × HeapState)) (id : Nat) : Option String :=
  match r with
  | .ok (_, st) => (st.readStr id).toOption
  | .error _ => none

/-- The reference count of `id` after a runtime step, for differential checks. -/
def PosSym.rcAfter (r : Except UBError (Val × HeapState)) (id : Nat) : Option Nat :=
  match r with
  | .ok (_, st) => some (st.getObjRefCount id)
  | .error _ => none

/-- The string produced by a runtime step that allocates a fresh object, for differential
checks (`extract` returns a new object; `get`/`next` return scalars). -/
def resultStr (r : Except UBError (Val × HeapState)) : Option String :=
  match r with
  | .ok (.objPtr id, st) => (st.readStr id).toOption
  | _ => none

/-- Mutant 1 (doc-mandated): `next` advances one *byte* instead of the code-point width.
Wrong inside multi-byte code points and past the end of a string ending with one. -/
def mutantNextPlusOne (arch : TargetArch) : FnSem
  | [.objPtr a, i], st => StrSym.withStr st (.objPtr a) fun _ =>
    match posOf arch i with
    | some p => (boxPos arch (p + 1)).map (·, st)
    | none => .error (.typeError "lean_string_utf8_next: non-scalar position")
  | _, _ => .error (.typeError "lean_string_utf8_next: bad arguments")

/-- Mutant 2: `get` returns the raw leading byte instead of the decoded code point. -/
def mutantGetByte (arch : TargetArch) : FnSem
  | [.objPtr a, i], st => StrSym.withStr st (.objPtr a) fun s =>
    match posOf arch i with
    | some p =>
      let bs := (utf8Layout s).data
      if h : p < bs.length then .ok (.u64 bs[p].toUInt64, st)
      else .ok (.u64 65, st)  -- past the end: `default : Char` = 'A'
    | none => .error (.typeError "lean_string_utf8_get: non-scalar position")
  | _, _ => .error (.typeError "lean_string_utf8_get: bad arguments")

/-- Mutant 3: `extract` swaps its bounds (returns `s.extract e b` instead of `s.extract b e`). -/
def mutantExtractSwapBE (arch : TargetArch) : FnSem
  | [.objPtr a, b, e], st => StrSym.withStr st (.objPtr a) fun s =>
    match posOf arch b, posOf arch e with
    | some bv, some ev =>
      let (id, st') := st.allocStr (LeanNative.Runtime.utf8Extract s ev bv)
      .ok (.objPtr id, st')
    | _, _ => .error (.typeError "lean_string_utf8_extract: non-scalar position")
  | _, _ => .error (.typeError "lean_string_utf8_extract: bad arguments")

/-- The table with Mutant 1 planted in place of `lean_string_utf8_next`. -/
def mutantTableNextPlusOne (arch : TargetArch) : RuntimeTable := fun s =>
  if s == PosSym.utf8Next.sym then
    some ⟨PosSym.utf8Next.sym, PosSym.utf8Next.shim, PosSym.utf8Next.sig, mutantNextPlusOne arch⟩
  else posRuntimeTable arch s

/-- The table with Mutant 2 planted in place of `lean_string_utf8_get`. -/
def mutantTableGetByte (arch : TargetArch) : RuntimeTable := fun s =>
  if s == PosSym.utf8Get.sym then
    some ⟨PosSym.utf8Get.sym, PosSym.utf8Get.shim, PosSym.utf8Get.sig, mutantGetByte arch⟩
  else posRuntimeTable arch s

/-- The table with Mutant 3 planted in place of `lean_string_utf8_extract`. -/
def mutantTableExtractSwapBE (arch : TargetArch) : RuntimeTable := fun s =>
  if s == PosSym.utf8Extract.sym then
    some ⟨PosSym.utf8Extract.sym, PosSym.utf8Extract.shim, PosSym.utf8Extract.sig,
      mutantExtractSwapBE arch⟩
  else posRuntimeTable arch s

end LeanNative.Runtime
