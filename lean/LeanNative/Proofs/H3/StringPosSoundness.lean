import LeanNative.Proofs.H3.StringSoundness
import LeanNative.Runtime.StringPos

/-!
# H3.2-S2 soundness: `String.Pos.Raw` runtime entries (`docs/H3_RUNTIME_OBJECTS.md` §3.2)

The reference semantics of the three UTF-8 position entries is byte-for-byte the `Init`
definition (`utf8Get_eq`, `utf8Next_eq`, `utf8Extract_eq`, against
`String.Pos.Raw.{get,next,extract}`), the entries are closed, disjoint from the substrate,
signature-correct (all arguments borrowed, results fresh) and evaluated by the R1 rule; the
three seeded mutants are refuted on concrete heaps (`*_killed`) with non-triviality witnesses
(`*_agrees_*`).
-/

namespace LeanNative.Proofs.H3.StringPos

open LeanNative.IR LeanNative.Runtime LeanNative.Semantics
open LeanNative.Proofs.H3.StringSoundness

/-! ## The models are the `Init` definitions (R1) -/

/-- The `String.Pos.Raw + Char` instance advances by the code-point width, by definition. -/
private theorem posRaw_add_char (i : Nat) (c : Char) :
    (String.Pos.Raw.mk i + c : String.Pos.Raw) = ⟨i + c.utf8Size⟩ := rfl

/-- `utf8GetAux` on byte offsets is `String.Pos.Raw.utf8GetAux` on raw positions. -/
theorem utf8GetAux_eq :
    ∀ (cs : List Char) (i p : Nat),
      LeanNative.Runtime.utf8GetAux cs i p = String.Pos.Raw.utf8GetAux cs ⟨i⟩ ⟨p⟩
  | [], _, _ => rfl
  | c :: cs, i, p => by
    by_cases h : i = p
    · simp [LeanNative.Runtime.utf8GetAux, String.Pos.Raw.utf8GetAux, h]
    · have ih := utf8GetAux_eq cs (i + c.utf8Size) p
      simp [LeanNative.Runtime.utf8GetAux, String.Pos.Raw.utf8GetAux, h, ih, posRaw_add_char]

/-- `utf8Get` is `String.Pos.Raw.get`. -/
theorem utf8Get_eq (s : String) (p : Nat) :
    LeanNative.Runtime.utf8Get s p = String.Pos.Raw.get s ⟨p⟩ := by
  show LeanNative.Runtime.utf8GetAux s.toList 0 p = _
  exact utf8GetAux_eq s.toList 0 p

/-- `utf8Next` is `String.Pos.Raw.next`, as a byte offset. -/
theorem utf8Next_eq (s : String) (p : Nat) :
    LeanNative.Runtime.utf8Next s p = (String.Pos.Raw.next s ⟨p⟩).byteIdx := by
  simp [LeanNative.Runtime.utf8Next, String.Pos.Raw.next, utf8Get_eq]

/-- `extract.go₂` on byte offsets is `String.Pos.Raw.extract.go₂` on raw positions. -/
theorem utf8Extract_go₂_eq :
    ∀ (cs : List Char) (i e : Nat),
      LeanNative.Runtime.utf8ExtractGo₂ cs i e = String.Pos.Raw.extract.go₂ cs ⟨i⟩ ⟨e⟩
  | [], _, _ => rfl
  | c :: cs, i, e => by
    by_cases h : i = e
    · simp [LeanNative.Runtime.utf8ExtractGo₂, String.Pos.Raw.extract.go₂, h]
    · have ih := utf8Extract_go₂_eq cs (i + c.utf8Size) e
      simp [LeanNative.Runtime.utf8ExtractGo₂, String.Pos.Raw.extract.go₂, h, ih,
        posRaw_add_char]

/-- `extract.go₁` on byte offsets is `String.Pos.Raw.extract.go₁` on raw positions. -/
theorem utf8Extract_go₁_eq :
    ∀ (cs : List Char) (i b e : Nat),
      LeanNative.Runtime.utf8ExtractGo₁ cs i b e = String.Pos.Raw.extract.go₁ cs ⟨i⟩ ⟨b⟩ ⟨e⟩
  | [], _, _, _ => rfl
  | c :: cs, i, b, e => by
    by_cases h : i = b
    · simp [LeanNative.Runtime.utf8ExtractGo₁, String.Pos.Raw.extract.go₁, h, utf8Extract_go₂_eq]
    · have ih := utf8Extract_go₁_eq cs (i + c.utf8Size) b e
      simp [LeanNative.Runtime.utf8ExtractGo₁, String.Pos.Raw.extract.go₁, h, ih,
        posRaw_add_char]

/-- `utf8Extract` is `String.Pos.Raw.extract`. -/
theorem utf8Extract_eq (s : String) (b e : Nat) :
    LeanNative.Runtime.utf8Extract s b e = String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩ := by
  unfold LeanNative.Runtime.utf8Extract
  by_cases h : b ≥ e
  · simp [String.Pos.Raw.extract, h]
  · simp [String.Pos.Raw.extract, h, utf8Extract_go₁_eq]

/-! ## The entries compute `String.Pos.Raw` (R-theorems) -/

section Entries
variable {arch : TargetArch} {st : HeapState} {a : Nat} {v : Val} {s : String} {p : Nat}
variable {vb ve : Val} {b e : Nat}

/-- `lean_string_utf8_get` decodes the code point at `p` (`default` at or past the end,
including inside a multi-byte code point). -/
theorem rt_utf8Get (ha : st.readStr a = .ok s) (hp : posOf arch v = some p) :
    PosSym.utf8Get.sem arch [.objPtr a, v] st =
      .ok (.u64 (String.Pos.Raw.get s ⟨p⟩).val.toUInt64, st) := by
  simp [PosSym.sem, StrSym.withStr, strArg, ha, hp, utf8Get_eq]

/-- `lean_string_utf8_next` is the first code-point boundary strictly after `p`. -/
theorem rt_utf8Next (ha : st.readStr a = .ok s) (hp : posOf arch v = some p)
    (hb : (String.Pos.Raw.next s ⟨p⟩).byteIdx ≤ maxSmallNat arch) :
    PosSym.utf8Next.sem arch [.objPtr a, v] st =
      .ok (.u64 (tagSmallWord (String.Pos.Raw.next s ⟨p⟩).byteIdx), st) := by
  simp [PosSym.sem, StrSym.withStr, strArg, ha, hp, utf8Next_eq, boxPos, hb, Except.map]

/-- `lean_string_utf8_next` fails closed above the small-`Nat` range. -/
theorem rt_utf8Next_big (ha : st.readStr a = .ok s) (hp : posOf arch v = some p)
    (hb : maxSmallNat arch < (String.Pos.Raw.next s ⟨p⟩).byteIdx) :
    PosSym.utf8Next.sem arch [.objPtr a, v] st =
      .error (.arithmeticOverflow "string position exceeds small nat") := by
  simp [PosSym.sem, StrSym.withStr, strArg, ha, hp, utf8Next_eq, boxPos, Except.map,
    Nat.not_le.mpr hb]

/-- `lean_string_utf8_extract` allocates a fresh `rc = 1` object holding the substring, and
leaves every pre-existing reference count (in particular the source's) unchanged. -/
theorem rt_utf8Extract (ha : st.readStr a = .ok s) (hb : posOf arch vb = some b)
    (he : posOf arch ve = some e) (hne : a ≠ st.nextId + 1) :
    ∃ id st',
      PosSym.utf8Extract.sem arch [.objPtr a, vb, ve] st = .ok (.objPtr id, st') ∧
        st'.readStr id = .ok (LeanNative.Runtime.utf8Extract s b e) ∧
        st'.getObjRefCount id = 1 ∧
        (∀ x, x ≠ id → st'.getObjRefCount x = st.getObjRefCount x) ∧
        st'.getObjRefCount a = st.getObjRefCount a := by
  refine ⟨(st.allocStr (LeanNative.Runtime.utf8Extract s b e)).1,
    (st.allocStr (LeanNative.Runtime.utf8Extract s b e)).2, ?_, (readStr_allocStr st _).1,
    (readStr_allocStr st _).2, ?_, rc_alloc_ne st strTag [] [encodeStr _] hne⟩
  · simp [PosSym.sem, StrSym.withStr, strArg, ha, hb, he]
  · intro x hx
    exact rc_alloc_ne st strTag [] [encodeStr (LeanNative.Runtime.utf8Extract s b e)] hx

/-- `get` is a pure observation: the heap is returned unchanged. -/
theorem rt_utf8Get_heap (ha : st.readStr a = .ok s) (hp : posOf arch v = some p) :
    (PosSym.utf8Get.sem arch [.objPtr a, v] st).map (·.2) = .ok st := by
  rw [rt_utf8Get ha hp]; rfl

/-- `next` is a pure observation: the heap is returned unchanged. -/
theorem rt_utf8Next_heap (ha : st.readStr a = .ok s) (hp : posOf arch v = some p)
    (hb : (String.Pos.Raw.next s ⟨p⟩).byteIdx ≤ maxSmallNat arch) :
    (PosSym.utf8Next.sem arch [.objPtr a, v] st).map (·.2) = .ok st := by
  rw [rt_utf8Next ha hp hb]; rfl

end Entries

/-! ## Signatures and ownership (R3) -/

/-- All `String.Pos.Raw` entries take only borrowed arguments. -/
theorem posSym_no_owned_arg (r : PosSym) : .owned ∉ r.sig.args := by cases r <;> decide

/-- Every result is a fresh owned object or a scalar (never a borrowed field). -/
theorem posSym_ret_fresh (r : PosSym) : r.sig.ret = .scalar .u32 ∨ r.sig.ret = .owned := by
  cases r <;> decide

/-! ## Table (R1) -/

theorem posRuntimeTable_sym (arch : TargetArch) (r : PosSym) :
    posRuntimeTable arch r.sym = some (r.entry arch) := by
  simp [posRuntimeTable, PosSym.ofSym?_sym]

theorem posRuntimeTable_closed {arch : TargetArch} {s : String} {e : RuntimeEntry}
    (h : posRuntimeTable arch s = some e) : ∃ r : PosSym, r.entry arch = e ∧ r.sym = s := by
  simp only [posRuntimeTable, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rfl, PosSym.ofSym?_eq_some hr⟩

/-- The position entries are disjoint from the H3.2-0 substrate table. -/
theorem posSym_not_rtSym (r : PosSym) : inRuntimeTable r.sym = false := by
  cases r <;> decide

/-- ... and from the H3.2-S1 string table. -/
theorem posSym_not_strSym (o : StrOracle) (r : PosSym) :
    (stringRuntimeTable o r.sym).isNone := by
  cases r <;> rfl

/-- ... and from the H3.2-N1 `Nat` table. -/
theorem posSym_not_natSym (arch : TargetArch) (r : PosSym) :
    (natRuntimeTable arch r.sym).isNone := by
  cases r <;> rfl

theorem withStringPos_pos (arch : TargetArch) (rt : RuntimeTable) (r : PosSym) :
    withStringPos arch rt r.sym = some (r.entry arch) := by
  simp [withStringPos, posRuntimeTable_sym]

theorem withStringPos_other (arch : TargetArch) (rt : RuntimeTable) {s : String}
    (h : ∀ r : PosSym, r.sym ≠ s) : withStringPos arch rt s = rt s := by
  have : posRuntimeTable arch s = none := by
    cases hs : posRuntimeTable arch s with
    | none => rfl
    | some e => exact absurd (posRuntimeTable_closed hs) fun ⟨r, _, hr⟩ => h r hr
  simp [withStringPos, this]

/-! ## Evaluation and lowering (R1, R2) -/

/-- A lowered position call runs exactly its entry's reference semantics. -/
theorem evalExprRt_lowerPosCall (arch : TargetArch) (rt : RuntimeTable) (r : PosSym)
    (env : VarEnv) (st : HeapState) (args : List VarId) (vals : List Val)
    (h : evalVarList env args = .ok vals) (funcs : FuncTable) :
    evalExprRt (withStringPos arch rt) env st (lowerPosCall r args) funcs = r.sem arch vals st := by
  simp [evalExprRt, lowerPosCall, h, withStringPos_pos, PosSym.entry]

/-- R2: the lowerer marks a position call extern, under a name the position table resolves. -/
theorem lowerPosCall_extern (arch : TargetArch) (r : PosSym) (args : List VarId) :
    ∃ f ty, lowerPosCall r args = .call f args ty true ∧ (posRuntimeTable arch f).isSome :=
  ⟨r.sym, r.retTy, rfl, by simp [posRuntimeTable_sym]⟩

/-! ## Concrete vectors: the doc's mandated positions, kernel-checked -/

/-- The multi-byte corpus `L∃∀N` (`4c e2 88 83 e2 88 80 4e`, 8 bytes) and `a😀`
(`61 f0 9f 98 80`, 5 bytes). -/
private theorem corpus_bytes :
    ("L∃∀N".toByteArray.data.toList = [0x4c, 0xe2, 0x88, 0x83, 0xe2, 0x88, 0x80, 0x4e]) ∧
    ("a😀".toByteArray.data.toList = [0x61, 0xf0, 0x9f, 0x98, 0x80]) := by decide

/-! ### Positions inside a multi-byte code point: `get` is `default`, `next` is `p + 1` -/

theorem get_inside : LeanNative.Runtime.utf8Get "L∃∀N" 2 = default ∧
    LeanNative.Runtime.utf8Get "L∃∀N" 3 = default ∧
    LeanNative.Runtime.utf8Get "L∃∀N" 5 = default ∧
    LeanNative.Runtime.utf8Get "a😀" 2 = default := by decide

theorem next_inside : LeanNative.Runtime.utf8Next "L∃∀N" 2 = 3 ∧
    LeanNative.Runtime.utf8Next "L∃∀N" 3 = 4 ∧
    LeanNative.Runtime.utf8Next "L∃∀N" 5 = 6 ∧
    LeanNative.Runtime.utf8Next "a😀" 2 = 3 := by decide

/-- At valid boundaries `get`/`next` decode the code point and skip its full width. -/
theorem get_next_boundaries : LeanNative.Runtime.utf8Get "L∃∀N" 1 = '∃' ∧
    LeanNative.Runtime.utf8Get "L∃∀N" 4 = '∀' ∧
    LeanNative.Runtime.utf8Next "L∃∀N" 1 = 4 ∧
    LeanNative.Runtime.utf8Next "L∃∀N" 4 = 7 ∧
    LeanNative.Runtime.utf8Next "L∃∀N" 7 = 8 ∧
    LeanNative.Runtime.utf8Next "a😀" 1 = 5 := by decide

/-! ### Past the end: `get` is `default`, `next` is `p + 1` -/

theorem get_next_pastEnd : LeanNative.Runtime.utf8Get "L∃∀N" 8 = default ∧
    LeanNative.Runtime.utf8Get "L∃∀N" 100 = default ∧
    LeanNative.Runtime.utf8Get "abc" 3 = default ∧
    LeanNative.Runtime.utf8Next "L∃∀N" 8 = 9 ∧
    LeanNative.Runtime.utf8Next "L∃∀N" 100 = 101 ∧
    LeanNative.Runtime.utf8Next "abc" 3 = 4 ∧
    LeanNative.Runtime.utf8Next "" 0 = 1 := by decide

/-! ### `extract` with `b > e` is `""`, with `b = e` is `""`, past the end copies to the end -/

theorem extract_empty : LeanNative.Runtime.utf8Extract "L∃∀N" 3 0 = "" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 3 3 = "" ∧
    LeanNative.Runtime.utf8Extract "abc" 2 0 = "" ∧
    LeanNative.Runtime.utf8Extract "" 0 0 = "" := by decide

theorem extract_pastEnd : LeanNative.Runtime.utf8Extract "L∃∀N" 4 100 = "∀N" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 2 100 = "" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 7 100 = "N" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 2 6 = "" := by decide

/-- The `docs/H3_RUNTIME_OBJECTS.md` examples, byte-accurate. -/
theorem extract_examples : LeanNative.Runtime.utf8Extract "red green blue" 0 3 = "red" ∧
    LeanNative.Runtime.utf8Extract "red green blue" 4 9 = "green" ∧
    LeanNative.Runtime.utf8Extract "red green blue" 10 14 = "blue" ∧
    LeanNative.Runtime.utf8Extract "red green blue" 0 14 = "red green blue" ∧
    LeanNative.Runtime.utf8Extract "red green blue" 14 0 = "" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 0 3 = "L∃∀N" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 0 4 = "L∃" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 1 4 = "∃" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 0 1 = "L" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 4 7 = "∀" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 4 5 = "∀N" ∧
    LeanNative.Runtime.utf8Extract "L∃∀N" 7 8 = "N" ∧
    LeanNative.Runtime.utf8Extract "a😀" 1 5 = "😀" ∧
    LeanNative.Runtime.utf8Extract "a😀" 0 1 = "a" ∧
    LeanNative.Runtime.utf8Extract "a😀" 2 3 = "" := by decide

/-! ## Seeded mutants: refutations and non-triviality -/

section Concrete

/-- The heap with exactly `L∃∀N` (object `srcId`, 9 bytes with the NUL). -/
private def w₁ : Nat × HeapState := HeapState.empty.allocStr "L∃∀N"

private def srcId : Nat := w₁.1

private def srcHeap : HeapState := w₁.2

local notation "σ" => srcHeap

/-- Mutant 1 agrees with `next` at a one-byte code point boundary (here offset `0` of
`L∃∀N`, where both advance by 1). -/
theorem mutantNextPlusOne_agrees_ascii :
    scalarAfter (PosSym.utf8Next.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0)] σ) =
      scalarAfter (mutantNextPlusOne .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0)] σ) := by
  decide

/-- Mutant 1 killed (doc-mandated): at offset `1` of `L∃∀N`, `next` is `4` (after the
3-byte `∃`), not `2`. -/
theorem mutantNextPlusOne_killed :
    scalarAfter (PosSym.utf8Next.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] σ) ≠
      scalarAfter (mutantNextPlusOne .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] σ) := by
  decide

/-- Mutant 2 agrees with `get` on a one-byte code point. -/
theorem mutantGetByte_agrees_ascii :
    scalarAfter (PosSym.utf8Get.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0)] σ) =
      scalarAfter (mutantGetByte .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0)] σ) := by
  decide

/-- Mutant 2 killed: at offset `1` of `L∃∀N`, `get` is the code point `∃` (U+2203), not the
raw leading byte `0xe2`. -/
theorem mutantGetByte_killed :
    scalarAfter (PosSym.utf8Get.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] σ) ≠
      scalarAfter (mutantGetByte .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] σ) := by
  decide

/-- Mutant 3 agrees with `extract` when the bounds coincide (both empty). -/
theorem mutantExtractSwapBE_agrees_empty :
    resultStr (PosSym.utf8Extract.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 3),
      .u64 (tagSmallWord 3)] σ) =
      resultStr (mutantExtractSwapBE .x86_64 [.objPtr srcId, .u64 (tagSmallWord 3),
        .u64 (tagSmallWord 3)] σ) := by
  decide

/-- Mutant 3 killed: `extract 0 3` of `L∃∀N` is the whole string, the swapped call is
`extract 3 0 = ""`. -/
theorem mutantExtractSwapBE_killed :
    resultStr (PosSym.utf8Extract.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0),
      .u64 (tagSmallWord 3)] σ) ≠
      resultStr (mutantExtractSwapBE .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0),
        .u64 (tagSmallWord 3)] σ) := by
  decide

end Concrete

/-! ## Two-sided regression: the R1 rule runs the entries end-to-end -/

/-- Positive witness: `String.Pos.Raw.next "L∃∀N" ⟨1⟩` through `evalCodeRt` over the
substrate table extended with the position entries yields the tagged scalar `4`. -/
theorem pos_next_witness :
    (evalCodeRt (withStringPos .x86_64 leanRuntimeTable) 8
      ((VarEnv.empty.bind 0 (.objPtr srcId)).bind 1 (.u64 (tagSmallWord 1))) w₁.2
      (.letBind 2 .taggedPtr (lowerPosCall .utf8Next [0, 1]) (.ret 2))).toOption.map (·.1) =
      some (.u64 (tagSmallWord 4)) := by
  decide

/-- Positive witness: `String.Pos.Raw.get "L∃∀N" ⟨1⟩` through `evalCodeRt` yields the code
point `∃` (U+2203) as a scalar word. -/
theorem pos_get_witness :
    (evalCodeRt (withStringPos .x86_64 leanRuntimeTable) 8
      ((VarEnv.empty.bind 0 (.objPtr srcId)).bind 1 (.u64 (tagSmallWord 1))) w₁.2
      (.letBind 2 .i32 (lowerPosCall .utf8Get [0, 1]) (.ret 2))).toOption.map (·.1) =
      some (.u64 0x2203) := by
  decide

end LeanNative.Proofs.H3.StringPos
