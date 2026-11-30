import LeanNative.Proofs.H3.StringPosSoundness
import LeanNative.IR.BridgeHelpers.TypesAndSigs

/-!
# H3.2-S2 `String.Pos.Raw` runtime tests

Kernel-checked facts (`decide` / `rfl` / `#guard`) on table closure, `lean.h` signatures,
ILP32 position rejection, the `Init` corpus of the `docs/H3_RUNTIME_OBJECTS.md` §3.2 vectors
(inside a multi-byte code point, past the end, `extract` with `b > e`), emitted C forwarders,
the R4 JSON records, the three seeded non-trivial mutants and the end-to-end R1 witnesses.
-/

namespace LeanNative.Tests.H3StringPosTests

open LeanNative.IR LeanNative.Runtime LeanNative.Semantics
open LeanNative.Proofs.H3.StringPos

/-! ## Table & ABI -/

theorem table_size : PosSym.all.length = 3 := by decide

theorem utf8Get_hit :
    posRuntimeTable .x86_64 "lean_string_utf8_get" = some (PosSym.utf8Get.entry .x86_64) :=
  posRuntimeTable_sym .x86_64 .utf8Get

theorem utf8Next_hit :
    posRuntimeTable .x86_64 "lean_string_utf8_next" = some (PosSym.utf8Next.entry .x86_64) :=
  posRuntimeTable_sym .x86_64 .utf8Next

theorem utf8Extract_hit :
    posRuntimeTable .x86_64 "lean_string_utf8_extract" =
      some (PosSym.utf8Extract.entry .x86_64) :=
  posRuntimeTable_sym .x86_64 .utf8Extract

theorem shim_not_key : posRuntimeTable .x86_64 PosSym.utf8Get.shim = none := by decide

/-- The substrate and family tables are untouched: position symbols are absent there. -/
theorem substrate_unchanged : inRuntimeTable "lean_string_utf8_get" = false := by decide

theorem string_table_unchanged :
    (stringRuntimeTable ⟨String.hash⟩ "lean_string_utf8_next").isNone := by decide

theorem nat_table_unchanged :
    (natRuntimeTable .x86_64 "lean_string_utf8_extract").isNone := by decide

theorem sig_utf8Get : PosSym.utf8Get.sig = ⟨[.borrowed, .borrowed], .scalar .u32⟩ := rfl

theorem sig_utf8Next : PosSym.utf8Next.sig = ⟨[.borrowed, .borrowed], .owned⟩ := rfl

theorem sig_utf8Extract :
    PosSym.utf8Extract.sig = ⟨[.borrowed, .borrowed, .borrowed], .owned⟩ := rfl

-- No position entry owns an argument; every result is fresh or scalar (R3).
#guard PosSym.all.all fun r => (.owned ∉ r.sig.args) &&
  (r.sig.ret == .scalar .u32 || r.sig.ret == .owned)

/-! ## Position codec -/

-- ILP32 (`wasm32`) rejects `2^31` as a small-Nat position; LP64 (`x86_64`) accepts it.
#guard posOf .wasm32 (.u64 (tagSmallWord (2 ^ 31))) == none
#guard posOf .x86_64 (.u64 (tagSmallWord (2 ^ 31))) == some (2 ^ 31)

-- A position must be a scalar word, never an object reference.
#guard posOf .x86_64 (.objPtr 0) == none
#guard posOf .x86_64 (.u64 2) == none

-- Boxed positions fail closed above the small-`Nat` range.
theorem boxPos_overflow :
    boxPos .x86_64 (2 ^ 63) = .error (.arithmeticOverflow "string position exceeds small nat") :=
  rfl

theorem boxPos_max : boxPos .x86_64 (2 ^ 63 - 1) = .ok (.u64 (tagSmallWord (2 ^ 63 - 1))) := rfl

/-! ## Corpus: the §3.2 vectors, kernel-checked -/

-- The corpus bytes: `L∃∀N` = `4c e2 88 83 e2 88 80 4e`, `a😀` = `61 f0 9f 98 80`.
#guard "L∃∀N".toByteArray.data.toList == [0x4c, 0xe2, 0x88, 0x83, 0xe2, 0x88, 0x80, 0x4e]
#guard "a😀".toByteArray.data.toList == [0x61, 0xf0, 0x9f, 0x98, 0x80]

-- `get`: valid boundaries decode the code point; inside a multi-byte code point and past the
-- end it is `default`.
#guard LeanNative.Runtime.utf8Get "L∃∀N" 0 == 'L'
#guard LeanNative.Runtime.utf8Get "L∃∀N" 1 == '∃'
#guard LeanNative.Runtime.utf8Get "L∃∀N" 4 == '∀'
#guard LeanNative.Runtime.utf8Get "L∃∀N" 7 == 'N'
#guard LeanNative.Runtime.utf8Get "L∃∀N" 2 == default
#guard LeanNative.Runtime.utf8Get "L∃∀N" 3 == default
#guard LeanNative.Runtime.utf8Get "L∃∀N" 5 == default
#guard LeanNative.Runtime.utf8Get "L∃∀N" 8 == default
#guard LeanNative.Runtime.utf8Get "L∃∀N" 100 == default
#guard LeanNative.Runtime.utf8Get "a😀" 1 == '😀'
#guard LeanNative.Runtime.utf8Get "a😀" 2 == default
#guard LeanNative.Runtime.utf8Get "abc" 3 == default

-- `next`: the first code-point boundary strictly after `p` (`p + 1` inside or past the end).
#guard LeanNative.Runtime.utf8Next "L∃∀N" 0 == 1
#guard LeanNative.Runtime.utf8Next "L∃∀N" 1 == 4
#guard LeanNative.Runtime.utf8Next "L∃∀N" 4 == 7
#guard LeanNative.Runtime.utf8Next "L∃∀N" 7 == 8
#guard LeanNative.Runtime.utf8Next "L∃∀N" 8 == 9
#guard LeanNative.Runtime.utf8Next "L∃∀N" 100 == 101
#guard LeanNative.Runtime.utf8Next "L∃∀N" 2 == 3
#guard LeanNative.Runtime.utf8Next "L∃∀N" 3 == 4
#guard LeanNative.Runtime.utf8Next "L∃∀N" 5 == 6
#guard LeanNative.Runtime.utf8Next "a😀" 1 == 5
#guard LeanNative.Runtime.utf8Next "a😀" 2 == 3
#guard LeanNative.Runtime.utf8Next "abc" 3 == 4
#guard LeanNative.Runtime.utf8Next "" 0 == 1

-- `extract`: `b > e` and `b = e` give `""`; a mid-code-point `e` copies to the end.
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 3 0 == ""
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 3 3 == ""
#guard LeanNative.Runtime.utf8Extract "abc" 2 0 == ""
#guard LeanNative.Runtime.utf8Extract "" 0 0 == ""
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 4 100 == "∀N"
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 2 100 == ""
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 7 100 == "N"
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 2 6 == ""
#guard LeanNative.Runtime.utf8Extract "red green blue" 0 3 == "red"
#guard LeanNative.Runtime.utf8Extract "red green blue" 4 9 == "green"
#guard LeanNative.Runtime.utf8Extract "red green blue" 10 14 == "blue"
#guard LeanNative.Runtime.utf8Extract "red green blue" 0 14 == "red green blue"
#guard LeanNative.Runtime.utf8Extract "red green blue" 14 0 == ""
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 0 3 == "L∃∀N"
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 0 4 == "L∃"
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 1 4 == "∃"
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 0 1 == "L"
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 4 7 == "∀"
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 4 5 == "∀N"
#guard LeanNative.Runtime.utf8Extract "L∃∀N" 7 8 == "N"
#guard LeanNative.Runtime.utf8Extract "a😀" 1 5 == "😀"
#guard LeanNative.Runtime.utf8Extract "a😀" 0 1 == "a"
#guard LeanNative.Runtime.utf8Extract "a😀" 2 3 == ""

/-! ## Entries on a concrete heap -/

/-- The heap with exactly `L∃∀N` (object `srcId`, 9 bytes with the NUL). -/
private def w₁ : Nat × HeapState := HeapState.empty.allocStr "L∃∀N"

private def srcId : Nat := w₁.1

private def srcHeap : HeapState := w₁.2

-- `get`/`next` are observations: entry results on the concrete corpus heap.
#guard scalarAfter (PosSym.utf8Get.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] srcHeap) ==
  some 0x2203
#guard scalarAfter (PosSym.utf8Get.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 2)] srcHeap) ==
  some 65
#guard scalarAfter (PosSym.utf8Get.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 100)] srcHeap) ==
  some 65
#guard scalarAfter (PosSym.utf8Next.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] srcHeap) ==
  some (tagSmallWord 4)
#guard scalarAfter (PosSym.utf8Next.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 2)] srcHeap) ==
  some (tagSmallWord 3)
#guard scalarAfter (PosSym.utf8Next.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 8)] srcHeap) ==
  some (tagSmallWord 9)

-- A non-scalar position argument fails closed.
#guard (PosSym.utf8Get.sem .x86_64 [.objPtr srcId, .objPtr 0] srcHeap).toBool == false
#guard (PosSym.utf8Next.sem .x86_64 [.objPtr srcId, .u64 4] srcHeap).toBool == false

-- A non-string first argument fails closed.
#guard (PosSym.utf8Extract.sem .x86_64 [.u64 0, .u64 (tagSmallWord 0),
  .u64 (tagSmallWord 4)] srcHeap).toBool == false

/-- The object `extract` allocates: `st.nextId + 1` (`alloc_fst`). -/
private def freshId : Nat := srcHeap.nextId + 1

/-- `extract` allocates a fresh `rc = 1` object with the substring, leaving the source's
reference count untouched. -/
theorem extract_fresh_object :
    resultStr (PosSym.utf8Extract.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0),
        .u64 (tagSmallWord 4)] srcHeap) = some "L∃" ∧
      PosSym.rcAfter (PosSym.utf8Extract.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0),
        .u64 (tagSmallWord 4)] srcHeap) freshId = some 1 ∧
      PosSym.rcAfter (PosSym.utf8Extract.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0),
        .u64 (tagSmallWord 4)] srcHeap) srcId = some 1 := by
  decide

/-- `extract` with `b > e` allocates the empty string. -/
theorem extract_b_gt_e :
    resultStr (PosSym.utf8Extract.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 3),
        .u64 (tagSmallWord 0)] srcHeap) = some "" := by
  decide

/-! ## Mutants (kernel-refuted, mirrored from the soundness module) -/

#guard scalarAfter (PosSym.utf8Next.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] srcHeap) !=
  scalarAfter (mutantNextPlusOne .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] srcHeap)
#guard scalarAfter (PosSym.utf8Next.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0)] srcHeap) ==
  scalarAfter (mutantNextPlusOne .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0)] srcHeap)
#guard scalarAfter (PosSym.utf8Get.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] srcHeap) !=
  scalarAfter (mutantGetByte .x86_64 [.objPtr srcId, .u64 (tagSmallWord 1)] srcHeap)
#guard scalarAfter (PosSym.utf8Get.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0)] srcHeap) ==
  scalarAfter (mutantGetByte .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0)] srcHeap)
#guard resultStr (PosSym.utf8Extract.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0),
    .u64 (tagSmallWord 3)] srcHeap) !=
  resultStr (mutantExtractSwapBE .x86_64 [.objPtr srcId, .u64 (tagSmallWord 0),
    .u64 (tagSmallWord 3)] srcHeap)
#guard resultStr (PosSym.utf8Extract.sem .x86_64 [.objPtr srcId, .u64 (tagSmallWord 3),
    .u64 (tagSmallWord 3)] srcHeap) ==
  resultStr (mutantExtractSwapBE .x86_64 [.objPtr srcId, .u64 (tagSmallWord 3),
    .u64 (tagSmallWord 3)] srcHeap)

-- The planted tables resolve the mutant under the pinned name, and forward everything else.
theorem mutant_tables_planted :
    (mutantTableNextPlusOne .x86_64 PosSym.utf8Next.sym).map (·.sym) = some PosSym.utf8Next.sym ∧
      (mutantTableNextPlusOne .x86_64 PosSym.utf8Next.sym).map (·.shim) =
        some PosSym.utf8Next.shim ∧
      (mutantTableNextPlusOne .x86_64 PosSym.utf8Next.sym).map (·.sig) = some PosSym.utf8Next.sig ∧
      (mutantTableGetByte .x86_64 PosSym.utf8Get.sym).map (·.sym) = some PosSym.utf8Get.sym ∧
      (mutantTableExtractSwapBE .x86_64 PosSym.utf8Extract.sym).map (·.sym) =
        some PosSym.utf8Extract.sym ∧
      (mutantTableNextPlusOne .x86_64 PosSym.utf8Get.sym).map (·.sym) =
        (posRuntimeTable .x86_64 PosSym.utf8Get.sym).map (·.sym) := by
  decide

/-! ## End-to-end R1 witnesses (mirrored from the soundness module) -/

theorem witness_next :
    (evalCodeRt (withStringPos .x86_64 leanRuntimeTable) 8
      ((VarEnv.empty.bind 0 (.objPtr srcId)).bind 1 (.u64 (tagSmallWord 1))) w₁.2
      (.letBind 2 .taggedPtr (lowerPosCall .utf8Next [0, 1]) (.ret 2))).toOption.map (·.1) =
      some (.u64 (tagSmallWord 4)) :=
  LeanNative.Proofs.H3.StringPos.pos_next_witness

theorem witness_get :
    (evalCodeRt (withStringPos .x86_64 leanRuntimeTable) 8
      ((VarEnv.empty.bind 0 (.objPtr srcId)).bind 1 (.u64 (tagSmallWord 1))) w₁.2
      (.letBind 2 .i32 (lowerPosCall .utf8Get [0, 1]) (.ret 2))).toOption.map (·.1) =
      some (.u64 0x2203) :=
  LeanNative.Proofs.H3.StringPos.pos_get_witness

-- R2: every position entry lowers to an extern call its table resolves.
theorem lower_extern : ∀ r : PosSym, ∃ f ty, lowerPosCall r [0, 1] = .call f [0, 1] ty true ∧
    (posRuntimeTable .x86_64 f).isSome := fun r => lowerPosCall_extern .x86_64 r [0, 1]

/-! ## Emitted C (golden) -/

#guard PosSym.utf8Get.cDef ==
  "LEAN_EXPORT uint32_t lean_native_rt_string_utf8_get(b_lean_obj_arg a0, " ++
  "b_lean_obj_arg a1) { return lean_string_utf8_get(a0, a1); }"

#guard PosSym.utf8Next.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_next(b_lean_obj_arg a0, " ++
  "b_lean_obj_arg a1) { return lean_string_utf8_next(a0, a1); }"

#guard PosSym.utf8Extract.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_extract(b_lean_obj_arg a0, " ++
  "b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_string_utf8_extract(a0, a1, a2); }"

/-! ## R4 signature-check JSON records (golden) -/

#guard PosSym.utf8Get.json ==
  "{\"sym\": \"lean_string_utf8_get\", \"shim\": \"lean_native_rt_string_utf8_get\", " ++
  "\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"uint32_t\"}"

#guard PosSym.utf8Next.json ==
  "{\"sym\": \"lean_string_utf8_next\", \"shim\": \"lean_native_rt_string_utf8_next\", " ++
  "\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"lean_obj_res\"}"

#guard PosSym.utf8Extract.json ==
  "{\"sym\": \"lean_string_utf8_extract\", \"shim\": \"lean_native_rt_string_utf8_extract\", " ++
  "\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\", \"b_lean_obj_arg\"], " ++
  "\"ret\": \"lean_obj_res\"}"

end LeanNative.Tests.H3StringPosTests
