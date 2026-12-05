import LeanNative.Proofs.H3.StringSoundness

/-!
# H3.2-S1 string runtime tests

Kernel-checked facts (`decide` / `rfl`) on table closure, signatures, NUL-terminated payload
decoding, the `m_size`/`m_length` layout of empty and 1–4-byte UTF-8 strings and the reference
semantics, plus `#guard` golden checks on layouts and emitted C (the static-literal layout is the
one `lean -c` produces for `"héllo!"` on `v4.36.0`).
-/

namespace LeanNative.Tests.H3StringTests

open LeanNative.Runtime LeanNative.Semantics LeanNative.Proofs.H3.StringSoundness

/-! ## Table -/

theorem table_size : StrSym.all.length = 7 := by decide

theorem append_hit (o : StrOracle) :
    stringRuntimeTable o "lean_string_append" = some (StrSym.append.entry o) :=
  stringRuntimeTable_sym o .append

theorem shim_not_key (o : StrOracle) : stringRuntimeTable o StrSym.append.shim = none := by
  simp [stringRuntimeTable, StrSym.ofSym?, StrSym.all, StrSym.sym, StrSym.shim, StrSym.stem]

/-- The substrate table is untouched: string symbols are still absent there. -/
theorem substrate_unchanged : inRuntimeTable "lean_string_append" = false := by decide

theorem sig_push : StrSym.push.sig = ⟨[.owned, .scalar .u32], .owned⟩ := rfl

theorem sig_decLt : StrSym.decLt.sig = ⟨[.borrowed, .borrowed], .scalar .u8⟩ := rfl

/-! ## Payload -/

theorem decode_multibyte : decodeStr (encodeStr "héllo!") = some "héllo!" :=
  decodeStr_encodeStr _

/-- A lone continuation byte is not UTF-8: the decoder refuses it. -/
theorem decode_rejects_invalid : decodeStr (.tuple [.u64 0x80]) = none := by decide

/-- A non-byte slot is refused (no silent truncation). -/
theorem decode_rejects_wide : decodeStr (.tuple [.u64 0x141]) = none := by decide

/-- `m_size` counts the NUL: 7 UTF-8 bytes + 1; `m_length` counts 6 scalars. -/
theorem layout_hello : (utf8Layout "héllo!").size = 8 ∧ (utf8Layout "héllo!").length = 6 := by
  decide

/-- A buffer missing its NUL terminator is refused even if the bytes are valid UTF-8. -/
theorem decode_rejects_no_nul : decodeStr (.tuple [.u64 0x61]) = none := by decide

/-- A NUL-terminated buffer decodes to the bytes before the NUL. -/
theorem decode_nul_terminated : decodeStr (.tuple [.u64 0x61, .u64 0]) = some "a" := by decide

/-! ## Layout: empty and multibyte UTF-8 (proved in `StringSoundness`, re-checked here) -/

#guard utf8Layout "" == ⟨1, 0, [0]⟩
#guard utf8Layout "é" == ⟨3, 1, [0xC3, 0xA9, 0]⟩
#guard utf8Layout "€" == ⟨4, 1, [0xE2, 0x82, 0xAC, 0]⟩
#guard utf8Layout "⊢" == ⟨4, 1, [0xE2, 0x8A, 0xA2, 0]⟩
#guard utf8Layout "😀" == ⟨5, 1, [0xF0, 0x9F, 0x98, 0x80, 0]⟩
#guard ["é", "€", "⊢", "😀"].all fun s => (utf8Layout s).length + 1 < (utf8Layout s).size
#guard (utf8Layout "é€").append (utf8Layout "😀") == utf8Layout "é€😀"
#guard ((utf8Layout "é€").append (utf8Layout "😀")).size == 6 + 5 - 1
#guard (utf8Layout "😀").eq (utf8Layout "😀") && !(utf8Layout "é").eq (utf8Layout "e")

/-! ## Semantics on a concrete heap -/

private def o₀ : StrOracle := ⟨fun s => s.length.toUInt64⟩

private def h₁ : Nat × HeapState := HeapState.empty.allocStr "ab"

theorem lit_reads : h₁.2.readStr h₁.1 = .ok "ab" := (readStr_allocStr _ _).1

theorem length_ab : StrSym.length.sem o₀ [.objPtr h₁.1] h₁.2 = .ok (.u64 2, h₁.2) :=
  rt_length o₀ lit_reads (by decide)

theorem decLt_ab : StrSym.decLt.sem o₀ [.objPtr h₁.1, .objPtr h₁.1] h₁.2 = .ok (.bool false, h₁.2) :=
  rt_decLt o₀ lit_reads lit_reads

private def h₂ : Nat × HeapState := h₁.2.allocStr "😀"

theorem grin_reads : h₂.2.readStr h₂.1 = .ok "😀" := (readStr_allocStr _ _).1

/-- `utf8_byte_size` of a 4-byte scalar is `m_size - 1 = 4`, `length` is 1. -/
theorem grin_sizes :
    StrSym.utf8ByteSize.sem o₀ [.objPtr h₂.1] h₂.2 = .ok (.u64 4, h₂.2) ∧
      StrSym.length.sem o₀ [.objPtr h₂.1] h₂.2 = .ok (.u64 1, h₂.2) :=
  ⟨rt_utf8ByteSize o₀ grin_reads (by decide), rt_length o₀ grin_reads (by decide)⟩

private def h₃ : Nat × HeapState := h₂.2.allocStr "😀"

theorem grin_reads' : h₃.2.readStr h₂.1 = .ok "😀" := rfl

theorem ab_reads₃ : h₃.2.readStr h₁.1 = .ok "ab" := rfl

theorem grin_reads₃ : h₃.2.readStr h₃.1 = .ok "😀" := (readStr_allocStr _ _).1

/-- Byte-level `dec_eq` on two distinct objects with equal 4-byte payloads (no pointer shortcut). -/
theorem decEq_grin_distinct : h₂.1 ≠ h₃.1 ∧
    StrSym.decEq.sem o₀ [.objPtr h₂.1, .objPtr h₃.1] h₃.2 = .ok (.bool true, h₃.2) :=
  ⟨by decide, rt_decEq o₀ grin_reads' grin_reads₃⟩

/-- Byte-level `dec_eq` of `"ab"` against `"😀"`: different `m_size`, so false. -/
theorem decEq_ab_grin : StrSym.decEq.sem o₀ [.objPtr h₁.1, .objPtr h₃.1] h₃.2 =
    .ok (.bool false, h₃.2) := rt_decEq o₀ ab_reads₃ grin_reads₃

theorem push_bad_scalar :
    StrSym.push.sem o₀ [.objPtr h₁.1, .u64 0xD800] h₁.2 =
      .error (.typeError "lean_string_push: not a Unicode scalar value") := by
  have hv : ¬ Nat.isValidChar 55296 := by decide
  simp [StrSym.sem, StrSym.withStr, strArg, lit_reads, hv]

theorem append_bad_arity : (StrSym.append.sem o₀ [] h₁.2).toBool = false := by decide

/-! ## Emitted C (golden) -/

#guard emitStrLiteral "l_s" "héllo!" ==
  "static const lean_string_object l_s_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, " ++
  ".m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 6, " ++
  ".m_data = \"\\x68\\xc3\\xa9\\x6c\\x6c\\x6f\\x21\"};"

#guard emitStrLiteral "l_e" "" ==
  "static const lean_string_object l_e_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, " ++
  ".m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = \"\"};"

#guard emitStrLiteral "l_g" "😀" ==
  "static const lean_string_object l_g_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, " ++
  ".m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 1, " ++
  ".m_data = \"\\xf0\\x9f\\x98\\x80\"};"

#guard StrSym.append.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_string_append(lean_obj_arg a0, b_lean_obj_arg a1) " ++
  "{ return lean_string_append(a0, a1); }"

end LeanNative.Tests.H3StringTests
