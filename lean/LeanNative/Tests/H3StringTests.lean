import LeanNative.Proofs.H3.StringSoundness

/-!
# H3.2-S1 string runtime tests

Kernel-checked facts (`decide` / `rfl`) on table closure, signatures, payload decoding and the
reference semantics, plus `#guard` golden checks on emitted C (the static-literal layout is the
one `lean -c` produces for `"héllo!"` on `v4.35.0`).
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

theorem layout_hello : utf8Layout "héllo!" = (7, 6) := by decide

/-! ## Semantics on a concrete heap -/

private def o₀ : StrOracle := ⟨fun s => s.length.toUInt64⟩

private def h₁ : Nat × HeapState := HeapState.empty.allocStr "ab"

theorem lit_reads : h₁.2.readStr h₁.1 = .ok "ab" := (readStr_allocStr _ _).1

theorem length_ab : StrSym.length.sem o₀ [.objPtr h₁.1] h₁.2 = .ok (.u64 2, h₁.2) :=
  rt_length o₀ lit_reads (by decide)

theorem decLt_ab : StrSym.decLt.sem o₀ [.objPtr h₁.1, .objPtr h₁.1] h₁.2 = .ok (.bool false, h₁.2) :=
  rt_decLt o₀ lit_reads lit_reads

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

#guard StrSym.append.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_string_append(lean_obj_arg a0, b_lean_obj_arg a1) " ++
  "{ return lean_string_append(a0, a1); }"

end LeanNative.Tests.H3StringTests
