import LeanNative.Runtime.CShim

/-!
# H3.2-0 `RuntimeTable` / C shim tests

Kernel-checked facts (`decide` / `rfl` only, no compiler-trusted reduction) about table
closure, ABI signatures and shim emission, plus `#guard` golden checks on the emitted C
text. The C side (R4 against `lean.h`, `cc -Werror`, `nm`, ABI probe) is
`scripts/h3_runtime_sig_check.py`.
-/

namespace LeanNative.Tests.RuntimeTableTests

open LeanNative.Runtime

/-! ## Closure and lookup -/

theorem table_size : RtSym.all.length = 28 := by decide

theorem box_hit : leanRuntimeTable "lean_box" = some RtSym.box.entry :=
  leanRuntimeTable_sym .box

/-- Family entries are not admitted by H3.2-0: they stay `Unsupported`. -/
theorem family_entries_absent :
    inRuntimeTable "lean_nat_add" = false ∧ inRuntimeTable "lean_string_append" = false ∧
      inRuntimeTable "lean_apply_1" = false ∧ inRuntimeTable "lean_array_push" = false := by
  decide

/-- Shim names are not themselves table keys (no forwarder-to-forwarder lookups). -/
theorem shim_not_key : inRuntimeTable RtSym.box.shim = false := by decide

theorem near_miss_absent :
    inRuntimeTable "lean_box_" = false ∧ inRuntimeTable "box" = false ∧
      inRuntimeTable "" = false := by decide

theorem every_entry_member : RtSym.all.all (inRuntimeTable ·.sym) = true := by decide

/-! ## ABI signatures (`lean.h`, v4.36.0) -/

theorem ctorSet_sig : RtSym.ctorSet.sig = ⟨[.borrowed, .scalar .uint, .owned], .void⟩ := rfl

theorem ctorGet_returns_borrowed : RtSym.ctorGet.sig.ret = .borrowed := rfl

theorem closureSet_unique : RtSym.closureSet.sig.args.head? = some .unique := rfl

theorem ioResultMkOk_consumes : RtSym.ioResultMkOk.sig = ⟨[.owned], .owned⟩ := rfl

/-- Exactly two entries consume an owned object without returning one (`dec`, `dec_ref`). -/
theorem pure_consumers :
    RtSym.all.filter (fun r => r.sig.args = [.owned] ∧ r.sig.ret = .void) =
      [.dec, .decRef] := by decide

/-! ## Fail-closed semantics -/

theorem box_sem_refuses (args : List Semantics.Val) (st : Semantics.HeapState) :
    RtSym.box.entry.sem args st = .error (.unsupportedCall "lean_box") :=
  leanRuntimeTable_sem_failClosed (leanRuntimeTable_sym .box) args st

/-! ## Shim emission (golden) -/

#guard RtSym.box.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_box(size_t a0) { return lean_box(a0); }"
#guard RtSym.dec.cDef == "LEAN_EXPORT void lean_native_rt_dec(lean_obj_arg a0) { lean_dec(a0); }"
#guard RtSym.ioMkWorld.cHead == "LEAN_EXPORT lean_obj_res lean_native_rt_io_mk_world(void)"
#guard RtSym.closureSet.cDef == "LEAN_EXPORT void lean_native_rt_closure_set(u_lean_obj_arg a0, "
  ++ "unsigned a1, lean_obj_arg a2) { lean_closure_set(a0, a1, a2); }"
#guard emitShimLines.length == 72
#guard emitShim.startsWith "/* lean_native_rt.c: GENERATED"
#guard (emitShim.splitOn "#include <lean/lean.h>").length == 2
#guard RtSym.all.all fun r => (emitShim.splitOn (r.shim ++ "(")).length == 3
#guard (emitTableJson.splitOn "\"sym\":").length == 29
-- H3.2-P1: the derived `ptr_eq` shim is declared and defined once, built from `lean_ptr_addr`.
#guard (emitShim.splitOn (LeanNative.Runtime.ptrEqShim ++ "(")).length == 3
#guard (emitShim.splitOn "lean_ptr_addr(a0) == lean_ptr_addr(a1)").length == 2
#guard (emitTableJson.splitOn "\"derived\":").length == 2
#guard RtSym.box.json == "{\"sym\": \"lean_box\", \"shim\": \"lean_native_rt_box\", "
  ++ "\"args\": [\"size_t\"], \"ret\": \"lean_obj_res\"}"

theorem emit_lines_count : emitShimLines.length = 72 := by decide

end LeanNative.Tests.RuntimeTableTests
