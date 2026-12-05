import LeanNative.Backend.LLVM

/-!
# H3.2 Batch 2A (Slice 36): Hosted Allocator Unification (`Backend/LLVM.lean`)

Kernel-checked IR and gate invariants for Slice 36 (Protected-File Batch 2A):
1. **Hosted 64-bit `extern_weak` declarations**: exact trio `@lean_native_rt_alloc_ctor`,
   `@lean_alloc_object`, `@lean_free_object` (`hostedAlloc_extern_decls_exact`), never emitted on
   freestanding embedded targets (`freestanding_no_hosted_alloc_decls`) or ILP32 targets.
2. **Allocate/free structural symmetry**: both `@lean_native_alloc_raw` and 64-bit
   `@lean_native_free_obj` test BOTH `@lean_alloc_object` and `@lean_free_object`, dispatching
   hosted iff both are non-null, standalone (`@malloc`/`@free`) iff both are null, and aborting
   fail-closed on mismatch (`allocRaw_checks_both_and_aborts_mismatch`,
   `freeObj_64_checks_both_and_aborts_mismatch`).
3. **`@lean_alloc_ctor` 3-priority dispatch & `lean.h` layout parity**:
   - Priority 1 checks `@lean_native_rt_alloc_ctor != null`, asserts `@lean_free_object != null`
     (aborting otherwise), and tail-calls `@lean_native_rt_alloc_ctor`
     (`allocCtor_64_prio1_checks_free_object`).
   - Priority 2 & 3 computes `align8(sz) = (sz + 7) & -8`, allocates via `@lean_native_alloc_raw`,
     zeroes the trailing 8-byte word whenever `align8(sz) > sz` (matching `lean.h:532-557`), and
     stores `m_cs_sz = trunc i64 %sz_al to i16` (`allocCtor_64_fallback_align8_zero_tail_and_cs_sz`).
   - ILP32 `@lean_alloc_ctor` and `@lean_native_free_obj` stay on `@malloc(i32)` / `@free`
     (`allocCtor_ilp32_uses_malloc32`, `freeObj_ilp32_uses_free_only`).
4. **Full `lean_alloc_ctor` header limits in `rcAdtLLVMLeafExpr?`**:
   - Exact equivalence (`rcAdtLLVMLeafExpr_allocCtor_iff`): `tag ≤ 243` (`LeanMaxCtorTag`),
     `objs.length ≤ 255` (`< LEAN_MAX_CTOR_FIELDS`), `8 * scalars.length < 1024`
     (`LEAN_MAX_CTOR_SCALARS_SIZE`), and `slotLLVMType ty = "ptr"`.
   - Rejects `tag = 244` (`LeanPromise`) and `scalars.length = 128` (`8 * 128 = 1024`), while
     accepting the exact maximum boundary `tag = 243`, `objs.length ≤ 255`, `scalars.length ≤ 127`.
-/

namespace LeanNative.Proofs.H3.HostedAllocBridge

open LeanNative.IR
open LeanNative.Backend.LLVM

/-- Exact 64-bit hosted allocator `extern_weak` declarations. -/
theorem hostedAlloc_extern_decls_exact :
    hostedAllocExternDecls = [
      "declare extern_weak ptr @lean_native_rt_alloc_ctor(i32, i32, i32)",
      "declare extern_weak ptr @lean_alloc_object(i64)",
      "declare extern_weak void @lean_free_object(ptr)"
    ] := rfl

/-- `@lean_native_alloc_raw` checks BOTH `@lean_alloc_object` and `@lean_free_object`, dispatches
    to `@lean_alloc_object` iff both are non-null, to `@malloc` iff both are null, and aborts on
    mismatch. -/
theorem allocRaw_checks_both_and_aborts_mismatch (attr : String) :
    "  %has_alloc = icmp ne ptr @lean_alloc_object, null" ∈ allocRawFnLines attr ∧
    "  %has_free = icmp ne ptr @lean_free_object, null" ∈ allocRawFnLines attr ∧
    "  %both = and i1 %has_alloc, %has_free" ∈ allocRawFnLines attr ∧
    "  %ho = tail call ptr @lean_alloc_object(i64 %sz)" ∈ allocRawFnLines attr ∧
    "  %either = or i1 %has_alloc, %has_free" ∈ allocRawFnLines attr ∧
    "  %mo = tail call noalias ptr @malloc(i64 %sz)" ∈ allocRawFnLines attr ∧
    "  call void @abort()" ∈ allocRawFnLines attr := by
  simp [allocRawFnLines]

/-- 64-bit `@lean_native_free_obj` structurally mirrors `@lean_native_alloc_raw`: dispatches to
    `@lean_free_object` iff both `@lean_alloc_object` and `@lean_free_object` are non-null, to
    `@free` iff both are null, and aborts on mismatch. -/
theorem freeObj_64_checks_both_and_aborts_mismatch (attr : String) :
    "  %has_alloc = icmp ne ptr @lean_alloc_object, null" ∈ freeObjFnLines attr false ∧
    "  %has_free = icmp ne ptr @lean_free_object, null" ∈ freeObjFnLines attr false ∧
    "  %both = and i1 %has_alloc, %has_free" ∈ freeObjFnLines attr false ∧
    "  tail call void @lean_free_object(ptr %o)" ∈ freeObjFnLines attr false ∧
    "  %either = or i1 %has_alloc, %has_free" ∈ freeObjFnLines attr false ∧
    "  tail call void @free(ptr %o)" ∈ freeObjFnLines attr false ∧
    "  call void @abort()" ∈ freeObjFnLines attr false := by
  simp [freeObjFnLines]

/-- ILP32 `@lean_native_free_obj` stays on `@free(ptr %o)` with no 64-bit hosted runtime symbols. -/
theorem freeObj_ilp32_uses_free_only (attr : String) :
    "  call void @free(ptr %o)" ∈ freeObjFnLines attr true ∧
    "  tail call void @lean_free_object(ptr %o)" ∉ freeObjFnLines attr true := by
  simp only [freeObjFnLines, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨by simp, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h; have hc := congrArg (fun s => s.toList[0]?) h; simp [toString] at hc
  · decide
  · decide
  · decide
  · decide

/-- 64-bit `@lean_alloc_ctor` Priority 1 checks `@lean_native_rt_alloc_ctor != null`, asserts
    `@lean_free_object != null` (aborting otherwise), and tail-calls `@lean_native_rt_alloc_ctor`. -/
theorem allocCtor_64_prio1_checks_free_object (attr : String) :
    "  %has_rt = icmp ne ptr @lean_native_rt_alloc_ctor, null" ∈ allocCtorFnLines attr false ∧
    "  br i1 %has_rt, label %chk_rt_free, label %fallback" ∈ allocCtorFnLines attr false ∧
    "  %has_rt_free = icmp ne ptr @lean_free_object, null" ∈ allocCtorFnLines attr false ∧
    "  br i1 %has_rt_free, label %rt_call, label %mismatch" ∈ allocCtorFnLines attr false ∧
    "  %rto = tail call ptr @lean_native_rt_alloc_ctor(i32 %tag, i32 %nobjs, i32 %ssz)" ∈
      allocCtorFnLines attr false ∧
    "  call void @abort()" ∈ allocCtorFnLines attr false := by
  simp [allocCtorFnLines]

/-- 64-bit `@lean_alloc_ctor` Priority 2 & 3 aligns size to 8 bytes (`(sz + 7) & -8`), allocates
    via `@lean_native_alloc_raw`, zeroes the trailing 8-byte word when `sz_al > sz` (matching
    `lean.h:532-557`), and stores `m_cs_sz = trunc i64 %sz_al to i16`. -/
theorem allocCtor_64_fallback_align8_zero_tail_and_cs_sz (attr : String) :
    "  %sz7 = add i64 %sz, 7" ∈ allocCtorFnLines attr false ∧
    "  %sz_al = and i64 %sz7, -8" ∈ allocCtorFnLines attr false ∧
    "  %o = call ptr @lean_native_alloc_raw(i64 %sz_al)" ∈ allocCtorFnLines attr false ∧
    "  %need_zero = icmp ugt i64 %sz_al, %sz" ∈ allocCtorFnLines attr false ∧
    "  %tail_off = sub i64 %sz_al, 8" ∈ allocCtorFnLines attr false ∧
    "  store i64 0, ptr %tail_ptr, align 8" ∈ allocCtorFnLines attr false ∧
    "  %b16 = trunc i64 %sz_al to i16" ∈ allocCtorFnLines attr false ∧
    "  store i16 %b16, ptr %cs, align 2" ∈ allocCtorFnLines attr false := by
  simp [allocCtorFnLines]

/-- ILP32 `@lean_alloc_ctor` stays on `@malloc(i32)` with no 64-bit hosted runtime symbols. -/
theorem allocCtor_ilp32_uses_malloc32 (attr : String) :
    "  %o = call noalias ptr @malloc(i32 %b)" ∈ allocCtorFnLines attr true ∧
    "  %has_rt = icmp ne ptr @lean_native_rt_alloc_ctor, null" ∉ allocCtorFnLines attr true ∧
    "  %o = call ptr @lean_native_alloc_raw(i64 %sz_al)" ∉ allocCtorFnLines attr true := by
  refine ⟨by simp [allocCtorFnLines], ?_, ?_⟩
  · intro h
    simp only [allocCtorFnLines, ↓reduceIte, List.mem_cons] at h
    rcases h with h | h
    · have hc := congrArg (fun s => s.toList[0]?) h; simp [toString] at hc
    · revert h; decide
  · intro h
    simp only [allocCtorFnLines, ↓reduceIte, List.mem_cons] at h
    rcases h with h | h
    · have hc := congrArg (fun s => s.toList[0]?) h; simp [toString] at hc
    · revert h; decide

/-- `rcAdtLLVMLeafExpr?` exact characterization on `.allocCtor`: `tag ≤ 243` (`LeanMaxCtorTag`),
    `objs.length ≤ 255` (`< LEAN_MAX_CTOR_FIELDS`), `8 * scalars.length < 1024`
    (`LEAN_MAX_CTOR_SCALARS_SIZE`), and `slotLLVMType ty = "ptr"`. -/
theorem rcAdtLLVMLeafExpr_allocCtor_iff (ty : LNIRType) (tag : Nat) (objs scalars : List VarId) :
    rcAdtLLVMLeafExpr? ty (.allocCtor tag objs scalars) = none ↔
      tag ≤ 243 ∧ objs.length ≤ 255 ∧ 8 * scalars.length < 1024 ∧ slotLLVMType ty = "ptr" := by
  unfold rcAdtLLVMLeafExpr?
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  split
  · rename_i h
    exact ⟨fun _ => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩, fun _ => rfl⟩
  · rename_i h
    constructor
    · intro hEq; cases hEq
    · rintro ⟨h1, h2, h3, h4⟩
      exact absurd ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ h

/-- `rcAdtLLVMLeafExpr?` rejects `tag = 244` (`LeanPromise`, strictly above `LeanMaxCtorTag = 243`). -/
theorem rcAdtLLVMLeafExpr_rejects_tag_244 (ty : LNIRType) (objs scalars : List VarId) :
    rcAdtLLVMLeafExpr? ty (.allocCtor 244 objs scalars) = some "allocCtor" := by
  simp [rcAdtLLVMLeafExpr?]

/-- `rcAdtLLVMLeafExpr?` rejects `scalars.length = 128` (`8 * 128 = 1024`, violating strict
    `scalar_sz < LEAN_MAX_CTOR_SCALARS_SIZE` at `lean.h:837`). -/
theorem rcAdtLLVMLeafExpr_rejects_scalars_1024 (ty : LNIRType) (tag : Nat) (objs scalars : List VarId)
    (hlen : scalars.length = 128) :
    rcAdtLLVMLeafExpr? ty (.allocCtor tag objs scalars) = some "allocCtor" := by
  simp [rcAdtLLVMLeafExpr?, hlen]

/-- `rcAdtLLVMLeafExpr?` accepts the exact `lean_alloc_ctor` upper boundary (`tag = 243`,
    `objs.length ≤ 255`, `scalars.length ≤ 127` so `8 * scalars.length ≤ 1016 < 1024`). -/
theorem rcAdtLLVMLeafExpr_accepts_max_boundary (objs scalars : List VarId)
    (ho : objs.length ≤ 255) (hs : scalars.length ≤ 127) :
    rcAdtLLVMLeafExpr? .objPtr (.allocCtor 243 objs scalars) = none := by
  rw [rcAdtLLVMLeafExpr_allocCtor_iff]
  exact ⟨Nat.le_refl 243, ho, by omega, rfl⟩

/-- Freestanding embedded intrinsics emit none of the hosted allocator declarations or helper
    definitions (`hostedAllocExternDecls`, `@lean_native_alloc_raw`, `@lean_alloc_ctor`,
    `@lean_native_free_obj`). -/
theorem freestanding_no_hosted_alloc_decls (attr : String) :
    (∀ d ∈ hostedAllocExternDecls, d ∉ emitFreestandingIntrinsicLines) ∧
    s!"define weak_odr dso_local ptr @lean_native_alloc_raw(i64 %sz) {attr} \{" ∉
      emitFreestandingIntrinsicLines ∧
    s!"define weak_odr dso_local ptr @lean_alloc_ctor(i32 %tag, i32 %nobjs, i32 %ssz) {attr} \{" ∉
      emitFreestandingIntrinsicLines ∧
    s!"define weak_odr dso_local void @lean_native_free_obj(ptr %o) {attr} \{" ∉
      emitFreestandingIntrinsicLines := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    simp only [hostedAllocExternDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide
  · simp only [emitFreestandingIntrinsicLines, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      have hc := congrArg (fun s => s.toList[2]?) h <;> simp [toString] at hc
  · simp only [emitFreestandingIntrinsicLines, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      have hc := congrArg (fun s => s.toList[2]?) h <;> simp [toString] at hc
  · simp only [emitFreestandingIntrinsicLines, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      have hc := congrArg (fun s => s.toList[2]?) h <;> simp [toString] at hc

end LeanNative.Proofs.H3.HostedAllocBridge
