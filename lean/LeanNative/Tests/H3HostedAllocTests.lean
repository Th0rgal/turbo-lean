import LeanNative.Backend.LLVM
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.HostedAllocBridge

/-!
# H3.2 Slice 36 tests: Protected-File Batch 2A (Hosted Allocator Unification)

Covers all 6 Quorum-approved invariants and killed mutants:
- All 12 `HostedAllocBridge` theorems registered in `CertChecker`.
- Hosted 64-bit LLVM IR (`.x86_64`, `.arm64`, optimized & baseline):
  - Declares `extern_weak` `@lean_native_rt_alloc_ctor(i32, i32, i32)`,
    `@lean_alloc_object(i64)`, and `@lean_free_object(ptr)`.
  - `@lean_native_alloc_raw` and `@lean_native_free_obj` structurally pair `@lean_alloc_object`
    and `@lean_free_object` (both non-null -> hosted, both null -> standalone, mismatch -> `@abort`).
  - `@lean_alloc_ctor` Priority 1 checks `@lean_free_object != null` before tail-calling
    `@lean_native_rt_alloc_ctor`; Priority 2 & 3 align size to 8 bytes, allocate via
    `@lean_native_alloc_raw`, zero the trailing 8-byte word when `align8(sz) > sz`, and store
    `m_cs_sz = trunc i64 %sz_al to i16`.
  - `@lean_native_ensure_exclusive_e1` / `_e8` allocate via `@lean_native_alloc_raw(i64 %bytes)`
    and explicitly store `m_cs_sz = 0` (`store i16 0, ptr %cs_ptr, align 2`).
  - `parFor` dot/non-dot `sarray` allocations use `@lean_native_alloc_raw(i64 ...)`.
  - Slice 32 `@lean_native_dec_obj` (`icmp ule i8 %t8, 243`) stays intact.
- ILP32 (`.wasm32`): stays on `@malloc(i32)` / `@free(ptr)` with no 64-bit hosted externs,
  while `mkEnsureExclFn` still zeroes `m_cs_sz`.
- Freestanding embedded (`.thumbv6m`, `.thumbv8mMain`, `.riscv32imac`): emits NONE of the hosted
  allocator declarations or helpers.
- `rcAdtLLVMLeafExpr?` boundary & killed-mutant tests (`tag ≤ 243`, `objs.length ≤ 255`,
  `8 * scalars.length < 1024`, `slotLLVMType ty = "ptr"`).
-/

namespace LeanNative.Tests.H3HostedAllocTests

open LeanNative.IR LeanNative.Backend.LLVM

private def hasSub (hay needle : String) : Bool := (hay.splitOn needle).length > 1

/-! ## Registered theorems -/

#guard [
    "hostedAlloc_extern_decls_exact",
    "allocRaw_checks_both_and_aborts_mismatch",
    "freeObj_64_checks_both_and_aborts_mismatch",
    "freeObj_ilp32_uses_free_only",
    "allocCtor_64_prio1_checks_free_object",
    "allocCtor_64_fallback_align8_zero_tail_and_cs_sz",
    "allocCtor_ilp32_uses_malloc32",
    "rcAdtLLVMLeafExpr_allocCtor_iff",
    "rcAdtLLVMLeafExpr_rejects_tag_244",
    "rcAdtLLVMLeafExpr_rejects_scalars_1024",
    "rcAdtLLVMLeafExpr_accepts_max_boundary",
    "freestanding_no_hosted_alloc_decls"
  ].all fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.HostedAllocBridge." ++ n)

/-! ## Sample modules for IR emission checks -/

private def sampleDecl : LNIRDecl :=
  { name := "f", params := [{ id := 0, name := "x", ty := .i64 }], retTy := .i64,
    body := .ret 0, assurance := .tested }

private def sampleMod : LNIRModule :=
  { moduleName := "s36_probe", decls := [sampleDecl] }

private def sarraySetDecl : LNIRDecl :=
  { name := "set_u8",
    params := [
      { id := 0, name := "a", ty := .sarray .i8 },
      { id := 1, name := "i", ty := .i64 },
      { id := 2, name := "v", ty := .i8 }
    ],
    retTy := .sarray .i8,
    body := .letBind 3 (.sarray .i8) (.sarraySet 0 1 2 .i8) (.ret 3),
    assurance := .tested }

private def parForDecl : LNIRDecl :=
  { name := "dot_f64",
    params := [
      { id := 0, name := "a", ty := .sarray .f64 },
      { id := 1, name := "b", ty := .sarray .f64 },
      { id := 2, name := "n", ty := .i64 }
    ],
    retTy := .sarray .f64,
    body := .parFor 3 2 [0, 1] .f64 .dotProduct (.ret 3),
    assurance := .tested }

private def heapMod : LNIRModule :=
  { moduleName := "s36_heap", decls := [sarraySetDecl, parForDecl] }

/-! ## Hosted 64-bit IR checks (`.x86_64`, `.arm64`, optimized & baseline) -/

private def irX64Opt : String := emitLLVMOptimized sampleMod
private def irX64Base : String := emitLLVMBaseline sampleMod
private def irArm64Opt : String := emitLLVMModule true sampleMod .arm64
private def irHeapX64 : String := emitLLVMOptimized heapMod
private def irHeapArm64 : String := emitLLVMModule true heapMod .arm64

-- Extern declarations (hosted 64-bit)
#guard hasSub irX64Opt "declare extern_weak ptr @lean_native_rt_alloc_ctor(i32, i32, i32)"
#guard hasSub irX64Opt "declare extern_weak ptr @lean_alloc_object(i64)"
#guard hasSub irX64Opt "declare extern_weak void @lean_free_object(ptr)"
#guard hasSub irX64Base "declare extern_weak ptr @lean_native_rt_alloc_ctor(i32, i32, i32)"
#guard hasSub irX64Base "declare extern_weak ptr @lean_alloc_object(i64)"
#guard hasSub irX64Base "declare extern_weak void @lean_free_object(ptr)"
#guard hasSub irArm64Opt "declare extern_weak ptr @lean_native_rt_alloc_ctor(i32, i32, i32)"
#guard hasSub irArm64Opt "declare extern_weak ptr @lean_alloc_object(i64)"
#guard hasSub irArm64Opt "declare extern_weak void @lean_free_object(ptr)"

-- Paired allocate/free symmetry in `@lean_native_alloc_raw` & `@lean_native_free_obj`
#guard hasSub irX64Opt "define weak_odr dso_local ptr @lean_native_alloc_raw(i64 %sz)"
#guard hasSub irX64Opt "  %has_alloc = icmp ne ptr @lean_alloc_object, null"
#guard hasSub irX64Opt "  %has_free = icmp ne ptr @lean_free_object, null"
#guard hasSub irX64Opt "  %both = and i1 %has_alloc, %has_free"
#guard hasSub irX64Opt "  %either = or i1 %has_alloc, %has_free"
#guard hasSub irX64Opt "  %ho = tail call ptr @lean_alloc_object(i64 %sz)"
#guard hasSub irX64Opt "  %mo = tail call noalias ptr @malloc(i64 %sz)"
#guard hasSub irX64Opt "  tail call void @lean_free_object(ptr %o)"
#guard hasSub irX64Opt "  tail call void @free(ptr %o)"
#guard hasSub irX64Opt "  call void @abort()"

-- `@lean_alloc_ctor`: Priority 1 guard + Priority 2/3 align8, zero-tail, m_cs_sz
#guard hasSub irX64Opt "  %has_rt = icmp ne ptr @lean_native_rt_alloc_ctor, null"
#guard hasSub irX64Opt "  %rto = tail call ptr @lean_native_rt_alloc_ctor(i32 %tag, i32 %nobjs, i32 %ssz)"
#guard hasSub irX64Opt "  %sz7 = add i64 %sz, 7"
#guard hasSub irX64Opt "  %sz_al = and i64 %sz7, -8"
#guard hasSub irX64Opt "  %o = call ptr @lean_native_alloc_raw(i64 %sz_al)"
#guard hasSub irX64Opt "  %need_zero = icmp ugt i64 %sz_al, %sz"
#guard hasSub irX64Opt "  %tail_off = sub i64 %sz_al, 8"
#guard hasSub irX64Opt "  store i64 0, ptr %tail_ptr, align 8"
#guard hasSub irX64Opt "  %b16 = trunc i64 %sz_al to i16"
#guard hasSub irX64Opt "  store i16 %b16, ptr %cs, align 2"

-- Slice 32 `@lean_native_dec_obj` remains bit-for-bit intact
#guard hasSub irX64Opt "icmp ule i8 %t8, 243"
#guard hasSub irX64Opt "store i32 1, ptr %o, align 4"
#guard hasSub irX64Opt "call void @lean_dec_ref_cold(ptr %o)"

-- `mkEnsureExclFn` (`@lean_native_ensure_exclusive_e1`) + `parFor` use `@lean_native_alloc_raw`
-- and `mkEnsureExclFn` explicitly zeroes `m_cs_sz` at offset 4.
#guard hasSub irHeapX64 "  %new_arr = call noalias ptr @lean_native_alloc_raw(i64 %total_bytes)"
#guard hasSub irHeapX64 "  store i16 0, ptr %cs_ptr, align 2"
#guard hasSub irHeapX64 "call noalias ptr @lean_native_alloc_raw(i64 32)"
#guard hasSub irHeapArm64 "  %new_arr = call noalias ptr @lean_native_alloc_raw(i64 %total_bytes)"
#guard hasSub irHeapArm64 "  store i16 0, ptr %cs_ptr, align 2"
#guard hasSub irHeapArm64 "call noalias ptr @lean_native_alloc_raw(i64 32)"

/-! ## ILP32 (`.wasm32`) stays on `@malloc(i32)` / `@free(ptr)` with no hosted 64-bit externs -/

private def irWasm : String := emitLLVMModule true heapMod .wasm32

#guard !hasSub irWasm "lean_native_rt_alloc_ctor"
#guard !hasSub irWasm "lean_alloc_object"
#guard !hasSub irWasm "lean_free_object"
#guard !hasSub irWasm "lean_native_alloc_raw"
#guard hasSub irWasm "  %o = call noalias ptr @malloc(i32 %b)"
#guard hasSub irWasm "  call void @free(ptr %o)"
#guard hasSub irWasm "  store i16 0, ptr %cs_ptr, align 2"

/-! ## Freestanding embedded targets emit NONE of the hosted allocator symbols -/

private def freestandingNoHostedAlloc (arch : TargetArch) : Bool :=
  let ir := emitLLVMModule true sampleMod arch none false true
  !(hasSub ir "lean_native_rt_alloc_ctor") &&
  !(hasSub ir "lean_alloc_object") &&
  !(hasSub ir "lean_free_object") &&
  !(hasSub ir "lean_native_alloc_raw") &&
  !(hasSub ir "lean_native_free_obj") &&
  !(hasSub ir "lean_alloc_ctor") &&
  !(hasSub ir "lean_dec_ref_cold") &&
  !(hasSub ir "lean_native_dec_obj")

#guard freestandingNoHostedAlloc .thumbv6m
#guard freestandingNoHostedAlloc .thumbv8mMain
#guard freestandingNoHostedAlloc .riscv32imac

/-! ## `rcAdtLLVMLeafExpr?` boundary & killed-mutant tests (Opus Condition 3) -/

#guard rcAdtLLVMLeafExpr? .objPtr (.allocCtor 0 [] []) == none
#guard rcAdtLLVMLeafExpr? .objPtr (.allocCtor 243 (List.replicate 255 0) (List.replicate 127 0)) == none
#guard rcAdtLLVMLeafExpr? .objPtr (.allocCtor 244 [] []) == some "allocCtor"
#guard rcAdtLLVMLeafExpr? .objPtr (.allocCtor 245 [] []) == some "allocCtor"
#guard rcAdtLLVMLeafExpr? .objPtr (.allocCtor 0 (List.replicate 256 0) []) == some "allocCtor"
#guard rcAdtLLVMLeafExpr? .objPtr (.allocCtor 0 [] (List.replicate 128 0)) == some "allocCtor"
#guard rcAdtLLVMLeafExpr? .i64 (.allocCtor 0 [] []) == some "allocCtor"

end LeanNative.Tests.H3HostedAllocTests
