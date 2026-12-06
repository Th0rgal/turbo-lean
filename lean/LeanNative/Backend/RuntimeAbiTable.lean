import LeanNative.IR.Types
import LeanNative.Runtime.MtStTasksRuntime
import LeanNative.Runtime.ClosureRuntime

/-!
# H3.4 (Slice 41, C5) Closed `RuntimeTable` ABI Registry for LLVM Emission

Single source of truth mapping every verified `lean_native_rt_*` shim from the closed
`RuntimeTable` families (`RtSym`, `ptrEqShim`, `IntSym`, `RnSym`, `CbSym`, `PanicSym`,
`ExprDataSym`, `panicNullaryShim`, `BaStrSym`, `StrExtSym`, `HostedIoFsSym`,
`WaveBContainersSym`, `MtStTasksSym`, and `ClosureRtSym.apply1..16` / `applyN` / `applyM`)
to its exact `AbiSig` and linkable C symbol (`lean_native_rt_*` in `lean_native_rt.c` or
`LEAN_EXPORT` `lean_apply_*` in `libleanshared.so`).

`LLVM.lean` uses this closed registry to:
1. Admit `lean_native_rt_*` calls strictly by verified symbol, target (hosted 64-bit CPU only),
   exact arity, and LLVM slot/return compatibility (C5);
2. Emit exact LLVM `declare` prototypes and argument/return coercions matching `lean_native_rt.c`
   and `libleanshared.so` (verified by `scripts/h3_runtime_sig_check.py`).
-/

namespace LeanNative.Backend

open LeanNative.IR
open LeanNative.Runtime

/-- One verified runtime shim ABI record derived from a closed `RuntimeTable` family. -/
structure RuntimeShimAbi where
  /-- The LNIR call symbol emitted by the bridge (e.g. `lean_native_rt_alloc_closure`). -/
  shim       : String
  /-- The linkable C symbol emitted in LLVM IR (either `shim` in `lean_native_rt.c`, or
      the direct `LEAN_EXPORT` `libleanshared.so` symbol for `lean_apply_*`). -/
  llvmCallee : String
  /-- Exact `lean.h` / `libleanshared.so` ABI signature checked by `h3_runtime_sig_check.py`. -/
  sig        : AbiSig
  deriving Repr, DecidableEq, Inhabited

/-- LLVM IR parameter type for a `RuntimeTable` `ArgMode` on hosted 64-bit targets. -/
def argModeLLVMType : ArgMode → String
  | .owned | .borrowed | .unique => "ptr"
  | .scalar .voidPtr => "ptr"
  | .scalar .bool => "i1"
  | .scalar .u8 => "i8"
  | .scalar .u16 => "i16"
  | .scalar .u32 | .scalar .uint => "i32"
  | .scalar .u64 | .scalar .usize => "i64"

/-- LLVM IR return type for a `RuntimeTable` `RetMode` on hosted 64-bit targets. -/
def retModeLLVMType : RetMode → String
  | .owned | .borrowed => "ptr"
  | .void => "void"
  | .scalar .voidPtr => "ptr"
  | .scalar .bool => "i1"
  | .scalar .u8 => "i8"
  | .scalar .u16 => "i16"
  | .scalar .u32 | .scalar .uint => "i32"
  | .scalar .u64 | .scalar .usize => "i64"

/-- Whether a `RetMode` returns a `ptr` value in LLVM IR. -/
def retModeIsPtr : RetMode → Bool
  | .owned | .borrowed | .scalar .voidPtr => true
  | _ => false

/-- Whether an `ArgMode` expects a `ptr` value in LLVM IR. -/
def argModeIsPtr : ArgMode → Bool
  | .owned | .borrowed | .unique | .scalar .voidPtr => true
  | _ => false

/-- Whether `target` supports the hosted 64-bit `libleanshared` / `lean_native_rt.c` ABI. -/
def targetSupportsHostedRuntimeTable (target : TargetArch) : Bool :=
  !target.isFreestandingEmbedded && !target.isILP32 &&
    target != .nvptx64 && target != .hybridCpuGpu

/-- Complete closed list of all verified `lean_native_rt_*` shims from the `RuntimeTable`
    families through Slice 40B, plus `ClosureRtSym` `apply_1..16` / `apply_n` / `apply_m`
    (which resolve directly to `LEAN_EXPORT` `lean_apply_*` in `libleanshared.so`). -/
def allRuntimeShimAbis : List RuntimeShimAbi :=
  (RtSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  [⟨ptrEqShim, ptrEqShim, ⟨[.borrowed, .borrowed], .scalar .u8⟩⟩] ++
  (IntSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (RnSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (CbSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (PanicSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (ExprDataSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  [⟨panicNullaryShim, panicNullaryShim, ⟨[.borrowed, .owned], .owned⟩⟩] ++
  (BaStrSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (StrExtSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (HostedIoFsSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (WaveBContainersSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (MtStTasksSym.all.map fun r => ⟨r.shim, r.shim, r.sig⟩) ++
  (ClosureRtSym.all.filterMap fun r =>
    match r with
    | .allocClosure | .closureSet | .closureGet => none
    | _ => some ⟨r.shim, r.sym, r.sig⟩)

/-- Closed target-gated lookup of a verified `lean_native_rt_*` runtime shim ABI (C5).
    Returns `none` on freestanding, ILP32, or GPU targets, and on any unknown symbol. -/
def lookupRuntimeShimAbi? (target : TargetArch) (shim : String) : Option RuntimeShimAbi :=
  if !targetSupportsHostedRuntimeTable target then none
  else allRuntimeShimAbis.find? (·.shim == shim)

/-- Whether an LNIR result slot type `ty` is compatible with a runtime shim's return mode. -/
def runtimeShimRetSlotOk (ty : LNIRType) (ret : RetMode) : Bool :=
  match ret with
  | .owned | .borrowed | .scalar .voidPtr =>
    match ty with
    | .objPtr | .taggedPtr | .sarray _ | .rawPtr _ | .storageMap => true
    | _ => false
  | .void =>
    match ty with
    | .unit | .i1 | .i8 | .i16 | .i32 | .i64 | .usize => true
    | _ => false
  | .scalar .bool | .scalar .u8 | .scalar .u16 | .scalar .u32 | .scalar .uint
  | .scalar .u64 | .scalar .usize =>
    match ty with
    | .unit | .i1 | .i8 | .i16 | .i32 | .i64 | .usize | .f32 | .f64 => true
    | _ => false

/-- Format the LLVM `declare` line for one verified `RuntimeShimAbi` entry. -/
def runtimeShimLLVMDecl (e : RuntimeShimAbi) : String :=
  let retStr := retModeLLVMType e.sig.ret
  let argStr := String.intercalate ", " (e.sig.args.map argModeLLVMType)
  s!"declare {retStr} @{e.llvmCallee}({argStr})"

/-- True iff `e.llvmCallee` is already declared by `hostedAllocExternDecls` in `LLVM.lean`. -/
def runtimeShimAlreadyDeclared (e : RuntimeShimAbi) : Bool :=
  e.llvmCallee == "lean_native_rt_alloc_ctor"

end LeanNative.Backend
