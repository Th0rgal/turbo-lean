import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Backend.LLVM
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.DecObjBaSetTagBridge

/-!
# H3.2 Slice 32 tests: `@lean_native_dec_obj` (`m_tag ≤ 243`), First-Class Hosted `ByteArray`, Cross-Type `setTag`

End-to-end coverage & killed mutants:
- LLVM IR emission: hosted `@lean_native_dec_obj` declares `extern_weak void @lean_dec_ref_cold(ptr)`,
  checks `icmp ule i8 %t8, 243` (`LeanMaxCtorTag`; `244` is `LeanPromise`), stores
  `store i32 1, ptr %o, align 4`, and delegates to `call void @lean_dec_ref_cold(ptr %o)`;
  freestanding embedded IR emits neither.
- Hosted first-class `ByteArray`: owned `ByteArray` parameter (even with scalar return and no heap ADT),
  `ByteArray` return (`idBa`, `mkBaOpt`), escaping `ByteArray` (`wrapBa`), and hosted `ByteArray`-param
  `pap` (direct and `abbrev` alias) + `boxedWrapperDeclsM`.
- Cross-type `setTag`: `lowerImpureStepPure` clears stale `activeCtor` to `none` instead of failing
  closed on `findSiblingCtor? cur cidx = none`, and a subsequent `sproj` on the cleared object fails closed.
- Killed mutants: freestanding embedded targets (`.thumbv6m`, `.thumbv8mMain`, `.riscv32imac`) reject
  boxed `ByteArray` params/returns and `ByteArray`-param `pap` wrappers; `FloatArray` stays rejected in
  Stage 1D; `@[export]` stays rejected; Stage 1B borrowed `ByteArray` slice (`baSlicePure`) keeps `.sarray .i8`.
-/

namespace LeanNative.Tests.H3DecObjBaSetTagTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.Backend.LLVM

/-! ## Fixtures -/

/-- Pure Stage 1B borrowed `ByteArray` slice (must stay `.sarray .i8`). -/
@[noinline] def baSlicePure (b : @& ByteArray) : USize := b.usize

/-- Hosted owned `ByteArray` parameter (consumed in `then`, `dec`'d in `else`!). -/
@[noinline] def ownedBaBranch (b : ByteArray) (flag : Bool) : Option ByteArray :=
  if flag then some b else none

/-- Hosted `ByteArray` identity (owned param + `ByteArray` return). -/
@[noinline] def idBa (b : ByteArray) : ByteArray := b

/-- Hosted `ByteArray` return from a Stage 1D `Option Nat`. -/
@[noinline] def mkBaOpt (o : Option Nat) : ByteArray :=
  match o with | some _ => ByteArray.empty | none => ByteArray.empty

/-- Hosted escaping `ByteArray` wrapped in `Option ByteArray`. -/
@[noinline] def wrapBa (b : ByteArray) : Option ByteArray := some b

/-- Hosted `ByteArray`-parameter `pap` target (both direct and `abbrev` alias). -/
abbrev S32Bytes := ByteArray
@[noinline] def s32BaTarget (b : @& ByteArray) (k : Nat) : Nat := b.size + k
@[noinline] def s32BaAliasTarget (b : @& S32Bytes) (k : Nat) : Nat := b.size + k
def s32PapBa (b : @& ByteArray) : Option (Nat → Nat) := some (s32BaTarget b)
def s32PapBaAlias (b : @& S32Bytes) : Option (Nat → Nat) := some (s32BaAliasTarget b)

/-- Negative fixtures: `FloatArray` and `@[export]` must stay rejected. -/
@[noinline] def s32FaOpt (a : @& FloatArray) (o : Option Nat) : Nat :=
  match o with | some n => n + a.size | none => 0
@[export lean_native_test_s32_ba_exp] def s32BaExp (b : ByteArray) : Nat := b.size

private def hasSub (hay needle : String) : Bool := (hay.splitOn needle).length > 1

private def ingestE (n : Name) (locals : Array Name := #[]) (arch : TargetArch := .x86_64) :
    CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d locals arch true true
  catch e => return .error (← e.toMessageData.toString)

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3DecObjBaSetTagTests: {msg}"

/-! ## Registered theorems -/

#guard [
    "llvm_hosted_declares_dec_ref_cold", "llvm_hosted_dec_obj_checks_tag_243",
    "llvm_hosted_dec_obj_restores_rc_one", "llvm_freestanding_no_dec_obj_or_cold",
    "setActiveCtorOpt_none_clears_both", "lowerSetTag_crossType_clears_activeCtor",
    "lowerSetTag_nonHeap_rejected", "baSlot_hosted_ret", "baSlot_embedded_ret_rejected",
    "baSlot_allowBoxed_false_ret_rejected", "aux_ba_ret_obj", "aux_ba_ret_arm64_obj",
    "aux_ba_param_still_false", "stage1DQualifies_ba_ret_vs_param"
  ].all fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.DecObjBaSetTagBridge." ++ n)

/-! ## LLVM IR emission checks (`@lean_native_dec_obj` `m_tag ≤ 243`, `store i32 1`, `@lean_dec_ref_cold`) -/

private def sampleDecl : LNIRDecl :=
  { name := "f", params := [{ id := 0, name := "x", ty := .i64 }], retTy := .i64,
    body := .ret 0, assurance := .tested }

private def sampleMod : LNIRModule :=
  { moduleName := "s32_probe", decls := [sampleDecl] }

#guard hasSub (emitLLVMOptimized sampleMod) "declare extern_weak void @lean_dec_ref_cold(ptr)"
#guard hasSub (emitLLVMOptimized sampleMod) "icmp ule i8 %t8, 243"
#guard !hasSub (emitLLVMOptimized sampleMod) "icmp ule i8 %t8, 244"
#guard hasSub (emitLLVMOptimized sampleMod) "store i32 1, ptr %o, align 4"
#guard hasSub (emitLLVMOptimized sampleMod) "call void @lean_dec_ref_cold(ptr %o)"
#guard hasSub (emitLLVMBaseline sampleMod) "icmp ule i8 %t8, 243"
#guard hasSub (emitLLVMBaseline sampleMod) "call void @lean_dec_ref_cold(ptr %o)"
#guard !hasSub (emitLLVMModule true sampleMod .thumbv6m none false true) "lean_dec_ref_cold"
#guard !hasSub (emitLLVMModule true sampleMod .thumbv6m none false true) "lean_native_dec_obj"

/-! ## Cross-type `setTag` pure lowering & fail-closed post-clear `sproj` -/

private def crossTypeSetTagOk : Bool :=
  let fv : FVarId := { name := `x }
  let ctx : RealBridgeCtx := {
    allowStage1DHeap := true
    ctorSiblings := [(``Option.some, 0, ``Option.none), (``Option.some, 1, ``Option.some)]
  }
  let st0 : RealBridgeState := {
    fvarMap := [(fv, 0)]
    varTypes := ({} : Std.TreeMap VarId LNIRType).insert 0 .objPtr
    activeCtor := [(0, ``Option.some)]
    nextVarId := 1
  }
  -- `cidx = 3` is out of range for `Option.some` (simulates cross-type `reset`/`reuse`).
  let code : Code .impure := .setTag fv 3 (.return fv) rfl
  match lowerImpureStepPure 8 ctx st0 (.inl code) with
  | .ok (_, stEnd) =>
    stEnd.getActiveCtor? 0 == none && stEnd.getExcluded 0 == []
  | .error _ => false

#guard crossTypeSetTagOk

private def crossTypeSetTagThenSprojRejected : Bool :=
  let fv : FVarId := { name := `x }
  let fvOut : FVarId := { name := `y }
  let ctx : RealBridgeCtx := {
    allowStage1DHeap := true
    ctorSiblings := [(``Option.some, 0, ``Option.none), (``Option.some, 1, ``Option.some)]
    ctorLayouts := [(``Option.some, { ctorName := ``Option.some, cidx := 1, objSlots := 1, usizeSlots := 0, scalarSlots := [(some 0, .i64)] })]
  }
  let st0 : RealBridgeState := {
    fvarMap := [(fv, 0)]
    varTypes := ({} : Std.TreeMap VarId LNIRType).insert 0 .objPtr
    activeCtor := [(0, ``Option.some)]
    nextVarId := 1
  }
  let sprojDecl : LetDecl .impure :=
    { fvarId := fvOut, binderName := `y, type := mkConst `UInt64, value := .sproj 0 0 fv }
  let code : Code .impure := .setTag fv 3 (.let sprojDecl (.return fvOut)) rfl
  match lowerImpureStepPure 16 ctx st0 (.inl code) with
  | .ok _ => false
  | .error _ => true

#guard crossTypeSetTagThenSprojRejected

/-! ## End-to-end hosted `ByteArray` & killed mutants -/

#eval show CoreM Unit from do
  -- Stage 1B pure borrowed slice preserved as `.sarray .i8`.
  match ← ingestE ``baSlicePure with
  | .ok (d, _) =>
    expect (d.params.head?.map (·.ty) == some (.sarray .i8))
      s!"baSlicePure must keep .sarray .i8: {repr (d.params.map (·.ty))}"
  | .error e => throwError "baSlicePure rejected: {e}"

  -- Hosted owned `ByteArray` param, `ByteArray` return, and escaping `ByteArray` all lower as boxed objects.
  for n in [``ownedBaBranch, ``idBa, ``mkBaOpt, ``wrapBa] do
    match ← ingestE n with
    | .ok (d, _) =>
      expect (d.params.all fun p => p.ty != .sarray .i8)
        s!"hosted {n} must keep ByteArray params boxed: {repr (d.params.map (·.ty))}"
    | .error e => throwError "hosted {n} unexpectedly rejected: {e}"

  -- Hosted `ByteArray`-param `pap` + `boxedWrapperDeclsM` succeed; embedded `.thumbv6m` rejects.
  for (n, target) in [(``s32PapBa, ``s32BaTarget), (``s32PapBaAlias, ``s32BaAliasTarget)] do
    match ← ingestE n #[target] with
    | .ok _ => pure ()
    | .error e => throwError "hosted {n} unexpectedly rejected: {e}"
    let ws ← boxedWrapperDeclsM #[n, target] #[] [] .x86_64
    expect (!ws.isEmpty) s!"hosted boxedWrapperDeclsM for {n} must emit wrapper"
    let embWrap : Except String (List LNIRDecl) ←
      try .ok <$> boxedWrapperDeclsM #[n, target] #[] [] .thumbv6m
      catch e => pure (.error (← e.toMessageData.toString))
    match embWrap with
    | .ok _ => throwError "embedded boxedWrapperDeclsM for {n} must stay rejected"
    | .error _ => pure ()

  -- Killed mutants: freestanding embedded targets reject hosted `ByteArray` owned/return lowering.
  for arch in [TargetArch.thumbv6m, .thumbv8mMain, .riscv32imac] do
    for n in [``ownedBaBranch, ``idBa, ``mkBaOpt, ``wrapBa] do
      match ← ingestE n #[] arch with
      | .ok _ => throwError "embedded {repr arch} {n} must stay rejected"
      | .error _ => pure ()

  -- Killed mutants: `FloatArray` in Stage 1D and `@[export]` stay rejected.
  match ← ingestE ``s32FaOpt with
  | .ok _ => throwError "s32FaOpt must stay rejected"
  | .error _ => pure ()
  match ← ingestE ``s32BaExp with
  | .ok _ => throwError "s32BaExp must stay rejected"
  | .error _ => pure ()

end LeanNative.Tests.H3DecObjBaSetTagTests
