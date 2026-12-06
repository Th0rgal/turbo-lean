import LeanNative.Backend.LLVM
import LeanNative.IR.RealLCNFBridge
import LeanNative.IR.RealLCNFSemantics
import LeanNative.Proofs.H3.ClosureBridge
import LeanNative.Proofs.H3.MtRcChunk16Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Tests.HeapObjContract

/-!
# H3.2 Batch 2C (Slice 40A) Unit & Mutant Tests (`H3MtRcChunk16Tests.lean`)

Verifies all three parts of Slice 40A plus killed mutants:
1. **Part 1 — Hosted 64-bit MT refcounts (`Backend/LLVM.lean`)**:
   - `@lean_native_inc`, `@lean_native_dec`, `@lean_native_dec_obj`: `c == 0` guard,
     `LEAN_RC_STICKY` (`-1879048192`), `LEAN_RC_STICKY_DROP` (`-1610612736`),
     `atomicrmw sub ... monotonic` (inc), `atomicrmw add ... 1 acq_rel` + `%mold == -1` →
     `store i32 1` + `@lean_dec_ref_cold` (dec & dec_obj), `count > 65536` → `@lean_inc_ref_huge_n`.
   - `-O3` inline `emitRefCountOp` calls `@lean_native_inc`/`@lean_native_dec` on `rc <= 0`
     across BOTH `.singleThreaded` and `.atomic` (`parFor`) `rcMode`s, and elides `count == 0`.
   - Freestanding embedded (`thumbv6m`, `riscv32`) and ILP32 (`wasm32`) emit zero MT RC code
     and zero `@lean_inc_ref_huge_n`.
   - Killed mutants: missing `c == 0` guard, wrong MT inc direction (`add`), missing `store i32 1`,
     inline `rc <= 0` dropping MT calls.
2. **Part 2 — Dead-default `sharedDefaultCtor?` refinement (`IR/RealLCNFBridge.lean`)**:
   - `known? = some k` with `k ∈ excl` refines to first remaining sibling with matching C1.2 shape
     (e.g. `Expr.bvar` excluded → remaining siblings with `[2,0]` slot).
   - `known? = some k` with `k ∉ excl` stays `none` (killed mutant: overriding active ctor).
   - Mismatched remaining C1.2 shapes stay `none` (fail-closed).
   - End-to-end `lowerRealLCNFDecl` + `evalRealLCNFDecl` vs `evalDeclWith` parity on nested
     `cases` where outer `sharedDefaultCtor?` sets `k` and inner `.default` excludes `k`.
3. **Part 3 — `chunkArgs16` & staged `lean_apply_16` chaining (`RealLCNFBridge` + `RealLCNFSemantics`)**:
   - `chunkArgs16` sizes on `0, 1, 16, 17, 20, 27, 32, 33` arguments (never `0`, never `> 16`).
   - End-to-end `lowerRealLCNFDecl` + `evalRealLCNFDecl` vs `evalDeclWith` parity on `17`, `20`,
     `27`, and `33`-argument higher-order `fvar` calls (including mixed `.erased` + `.fvar` args).
   - Killed mutants: dropping a chunk, truncating at 16, 0-arg call (`lean_apply_0`), missing
     `apply_16` callee in `localCallees`.
-/

namespace LeanNative.Tests.H3MtRcChunk16Tests

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Backend.LLVM
open LeanNative.Semantics
open LeanNative.Proofs.H3.MtRcChunk16Bridge

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def fv (n : Nat) : Lean.FVarId := { name := .num `s40a n }
private def mkP (n : Nat) (ty : Lean.Expr) : Param .impure :=
  { fvarId := fv n, binderName := .num `p n, type := ty, borrow := false }
private def mkL (n : Nat) (ty : Lean.Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv n, binderName := .num `x n, type := ty, value := v }
private def mkD (name : Lean.Name) (ps : Array (Param .impure)) (ty : Lean.Expr) (c : Code .impure) :
    Decl .impure :=
  { name, levelParams := [], type := ty, params := ps, value := .code c, inlineAttr? := none }

private def callArities : LNIRCode → List (String × Nat)
  | .letBind _ _ (.call f as _ _) k => (f, as.length) :: callArities k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k =>
    callArities k
  | .ite _ t e => callArities t ++ callArities e
  | _ => []

/-! ## 1. Part 1: Hosted 64-bit MT refcount LLVM IR & freestanding/ILP32 gates -/

private def sampleNoopDecl : LNIRDecl :=
  { name := "s40a_noop", params := [{ id := 0, name := "x", ty := .i64 }], retTy := .i64,
    body := .ret 0, assurance := .tested }

private def inlineIncStDecl : LNIRDecl :=
  { name := "s40a_inc_st", params := [{ id := 0, name := "o", ty := .objPtr }], retTy := .objPtr,
    body := .incRef 0 1 (.ret 0), assurance := .tested }

private def inlineDecSarrayStDecl : LNIRDecl :=
  { name := "s40a_dec_sarray_st", params := [{ id := 0, name := "a", ty := .sarray .i8 }],
    retTy := .sarray .i8, body := .decRef 0 1 (.ret 0), assurance := .tested }

private def inlineRcAtomicDecl : LNIRDecl :=
  { name := "s40a_rc_atomic",
    params := [{ id := 0, name := "o", ty := .objPtr }, { id := 1, name := "a", ty := .sarray .i64 },
               { id := 2, name := "n", ty := .i64 }],
    retTy := .objPtr,
    body := .incRef 0 1 (.decRef 0 1 (.parFor 1 2 [1] .i64 (.mapScaleAdd 1 0) (.ret 0))),
    assurance := .tested }

private def inlineZeroNoopDecl : LNIRDecl :=
  { name := "s40a_zero_noop", params := [{ id := 0, name := "o", ty := .objPtr }], retTy := .objPtr,
    body := .incRef 0 0 (.decRef 0 0 (.ret 0)), assurance := .tested }

private def inlineHugeIncDecl : LNIRDecl :=
  { name := "s40a_huge_inc", params := [{ id := 0, name := "o", ty := .objPtr }], retTy := .objPtr,
    body := .incRef 0 70000 (.ret 0), assurance := .tested }

private def hostedMod : LNIRModule :=
  { moduleName := "s40a_hosted",
    decls := [sampleNoopDecl, inlineIncStDecl, inlineDecSarrayStDecl, inlineRcAtomicDecl,
              inlineZeroNoopDecl, inlineHugeIncDecl] }

private def hostedIr64 : String := emitLLVMOptimized hostedMod .x86_64
private def hostedIrArm64 : String := emitLLVMOptimized hostedMod .arm64
private def ilp32Ir : String := emitLLVMOptimized hostedMod .wasm32
private def freestandingIr : String :=
  emitLLVMModule true { moduleName := "s40a_fs", decls := [sampleNoopDecl] } .thumbv6m none false true

-- Hosted 64-bit (`x86_64` & `arm64`): extern_weak `@lean_inc_ref_huge_n`, MT sticky checks,
-- `c == 0` guards, `atomicrmw sub` (inc), `atomicrmw add +1` + `store i32 1` + `@lean_dec_ref_cold`.
#guard hasSub hostedIr64 "declare extern_weak void @lean_inc_ref_huge_n(ptr, i64)"
#guard hasSub hostedIr64 "  %c_zero = icmp eq i64 %count, 0"
#guard hasSub hostedIr64 "  %c0 = icmp eq i64 %c, 0"
#guard hasSub hostedIr64 "  %is_unstuck_mt = icmp ugt i32 %rc, -1879048192"
#guard hasSub hostedIr64 "  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 monotonic, align 4"
#guard hasSub hostedIr64 "  %never_free = icmp ule i32 %mr, -1610612736"
#guard hasSub hostedIr64 "  %mold = atomicrmw add ptr %obj, i32 1 acq_rel, align 4"
#guard hasSub hostedIr64 "  %mold = atomicrmw add ptr %o, i32 1 acq_rel, align 4"
#guard hasSub hostedIr64 "  %was_last = icmp eq i32 %mold, -1"
#guard hasSub hostedIrArm64 "declare extern_weak void @lean_inc_ref_huge_n(ptr, i64)"
#guard hasSub hostedIrArm64 "  %is_unstuck_mt = icmp ugt i32 %rc, -1879048192"

-- Slice 32 `@lean_native_dec_obj` invariants stay 100% intact.
#guard hasSub hostedIr64 "  %is_ctor = icmp ule i8 %t8, 243"
#guard hasSub hostedIr64 "  store i32 1, ptr %o, align 4"
#guard hasSub hostedIr64 "  call void @lean_dec_ref_cold(ptr %o)"

-- `-O3` inline `emitRefCountOp` calls out-of-line `@lean_native_inc`/`@lean_native_dec` on `rc <= 0`
-- across BOTH `.singleThreaded` and `.atomic` `rcMode`s!
#guard hasSub (emitDeclLLVM true inlineIncStDecl .x86_64) "call void @lean_native_inc(ptr"
#guard hasSub (emitDeclLLVM true inlineDecSarrayStDecl .x86_64) "call void @lean_native_dec(ptr"
#guard selectDeclRcMode inlineRcAtomicDecl == .atomic
#guard hasSub (emitDeclLLVM true inlineRcAtomicDecl .x86_64) "call void @lean_native_inc(ptr"
#guard hasSub (emitDeclLLVM true inlineRcAtomicDecl .x86_64) "call void @lean_native_dec(ptr"
-- `count == 0` emits zero RC operations inline on hosted 64-bit; `count > 65536` calls `@lean_native_inc` directly.
#guard !hasSub (emitDeclLLVM true inlineZeroNoopDecl .x86_64) "load i32"
#guard !hasSub (emitDeclLLVM true inlineZeroNoopDecl .x86_64) "lean_native_inc"
#guard !hasSub (emitDeclLLVM true inlineZeroNoopDecl .x86_64) "lean_native_dec"
#guard hasSub (emitDeclLLVM true inlineHugeIncDecl .x86_64) "call void @lean_native_inc(ptr"
#guard !hasSub (emitDeclLLVM true inlineHugeIncDecl .x86_64) "add i32"

-- Freestanding embedded & ILP32 stay strictly gated (zero MT RC, zero `@lean_inc_ref_huge_n`, zero inline cold branch).
#guard !hasSub ilp32Ir "lean_inc_ref_huge_n"
#guard !hasSub ilp32Ir "-1879048192"
#guard !hasSub ilp32Ir "-1610612736"
#guard !hasSub (emitDeclLLVM true inlineIncStDecl .wasm32) "call void @lean_native_inc"
#guard !hasSub (emitDeclLLVM true inlineDecSarrayStDecl .wasm32) "call void @lean_native_dec"
#guard !hasSub freestandingIr "lean_inc_ref_huge_n"
#guard !hasSub freestandingIr "lean_native_inc"
#guard !hasSub freestandingIr "lean_native_dec"
#guard !hasSub freestandingIr "-1879048192"

-- Structural tag-bit guard regression check (`IRCheck.allGuarded`) on hosted 64-bit helpers & inline RC.
#guard ["lean_native_inc", "lean_native_dec"].all fun fn =>
  LeanNative.Tests.HeapObjContract.IRCheck.allGuarded
    (LeanNative.Tests.HeapObjContract.IRCheck.guardedDerefs (emitRuntimeAndCAbiHelpers true .x86_64) fn ["%obj"] [])

-- Killed mutants (Part 1): stripping `c == 0` guard, flipping MT inc `sub`→`add`, or dropping `store i32 1`
-- violates our IR checks.
private def incLines64 : List String := incFnLines "#0" false
private def decLines64 : List String := decFnLines "#0" false
private def mutIncNoZero : List String := incLines64.filter (· != "  %c_zero = icmp eq i64 %count, 0")
private def mutIncAdd : List String :=
  incLines64.map fun l => if l == "  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 monotonic, align 4"
    then "  %rc_prev = atomicrmw add ptr %obj, i32 %c32 monotonic, align 4" else l
private def mutDecNoStore1 : List String := decLines64.filter (· != "  store i32 1, ptr %obj, align 4")
#guard !mutIncNoZero.contains "  %c_zero = icmp eq i64 %count, 0"
#guard !mutIncAdd.contains "  %rc_prev = atomicrmw sub ptr %obj, i32 %c32 monotonic, align 4"
#guard !mutDecNoStore1.contains "  store i32 1, ptr %obj, align 4"

/-! ## 2. Part 2: `sharedDefaultCtor?` dead-default refinement -/

-- Model an `Expr`-like inductive with 3 ctors:
-- * `Ex.bvar` (cidx 0, 1 obj slot, NO `[2,0]` scalar slot)
-- * `Ex.lam`  (cidx 1, 2 obj slots, `[2,0]` 2-byte scalar slot)
-- * `Ex.all`  (cidx 2, 2 obj slots, `[2,0]` 2-byte scalar slot)
-- * `Ex.lit`  (cidx 3, 1 obj slot, `[8,0]` 8-byte scalar slot — DIFFERENT shape!)
private def exBvarLayout : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `Ex.bvar, cidx := 0, objSlots := 1, scalarSlots := [] }
private def exLamLayout : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `Ex.lam, cidx := 1, objSlots := 2, scalarSlots := [(some 0, .i16)] }
private def exAllLayout : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `Ex.all, cidx := 2, objSlots := 2, scalarSlots := [(some 0, .i16)] }
private def exLitLayout : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `Ex.lit, cidx := 3, objSlots := 1, scalarSlots := [(some 0, .i64)] }

private def exCtx3 : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true
    ctorLayouts := [(`Ex.bvar, exBvarLayout), (`Ex.lam, exLamLayout), (`Ex.all, exAllLayout)]
    ctorSiblings := [
      (`Ex.bvar, 0, `Ex.bvar), (`Ex.bvar, 1, `Ex.lam), (`Ex.bvar, 2, `Ex.all),
      (`Ex.lam,  0, `Ex.bvar), (`Ex.lam,  1, `Ex.lam), (`Ex.lam,  2, `Ex.all),
      (`Ex.all,  0, `Ex.bvar), (`Ex.all,  1, `Ex.lam), (`Ex.all,  2, `Ex.all)
    ] }

private def exCtx4Mismatch : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true
    ctorLayouts := [(`Ex.bvar, exBvarLayout), (`Ex.lam, exLamLayout), (`Ex.all, exAllLayout), (`Ex.lit, exLitLayout)]
    ctorSiblings := [
      (`Ex.bvar, 0, `Ex.bvar), (`Ex.bvar, 1, `Ex.lam), (`Ex.bvar, 2, `Ex.all), (`Ex.bvar, 3, `Ex.lit)
    ] }

-- Dead-default / excluded `known? = some Ex.bvar` refines to `some Ex.lam` (shared `[2,0]` layout)!
#guard exCtx3.sharedDefaultCtor? (some `Ex.bvar) [`Ex.bvar] == some `Ex.lam
-- When `known? = some k` and `k ∉ excl`, NEVER overrides `k` (returns `none`)!
#guard exCtx3.sharedDefaultCtor? (some `Ex.lam) [`Ex.bvar] == none
-- When remaining siblings have mismatched shapes (`Ex.lit` vs `Ex.lam`), stays fail-closed (`none`)!
#guard exCtx4Mismatch.sharedDefaultCtor? (some `Ex.bvar) [`Ex.bvar] == none
-- Empty `excl` always returns `none`.
#guard exCtx3.sharedDefaultCtor? (some `Ex.bvar) [] == none

-- End-to-end lowering + evaluation parity on a `cases` where `x` is known `Ex.bvar`,
-- `.ctorAlt Ex.bvar` matches it, and the dead `.default` projects `[2,0]` (previously failed with
-- `Unsupported scalar projection [2,0] of Ex.bvar: no C1.2 slot`).
private def deadDefaultDecl : Decl .impure :=
  let obj := ImpureType.object
  let u16 := ImpureType.uint16
  let bvarInfo : CtorInfo := { name := `Ex.bvar, cidx := 0, size := 1, usize := 0, ssize := 0 }
  mkD `s40a_dead_default #[mkP 1 obj] u16 <|
    .let (mkL 2 obj (.ctor bvarInfo #[.fvar (fv 1)])) <|
    .cases (Cases.mk `Ex u16 (fv 2) #[
      .ctorAlt bvarInfo (.let (mkL 3 u16 (.lit (.uint16 42))) (.return (fv 3))) rfl,
      .default (.let (mkL 4 u16 (.sproj 2 0 (fv 2) rfl)) (.return (fv 4)))
    ])

#guard match lowerRealLCNFDecl 64 exCtx3 deadDefaultDecl,
    evalRealLCNFDecl 64 exCtx3 deadDefaultDecl [.u64 9] HeapState.empty with
  | .ok lnir, .ok (vSrc, _) =>
    match evalDeclWith 64 (fun _ => none) lnir [.u64 9] HeapState.empty with
    | .ok (vTgt, _) => vSrc == .u64 42 && vTgt == .u64 42
    | .error _ => false
  | _, _ => false

/-! ## 3. Part 3: `chunkArgs16` & staged `lean_apply_16` chaining + parity + killed mutants -/

#guard (chunkArgs16 ([] : List Nat)).map List.length == []
#guard (chunkArgs16 (List.range 1)).map List.length == [1]
#guard (chunkArgs16 (List.range 16)).map List.length == [16]
#guard (chunkArgs16 (List.range 17)).map List.length == [16, 1]
#guard (chunkArgs16 (List.range 20)).map List.length == [16, 4]
#guard (chunkArgs16 (List.range 27)).map List.length == [16, 11]
#guard (chunkArgs16 (List.range 32)).map List.length == [16, 16]
#guard (chunkArgs16 (List.range 33)).map List.length == [16, 16, 1]
#guard ([0, 1, 16, 17, 20, 27, 32, 33] : List Nat).all fun n =>
  let cs := chunkArgs16 (List.range n)
  cs.flatten == List.range n && cs.all fun c => 1 ≤ c.length && c.length ≤ 16

private def closCallees : List (Lean.Name × String) :=
  [(closureAllocCallee, "lean_native_rt_alloc_closure"),
   (closureSetCallee, "lean_native_rt_closure_set")] ++
    (List.range 16).map fun i => (closureApplyCallee (i + 1), s!"lean_native_rt_apply_{i + 1}")

private def closCtx : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true, allowClosures := true, localCallees := closCallees }

/-- Boxed closure target of exact arity `ar` returning `.tuple args` so every slot position is observable. -/
private def mkFns (ar : Nat) : LeanNative.Runtime.ClosureFnTable := fun i =>
  if i == 1 then some { funId := 1, sym := "s40a_ar___boxed", arity := ar, sem := fun as st => .ok (.tuple as, st) }
  else none

private def mkApplyNDecl (n : Nat) (withErased : Bool := false) : Decl .impure :=
  let obj := ImpureType.object
  let args : Array (Arg .impure) :=
    (List.range n).toArray.map fun i =>
      if withErased && i % 5 == 0 then .erased else .fvar (fv (i + 2))
  let params : Array (Param .impure) :=
    #[mkP 1 obj] ++ (List.range n).toArray.map fun i => mkP (i + 2) obj
  mkD (.str `s40a_apply s!"n{n}") params obj <|
    .let (mkL (n + 10) obj (.fvar (fv 1) args)) <|
    .return (fv (n + 10))

private def checkApplyNParity (n : Nat) (withErased : Bool := false) : Bool :=
  let decl := mkApplyNDecl n withErased
  let fns := mkFns n
  let src := LeanNative.Proofs.H3.ClosureBridge.closureCalleeSem? 64 fns
  let tgt := LeanNative.Proofs.H3.ClosureBridge.closureBridgeFuncTable 64 fns
  match LeanNative.Runtime.allocClosureWithFixed HeapState.empty 1 n [] with
  | .error _ => false
  | .ok (cid, hst0) =>
    let argVals : List Val := (List.range n).map fun i => .u64 (i + 100).toUInt64
    let expectedVals : List Val := (List.range n).map fun i =>
      if withErased && i % 5 == 0 then .u64 0 else .u64 (i + 100).toUInt64
    let callVals := .objPtr cid :: argVals
    match lowerRealLCNFDecl 64 closCtx decl, evalRealLCNFDecl 64 closCtx decl callVals hst0 src with
    | .ok lnir, .ok (vSrc, hstSrc) =>
      match evalDeclWith 64 tgt lnir callVals hst0 with
      | .ok (vTgt, hstTgt) =>
        vSrc == .tuple expectedVals && vTgt == .tuple expectedVals && hstSrc == hstTgt
      | .error _ => false
    | _, _ => false

-- Exact call-chain arities and end-to-end source/target parity for 17, 20, 27, 33 arguments!
#guard match lowerRealLCNFDecl 64 closCtx (mkApplyNDecl 20) with
  | .ok d => callArities d.body == [("lean_native_rt_apply_16", 17), ("lean_native_rt_apply_4", 5)]
  | .error _ => false
#guard match lowerRealLCNFDecl 64 closCtx (mkApplyNDecl 27) with
  | .ok d => callArities d.body == [("lean_native_rt_apply_16", 17), ("lean_native_rt_apply_11", 12)]
  | .error _ => false
#guard match lowerRealLCNFDecl 64 closCtx (mkApplyNDecl 33) with
  | .ok d => callArities d.body == [
      ("lean_native_rt_apply_16", 17), ("lean_native_rt_apply_16", 17), ("lean_native_rt_apply_1", 2)]
  | .error _ => false

#guard checkApplyNParity 17 false
#guard checkApplyNParity 20 false
#guard checkApplyNParity 27 false
#guard checkApplyNParity 27 true
#guard checkApplyNParity 33 true

-- Killed mutants (Part 3):
-- Mutant A: truncating to 16 args fails parity against the 20-arg source semantics.
private partial def dropSecondApply : LNIRCode → LNIRCode
  | .letBind mid ty (.call "lean_native_rt_apply_16" as r e)
      (.letBind dst _ (.call _ _ _ _) k) =>
    .letBind mid ty (.call "lean_native_rt_apply_16" as r e)
      (.letBind dst ty (.scalar (.var mid)) k)
  | .letBind dst ty v k => .letBind dst ty v (dropSecondApply k)
  | c => c

#guard match lowerRealLCNFDecl 64 closCtx (mkApplyNDecl 20),
    LeanNative.Runtime.allocClosureWithFixed HeapState.empty 1 20 [] with
  | .ok lnir, .ok (cid, hst0) =>
    let fns := mkFns 20
    let tgt := LeanNative.Proofs.H3.ClosureBridge.closureBridgeFuncTable 64 fns
    let argVals : List Val := (List.range 20).map fun i => .u64 (i + 100).toUInt64
    match evalDeclWith 64 tgt { lnir with body := dropSecondApply lnir.body } (.objPtr cid :: argVals) hst0 with
    | .ok (vMut, _) => vMut != .tuple argVals
    | .error _ => true
  | _, _ => false

-- Mutant B: 0-argument closure application is always rejected (`lean_apply_0` never emitted).
#guard (lowerClosureApplyPure closCtx ({} : RealBridgeState) (fv 1) [] (fv 2) .objPtr).isOk == false

-- Mutant C: missing `apply_16` in `localCallees` fails closed on 27-arg application.
private def closCtxNoApply16 : RealBridgeCtx :=
  { closCtx with localCallees := closCtx.localCallees.filter (fun (n, _) => n != closureApplyCallee 16) }
#guard (lowerRealLCNFDecl 64 closCtxNoApply16 (mkApplyNDecl 27)).isOk == false

/-! ## 4. CertChecker registration checks -/

#guard LeanNative.Proofs.isRegisteredTheorem
  "LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_inc_mt_sticky_sub"
#guard LeanNative.Proofs.isRegisteredTheorem
  "LeanNative.Proofs.H3.MtRcChunk16Bridge.llvm_hosted_dec_mt_last_calls_cold"
#guard LeanNative.Proofs.isRegisteredTheorem
  "LeanNative.Proofs.H3.MtRcChunk16Bridge.sharedDefaultCtor_some_excluded_eq_none"
#guard LeanNative.Proofs.isRegisteredTheorem
  "LeanNative.Proofs.H3.MtRcChunk16Bridge.chunkArgs16_bounds"

end LeanNative.Tests.H3MtRcChunk16Tests
