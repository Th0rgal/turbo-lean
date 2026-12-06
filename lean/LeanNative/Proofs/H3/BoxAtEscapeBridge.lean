import LeanNative.Proofs.RealLCNFBridgeProofs
import LeanNative.Proofs.H3.PtrEqBridge
import LeanNative.Backend.LLVM
import LeanNative.IR.BridgeHelpers.PtrEqFusion

/-!
# H3.2 Batch 2B (Slice 38): Box-at-Escape Nullary-Ctor Boxing & Real `.box`/`.unbox`

Kernel-checked specification & bridge invariants for Slice 38 (Conditions C1–C9):

* **C1 & C3 (raw binders, scalar classes, nullary bounds)**: `isBoxableNullaryCtor` excludes scalar
  nullaries (`Bool.false`, `Bool.true`, `Unit.unit`, `PUnit.unit`); `boxScalarClassOk` agrees
  identically with LLVM's `rcAdtBoxClassOk` (`boxScalarClassOk_iff_rcAdtBoxClassOk`), rejects
  heap-width boxes and `.i32` on ILP32 targets, and admits all 8 scalar classes on hosted 64-bit
  targets; `maxNullaryCidxBound` is `2^62` on 64-bit and `2^30` on ILP32.
* **C2 & C4 (box-at-escape & borrowed `.decRef b 1`)**: non-`rawImm` values (including
  `tagSmallWord` `Nat` literals and external `.fap` results) are never double-boxed
  (`escapeBoxOnePure_nonRawImm_noop`); `rawImm` escapes emit `.boxScalar` iff `boxScalarClassOk`
  holds and fail closed otherwise; borrowed (`@&`) `ptr`-ABI heap-width escapes record a post-call
  `.decRef b 1` while owned `ptr`-ABI, tagged-immediate, and scalar-ABI calls emit no `.decRef`.
* **C5 (type-aware `.unbox`)**: `isPtrSlotType` matches `slotLLVMType ty == "ptr"` identically
  (`isPtrSlotType_iff_slotLLVMType_ptr`).
* **C6 (`@lean_native_ctor_tag` NULL guard)**: `ctorTagFnLines` checks `icmp eq ptr %o, null` and
  returns `0` before inspecting bit 0 or reading `m_tag`.
* **C7 (`rcAdtLLVMLeafExpr?` narrowing)**: exact `iff` characterizations for `boxScalar` and
  `unboxScalar`, rejecting non-`ptr` dst/src and ILP32 heap-width/`.i32`, while direct
  `lean_native_box_u64`/`lean_native_unbox_u64` calls remain rejected.
* **C8 (`PtrEqFusion` heap-width `.box` rejection)**: `isHeapWidthBoxType` selects exactly
  `UInt64`/`USize`/`Float`/`Float32`, and `fuseTripleChecked?` rejects any operand in
  `heapBoxVars` while agreeing with `fuseTriple?` on non-heap-box operands.
* **C9 (bridge simulation)**: `wrapEscapeBox_sound`, `wrapBorrowedBoxDecs_sound`, and
  `lowerLocalCall_sound_borrowed_box_dec`.
-/

namespace LeanNative.Proofs.H3.BoxAtEscapeBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.IR.PtrEqFusion
open LeanNative.Backend.LLVM
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs

/-! ### C1, C3, C5: Slot predicates & scalar box class agreement -/

/-- C5: `isPtrSlotType` in `RealLCNFBridge` matches the LLVM backend's `slotLLVMType ty == "ptr"`
    identically on every `LNIRType`. -/
theorem isPtrSlotType_iff_slotLLVMType_ptr (ty : LNIRType) :
    isPtrSlotType ty = (slotLLVMType ty == "ptr") := by
  cases ty <;> rfl

/-- C3 + C7: the bridge's `boxScalarClassOk` and the LLVM gate's `rcAdtBoxClassOk` agree identically
    on every `(target, ty)` pair. -/
theorem boxScalarClassOk_iff_rcAdtBoxClassOk (target : TargetArch) (ty : LNIRType) :
    boxScalarClassOk target ty = rcAdtBoxClassOk target ty := by
  cases target <;> cases ty <;> rfl

/-- C1: `isBoxableNullaryCtor` excludes scalar-typed nullaries (`Bool`, `Unit`, `PUnit`) and
    includes heap-object nullaries (`List.nil`, `Option.none`). -/
theorem isBoxableNullaryCtor_excludes_scalars :
    isBoxableNullaryCtor ``Bool.false = false ∧
    isBoxableNullaryCtor ``Bool.true = false ∧
    isBoxableNullaryCtor ``Unit.unit = false ∧
    isBoxableNullaryCtor ``PUnit.unit = false ∧
    isBoxableNullaryCtor ``List.nil = true ∧
    isBoxableNullaryCtor ``Option.none = true := by
  decide

/-- C3: on ILP32 targets, `boxScalarClassOk` rejects `.i32` and all heap-width boxes
    (`.i64`/`.usize`/`.f64`/`.f32`) while admitting narrow tagged classes (`.i1`/`.i8`/`.i16`). -/
theorem boxScalarClassOk_ilp32_rejects_heap_and_i32 :
    ∀ t ∈ [TargetArch.wasm32, TargetArch.thumbv6m, TargetArch.thumbv8mMain, TargetArch.riscv32imac],
      (∀ ty ∈ [LNIRType.i32, .i64, .usize, .f64, .f32], boxScalarClassOk t ty = false) ∧
      (∀ ty ∈ [LNIRType.i1, .i8, .i16], boxScalarClassOk t ty = true) := by
  decide

/-- C3: on hosted 64-bit targets (`.x86_64`, `.arm64`), `boxScalarClassOk` admits all 8 scalar box
    classes and rejects pointer/unit types. -/
theorem boxScalarClassOk_hosted64_accepts_all_scalars :
    ∀ t ∈ [TargetArch.x86_64, TargetArch.arm64],
      (∀ ty ∈ [LNIRType.i1, .i8, .i16, .i32, .i64, .usize, .f64, .f32], boxScalarClassOk t ty = true) ∧
      (∀ ty ∈ [LNIRType.objPtr, .taggedPtr, .unit], boxScalarClassOk t ty = false) := by
  decide

/-- C3: `maxNullaryCidxBound` is `2^62` on 64-bit targets and `2^30` on ILP32 targets. -/
theorem maxNullaryCidxBound_spec :
    maxNullaryCidxBound .x86_64 = 2 ^ 62 ∧
    maxNullaryCidxBound .arm64 = 2 ^ 62 ∧
    maxNullaryCidxBound .wasm32 = 2 ^ 30 ∧
    maxNullaryCidxBound .thumbv6m = 2 ^ 30 := by
  decide

/-! ### C2 & C4: Escape boxing & borrowed `.decRef` invariants -/

/-- C2: a variable not in `st.rawImm` (e.g. a `tagSmallWord` `Nat` literal, external `.fap` result,
    or heap ctor) is NEVER double-boxed by `escapeBoxOnePure`. -/
theorem escapeBoxOnePure_nonRawImm_noop (ctx : RealBridgeCtx) (st : RealBridgeState) (v : VarId)
    (h : st.getRawImm? v = none) :
    escapeBoxOnePure ctx st v = .ok (v, none, st) := by
  simp [escapeBoxOnePure, h]

/-- C2 + C3: a `rawImm` variable with valid `boxScalarClassOk` allocates a fresh `.objPtr` box
    binding; an invalid class (e.g. heap-width on ILP32) fails closed. -/
theorem escapeBoxOnePure_rawImm_spec (ctx : RealBridgeCtx) (st : RealBridgeState) (v : VarId)
    (bty : LNIRType) (h : st.getRawImm? v = some bty) :
    (boxScalarClassOk ctx.arch bty = true →
      escapeBoxOnePure ctx st v =
        .ok ((st.freshVar .objPtr).1, some ((st.freshVar .objPtr).1, v, bty), (st.freshVar .objPtr).2)) ∧
    (boxScalarClassOk ctx.arch bty = false →
      ∃ msg, escapeBoxOnePure ctx st v = .error msg) := by
  constructor
  · intro hok; simp [escapeBoxOnePure, h, hok]
  · intro hbad; simp [escapeBoxOnePure, h, hbad]

/-- C4: a borrowed (`@&`) `ptr`-ABI argument `(true, true)` whose source is a heap-width `rawImm`
    binder allocates a fresh `.unit` release binder and records `(tmp, b)` in `borrowDecs` for
    immediate post-call `lean_native_dec_box [b]` (which lowers to `@lean_native_dec_obj(ptr %b, i64 1)`). -/
theorem escapeBoxCallArgsPure_borrowed_heap_records_dec (ctx : RealBridgeCtx) (st : RealBridgeState)
    (v : VarId) (bty : LNIRType)
    (hri : st.getRawImm? v = some bty)
    (hok : boxScalarClassOk ctx.arch bty = true)
    (hhb : isHeapBoxScalarTy bty = true) :
    escapeBoxCallArgsPure ctx st [v] [(true, true)] =
      .ok ([(st.freshVar .objPtr).1], [((st.freshVar .objPtr).1, v, bty)],
        [(((st.freshVar .objPtr).2.freshVar .unit).1, (st.freshVar .objPtr).1)],
        ((st.freshVar .objPtr).2.freshVar .unit).2) := by
  dsimp only [escapeBoxCallArgsPure, escapeBoxOnePure]
  rw [hri]
  dsimp only
  rw [hok]
  dsimp only [allocBorrowedBoxDec, Bind.bind, Except.bind, pure, Except.pure]
  simp [hhb]

/-- C4: an owned `ptr`-ABI argument `(true, false)` transfers ownership to the callee and records no
    post-call `.decRef` (`borrowDecs = []`). -/
theorem escapeBoxCallArgsPure_owned_no_dec (ctx : RealBridgeCtx) (st : RealBridgeState)
    (v : VarId) (bty : LNIRType)
    (hri : st.getRawImm? v = some bty)
    (hok : boxScalarClassOk ctx.arch bty = true) :
    escapeBoxCallArgsPure ctx st [v] [(true, false)] =
      .ok ([(st.freshVar .objPtr).1], [((st.freshVar .objPtr).1, v, bty)],
        [], (st.freshVar .objPtr).2) := by
  dsimp only [escapeBoxCallArgsPure, escapeBoxOnePure]
  rw [hri]
  dsimp only
  rw [hok]
  rfl

/-- C4: a borrowed `ptr`-ABI argument `(true, true)` on a tagged-immediate `rawImm` (`.i8` nullary
    ctor or `.erased`) needs no heap allocation and records no post-call `.decRef`. -/
theorem escapeBoxCallArgsPure_tagged_no_dec (ctx : RealBridgeCtx) (st : RealBridgeState)
    (v : VarId) (hri : st.getRawImm? v = some .i8) :
    escapeBoxCallArgsPure ctx st [v] [(true, true)] =
      .ok ([(st.freshVar .objPtr).1], [((st.freshVar .objPtr).1, v, .i8)],
        [], (st.freshVar .objPtr).2) := by
  have hok : boxScalarClassOk ctx.arch .i8 = true := rfl
  dsimp only [escapeBoxCallArgsPure, escapeBoxOnePure]
  rw [hri]
  dsimp only
  rw [hok]
  rfl

/-- C2: a scalar-ABI parameter `(false, isBor)` never boxes its argument and emits no `.decRef`. -/
theorem escapeBoxCallArgsPure_scalar_abi_noop (ctx : RealBridgeCtx) (st : RealBridgeState)
    (v : VarId) (isBor : Bool) :
    escapeBoxCallArgsPure ctx st [v] [(false, isBor)] = .ok ([v], [], [], st) := by
  simp [escapeBoxCallArgsPure, Functor.map, Except.map]

/-! ### C6: `@lean_native_ctor_tag` NULL guard -/

/-- C6: `ctorTagFnLines` guards against `NULL` (`icmp eq ptr %o, null → ret i64 0`) before
    inspecting the tagged-immediate bit or dereferencing `m_tag`. -/
theorem ctorTagFnLines_null_guard (attr : String) :
    "  %is_null = icmp eq ptr %o, null" ∈ ctorTagFnLines attr ∧
    "  br i1 %is_null, label %null_ret, label %nonnull" ∈ ctorTagFnLines attr ∧
    "null_ret:" ∈ ctorTagFnLines attr ∧
    "  ret i64 0" ∈ ctorTagFnLines attr := by
  simp [ctorTagFnLines]

/-! ### C7: Narrowed `rcAdtLLVMLeafExpr?` gate -/

/-- C7: exact characterization of `rcAdtLLVMLeafExpr?` on `.boxScalar`. -/
theorem rcAdtLLVMLeafExpr_boxScalar_iff (ty bty : LNIRType) (v : VarId)
    (vars : List (VarId × LNIRType)) (target : TargetArch) :
    rcAdtLLVMLeafExpr? ty (.boxScalar v bty) vars target = none ↔
      slotLLVMType ty = "ptr" ∧ rcAdtBoxClassOk target bty = true := by
  unfold rcAdtLLVMLeafExpr?
  dsimp only
  cases h1 : (slotLLVMType ty == "ptr") <;> cases h2 : rcAdtBoxClassOk target bty <;>
    simp [beq_iff_eq] at h1 ⊢ <;> simp [h1]

/-- C7: exact characterization of `rcAdtLLVMLeafExpr?` on `.unboxScalar`. -/
theorem rcAdtLLVMLeafExpr_unboxScalar_iff (ty bty : LNIRType) (v : VarId)
    (vars : List (VarId × LNIRType)) (target : TargetArch) :
    rcAdtLLVMLeafExpr? ty (.unboxScalar v bty) vars target = none ↔
      (∃ svTy, vars.lookup v = some svTy ∧ slotLLVMType svTy = "ptr") ∧
      slotLLVMType ty = "i64" ∧ rcAdtBoxClassOk target bty = true := by
  unfold rcAdtLLVMLeafExpr?
  dsimp only
  cases hl : vars.lookup v with
  | none => simp
  | some svTy =>
    dsimp only
    by_cases h1 : slotLLVMType svTy = "ptr" <;>
    by_cases h2 : slotLLVMType ty = "i64" <;>
    by_cases h3 : rcAdtBoxClassOk target bty = true <;>
    simp [h1, h2, h3]

/-- C5 + C7 mutant: `.unboxScalar` on a raw `i64` slot (non-`ptr`) is rejected by the LLVM gate. -/
theorem rcAdtLLVMLeafExpr_unboxScalar_i64_src_rejected (v : VarId) (bty : LNIRType)
    (target : TargetArch) :
    rcAdtLLVMLeafExpr? .i64 (.unboxScalar v bty) [(v, .i64)] target = some "unboxScalar" := by
  simp [rcAdtLLVMLeafExpr?, List.lookup, slotLLVMType]

/-- C7: direct calls to `lean_native_box_u64` / `lean_native_unbox_u64` stay rejected in
    `findUnsupportedRcAdtLLVMInCode`. -/
theorem findUnsupportedRcAdtLLVMInCode_direct_box_unbox_rejected
    (sigs : List (String × List LNIRType × LNIRType)) (vars : List (VarId × LNIRType))
    (target : TargetArch) (dst src : VarId) :
    findUnsupportedRcAdtLLVMInCode sigs vars target
        (.letBind dst .objPtr (.call "lean_native_box_u64" [src] .objPtr false) (.ret dst)) =
      some "lean_native_box_u64" ∧
    findUnsupportedRcAdtLLVMInCode sigs vars target
        (.letBind dst .i64 (.call "lean_native_unbox_u64" [src] .i64 false) (.ret dst)) =
      some "lean_native_unbox_u64" := by
  simp [findUnsupportedRcAdtLLVMInCode, findUnsupportedRcAdtLLVMInCodeAux]

/-! ### C8: `PtrEqFusion` heap-width `.box` rejection -/

/-- C8: `isHeapWidthBoxType` accepts exactly the four heap-boxed scalar types and rejects narrow
    tagged scalars and `Nat`. -/
theorem isHeapWidthBoxType_exact :
    isHeapWidthBoxType (mkConst ``UInt64) = true ∧
    isHeapWidthBoxType (mkConst ``USize) = true ∧
    isHeapWidthBoxType (mkConst ``Float) = true ∧
    isHeapWidthBoxType (mkConst ``Float32) = true ∧
    isHeapWidthBoxType (mkConst ``UInt8) = false ∧
    isHeapWidthBoxType (mkConst ``UInt16) = false ∧
    isHeapWidthBoxType (mkConst ``UInt32) = false ∧
    isHeapWidthBoxType (mkConst ``Bool) = false ∧
    isHeapWidthBoxType (mkConst ``Nat) = false := by
  decide

/-- C8: `fuseTripleChecked?` rejects any triple whose left operand is in `heapBoxVars`. -/
theorem fuseTripleChecked_rejects_heapBox_left (heapBoxVars : List FVarId)
    (d1 d2 d3 : LetDecl .impure) (k : Code .impure) (a : FVarId)
    (ha : ptrAddrOf? d1.value = some a) (hmem : heapBoxVars.contains a = true) :
    fuseTripleChecked? heapBoxVars d1 d2 d3 k = none := by
  unfold fuseTripleChecked?
  rw [ha]
  cases ptrAddrOf? d2.value with
  | none => rfl
  | some b =>
    have hm : a ∈ heapBoxVars := List.contains_iff_mem.mp hmem
    simp [hm]

/-- C8: `fuseTripleChecked?` rejects any triple whose right operand is in `heapBoxVars`. -/
theorem fuseTripleChecked_rejects_heapBox_right (heapBoxVars : List FVarId)
    (d1 d2 d3 : LetDecl .impure) (k : Code .impure) (b : FVarId)
    (hb : ptrAddrOf? d2.value = some b) (hmem : heapBoxVars.contains b = true) :
    fuseTripleChecked? heapBoxVars d1 d2 d3 k = none := by
  unfold fuseTripleChecked?
  rw [hb]
  cases ptrAddrOf? d1.value with
  | none => rfl
  | some a =>
    have hm : b ∈ heapBoxVars := List.contains_iff_mem.mp hmem
    simp [hm]

/-- C8: when neither operand is in `heapBoxVars`, `fuseTripleChecked?` agrees identically with
    `fuseTriple?`. -/
theorem fuseTripleChecked_agrees_nonbox (heapBoxVars : List FVarId)
    (d1 d2 d3 : LetDecl .impure) (k : Code .impure) (a b : FVarId)
    (ha : ptrAddrOf? d1.value = some a) (hb : ptrAddrOf? d2.value = some b)
    (hna : heapBoxVars.contains a = false) (hnb : heapBoxVars.contains b = false) :
    fuseTripleChecked? heapBoxVars d1 d2 d3 k = fuseTriple? d1 d2 d3 k := by
  have hma : a ∉ heapBoxVars := by simpa [List.contains_iff_mem] using hna
  have hmb : b ∉ heapBoxVars := by simpa [List.contains_iff_mem] using hnb
  simp [fuseTripleChecked?, ha, hb, hma, hmb]

/-! ### C9: Re-exported bridge simulation theorems -/

/-- C9: `wrapEscapeBox_sound` — escape-boxing a list of pointer-ABI variables preserves
    `BridgeStateInv`, earlier bindings, and exact evaluation semantics. -/
theorem wrapEscapeBox_bridge_sound (ctx : RealBridgeCtx) (fuel : Nat) (hst : HeapState) (tf : FuncTable)
    (vs : List VarId) (st st1 : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
    (vs' : List VarId) (bs : List (VarId × VarId × LNIRType)) (vals : List Val)
    (hinv : BridgeStateInv st lenv venv)
    (hlt : ∀ u ∈ vs, u < st.nextVarId)
    (hvl : evalVarList venv vs = .ok vals)
    (h : escapeBoxListPure ctx st vs = .ok (vs', bs, st1)) :
    ∃ venv1,
      BridgeStateInv st1 lenv venv1 ∧
      (∀ u, u < st.nextVarId → venv1 u = venv u) ∧
      (∀ u ∈ vs', u < st1.nextVarId) ∧
      evalVarList venv1 vs' = .ok vals ∧
      ∀ body, evalCode (fuel + 1) venv hst (wrapEscapeBoxPure bs body) tf = evalCode (fuel + 1) venv1 hst body tf :=
  wrapEscapeBox_sound ctx fuel hst tf vs st st1 lenv venv vs' bs vals hinv hlt hvl h

/-- C4 + C9: `lowerLocalCall_sound_borrowed_box_dec` — unconditional soundness of a local call
    WITH borrowed (`@&`) `ptr`-ABI heap-width `.box` escape release (`lean_native_dec_box`). -/
theorem lowerLocalCall_borrowed_box_dec_bridge_sound {tf : FuncTable} (fuel : Nat) (ctx : RealBridgeCtx)
    (ih : StepSimIH fuel ctx tf) (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
    (hst hst' : HeapState) (v : Val) (fvarId : Lean.FVarId) (binderName : Lean.Name)
    (declTy : Lean.Expr) (fn : Lean.Name) (args : Array (Lean.Compiler.LCNF.Arg .impure))
    (himp : Lean.Compiler.LCNF.Purity.impure = .impure) (k : Lean.Compiler.LCNF.Code .impure)
    (code : LNIRCode) (sym : String) (hinv : BridgeStateInv st lenv venv)
    (hloc : ctx.findLocalCallee? fn = some sym)
    (h_lower : lowerLocalCallStep fuel ctx st fvarId declTy fn args k sym = .ok (code, st'))
    (h_eval : evalStep (fuel + 1) ctx lenv hst
      (.inl (.let ⟨fvarId, binderName, declTy, .fap fn args himp⟩ k)) = .ok (v, hst'))
    (hrel : FuncsRel ctx lenv.funcs tf) :
    evalCode (fuel + 1) venv hst code tf = .ok (v, hst') :=
  lowerLocalCall_sound_borrowed_box_dec fuel ctx ih st st' lenv venv hst hst' v fvarId binderName
    declTy fn args himp k code sym hinv hloc h_lower h_eval hrel

/-! ### Non-vacuity witness on a real borrowed `Nat.add` + `ptrEqCallee` context -/

/-- Concrete hosted context carrying real borrowed `ptr`-ABI metadata for BOTH `Nat.add`
    (`[(true, true), (true, true)]`) and `ptrEqCallee` (`[(true, true), (true, true)]`). -/
def borrowedPtrEqWitnessCtx : RealBridgeCtx :=
  { paramTypeMap :=
      [ (⟨`s38_w_a⟩, .taggedPtr)
      , (⟨`s38_w_b⟩, .taggedPtr)
      , (⟨`s38_w_u⟩, .i64) ]
    allowStage1DHeap := true
    arch := .x86_64
    localCallees :=
      [ (``Nat.add, "lean_native_rt_nat_add")
      , (ptrEqCallee, ptrEqShim) ]
    calleeParamAbi :=
      [ (``Nat.add, [(true, true), (true, true)])
      , (ptrEqCallee, [(true, true), (true, true)]) ] }

/-- Concrete declaration calling borrowed `Nat.add` AND passing a heap-width `.box`ed `UInt64`
    to borrowed `ptrEqCallee`, exercising both borrowed `ptr`-ABI calls and C4 `lean_native_dec_box`. -/
def borrowedPtrEqWitnessDecl : Decl .impure :=
  let pa : Param .impure := ⟨⟨`s38_w_a⟩, `a, ImpureType.object, true⟩
  let pb : Param .impure := ⟨⟨`s38_w_b⟩, `b, ImpureType.object, true⟩
  let pu : Param .impure := ⟨⟨`s38_w_u⟩, `u, ImpureType.uint64, false⟩
  let lSum : LetDecl .impure :=
    ⟨⟨`s38_w_sum⟩, `s, ImpureType.object, .fap ``Nat.add #[.fvar ⟨`s38_w_a⟩, .fvar ⟨`s38_w_b⟩] rfl⟩
  let lBox : LetDecl .impure :=
    ⟨⟨`s38_w_box⟩, `bx, ImpureType.object, .box ImpureType.uint64 ⟨`s38_w_u⟩ rfl⟩
  let lEq : LetDecl .impure :=
    ⟨⟨`s38_w_eq⟩, `eq, ImpureType.uint8, .fap ptrEqCallee #[.fvar ⟨`s38_w_sum⟩, .fvar ⟨`s38_w_box⟩] rfl⟩
  { name := `s38_nonvacuous_borrowed
    levelParams := []
    type := ImpureType.uint8
    params := #[pa, pb, pu]
    value := .code (.let lSum (.let lBox (.let lEq (.return ⟨`s38_w_eq⟩))))
    safe := true
    recursive := false
    inlineAttr? := none }

private theorem findLocalCallee_witness (fn : Name) (sym : String)
    (h : borrowedPtrEqWitnessCtx.findLocalCallee? fn = some sym) :
    (fn = ``Nat.add ∧ sym = "lean_native_rt_nat_add") ∨ (fn = ptrEqCallee ∧ sym = ptrEqShim) := by
  unfold RealBridgeCtx.findLocalCallee? borrowedPtrEqWitnessCtx at h
  dsimp only [List.find?, Option.map] at h
  cases h1 : (``Nat.add == fn)
  · rw [h1] at h
    dsimp only at h
    cases h2 : (ptrEqCallee == fn)
    · rw [h2] at h
      exact nomatch h
    · rw [h2] at h
      injection h with hs
      exact Or.inr ⟨(beq_iff_eq.mp h2).symm, hs.symm⟩
  · rw [h1] at h
    injection h with hs
    exact Or.inl ⟨(beq_iff_eq.mp h1).symm, hs.symm⟩

private theorem borrowedPtrEqWitnessCtx_wf :
    NatBridge.NatCalleesWF borrowedPtrEqWitnessCtx ∧
    ArrayBridge.ArrCalleesWF borrowedPtrEqWitnessCtx ∧
    ClosureBridge.ClosureCalleesWF borrowedPtrEqWitnessCtx ∧
    StrBridge.StrCalleesWF borrowedPtrEqWitnessCtx ∧
    MixHashBridge.MixHashCalleesWF borrowedPtrEqWitnessCtx ∧
    PtrEqBridge.PtrEqCalleesWF borrowedPtrEqWitnessCtx := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fn sym hloc hsem
    rcases findLocalCallee_witness fn sym hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · decide
    · cases hsem
  · intro fn sym hloc hsem
    rcases findLocalCallee_witness fn sym hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hsem
  · intro fn sym hloc hsem
    rcases findLocalCallee_witness fn sym hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hsem
  · intro fn sym hloc hsem
    rcases findLocalCallee_witness fn sym hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hsem
  · intro fn sym hloc hsem
    rcases findLocalCallee_witness fn sym hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hsem
  · intro fn sym hloc hsem
    rcases findLocalCallee_witness fn sym hloc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hsem
    · decide

/-- Non-vacuity witness (Opus F1): a concrete hosted context with real borrowed `ptr`-ABI entries
    (`hasBorrowedPtrAbi = true`) for BOTH `Nat.add` and `ptrEqCallee` satisfies `NatCalleesWF ∧
    PtrEqCalleesWF`, lowers `borrowedPtrEqWitnessDecl` cleanly (emitting `lean_native_dec_box`),
    and instantiates `lowerRealLCNFDecl_sound_rt_ptrEq` directly. -/
theorem lowerRealLCNFDecl_sound_rt_ptrEq_nonvacuous_borrowed
    (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) :
    borrowedPtrEqWitnessCtx.hasBorrowedPtrAbi = true ∧
    NatBridge.NatCalleesWF borrowedPtrEqWitnessCtx ∧
    PtrEqBridge.PtrEqCalleesWF borrowedPtrEqWitnessCtx ∧
    ∃ d,
      lowerRealLCNFDecl 8 borrowedPtrEqWitnessCtx borrowedPtrEqWitnessDecl "s38_nonvacuous_borrowed" = .ok d ∧
      ∀ (args : List Val) (hst hst' : HeapState) (v : Val),
        evalRealLCNFDecl 8 borrowedPtrEqWitnessCtx borrowedPtrEqWitnessDecl args hst
            (PtrEqBridge.rtPtrCalleeSem? .x86_64 cfuel fns o) = .ok (v, hst') →
          evalDeclWith 8 (PtrEqBridge.rtPtrBridgeFuncTable .x86_64 cfuel fns o) d args hst = .ok (v, hst') := by
  rcases borrowedPtrEqWitnessCtx_wf with ⟨hn, ha, hc, hs, hm, hp⟩
  refine ⟨by decide, hn, hp, ?_⟩
  cases hl : lowerRealLCNFDecl 8 borrowedPtrEqWitnessCtx borrowedPtrEqWitnessDecl "s38_nonvacuous_borrowed" with
  | error e =>
    have hok : (lowerRealLCNFDecl 8 borrowedPtrEqWitnessCtx borrowedPtrEqWitnessDecl "s38_nonvacuous_borrowed").isOk = true := by
      decide
    rw [hl] at hok
    exact nomatch hok
  | ok d =>
    refine ⟨d, rfl, fun args hst hst' v h_eval => ?_⟩
    exact PtrEqBridge.lowerRealLCNFDecl_sound_rt_ptrEq 8 borrowedPtrEqWitnessCtx cfuel fns o
      hn ha hc hs hm hp borrowedPtrEqWitnessDecl args hst hst' v d "s38_nonvacuous_borrowed" hl h_eval

end LeanNative.Proofs.H3.BoxAtEscapeBridge
