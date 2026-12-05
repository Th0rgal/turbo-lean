import LeanNative.IR.Bridge
import LeanNative.Proofs.H3.ClosureSig

/-!
# H3.2-BA-SIG: Stage 1D `ByteArray` parameters as boxed `.objPtr`

On a hosted target, a Stage 1D declaration (`allowBoxed`) may take a `ByteArray` parameter: the
slot is classified `some false` (`stage1DByteArrayParamSlot`, `stage1DSigSlotClass`,
`auxDeclSlotClass`), and `recoverParamType` keeps the boxed `.objPtr`/`.taggedPtr` instead of the
`.sarray .i8` slice. A `ByteArray` return, a freestanding embedded target and `allowBoxed = false`
keep the previous behaviour; `FloatArray` (`.sarray .f64`) is untouched.

The boxed parameter is a `LeanScalarArray` (`m_tag = 248`), which `@lean_native_dec_obj` would
release as a constructor object (reading `m_other` as the field count), so the declaration must
never own it: `baParamAdmit` requires `@&`, and `baBorrowOnly` rejects any `inc`/`dec`/`del`,
escaping `let` value, `oset`, `return` or `jmp` of a tracked binder.
-/

namespace LeanNative.Proofs.H3.BaSigBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge

/-! ### Slot classification -/

/-- Backward equivalence: without `allowBoxed` the slot is never a `ByteArray` slot. -/
theorem baSlot_not_allowBoxed (arch : TargetArch) (dom : Expr) (isRet : Bool) :
    stage1DByteArrayParamSlot arch dom false isRet = false := by
  simp [stage1DByteArrayParamSlot]

/-- A freestanding embedded target keeps its `.sarray .i8` slice. -/
theorem baSlot_embedded (arch : TargetArch) (dom : Expr) (allowBoxed isRet : Bool)
    (h : arch.isFreestandingEmbedded = true) :
    stage1DByteArrayParamSlot arch dom allowBoxed isRet = false := by
  simp [stage1DByteArrayParamSlot, h]

/-- On freestanding embedded targets, a `ByteArray` return is never admitted as a boxed slot. -/
theorem baSlot_ret (arch : TargetArch) (dom : Expr) (allowBoxed : Bool)
    (h : arch.isFreestandingEmbedded = true) :
    stage1DByteArrayParamSlot arch dom allowBoxed true = false := by
  simp [stage1DByteArrayParamSlot, h]

theorem baSlot_embedded_targets (dom : Expr) (allowBoxed isRet : Bool) :
    stage1DByteArrayParamSlot .thumbv6m dom allowBoxed isRet = false ∧
      stage1DByteArrayParamSlot .thumbv8mMain dom allowBoxed isRet = false ∧
      stage1DByteArrayParamSlot .riscv32imac dom allowBoxed isRet = false :=
  ⟨baSlot_embedded _ _ _ _ rfl, baSlot_embedded _ _ _ _ rfl, baSlot_embedded _ _ _ _ rfl⟩

/-- Only `ByteArray`: `FloatArray` and every other constant is not a `ByteArray` slot. -/
theorem baSlot_floatArray (arch : TargetArch) (allowBoxed isRet : Bool) :
    stage1DByteArrayParamSlot arch (.const ``FloatArray []) allowBoxed isRet = false := by
  simp [stage1DByteArrayParamSlot, Expr.consumeMData, Expr.isConstOf]

/-- The positive case: a hosted `ByteArray` parameter under `allowBoxed`. -/
theorem baSlot_hosted_param :
    stage1DByteArrayParamSlot .x86_64 (.const ``ByteArray []) true false = true ∧
      stage1DByteArrayParamSlot .arm64 (.const ``ByteArray []) true false = true := by
  simp [stage1DByteArrayParamSlot, Expr.consumeMData, Expr.isConstOf, TargetArch.isFreestandingEmbedded]

/-- The kernel classifier's `ByteArray` branch fires only under `allowBoxed`, off-embedded:
    `stage1DSigSlotClass … (allowBoxed := false)` is the Slice 26 classifier. -/
theorem sigSlotClass_ba_branch_gated (arch : TargetArch) (dom : Expr) (isRet : Bool) :
    stage1DByteArrayParamSlot arch dom false isRet = false ∧
      (arch.isFreestandingEmbedded = true → stage1DByteArrayParamSlot arch dom true isRet = false) :=
  ⟨baSlot_not_allowBoxed arch dom isRet, fun h => baSlot_embedded arch dom true isRet h⟩

/-- Off the H3.2-PROP-SIG (Slice 28) proposition parameter branch, the only deviation from the
    Slice 21 slot classifier with `allowBoxed` (and no closures) on a closed slot is the hosted
    `ByteArray` branch (`some false` on params, `some true` on returns): wherever Slice 21
    classified the slot the classes coincide, and where it rejected it the slot is `some isRet`
    exactly on that branch. -/
theorem slot_class_ba_only_deviation (env : Environment) (arch : TargetArch) (dom : Expr) (isRet : Bool)
    (hc : dom.hasLooseBVars = false) (hp : stage1DPropParamSlot env dom true isRet = false)
    (hndec : dom.consumeMData.isAppOfArity ``Decidable 1 = false) :
    stage1DSigSlotClass env arch dom false true isRet =
      (match ClosureSig.stage1DSigSlotClassS21 env arch dom false true with
        | some h => some h
        | none => if stage1DByteArrayParamSlot arch dom true isRet then some isRet else none) := by
  simp only [stage1DSigSlotClass, ClosureSig.stage1DSigSlotClassS21, hc, hp, hndec]
  repeat' split <;> simp_all

/-- A slot under binders (loose bound variables), off the H3.2-PROP-SIG (Slice 28) proposition
    parameter and H3.2-SIG-C12 (Slice 34) loose-scalar branches, is classified as in Slice 21. -/
theorem slot_class_loose_unchanged (env : Environment) (arch : TargetArch) (dom : Expr) (c b isRet : Bool)
    (hl : dom.hasLooseBVars = true) (hp : stage1DPropParamSlot env dom b isRet = false)
    (hlsc : stage1DLooseScalarSlot env arch dom b = false) :
    stage1DSigSlotClass env arch dom c b isRet =
      (if b && (isBoxedSigSlotExpr env dom || (c && isKnownClosureSigSlotExpr env dom)) then some true
       else none) := by
  simp [stage1DSigSlotClass, hl, hp, hlsc]

/-! ### `recoverParamType`

`LNIRType`'s derived `BEq` does not reduce in the kernel, so the statements take the boxed check
`isBoxed raw` (`raw == .objPtr || raw == .taggedPtr`) of `recoverParamType` as a hypothesis. -/

/-- The boxed check of `recoverParamType` and `isStage1DBaParam`. -/
abbrev isBoxed (raw : LNIRType) : Bool := raw == .objPtr || raw == .taggedPtr

/-- Backward equivalence: outside Stage 1D the `ByteArray` slice is recovered as before. -/
theorem recover_ba_not_stage1D (raw : LNIRType) (emb : Bool) (h : isBoxed raw = true) :
    recoverParamType false raw (some (.sarray .i8)) emb = .sarray .i8 := by
  simp_all [recoverParamType]

/-- Backward equivalence: an embedded Stage 1D declaration keeps the slice. -/
theorem recover_ba_embedded (raw : LNIRType) (h : isBoxed raw = true) :
    recoverParamType true raw (some (.sarray .i8)) true = .sarray .i8 := by
  simp_all [recoverParamType]

/-- A hosted Stage 1D declaration keeps the boxed object. -/
theorem recover_ba_stage1D_hosted (raw : LNIRType) (h : isBoxed raw = true) :
    recoverParamType true raw (some (.sarray .i8)) false = raw := by
  simp_all [recoverParamType]

/-- `FloatArray` is untouched: always the `.sarray .f64` slice. -/
theorem recover_floatArray (st emb : Bool) (raw : LNIRType) (h : isBoxed raw = true) :
    recoverParamType st raw (some (.sarray .f64)) emb = .sarray .f64 := by
  simp_all [recoverParamType]

/-- Stage 1B preservation: a non-boxed parameter (e.g. the `.sarray .i8` slice) is unchanged. -/
theorem recover_unboxed_kept (st emb : Bool) (raw : LNIRType) (env? : Option LNIRType)
    (h : isBoxed raw = false) : recoverParamType st raw env? emb = raw := by
  simp_all [recoverParamType]

/-! ### `auxDeclSlotClass` -/

/-- The aux classifier admits a `ByteArray` parameter only with an `obj`/`tobj` impure type. -/
theorem aux_ba_param_obj (env : Environment) (allowClosures : Bool) :
    auxDeclSlotClass env .x86_64 allowClosures (.const ``ByteArray []) (.const `obj []) = some false := by
  simp [auxDeclSlotClass, stage1DByteArrayParamSlot, isImpureClosureObjType, Expr.consumeMData,
    Expr.isConstOf, TargetArch.isFreestandingEmbedded]

/-- With a non-object impure type the `ByteArray` branch does not fire. -/
theorem aux_ba_branch_needs_obj (arch : TargetArch) (monoTy : Expr) (isRet : Bool) (impTy : Expr)
    (h : isImpureClosureObjType impTy = false) :
    (stage1DByteArrayParamSlot arch monoTy true isRet && isImpureClosureObjType impTy) = false := by
  simp [h]

/-- On freestanding embedded targets, a `ByteArray` return never takes the boxed branch of the aux classifier. -/
theorem aux_ba_branch_not_ret (arch : TargetArch) (monoTy impTy : Expr)
    (h : arch.isFreestandingEmbedded = true) :
    (stage1DByteArrayParamSlot arch monoTy true true && isImpureClosureObjType impTy) = false := by
  simp [stage1DByteArrayParamSlot, h]

/-! ### Ownership gate -/

/-- An owned (`borrow = false`) boxed `ByteArray` parameter is rejected. -/
theorem baParamAdmit_owned_rejected (pTy : LNIRType) (envTy? : Option LNIRType)
    (h : isBoxed pTy = true) (he : (envTy? == some (.sarray .i8)) = true) :
    baParamAdmit pTy envTy? false = false := by
  simp only [isBoxed] at h
  simp [baParamAdmit, isStage1DBaParam, h, he]

/-- A borrowed boxed `ByteArray` parameter is admitted. -/
theorem baParamAdmit_borrowed (pTy : LNIRType) (env? : Option LNIRType) :
    baParamAdmit pTy env? true = true := by
  simp [baParamAdmit]

/-- Stage 1B preservation: a non-boxed parameter (the `.sarray .i8` slice) is never a boxed
    `ByteArray` parameter, and is admitted owned or borrowed. -/
theorem baParam_unboxed (pTy : LNIRType) (env? : Option LNIRType) (b : Bool) (h : isBoxed pTy = false) :
    isStage1DBaParam pTy env? = false ∧ baParamAdmit pTy env? b = true := by
  simp_all [isStage1DBaParam, baParamAdmit]

/-- Without a kernel/mono `ByteArray` (`FloatArray`, no type) it is never a boxed `ByteArray`
    parameter, so ownership is not constrained. -/
theorem baParam_not_ba (pTy : LNIRType) (envTy? : Option LNIRType) (b : Bool)
    (he : (envTy? == some (.sarray .i8)) = false) :
    isStage1DBaParam pTy envTy? = false ∧ baParamAdmit pTy envTy? b = true := by
  simp_all [isStage1DBaParam, baParamAdmit]

theorem baParam_none (pTy : LNIRType) : isStage1DBaParam pTy none = false := by
  simp [isStage1DBaParam]

/-- A tracked binder that is released (`dec`) is rejected, at any fuel. -/
theorem baBorrowOnly_dec_rejected (baFn : Name → Bool) (fuel : Nat) (xs : FVarIdSet) (x : FVarId)
    (n : Nat) (c p : Bool) (o : Option Nat) (k : Code .impure) (hx : xs.contains x = true) :
    baBorrowOnly baFn fuel xs (.dec x n c p o k) = false := by
  cases fuel <;> simp [baBorrowOnly, hx]

/-- A tracked binder that is retained (`inc`, i.e. consumed by an owned slot) is rejected. -/
theorem baBorrowOnly_inc_rejected (baFn : Name → Bool) (fuel : Nat) (xs : FVarIdSet) (x : FVarId)
    (n : Nat) (c p : Bool) (k : Code .impure) (hx : xs.contains x = true) :
    baBorrowOnly baFn fuel xs (.inc x n c p k) = false := by
  cases fuel <;> simp [baBorrowOnly, hx]

/-- A tracked binder that is returned is rejected. -/
theorem baBorrowOnly_return_rejected (baFn : Name → Bool) (fuel : Nat) (xs : FVarIdSet) (x : FVarId)
    (hx : xs.contains x = true) : baBorrowOnly baFn fuel xs (.return x) = false := by
  cases fuel <;> simp [baBorrowOnly, hx]

/-- A tracked binder stored in a constructor (`Prod.mk b n`) escapes. -/
theorem baEscapes_ctor (xs : FVarIdSet) (i : CtorInfo) (x : FVarId) (args : Array (Arg .impure))
    (hx : xs.contains x = true) : baLetValueEscapes xs (.ctor i (args.push (.fvar x))) = true := by
  simp [baLetValueEscapes, baArgHits, hx]

/-- A tracked binder captured by a partial application escapes. -/
theorem baEscapes_pap (xs : FVarIdSet) (fn : Name) (x : FVarId) (args : Array (Arg .impure))
    (hx : xs.contains x = true) : baLetValueEscapes xs (.pap fn (args.push (.fvar x))) = true := by
  simp [baLetValueEscapes, baArgHits, hx]

/-- A tracked binder aliased or applied as a closure escapes. -/
theorem baEscapes_fvar (xs : FVarIdSet) (x : FVarId) (args : Array (Arg .impure))
    (hx : xs.contains x = true) : baLetValueEscapes xs (.fvar x args) = true := by
  simp [baLetValueEscapes, hx]

/-- A full application is not an escape by itself (the RC pass adds an `inc` for an owned slot). -/
theorem baEscapes_fap (xs : FVarIdSet) (fn : Name) (args : Array (Arg .impure)) :
    baLetValueEscapes xs (.fap fn args) = false := by
  simp [baLetValueEscapes]

/-- An owned `ByteArray` produced by a callee is tracked once a parameter is. -/
theorem baTrackLet_fap (baFn : Name → Bool) (xs : FVarIdSet) (d : LetDecl .impure) (fn : Name)
    (args : Array (Arg .impure)) (hv : d.value = .fap fn args) (hne : xs.isEmpty = false)
    (hf : baFn fn = true) : baTrackLet baFn xs d = xs.insert d.fvarId := by
  simp [baTrackLet, hv, hne, hf]

/-- Running out of fuel rejects. -/
theorem baBorrowOnly_zero (baFn : Name → Bool) (xs : FVarIdSet) (c : Code .impure) :
    baBorrowOnly baFn 0 xs c = false := by
  simp [baBorrowOnly]

/-! ### Fail-closed callee results (`exprMayContainBa`, `calleeMayReturnBaM`)

A callee result is tracked unless its type positively cannot be or contain a `ByteArray`. -/

/-- Running out of fuel answers "may contain a `ByteArray`". -/
theorem baMay_zero (env : Environment) (visited : List Expr) (e : Expr) :
    exprMayContainBa env 0 visited e = true := by
  simp [exprMayContainBa]

/-- `ByteArray` itself (at any universe list) may contain a `ByteArray`. -/
theorem baMay_byteArray (env : Environment) (fuel : Nat) (visited : List Expr) (us : List Level) :
    exprMayContainBa env (fuel + 1) visited (.const ``ByteArray us) = true := by
  simp [exprMayContainBa, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.getAppFn]

/-- A polymorphic `lcAny` result (e.g. `borrowId._redArg : lcAny → lcAny`) fails closed. -/
theorem baMay_lcAny (env : Environment) (fuel : Nat) (visited : List Expr) (us : List Level) :
    exprMayContainBa env (fuel + 1) visited (.const ``lcAny us) = true := by
  simp [exprMayContainBa, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.getAppFn]

/-- An erased (`lcErased`) result fails closed. -/
theorem baMay_lcErased (env : Environment) (fuel : Nat) (visited : List Expr) (us : List Level) :
    exprMayContainBa env (fuel + 1) visited (.const ``lcErased us) = true := by
  simp [exprMayContainBa, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.getAppFn]

/-- A type variable (`.bvar`) fails closed. -/
theorem baMay_bvar (env : Environment) (fuel : Nat) (visited : List Expr) (i : Nat) :
    exprMayContainBa env (fuel + 1) visited (.bvar i) = true := by
  simp [exprMayContainBa, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.getAppFn]

/-- A free type variable fails closed. -/
theorem baMay_fvar (env : Environment) (fuel : Nat) (visited : List Expr) (f : FVarId) :
    exprMayContainBa env (fuel + 1) visited (.fvar f) = true := by
  simp [exprMayContainBa, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.getAppFn]

/-- A function type (a closure may capture a `ByteArray`) fails closed. -/
theorem baMay_forall (env : Environment) (fuel : Nat) (visited : List Expr) (n : Name)
    (d b : Expr) (bi : BinderInfo) :
    exprMayContainBa env (fuel + 1) visited (.forallE n d b bi) = true := by
  simp [exprMayContainBa, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.getAppFn]

/-- The positive evidence for ground types: `Nat`, `Bool` and `UInt8` never contain one. -/
theorem baMay_ground (env : Environment) (fuel : Nat) (visited : List Expr) (us : List Level) :
    exprMayContainBa env (fuel + 1) visited (.const ``Nat us) = false ∧
      exprMayContainBa env (fuel + 1) visited (.const ``Bool us) = false ∧
      exprMayContainBa env (fuel + 1) visited (.const ``UInt8 us) = false := by
  simp [exprMayContainBa, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.getAppFn, baGroundTypeNames]

/-- A callee whose return type cannot be read fails closed. -/
theorem calleeRet_none (env : Environment) : calleeRetMayContainBa env none = true := rfl

/-- An object projection of a tracked binder (a field of an owned container) is tracked. -/
theorem baTrackLet_oproj (baFn : Name → Bool) (xs : FVarIdSet) (d : LetDecl .impure) (i : Nat)
    (x : FVarId) (hv : d.value = .oproj i x) (hx : xs.contains x = true) :
    baTrackLet baFn xs d = xs.insert d.fvarId := by
  simp [baTrackLet, hv, hx]

/-- A closure application (result type not visible) is tracked once a parameter is. -/
theorem baTrackLet_fvar_app (baFn : Name → Bool) (xs : FVarIdSet) (d : LetDecl .impure)
    (f : FVarId) (args : Array (Arg .impure)) (hv : d.value = .fvar f args)
    (hne : xs.isEmpty = false) (ha : args.isEmpty = false) :
    baTrackLet baFn xs d = xs.insert d.fvarId := by
  simp [baTrackLet, hv, hne, ha]

end LeanNative.Proofs.H3.BaSigBridge
