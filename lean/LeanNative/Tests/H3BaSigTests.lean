import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Backend.LLVM
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.BaSigBridge

/-!
# H3.2-BA-SIG (Slice 27) tests: Stage 1D `ByteArray` parameters as boxed `.objPtr`

Mutants killed (each by a registered theorem, a `#guard`, or an end-to-end ingest of a declaration
compiled in this file):
- M1 Stage 1B preservation: a pure `ByteArray` (slice) declaration keeps its `.sarray .i8`
  parameter.
- M2 Stage 1D: a borrowed `ByteArray` next to an `Option Nat` is admitted as a boxed `.objPtr`
  parameter, read through `ByteArray.size`.
- M3 ownership: an owned `ByteArray` (released with `dec`, i.e. `@lean_native_dec_obj` under
  `--allow-rc-adt-llvm`, undefined behaviour on a `LeanScalarArray`), or a borrowed one that
  escapes (stored in `Prod.mk`) or is passed to an owned slot, is rejected at ingestion; no admitted
  declaration decrements a `ByteArray` parameter.
- M4 `FloatArray`: still the `.sarray .f64` slice; a Stage 1D `FloatArray` stays rejected.
- M5 `@[export]` and freestanding embedded targets: unchanged.
- M6 return-type symmetry: a `ByteArray` return is rejected by the kernel classifier and by
  `auxDeclSlotClass`.
- M7 `auxDeclSlotClass`: a `ByteArray` with a non-object impure type is not the boxed branch.
- M8 fail-closed callee results (`calleeMayReturnBaM`): a `ByteArray` obtained from a polymorphic
  callee (`borrowId._redArg : lcAny → lcAny`), returned inside an `Option ByteArray`, or through an
  alias (`abbrev Bytes := ByteArray`) is tracked, so `baDirectDec` (stores it in `Option.some`) and
  `baCallerDecsIt` (`dec`s the `Option ByteArray` it receives, which `@lean_native_dec_obj` would
  release field by field) and `baAlias` (`dec`s a `Bytes`) are rejected at ingestion.
-/

namespace LeanNative.Tests.H3BaSigTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge

@[noinline] def baSlice (b : @& ByteArray) : USize := b.usize
@[noinline] def baOptNat (b : @& ByteArray) (o : Option Nat) : Nat :=
  match o with | some n => n + b.size | none => 0
@[noinline] def baDrop (b : ByteArray) (o : Option Nat) : Nat :=
  match o with | some n => (b.push 0).size + n | none => 0
@[noinline] def baEsc (b : @& ByteArray) (o : Option Nat) : Option (ByteArray × Nat) :=
  match o with | some n => some (b, n) | none => none
@[noinline] def baSink (b : ByteArray) (o : Option Nat) : Nat :=
  match o with | some n => n | none => (b.push 0).size
@[noinline] def baOwnedSlot (b : @& ByteArray) (o : Option Nat) : Nat :=
  match o with | some n => n | none => baSink b none
@[noinline] def faOptNat (a : @& FloatArray) (o : Option Nat) : Nat :=
  match o with | some n => n + a.size | none => 0
@[noinline] def baRet (o : Option Nat) : ByteArray :=
  match o with | some n => ByteArray.mk #[n.toUInt8] | none => ByteArray.empty
abbrev Bytes := ByteArray
@[noinline] def borrowId {α : Type} (x : @& α) : α := x
@[noinline] def baDirectDec (b : @& ByteArray) (flag : Bool) (o : Option Nat) : Option ByteArray :=
  let b2 : ByteArray := borrowId b
  if flag then match o with | some _ => some b2 | none => none else none
@[noinline] def baCallerDecsIt (b : @& ByteArray) (o : Option Nat) : Nat :=
  match baDirectDec b true o with | some _ => 1 | none => 0
@[noinline] def mkBytes (n : Nat) : Bytes := ByteArray.mk #[n.toUInt8]
@[noinline] def baAlias (b : @& ByteArray) (o : Option Nat) : Nat :=
  match o with | some n => (mkBytes n).size + b.size | none => 0
@[export lean_native_test_ba_sig_exp] def baExp (b : ByteArray) (o : Option Nat) : Nat :=
  match o with | some n => n + b.size | none => 0

private def ingestE (n : Name) (arch : TargetArch := .x86_64) :
    CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d #[] arch true true
  catch e => return .error (← e.toMessageData.toString)

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3BaSigTests: {msg}"

private def contains (m s : String) : Bool := (m.splitOn s).length > 1

private def isBoxedTy (t : LNIRType) : Bool := t == .objPtr || t == .taggedPtr

/-! ## Registered theorems -/

#guard [ "baSlot_not_allowBoxed", "baSlot_embedded", "baSlot_ret", "baSlot_embedded_targets",
    "baSlot_floatArray", "baSlot_hosted_param", "sigSlotClass_ba_branch_gated",
    "slot_class_ba_only_deviation", "slot_class_loose_unchanged", "recover_ba_not_stage1D",
    "recover_ba_embedded", "recover_ba_stage1D_hosted", "recover_floatArray",
    "recover_unboxed_kept", "aux_ba_param_obj", "aux_ba_branch_needs_obj", "aux_ba_branch_not_ret",
    "baParamAdmit_owned_rejected", "baParamAdmit_borrowed", "baParam_unboxed", "baParam_not_ba",
    "baParam_none", "baBorrowOnly_dec_rejected", "baBorrowOnly_inc_rejected",
    "baBorrowOnly_return_rejected", "baEscapes_ctor", "baEscapes_pap", "baEscapes_fvar",
    "baEscapes_fap", "baTrackLet_fap", "baBorrowOnly_zero", "baMay_zero", "baMay_byteArray",
    "baMay_lcAny", "baMay_lcErased", "baMay_bvar", "baMay_fvar", "baMay_forall", "baMay_ground",
    "calleeRet_none", "baTrackLet_oproj", "baTrackLet_fvar_app" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.BaSigBridge." ++ n)

/-! ## Classifiers -/

-- M1/M4: `recoverParamType` keeps the slice outside Stage 1D and for `FloatArray`.
#guard recoverParamType false .objPtr (some (.sarray .i8)) == .sarray .i8
#guard recoverParamType true .objPtr (some (.sarray .i8)) == .objPtr
#guard recoverParamType true .taggedPtr (some (.sarray .i8)) == .taggedPtr
#guard recoverParamType true .objPtr (some (.sarray .f64)) == .sarray .f64
-- M5: embedded keeps the slice.
#guard recoverParamType true .objPtr (some (.sarray .i8)) (embedded := true) == .sarray .i8
#guard [TargetArch.thumbv6m, .thumbv8mMain, .riscv32imac].all
  fun a => !stage1DByteArrayParamSlot a (.const ``ByteArray []) true false
#guard [TargetArch.x86_64, .arm64, .macosArm64, .wasm32].all
  fun a => stage1DByteArrayParamSlot a (.const ``ByteArray []) true false
-- M6: a return is never a boxed `ByteArray` slot; nor is anything without `allowBoxed`.
#guard !stage1DByteArrayParamSlot .x86_64 (.const ``ByteArray []) true true
#guard !stage1DByteArrayParamSlot .x86_64 (.const ``ByteArray []) false false
-- M4: `FloatArray` is not a `ByteArray` slot.
#guard !stage1DByteArrayParamSlot .x86_64 (.const ``FloatArray []) true false
-- M3: an owned boxed `ByteArray` parameter is rejected; a borrowed one admitted.
#guard !baParamAdmit .objPtr (some (.sarray .i8)) false
#guard baParamAdmit .objPtr (some (.sarray .i8)) true
#guard baParamAdmit (.sarray .i8) (some (.sarray .i8)) false
#guard baParamAdmit .objPtr (some (.sarray .f64)) false

#eval show CoreM Unit from do
  let env ← getEnv
  -- M6: the kernel classifier and the aux classifier agree on a `ByteArray` return (rejected).
  expect (stage1DSigSlotClass env .x86_64 (.const ``ByteArray []) false true true).isNone
    "kernel classifier rejects a ByteArray return"
  expect (auxDeclSlotClass env .x86_64 false (.const ``ByteArray []) (.const `obj []) true).isNone
    "aux classifier rejects a ByteArray return"
  expect (stage1DSigSlotClass env .x86_64 (.const ``ByteArray []) false true false == some false)
    "kernel classifier: hosted ByteArray parameter"
  expect (auxDeclSlotClass env .x86_64 false (.const ``ByteArray []) (.const `obj []) == some false)
    "aux classifier: hosted ByteArray parameter"
  -- M5: embedded: neither classifier takes the boxed branch.
  expect (stage1DSigSlotClass env .thumbv6m (.const ``ByteArray []) false true false != some false)
    "kernel classifier: embedded ByteArray"
  expect (auxDeclSlotClass env .thumbv6m false (.const ``ByteArray []) (.const `obj []) != some false)
    "aux classifier: embedded ByteArray"
  -- Backward equivalence: without `allowBoxed` the kernel classifier is unchanged (no `some false`).
  expect (stage1DSigSlotClass env .x86_64 (.const ``ByteArray []) false false false).isNone
    "kernel classifier without allowBoxed"
  -- M7: a `ByteArray` whose impure type is not `obj`/`tobj` is not the boxed branch.
  expect (auxDeclSlotClass env .x86_64 false (.const ``ByteArray []) (.const `UInt8 [])).isNone
    "aux classifier with a non-object impure type"

-- M8: the fail-closed type check.
#eval show CoreM Unit from do
  let env ← getEnv
  let may (e : Expr) := exprMayContainBa env baTypeFuel [] e
  let opt (e : Expr) := mkApp (mkConst ``Option [0]) e
  let prod (a b : Expr) := mkApp2 (mkConst ``Prod [0, 0]) a b
  let ba := mkConst ``ByteArray
  let nat := mkConst ``Nat
  for (e, want) in [(ba, true), (mkConst ``Bytes, true), (opt ba, true), (prod ba nat, true),
      (mkApp (mkConst ``List [0]) ba, true), (mkApp (mkConst ``Array [0]) ba, true),
      (mkConst ``lcAny, true), (mkConst ``lcErased, true), (.bvar 0, true),
      (mkConst `Nope.nope, true), (.forallE `x nat nat .default, true),
      (nat, false), (opt nat, false), (prod nat nat, false), (mkApp (mkConst ``List [0]) nat, false),
      (mkConst ``String, false), (mkConst ``FloatArray, false)] do
    expect (may e == want) s!"exprMayContainBa {e} = {want}"
  for (n, want) in [(`LeanNative.Tests.H3BaSigTests.borrowId._redArg, true), (``baDirectDec, true),
      (``mkBytes, true), (``ByteArray.push, true), (`Nope.nope, true), (``ByteArray.size, false),
      (``Nat.add, false), (``ByteArray.get!, false), (``baCallerDecsIt, false)] do
    expect ((← calleeMayReturnBaM n) == want) s!"calleeMayReturnBaM {n} = {want}"

/-! ## End to end -/

#eval show CoreM Unit from do
  -- M1: Stage 1B slice preserved.
  match ← ingestE ``baSlice with
  | .ok (d, _) => expect (d.params.head?.map (·.ty) == some (.sarray .i8)) s!"baSlice slice: {repr (d.params.map (·.ty))}"
  | .error m => throwError s!"baSlice rejected: {m}"
  -- M2: Stage 1D borrowed `ByteArray` + `Option Nat`: boxed object parameter.
  match ← ingestE ``baOptNat with
  | .ok (d, _) =>
    expect (d.params.head?.map (isBoxedTy ·.ty) == some true) s!"baOptNat boxed: {repr (d.params.map (·.ty))}"
    expect (LeanNative.Backend.findUnsupportedLLVMCallWith? true { moduleName := "m", decls := [d] }
      |>.all fun (_, c) => c == "lean_native_rt_byte_array_size") "baOptNat LLVM gate"
  | .error m => throwError s!"baOptNat rejected: {m}"
  -- M3: owned, escaping, or passed to an owned slot: rejected at ingestion (never reaches LLVM).
  match ← ingestE ``baDrop with
  | .ok _ => throwError "baDrop (owned ByteArray) must be rejected"
  | .error m => expect (contains m "requires borrow `@&`") s!"baDrop: {m}"
  for n in [``baEsc, ``baOwnedSlot] do
    match ← ingestE n with
    | .ok _ => throwError s!"{n} must be rejected"
    | .error m => expect (contains m "owned or escaping Stage 1D `ByteArray`") s!"{n}: {m}"
  -- M3 (forced): the same `baDrop` body with the parameter flagged borrowed still fails the gate.
  let some d ← getLocalImpureDecl? ``baDrop | throwError "no baDrop"
  let d' : Decl .impure := { d with params := d.params.map fun p => { p with borrow := true } }
  let forced : Except String (LNIRDecl × List LNIRDecl) ←
    try .ok <$> ingestImpureDeclWithLibM d' #[] .x86_64 true true
    catch e => pure (.error (← e.toMessageData.toString))
  match forced with
  | .ok _ => throwError "forced-borrow baDrop must be rejected"
  | .error m => expect (contains m "owned or escaping Stage 1D `ByteArray`") s!"forced baDrop: {m}"
  -- M8: owned `ByteArray`s through a polymorphic callee, an `Option ByteArray`, or an alias.
  for n in [``baDirectDec, ``baCallerDecsIt, ``baAlias] do
    match ← ingestE n with
    | .ok _ => throwError s!"{n} must be rejected (owned ByteArray reaches dec_obj)"
    | .error m => expect (contains m "owned or escaping Stage 1D `ByteArray`") s!"{n}: {m}"
  -- M4: a Stage 1D `FloatArray` stays rejected.
  match ← ingestE ``faOptNat with
  | .ok _ => throwError "faOptNat must stay rejected"
  | .error _ => pure ()
  -- M6: a `ByteArray` return stays rejected.
  match ← ingestE ``baRet with
  | .ok _ => throwError "baRet must stay rejected"
  | .error _ => pure ()
  -- M5: `@[export]` unchanged (non-scalar exported parameter); embedded: no boxed `ByteArray`.
  match ← ingestE ``baExp with
  | .ok _ => throwError "baExp must stay rejected"
  | .error m => expect (contains m "exported parameter") s!"baExp: {m}"
  match ← ingestE ``baOptNat .thumbv6m with
  | .ok (d, _) =>
    expect (d.params.head?.map (isBoxedTy ·.ty) != some true)
      s!"embedded baOptNat boxed: {repr (d.params.map (·.ty))}"
  | .error _ => pure ()

end LeanNative.Tests.H3BaSigTests
