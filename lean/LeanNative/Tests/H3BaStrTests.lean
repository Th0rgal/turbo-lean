import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.BaStrBridge

/-!
# H3.2-BA-STR-PTR (Slice 33) tests: hosted `ByteArray` / `String` shims & `ByteArray.isEmpty`

Mutants killed (each by a registered theorem, a `#guard` on the model, or an end-to-end ingest of a
declaration compiled in this file):
- M1 ownership: wrong borrow flags (e.g. `ByteArray.copySlice` with `[false, …]` or owned `dest`
  flipped to borrowed, `ByteArray.set!` with `[false, false, false]`, `String.toUTF8` with `[false]`)
  are rejected.
- M2 trailing erased proof: `String.ofByteArray`, `String.decodeChar`/`String.Pos.Raw.get'`, and
  `String.Pos.next`/`String.Pos.Raw.next'` require the trailing erased proof in both signature
  admission and call-site checks, and drop it via `erasedDropCallees` (passing 1, 2, 2 runtime args).
- M3 excluded constants: `ptrAddrUnsafe` (standing H3 policy), `Nat.log2`, and
  `Array.get!Internal` stay rejected.
- M4 return type: `String.Pos.next` / `String.Pos.Raw.next'` return `.taggedPtr` (boxed `Nat`),
  never unboxed `.i64`.
- M5 `ByteArray.isEmpty` target split:
  - freestanding `.thumbv8mMain` and Stage 1B hosted slice (`ByteArray → Bool`) lower `isEmpty`
    to `.sarrayLen` compared to `0` (zero calls to `lean_native_rt_byte_array_is_empty`);
  - hosted Stage 1D (`ByteArray → Bool × ByteArray` or `Option Bool`) calls
    `lean_native_rt_byte_array_is_empty` (zero library copy, never comparing boxed `Nat` to raw `0`).
- M6 `sliceInScope` guard: Stage 1B `ByteArray → Bool` calling `ByteArray.validateUTF8` fails
  closed instead of passing a `.sarray .i8` slice to a boxed `lean_object *` forwarder.
- M7 unblocked `lean_body` callers: `ByteArray.extract` and `String.fromUTF8!` ingest end-to-end.
-/

namespace LeanNative.Tests.H3BaStrTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.Semantics LeanNative.Runtime

def tPush (b : ByteArray) (x : UInt8) : ByteArray := b.push x
def tToUtf8 (s : String) : ByteArray := s.toUTF8
def tCopySlice (a b : ByteArray) : ByteArray := ByteArray.copySlice a 0 b 0 2 true
def tValUtf8Hosted (b : ByteArray) : Option Bool := some b.validateUTF8
def tValUtf8Slice (b : ByteArray) : Bool := if b.usize > 0 then b.validateUTF8 else false
def tOfBa (b : ByteArray) (h : b.IsValidUTF8) : String := String.ofByteArray b h
def tSetBang (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray := b.set! i x
def tRawGet (s : String) (p : String.Pos.Raw) (h : ¬ p.atEnd s) : Char := p.get' s h
def tDecodeChar (s : String) : Char :=
  if h : s.startPos ≠ s.endPos then s.startPos.get h else ' '
def tRawNext (s : String) (p : String.Pos.Raw) (h : ¬ p.atEnd s) : String.Pos.Raw := p.next' s h
def tPosNext (s : String) : Nat :=
  if h : s.startPos ≠ s.endPos then (s.startPos.next h).offset.byteIdx else 0
def tIsEmptyHosted (b : ByteArray) : Bool × ByteArray := (b.isEmpty, b)
def tIsEmptySlice (b : ByteArray) : Bool := b.isEmpty
def tExtract (b : ByteArray) : ByteArray := b.extract 1 3
def tFromUtf8 (b : ByteArray) : String := String.fromUTF8! b
def tLog2 (n : Nat) : Nat := Nat.log2 n

private partial def calls : LNIRCode → List String
  | .letBind _ _ (.call f _ _) k => f :: calls k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => calls k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => calls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => calls t ++ calls e
  | _ => []

private partial def callArgs (shim : String) : LNIRCode → List Nat
  | .letBind _ _ (.call f as _) k => (if f == shim then [as.length] else []) ++ callArgs shim k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => callArgs shim k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => callArgs shim k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => callArgs shim t ++ callArgs shim e
  | _ => []

private partial def hasSArrayLen : LNIRCode → Bool
  | .letBind _ _ (.sarrayLen _) _ => true
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => hasSArrayLen k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => hasSArrayLen k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => hasSArrayLen t || hasSArrayLen e
  | _ => false

private def ingestWith (arch : TargetArch) (n : Name) :
    CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d #[] arch true true
  catch e => return .error (← e.toMessageData.toString)

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3BaStrTests: {msg}"

/-! ## Registered theorems -/

#guard [ "baStrSym_shim_not_builtin", "baStrSym_find_shim", "baStrBridgeFuncTable_sym",
    "baStrBridgeFuncTable_shim", "funcsRel_bastr", "lowerRealLCNFDecl_sound_bastr",
    "rtPanicNullaryBridgeFuncTable_bastr_none", "funcsRel_rt_bastr",
    "lowerRealLCNFDecl_sound_rt_bastr", "libSymbol_ne_baStr", "rtBaStrBridgeFuncTable_lib_none",
    "lowerRealLCNFDecl_sound_lib_rt_bastr", "baStrLCNF_closed", "baStrLCNF_shims",
    "baStr_copySlice_borrows_exact", "baStr_ownership_mutant_rejected",
    "baStr_symbol_mutant_rejected", "baStr_trailing_proof_required", "baStr_admit_exact",
    "baStr_posNext_retTy_tagged", "baStr_sliceGuard_needsBoxedBa", "baStr_readOnly_pure",
    "baStr_byteArrayIsEmpty_spec", "baStr_byteArraySet_oob_unchanged",
    "baStr_stringFromUtf8Unchecked_invalid_rejected", "baStr_stringUtf8NextFast_tagged",
    "baStr_arity_rejected" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.BaStrBridge." ++ n)

/-! ## Table & disjointness guards -/

#guard BaStrSym.all.length == 9
#guard (BaStrSym.all.filter (·.kind != .derivedHeader)).all fun r => inInitRuntimeTable r.sym
#guard !inInitRuntimeTable "lean_byte_array_is_empty"
-- Disjoint from every earlier family (in particular `BaSym` and `StrSym` stay unchanged).
#guard BaStrSym.all.all fun r =>
  !inRuntimeTable r.sym && !inNatRuntimeTable r.sym && (StrSym.ofSym? r.sym).isNone &&
    (ArrSym.ofSym? r.sym).isNone && (BaSym.ofSym? r.sym).isNone && !inIntRuntimeTable r.sym &&
    !inMixHashRuntimeTable r.sym && !inReprNameRuntimeTable r.sym && !inConvBaEmptyRuntimeTable r.sym &&
    !inPanicRuntimeTable r.sym && !inExprDataRuntimeTable r.sym
#guard [``ByteArray.push, ``String.toUTF8, ``ByteArray.copySlice, ``ByteArray.validateUTF8,
    ``String.ofByteArray, ``ByteArray.set!, ``String.decodeChar, ``String.Pos.Raw.get',
    ``String.Pos.next, ``String.Pos.Raw.next', ``ByteArray.isEmpty].all LeanNative.IR.libServedByShim
-- M3: excluded names stay out of `baStrRuntimeCalleeShim?` (`ptrAddrUnsafe` stays out of
-- `libServedByShim`; `Array.get!Internal` is served by Slice 35 `StrExtLowering` and
-- `String.toList` is served by Slice 39 `WaveBContainersLowering`).
#guard ![``ptrAddrUnsafe].any LeanNative.IR.libServedByShim
#guard ![``ptrAddrUnsafe, ``String.toList, ``Array.get!Internal].any fun n =>
  (baStrRuntimeCalleeShim? n).isSome

/-! ## Reference model checks -/

#guard
  let (sid, st1) := (HeapState.empty).allocStr "héllo 🚀"
  match rtStringToUtf8 [.objPtr sid] st1 with
  | .ok (.sarrayId bid, st2) =>
    match readBytes st2 (.sarrayId bid), rtStringValidateUtf8 [.sarrayId bid] st2,
          rtByteArrayIsEmpty [.sarrayId bid] st2, rtStringFromUtf8Unchecked [.sarrayId bid] st2 with
    | .ok bs, .ok (.u64 1, _), .ok (.u64 0, _), .ok (.objPtr sid2, st3) =>
      bs.size == 11 && match st3.readStr sid2 with | .ok s => s == "héllo 🚀" | _ => false
    | _, _, _, _ => false
  | _ => false

#guard
  let (sid, st1) := (HeapState.empty).allocStr ""
  match rtStringToUtf8 [.objPtr sid] st1 with
  | .ok (.sarrayId bid, st2) =>
    match readBytes st2 (.sarrayId bid), rtByteArrayIsEmpty [.sarrayId bid] st2 with
    | .ok bs, .ok (.u64 1, _) => bs.size == 0
    | _, _ => false
  | _ => false

#guard
  let (sid, st1) := (HeapState.empty).allocStr "héllo 🚀"
  match rtStringUtf8GetFast .x86_64 [.objPtr sid, .u64 (tagSmallWord 0)] st1,
        rtStringUtf8GetFast .x86_64 [.objPtr sid, .u64 (tagSmallWord 1)] st1,
        rtStringUtf8GetFast .x86_64 [.objPtr sid, .u64 (tagSmallWord 7)] st1,
        rtStringUtf8NextFast .x86_64 [.objPtr sid, .u64 (tagSmallWord 0)] st1,
        rtStringUtf8NextFast .x86_64 [.objPtr sid, .u64 (tagSmallWord 1)] st1,
        rtStringUtf8NextFast .x86_64 [.objPtr sid, .u64 (tagSmallWord 7)] st1 with
  | .ok (.u64 0x68, _), .ok (.u64 0xe9, _), .ok (.u64 0x1f680, _),
    .ok (.u64 nx0, _), .ok (.u64 nx1, _), .ok (.u64 nx7, _) =>
    nx0 == tagSmallWord 1 && nx1 == tagSmallWord 3 && nx7 == tagSmallWord 11
  | _, _, _, _, _, _ => false

#guard
  let (bid, st1) := allocByteSArray HeapState.empty #[0xff, 0xfe]
  match rtStringValidateUtf8 [.sarrayId bid] st1, rtStringFromUtf8Unchecked [.sarrayId bid] st1 with
  | .ok (.u64 0, _), .error _ => true
  | _, _ => false

/-! ## Live environment & end-to-end ingestion checks -/

#eval show CoreM Unit from do
  let env ← getEnv
  -- Verify real Init impure signatures & InitReason for all 11 admitted LCNF constants.
  -- v4.36.0 basis: core implements `String.toUTF8` in Lean (no `@[extern]`), so that row reads
  -- `.leanBody` and `baStrCalleeAdmit?` keeps it fail-closed; the other 10 rows hold as shipped.
  for (n, r) in baStrLCNFTable do
    let some sig ← getImpureSignature? n | throwError "missing impure signature for {n}"
    let paramInfo := sig.params.toList.map fun p => (p.type.isErased, p.borrow)
    if n == ``String.toUTF8 then
      expect (initReasonOf env n == .leanBody) s!"{n}: expected reason leanBody (v4.36.0 basis)"
      expect (baStrCalleeAdmit? n (initReasonOf env n) (some paramInfo) == none)
        s!"{n}: must stay fail-closed on the v4.36.0 basis"
    else
      expect (initReasonOf env n == baStrReason r) s!"{n}: expected reason {reprStr (baStrReason r)}"
      expect (baStrCalleeAdmit? n (initReasonOf env n) (some paramInfo) == some r.shim)
        s!"{n}: real Init signature not admitted ({reprStr paramInfo})"
  -- 1. ByteArray.push
  let .ok (dPush, csPush) ← ingestWith .x86_64 ``tPush | throwError "tPush failed"
  expect (calls dPush.body == ["lean_native_rt_byte_array_push"] && csPush.isEmpty &&
    callArgs "lean_native_rt_byte_array_push" dPush.body == [2]) "tPush lowering"
  -- 2. String.toUTF8 (v4.36.0 basis: `leanBody` in core, not in the admitted reason; fails closed)
  let .error _ ← ingestWith .x86_64 ``tToUtf8
    | throwError "tToUtf8 must fail closed on the v4.36.0 basis"
  -- 3. ByteArray.copySlice (exact 6 runtime args)
  let .ok (dCs, csCs) ← ingestWith .x86_64 ``tCopySlice | throwError "tCopySlice failed"
  expect (calls dCs.body == ["lean_native_rt_byte_array_copy_slice"] && csCs.isEmpty &&
    callArgs "lean_native_rt_byte_array_copy_slice" dCs.body == [6]) "tCopySlice lowering"
  -- 4. ByteArray.validateUTF8 (hosted Stage 1D succeeds; M6 Stage 1B slice fails closed)
  let .ok (dValH, csValH) ← ingestWith .x86_64 ``tValUtf8Hosted | throwError "tValUtf8Hosted failed"
  expect (calls dValH.body == ["lean_native_rt_string_validate_utf8"] && csValH.isEmpty &&
    callArgs "lean_native_rt_string_validate_utf8" dValH.body == [1]) "tValUtf8Hosted lowering"
  let .error _ ← ingestWith .x86_64 ``tValUtf8Slice
    | throwError "M6: tValUtf8Slice (sliceInScope) must fail closed"
  -- 5. String.ofByteArray (M2: trailing erased proof dropped -> 1 runtime arg)
  let .ok (dOfBa, csOfBa) ← ingestWith .x86_64 ``tOfBa | throwError "tOfBa failed"
  expect (calls dOfBa.body == ["lean_native_rt_string_from_utf8_unchecked"] && csOfBa.isEmpty &&
    callArgs "lean_native_rt_string_from_utf8_unchecked" dOfBa.body == [1]) "tOfBa erased drop"
  -- 6. ByteArray.set!
  let .ok (dSet, csSet) ← ingestWith .x86_64 ``tSetBang | throwError "tSetBang failed"
  expect (calls dSet.body == ["lean_native_rt_byte_array_set"] && csSet.isEmpty &&
    callArgs "lean_native_rt_byte_array_set" dSet.body == [3]) "tSetBang lowering"
  -- 7. String.Pos.Raw.get' & String.decodeChar (M2: trailing erased proof dropped -> 2 runtime args)
  let .ok (dGet, csGet) ← ingestWith .x86_64 ``tRawGet | throwError "tRawGet failed"
  expect (calls dGet.body == ["lean_native_rt_string_utf8_get_fast"] && csGet.isEmpty &&
    callArgs "lean_native_rt_string_utf8_get_fast" dGet.body == [2] && dGet.retTy == .i32)
    "tRawGet erased drop + i32 return"
  let .ok (dDec, csDec) ← ingestWith .x86_64 ``tDecodeChar | throwError "tDecodeChar failed"
  expect ((calls dDec.body).contains "lean_native_rt_string_utf8_get_fast" && csDec.isEmpty &&
    callArgs "lean_native_rt_string_utf8_get_fast" dDec.body == [2] && dDec.retTy == .i32)
    "tDecodeChar erased drop + i32 return"
  -- 8. String.Pos.Raw.next' & String.Pos.next (M2 + M4: 2 runtime args, .taggedPtr return)
  let .ok (dNextR, csNextR) ← ingestWith .x86_64 ``tRawNext | throwError "tRawNext failed"
  expect (calls dNextR.body == ["lean_native_rt_string_utf8_next_fast"] && csNextR.isEmpty &&
    callArgs "lean_native_rt_string_utf8_next_fast" dNextR.body == [2] && dNextR.retTy == .taggedPtr)
    "tRawNext erased drop + taggedPtr return"
  let .ok (dNextP, csNextP) ← ingestWith .x86_64 ``tPosNext | throwError "tPosNext failed"
  expect ((calls dNextP.body).contains "lean_native_rt_string_utf8_next_fast" && csNextP.isEmpty &&
    callArgs "lean_native_rt_string_utf8_next_fast" dNextP.body == [2] && dNextP.retTy == .taggedPtr)
    "tPosNext erased drop + taggedPtr return"
  -- 9. ByteArray.isEmpty (M5 target split: hosted Stage 1D vs Stage 1B slice vs freestanding)
  let .ok (dIeH, csIeH) ← ingestWith .x86_64 ``tIsEmptyHosted | throwError "tIsEmptyHosted failed"
  expect (calls dIeH.body == ["lean_native_rt_byte_array_is_empty"] && csIeH.isEmpty &&
    callArgs "lean_native_rt_byte_array_is_empty" dIeH.body == [1])
    "tIsEmptyHosted calls derived byte_array_is_empty shim"
  let .ok (dIeSlice, csIeSlice) ← ingestWith .x86_64 ``tIsEmptySlice | throwError "tIsEmptySlice failed"
  expect (calls dIeSlice.body == [] && csIeSlice.isEmpty && hasSArrayLen dIeSlice.body)
    "tIsEmptySlice lowers to zero-copy .sarrayLen == 0 without runtime shim"
  let .ok (dIeEmb, csIeEmb) ← ingestWith .thumbv8mMain ``tIsEmptySlice | throwError "tIsEmptySlice embedded failed"
  expect (calls dIeEmb.body == [] && csIeEmb.isEmpty && hasSArrayLen dIeEmb.body)
    "tIsEmptySlice freestanding lowers to zero-copy .sarrayLen == 0 without runtime shim"
  -- M7: unblocked lean_body callers (ByteArray.extract, String.fromUTF8!)
  let .ok (_, csExt) ← ingestWith .x86_64 ``tExtract | throwError "tExtract failed"
  expect (!csExt.isEmpty && (csExt.any fun c => calls c.body |>.contains "lean_native_rt_byte_array_copy_slice"))
    "tExtract lowers ByteArray.extract lib copy calling copy_slice shim"
  let .ok (dFrom, _) ← ingestWith .x86_64 ``tFromUtf8 | throwError "tFromUtf8 failed"
  expect ((calls dFrom.body).contains "lean_native_rt_string_validate_utf8" &&
    (calls dFrom.body).contains "lean_native_rt_string_from_utf8_unchecked")
    "tFromUtf8 calls validate_utf8 + string_from_utf8_unchecked"
  -- M3: unmodeled Nat.log2 stays rejected (on v4.36.0 + Slice 39, String.toList lowers on hosted 64-bit)
  let .error _ ← ingestWith .x86_64 ``tLog2 | throwError "M3: tLog2 must stay rejected"
  IO.println "H3BaStrTests: all Slice 33 checks and mutants passed"

end LeanNative.Tests.H3BaStrTests
