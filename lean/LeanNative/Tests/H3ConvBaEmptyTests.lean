import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.ConvBaEmptyBridge

/-!
# H3.2-CONV-BA-EMPTY (Slice 25) tests: `UInt8.toNat`, `UInt32.toNat`, `ByteArray.emptyWithCapacity`,
`ByteArray.empty`

Mutants killed (each by a registered theorem, a `#guard` on the model, or an end-to-end ingest of a
declaration compiled in this file):
- M1 ownership: an owned `emptyWithCapacity` capacity / a borrowed scalar is not admitted.
- M2 symbol: a `runtime_table` reason for another symbol (or `leanBody` for an extern, or a
  `runtime_table` reason for `ByteArray.empty`) is not admitted.
- M3 neighbours: `UInt16.toNat` and `ByteArray.push` (unshimmed siblings) keep their callers
  rejected (`UInt64.toNat`/`USize.toNat` are already served by an earlier family).
- M4 boundaries: `UInt8.toNat` of 0 and 255, `UInt32.toNat` of `2^32-1` (small on LP64, big on ILP32);
  an out-of-range word fails closed.
- M5 `ByteArray.empty`: size 0, exclusive, fresh; its pinned `Init` body is `emptyWithCapacity 0`.
- M6 `@[export]`: an exported `Nat` parameter is still "Unsupported exported parameter"; an exported
  `UInt8 → UInt64` caller is unchanged.
-/

namespace LeanNative.Tests.H3ConvBaEmptyTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.Semantics LeanNative.Runtime

def u8n (x : UInt8) : Nat := x.toNat
def u32n (x : UInt32) : Nat := x.toNat
def u16n (x : UInt16) : Nat := x.toNat
def baPush (x : UInt8) : Nat := (ByteArray.empty.push x).size
def u8sum (x y : UInt8) : Nat := x.toNat + y.toNat
structure TB where (a : ByteArray) (n : Nat)
def tbEmpty (_ : Unit) : TB := ⟨ByteArray.empty, 0⟩
def tbCap (n : Nat) : TB := ⟨ByteArray.emptyWithCapacity n, n⟩
def emptySize (_ : Unit) : Nat := ByteArray.empty.size

/-- Exported twins: the exported-parameter gate is unchanged by Slice 25. -/
@[export lean_native_h3_conv_ba_exp_nat]
def expNat (n : Nat) : UInt64 := (UInt8.ofNat n).toNat.toUInt64
@[export lean_native_h3_conv_ba_exp_u8]
def expU8 (x : UInt8) : UInt64 := x.toNat.toUInt64

private partial def calls : LNIRCode → List String
  | .letBind _ _ (.call f _ _) k => f :: calls k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => calls k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => calls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => calls t ++ calls e
  | _ => []

private def ingestE (n : Name) : CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d #[] .x86_64 true true
  catch e => return .error (← e.toMessageData.toString)

private def ingest (n : Name) : CoreM (Option (LNIRDecl × List LNIRDecl)) :=
  return (← ingestE n).toOption

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3ConvBaEmptyTests: {msg}"

/-! ## Registered theorems -/

#guard [ "funcsRel_cb", "lowerRealLCNFDecl_sound_cb", "funcsRel_rt_cb", "lowerRealLCNFDecl_sound_rt_cb",
    "rtCbBridgeFuncTable_lib_none", "lowerRealLCNFDecl_sound_lib_rt_cb", "cbLCNF_closed", "cbLCNF_shims",
    "cbCallArity_exact", "cb_ownership_mutant_rejected", "cb_symbol_mutant_rejected", "cb_admit_exact",
    "uint8ToNat_bounds", "uint32ToNat_max", "uintToNat_range_rejected", "mkEmpty_spec",
    "mkEmpty_nonscalar_rejected", "byteArrayEmpty_eq", "byteArrayEmpty_spec" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.ConvBaEmptyBridge." ++ n)

/-! ## Tables -/

#guard CbSym.all.map CbSym.shim ==
  ["lean_native_rt_uint8_to_nat", "lean_native_rt_uint32_to_nat", "lean_native_rt_mk_empty_byte_array",
    "lean_native_rt_byte_array_empty"]
#guard (CbSym.all.filter (!·.isDerived)).all fun r => inInitRuntimeTable r.sym
#guard !inInitRuntimeTable CbSym.byteArrayEmpty.sym
-- Disjoint from every earlier family (base, `Nat`, `String`, `Array`, `ByteArray`, `Int`, `mixHash`,
-- REPR-NAME): `NatConvSym` and `BaSym` are untouched.
#guard CbSym.all.all fun r =>
  !inRuntimeTable r.sym && !inNatRuntimeTable r.sym && (StrSym.ofSym? r.sym).isNone &&
    (ArrSym.ofSym? r.sym).isNone && (BaSym.ofSym? r.sym).isNone && !inIntRuntimeTable r.sym &&
    !inMixHashRuntimeTable r.sym && !inReprNameRuntimeTable r.sym
#guard CbSym.all.all fun r => (RnSym.all.find? (·.shim == r.shim)).isNone
-- M1: `lean.h` ownership.
#guard CbSym.uint8ToNat.sig == ⟨[.scalar .u8], .owned⟩
#guard CbSym.uint32ToNat.sig == ⟨[.scalar .u32], .owned⟩
#guard CbSym.mkEmptyByteArray.sig == ⟨[.borrowed], .owned⟩
#guard convBaEmptySigBorrows .mkEmptyByteArray == [true] && convBaEmptySigBorrows .uint8ToNat == [false]
#guard convBaEmptySigBorrows .byteArrayEmpty == []
-- `libServedByShim`: shims never become library copies.
#guard [``UInt8.toNat, ``UInt32.toNat, ``ByteArray.emptyWithCapacity, ``ByteArray.empty].all
  LeanNative.IR.libServedByShim
#guard !LeanNative.IR.libServedByShim ``UInt16.toNat &&
  (convBaEmptyRuntimeCalleeShim? ``ByteArray.mk).isNone

/-! ## Models -/

private def st0 : HeapState := HeapState.empty

/-- `r = .ok (v, st)` (no `BEq` on `Except`). -/
private def okEq (r : Except UBError (Val × HeapState)) (p : Val × HeapState) : Bool :=
  match r with
  | .ok (v', st') => v' == p.1 && st' == p.2
  | .error _ => false

-- M4: boundaries.
#guard okEq (CbSym.uint8ToNat.sem .x86_64 [.u64 0] st0) (.u64 (tagSmallWord 0), st0)
#guard okEq (CbSym.uint8ToNat.sem .x86_64 [.u64 255] st0) (.u64 (tagSmallWord 255), st0)
#guard okEq (CbSym.uint8ToNat.sem .wasm32 [.u64 255] st0) (.u64 (tagSmallWord 255), st0)
#guard (CbSym.uint8ToNat.sem .x86_64 [.u64 256] st0).toOption.isNone
#guard okEq (CbSym.uint32ToNat.sem .x86_64 [.u64 0xFFFFFFFF] st0) (.u64 (tagSmallWord 4294967295), st0)
#guard okEq (CbSym.uint32ToNat.sem .x86_64 [.u64 0] st0) (.u64 (tagSmallWord 0), st0)
#guard (CbSym.uint32ToNat.sem .x86_64 [.u64 0x100000000] st0).toOption.isNone
-- On ILP32 `2^32-1` exceeds the small range: a big `LeanMPZ` that decodes back.
#guard match CbSym.uint32ToNat.sem .wasm32 [.u64 0xFFFFFFFF] st0 with
  | .ok (v, st) => (decodeNat .wasm32 st v).toOption == some 4294967295 &&
      (match v with | .objPtr _ => true | _ => false)
  | .error _ => false
#guard (CbSym.uint8ToNat.sem .x86_64 [] st0).toOption.isNone

-- M5: `emptyWithCapacity` / `ByteArray.empty` are fresh, exclusive and empty.
private def emptyBuf? (r : Except UBError (Val × HeapState)) : Bool :=
  match r with
  | .ok (.sarrayId b, st) =>
    (st.buffers.find? (·.id == b)).any fun buf => buf.exclusive && buf.data.size == 0
  | _ => false

#guard emptyBuf? (CbSym.mkEmptyByteArray.sem .x86_64 [.u64 (tagSmallWord 16)] st0)
#guard emptyBuf? (CbSym.mkEmptyByteArray.sem .x86_64 [.u64 (tagSmallWord 0)] st0)
#guard emptyBuf? (CbSym.byteArrayEmpty.sem .x86_64 [] st0)
#guard emptyBuf? (CbSym.byteArrayEmpty.sem .wasm32 [] st0)
-- Two empties are distinct buffers.
#guard match CbSym.byteArrayEmpty.sem .x86_64 [] st0 with
  | .ok (.sarrayId b₁, st₁) => match CbSym.byteArrayEmpty.sem .x86_64 [] st₁ with
    | .ok (.sarrayId b₂, _) => b₁ != b₂
    | _ => false
  | _ => false
-- A non-scalar capacity (where `lean.h` panics) fails closed.
#guard (CbSym.mkEmptyByteArray.sem .x86_64 [.objPtr 1] st0).toOption.isNone
#guard (CbSym.byteArrayEmpty.sem .x86_64 [.u64 1] st0).toOption.isNone

/-! ## End to end -/

#eval show CoreM Unit from do
  let env ← getEnv
  for r in CbSym.all do
    let some (n, _) := convBaEmptyLCNFTable.find? (·.2 == r) | throwError "table"
    expect (initReasonOf env n == convBaEmptyReason r) s!"{n} has its expected reason"
  -- M5: the pinned `Init` body of `ByteArray.empty` is `emptyWithCapacity 0`.
  let some sig ← getImpureSignature? ``ByteArray.empty | throwError "no ByteArray.empty signature"
  expect sig.params.isEmpty "ByteArray.empty has no parameter"
  let some d ← LeanNative.IR.libImpureDeclM ``ByteArray.empty | throwError "no ByteArray.empty body"
  let body := toString (← ppDecl' d .impure)
  expect ((body.splitOn "ByteArray.emptyWithCapacity").length == 2) s!"body calls emptyWithCapacity: {body}"
  expect ((body.splitOn ":= 0;").length == 2) s!"with capacity 0: {body}"
  let some (d, cs) ← ingest ``u8n | throwError "u8n rejected"
  expect (calls d.body == ["lean_native_rt_uint8_to_nat"] && cs.isEmpty) "u8n calls uint8_to_nat"
  let some (d, _) ← ingest ``u32n | throwError "u32n rejected"
  expect (calls d.body == ["lean_native_rt_uint32_to_nat"] && d.retTy == .taggedPtr) "u32n calls uint32_to_nat"
  let some (d, _) ← ingest ``u8sum | throwError "u8sum rejected"
  expect (calls d.body == ["lean_native_rt_uint8_to_nat", "lean_native_rt_uint8_to_nat",
    "lean_native_rt_nat_add"]) "u8sum"
  let some (_, cs) ← ingest ``tbEmpty | throwError "tbEmpty rejected"
  expect (cs.any fun c => (calls c.body).contains "lean_native_rt_byte_array_empty") "tbEmpty uses byte_array_empty"
  let some (d, cs) ← ingest ``tbCap | throwError "tbCap rejected"
  expect ((d :: cs).any fun c => (calls c.body).contains "lean_native_rt_mk_empty_byte_array")
    "tbCap uses mk_empty_byte_array"
  let some _ ← ingest ``emptySize | throwError "emptySize rejected"
  -- M3: unshimmed siblings stay rejected, with the protected Stage-1B reason.
  match ← ingestE ``u16n with
  | .ok _ => throwError "u16n must stay rejected"
  | .error m => expect ((m.splitOn "Unsupported external or non-scalar call `UInt16.toNat`").length > 1) s!"u16n: {m}"
  -- `ByteArray.push` is now admitted by Slice 33 (`H3.2-BA-STR-PTR`).
  expect (← ingest ``baPush).isSome "ByteArray.push caller lowered by Slice 33"
  -- M6: `@[export]` unchanged.
  match ← ingestE ``expNat with
  | .ok _ => throwError "expNat must stay rejected"
  | .error m => expect ((m.splitOn "Unsupported exported parameter").length > 1) s!"expNat: {m}"
  let some (d, _) ← ingest ``expU8 | throwError "expU8 rejected"
  expect (d.retTy == .i64) "expU8 returns uint64_t"

-- M2: the derived shim is never a library copy, and no extern member is.
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``UInt8.toNat, ``UInt32.toNat, ``ByteArray.emptyWithCapacity] do
    expect (!libCalleeAdmit (initReasonOf env n)) s!"{n} is never a library copy"

end LeanNative.Tests.H3ConvBaEmptyTests
