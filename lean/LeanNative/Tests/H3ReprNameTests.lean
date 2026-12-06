import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.ReprNameBridge

/-!
# H3.2-REPR-NAME (Slice 24) tests: `Nat.pow`, `String.ofList`, `USize.repr`, `Name.beq`, `getNumBits`

Mutants killed (each by a registered theorem, a `#guard` on the model, or an end-to-end ingest of a
declaration compiled in this file):
- M1 ownership: an owned `Nat.pow` argument / borrowed `String.ofList` list is not admitted.
- M2 removal: without the H3.2-REPR-NAME shims, `Nat.repr` callers are rejected again.
- M3 neighbours: `String.toUTF8`, `Nat.gcd` (unshimmed externs) keep their callers rejected.
- M4 all-or-nothing: a `Nat.reprFast` closure is copied whole; a closure with an unshimmed extern
  copies nothing.
- M5 `@[export]`: an exported `Nat` caller stays rejected (exported-parameter gate unchanged).
- M6 `Nat.pow`: results `≥ 2^64` are big `LeanMPZ` cells equal to the Lean reference.
- M7 `getNumBits`: `32` on ILP32 targets, `64` on LP64.
- M8 `Name.beq`: agrees with `Lean.Name.beq` on anonymous, `str`, `num` and nested names.
-/

namespace LeanNative.Tests.H3ReprNameTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.Semantics LeanNative.Runtime

def pw (a b : Nat) : Nat := a ^ b
def nb (_ : Unit) : Nat := System.Platform.numBits
def usr (x : USize) : String := x.repr
def sol (c : Char) : String := String.ofList [c, c]
def nmEq (a b : Name) : Bool := a == b
def repLen (n : Nat) : Nat := (toString n).length
def utfSize (n : Nat) : Nat := (toString n).toUTF8.size
def gcdRep (a b : Nat) : Nat := (toString (Nat.gcd a b)).length

/-- Exported twin: the exported-parameter gate is unchanged by Slice 24. -/
@[export lean_native_h3_repr_name_exp]
def repExp (n : Nat) : String := Nat.repr n

private partial def calls : LNIRCode → List String
  | .letBind _ _ (.call f _ _) k => f :: calls k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => calls k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => calls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => calls t ++ calls e
  | _ => []

private def ingest (n : Name) : CoreM (Option (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try some <$> ingestImpureDeclWithLibM d #[] .x86_64 true true catch _ => pure none

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3ReprNameTests: {msg}"

/-! ## Registered theorems -/

#guard [ "funcsRel_rn", "lowerRealLCNFDecl_sound_rn", "funcsRel_rt_rn", "lowerRealLCNFDecl_sound_rt_rn",
    "rtRnBridgeFuncTable_lib_none", "lowerRealLCNFDecl_sound_lib_rt_rn", "rnLCNF_closed", "rnLCNF_shims",
    "rnCallArity_exact", "rn_ownership_mutant_rejected", "rn_symbol_mutant_rejected", "nbits_ilp32",
    "nbits_lp64", "natPow_spec", "natPow_huge_rejected", "nameEq_spec", "nameEq_pure" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.ReprNameBridge." ++ n)

/-! ## Tables -/

#guard RnSym.all.map RnSym.sym ==
  ["lean_nat_pow", "lean_string_mk", "lean_string_of_usize", "lean_name_eq", "lean_system_platform_nbits"]
#guard RnSym.all.all fun r => inInitRuntimeTable r.sym
#guard (RnSym.all.map RnSym.shim).eraseDups.length == 5
-- Disjoint from every earlier family (base, `Nat`, `String`, `Array`, `ByteArray`, `Int`, `mixHash`).
#guard RnSym.all.all fun r =>
  !inRuntimeTable r.sym && !inNatRuntimeTable r.sym && (StrSym.ofSym? r.sym).isNone &&
    (ArrSym.ofSym? r.sym).isNone && (BaSym.ofSym? r.sym).isNone && !inIntRuntimeTable r.sym &&
    !inMixHashRuntimeTable r.sym
-- M1: `lean.h` ownership.
#guard RnSym.natPow.sig.args == [.borrowed, .borrowed]
#guard RnSym.stringMk.sig.args == [.owned]
#guard RnSym.stringOfUSize.sig.args == [.scalar .usize]
#guard RnSym.nameEq.sig == ⟨[.borrowed, .borrowed], .scalar .u8⟩
#guard reprNameSigBorrows .natPow == [true, true] && reprNameSigBorrows .stringMk == [false]
-- `libServedByShim`: shims never become library copies; a copy candidate is never shimmed.
#guard [``Nat.pow, ``String.ofList, ``USize.repr, ``Lean.Name.beq, ``System.Platform.getNumBits].all
  LeanNative.IR.libServedByShim
#guard (reprNameRuntimeCalleeShim? ``String.toList).isNone && !LeanNative.IR.libServedByShim ``Nat.log2

/-! ## Models -/

private def st0 : HeapState := HeapState.empty

/-- `r = .ok (v, st)` (no `BEq` on `Except`). -/
private def okEq (r : Except UBError (Val × HeapState)) (p : Val × HeapState) : Bool :=
  match r with
  | .ok (v', st') => v' == p.1 && st' == p.2
  | .error _ => false

-- M6: `Nat.pow` beyond `2^64` is a big `Nat` equal to the Lean reference.
#guard match RnSym.natPow.sem .x86_64 [.u64 (tagSmallWord 2), .u64 (tagSmallWord 100)] st0 with
  | .ok (v, st) => (decodeNat .x86_64 st v).toOption == some (2 ^ 100) && st.heapObjs.length == 1
  | .error _ => false
#guard match RnSym.natPow.sem .x86_64 [.u64 (tagSmallWord 3), .u64 (tagSmallWord 41)] st0 with
  | .ok (v, st) => (decodeNat .x86_64 st v).toOption == some (3 ^ 41)
  | .error _ => false
#guard match RnSym.natPow.sem .x86_64 [.u64 (tagSmallWord 2), .u64 (tagSmallWord 10)] st0 with
  | .ok (v, st) => v == .u64 (tagSmallWord 1024) && st == st0
  | .error _ => false
-- On ILP32 `2^40` is already big.
#guard match RnSym.natPow.sem .wasm32 [.u64 (tagSmallWord 2), .u64 (tagSmallWord 40)] st0 with
  | .ok (v, st) => (decodeNat .wasm32 st v).toOption == some (2 ^ 40) && (match v with | .objPtr _ => true | _ => false)
  | .error _ => false
-- Big operands: `(2^70)^2` round-trips through `encodeNat`/`decodeNat`.
#guard
  let (a, st₁) := encodeNat .x86_64 st0 (2 ^ 70)
  match RnSym.natPow.sem .x86_64 [a, .u64 (tagSmallWord 2)] st₁ with
  | .ok (v, st) => (decodeNat .x86_64 st v).toOption == some (2 ^ 140)
  | .error _ => false

-- M7: `getNumBits`.
#guard okEq (RnSym.platformNBits.sem .x86_64 [.u64 0] st0) (.u64 0x81, st0)
#guard okEq (RnSym.platformNBits.sem .arm64 [.u64 0] st0) (.u64 (tagSmallWord 64), st0)
#guard okEq (RnSym.platformNBits.sem .wasm32 [.u64 0] st0) (.u64 (tagSmallWord 32), st0)
#guard okEq (RnSym.platformNBits.sem .riscv32imac [.u64 0] st0) (.u64 (tagSmallWord 32), st0)
#guard (RnSym.platformNBits.sem .x86_64 [] st0).toOption.isNone

-- `USize.repr`: decimal digits; an out-of-range `size_t` fails closed on ILP32.
#guard match RnSym.stringOfUSize.sem .x86_64 [.u64 18446744073709551615] st0 with
  | .ok (.objPtr id, st) => (st.readStr id).toOption == some "18446744073709551615"
  | _ => false
#guard (RnSym.stringOfUSize.sem .wasm32 [.u64 (2 ^ 32)] st0).toOption.isNone

-- `String.ofList`: consumes an exclusive list (cells freed) and builds the string.
private def listOf (st : HeapState) : List Char → Val × HeapState
  | [] => (.u64 0, st)
  | c :: cs =>
    let (tl, st₁) := listOf st cs
    let (id, st₂) := st₁.allocHeapCtor listConsTag [.u64 c.val.toUInt64, tl] []
    (.objPtr id, st₂)

#guard
  let (l, st₁) := listOf st0 ['h', 'é', '∀', '𝔸']
  match RnSym.stringMk.sem .x86_64 [l] st₁ with
  | .ok (.objPtr id, st) => (st.readStr id).toOption == some "hé∀𝔸" &&
      (match l with | .objPtr c => st.getObjRefCount c == 0 | _ => false)
  | _ => false
-- A surrogate code point is not a `Char`: fail-closed.
#guard
  let (id, st₁) := st0.allocHeapCtor listConsTag [.u64 0xD800, .u64 0] []
  (RnSym.stringMk.sem .x86_64 [.objPtr id] st₁).toOption.isNone

-- M8: `Name.beq` against `Lean.Name.beq`.
private partial def nameVal (st : HeapState) : Name → Val × HeapState
  | .anonymous => (.u64 0, st)
  | .str p s =>
    let (pv, st₁) := nameVal st p
    let (sid, st₂) := st₁.allocStr s
    let (id, st₃) := st₂.allocHeapCtor nameStrTag [pv, .objPtr sid] [.u64 (Name.str p s).hash]
    (.objPtr id, st₃)
  | .num p i =>
    let (pv, st₁) := nameVal st p
    let (id, st₂) := st₁.allocHeapCtor nameNumTag [pv, .u64 (tagSmallWord i)] [.u64 (Name.num p i).hash]
    (.objPtr id, st₂)

private def nameEqAgrees (a b : Name) : Bool :=
  let (va, st₁) := nameVal st0 a
  let (vb, st₂) := nameVal st₁ b
  okEq (RnSym.nameEq.sem .x86_64 [va, vb] st₂) (rnU8Bool (a == b), st₂)

private def sampleNames : List Name :=
  [.anonymous, `a, `b, `a.b, `a.c, `a.b.c, .num `a 0, .num `a 1, .num (.num `a 1) 2, `Lean.Syntax.ident,
    .str (.num `x 3) "y", .num .anonymous 7]

#guard sampleNames.all fun a => sampleNames.all fun b => nameEqAgrees a b
-- A malformed cell (wrong tag) fails closed.
#guard
  let (id, st₁) := st0.allocHeapCtor 5 [.u64 0, .u64 1] [.u64 0]
  (RnSym.nameEq.sem .x86_64 [.objPtr id, .u64 0] st₁).toOption.isNone

/-! ## End to end (M2–M5) -/

#eval show CoreM Unit from do
  let env ← getEnv
  for r in RnSym.all do
    let some (n, _) := reprNameLCNFTable.find? (·.2 == r) | throwError "table"
    expect (initReasonOf env n == .runtimeTable r.sym) s!"{n} is runtime_table:{r.sym}"
  let some (d, cs) ← ingest ``pw | throwError "pw rejected"
  expect (calls d.body == ["lean_native_rt_nat_pow"] && cs.isEmpty) "pw calls the nat_pow shim"
  let some (d, _) ← ingest ``usr | throwError "usr rejected"
  expect (calls d.body == ["lean_native_rt_string_of_usize"]) "usr calls string_of_usize"
  let some (d, _) ← ingest ``sol | throwError "sol rejected"
  expect (calls d.body == ["lean_native_rt_string_mk"]) "sol calls string_mk"
  let some (d, _) ← ingest ``nmEq | throwError "nmEq rejected"
  expect (calls d.body == ["lean_native_rt_name_eq"] && d.retTy == .i8) "nmEq calls name_eq (uint8_t)"
  let some (d, cs) ← ingest ``nb | throwError "nb rejected"
  expect (calls d.body == [libSymbol ``System.Platform.numBits]) "nb calls the numBits copy"
  expect (cs.any fun c => calls c.body == ["lean_native_rt_system_platform_nbits"]) "numBits calls nbits"
  -- M4: the whole `Nat.reprFast` closure (11 members) is copied, under private symbols only.
  let some (d, cs) ← ingest ``repLen | throwError "repLen rejected"
  expect (calls d.body == [libSymbol ``Nat.reprFast, "lean_native_rt_string_length"]) "repLen calls reprFast"
  expect (cs.length == 11 && cs.all (·.name.startsWith libSymbolPrefix)) "reprFast closure copied whole"
  expect (cs.all fun c => (calls c.body).all fun f =>
    f.startsWith libSymbolPrefix || f.startsWith "lean_native_") "copies only call copies or shims"
  -- Slice 33 (`H3.2-BA-STR-PTR`) admits `String.toUTF8` through its v4.35.0 `@[extern]`; on the
  -- v4.36.0 basis core implements it in Lean (`leanBody`), so `utfSize` stays fail-closed here.
  -- Slice 35 (`H3.2-STR-BASEIO-C12`) admits `Nat.gcd`, so `gcdRep` lowers.
  expect (← ingest ``utfSize).isNone "String.toUTF8 caller stays rejected on the v4.36.0 basis"
  expect (← ingest ``gcdRep).isSome "Nat.gcd caller lowered by Slice 35"
  -- M5: `@[export]` caller unchanged.
  expect (← ingest ``repExp).isNone "exported repExp stays rejected"

-- M2: without the shims the closure is not admissible (each member is a lean.h extern with no
-- library body, so `libCopyCandidate` refuses it).
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``Nat.pow, ``String.ofList, ``USize.repr, ``Lean.Name.beq, ``System.Platform.getNumBits] do
    expect (!libCalleeAdmit (initReasonOf env n)) s!"{n} is never a library copy"

end LeanNative.Tests.H3ReprNameTests
