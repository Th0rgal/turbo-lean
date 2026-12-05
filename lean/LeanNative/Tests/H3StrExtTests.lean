import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.StrExtBridge

/-!
# H3.2-STR-BASEIO-C12 (Slice 35) tests: 20 extended shims, `libClosureMaxSize`, and Part 3 C1.2

Mutants killed & end-to-end checks:
- M1 Batch-2 deferred symbols: `IO.getStdout`, `IO.getStderr`, `Runtime.markPersistent`,
  `ByteArray.mk`, `ByteArray.data`, `String.toList`, `ptrAddrUnsafe` stay rejected.
- M2 ownership & symbol checks: exact pinned `v4.35.0` impure `(isErased, borrow, isVoid)` shape
  verified live against the toolchain environment for all 20 entries.
- M3 hosted-only & slice guards: `IO.monoMsNow`, `IO.monoNanosNow`, `getHardwareConcurrency`, and
  `ByteArray.get!` are rejected on freestanding `.thumbv8mMain`; `ByteArray.get!` on Stage 1B
  slice (`ByteArray → Nat → UInt8`) stays suppressed when `sliceInScope`.
- M4 `Array.get!Internal` panic-default & element-type safety:
  - `Array String` with guaranteed `obj` default (`""`) lowers cleanly with 3 runtime args;
  - `Array UInt8` (`.box`-ed scalar default + unboxed result) stays rejected;
  - `Array (Option Nat)` (untagged nullary `none` default) stays rejected.
- M5 Part 3 C1.2 `cases`-arm `.oproj` & loose-bvar `.fap` returns:
  - `cases` on closed `Option MyRec` (universe-polymorphic `Option` with erased mono levels)
    propagates `MyRec` to `.oproj 0` and lowers `.sproj`;
  - `ctorFieldTypeAt?` fails closed (`none`) on loose bvars and mismatched/generic scrutinees;
  - saturated `.fap` returning loose-bvar `PolyBox α` seeds only the single-ctor name without
    inserting loose-bvar types into `sm`, lowering scalar projection on the result.
-/

namespace LeanNative.Tests.H3StrExtTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.Semantics LeanNative.Runtime

/-! ## Fixtures -/

def tStrIsEmpty (s : String) : Bool := String.Internal.isEmpty s
def tStrFoldl (f : String → Char → String) (init s : String) : String := String.Internal.foldl f init s
def tStrExtract (s : String) (b e : s.Pos) : String := String.extract b e
def tRawExtract (s : String) (b e : String.Pos.Raw) : String := String.Pos.Raw.extract s b e
def tRawGet (s : String) (p : String.Pos.Raw) : Char := String.Pos.Raw.get s p
def tRawNext (s : String) (p : String.Pos.Raw) : String.Pos.Raw := String.Pos.Raw.next s p
def tRawSet (s : String) (p : String.Pos.Raw) (c : Char) : String := String.Pos.Raw.set s p c
def tMemcmp (a b : String) (ls rs len : String.Pos.Raw)
    (h1 : len.offsetBy ls ≤ a.rawEndPos) (h2 : len.offsetBy rs ≤ b.rawEndPos) : Bool :=
  String.Slice.Pattern.Internal.memcmpStr a b ls rs len h1 h2
def tStrCompare (a b : String) : Ordering := String.compare a b
def tNatGcd (a b : Nat) : Nat := Nat.gcd a b
def tMonoMs : BaseIO Nat := IO.monoMsNow
def tMonoNanos : BaseIO Nat := IO.monoNanosNow
def tHwConc (u : Unit) : UInt32 := System.Platform.Internal.getHardwareConcurrency u
def tRawAtEnd (s : String) (p : String.Pos.Raw) : Bool := String.Pos.Raw.atEnd s p
def tGetUtf8Byte (s : String) (p : String.Pos.Raw) (h : p < s.rawEndPos) : UInt8 :=
  String.getUTF8Byte s p h
def tExprData (e : Lean.Expr) : Lean.Expr.Data := Lean.Expr.data e
def tBaGetHosted (b : ByteArray) (i : Nat) : UInt8 × ByteArray := (ByteArray.get! b i, b)
def tArrGetStr (a : Array String) (i : Nat) : String := Array.get!Internal (a.push "y") i
def tArrGetU8 (a : Array UInt8) (i : Nat) : UInt8 := Array.get!Internal a i
def tArrGetOpt (a : Array (Option Nat)) (i : Nat) : Option Nat := Array.get!Internal (a.push none) i
def tCharOfNatAux (n : Nat) (h : n.isValidChar) : Char := Char.ofNatAux n h
def tU32OfBitVec (bv : BitVec 32) : UInt32 := UInt32.ofBitVec bv

-- Part 3 fixtures: closed multi-ctor `Option MyRec` and loose-bvar single-ctor `PolyBox α`.
structure MyRec where
  flag : Bool
  count : UInt64
  label : String

structure PolyBox (α : Type) where
  flag : Bool
  payload : α
  code : UInt32

def mkPolyBox {α : Type} (x : α) (c : UInt32) : PolyBox α :=
  { flag := true, payload := x, code := c }

def casesOptMyRec (o : Option MyRec) : UInt64 :=
  match o with
  | some r => if r.flag then r.count else 0
  | none => 42

def looseFapPolyBox {α : Type} (x : α) (c : UInt32) : UInt32 :=
  let b := mkPolyBox x c
  if b.flag then b.code else 0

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

private def ingestWith (arch : TargetArch) (n : Name) (locals : Array Name := #[]) :
    CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d locals arch true true
  catch e => return .error (← e.toMessageData.toString)

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3StrExtTests: {msg}"

/-! ## Registered theorems -/

#guard [ "strExtSym_shim_not_builtin", "strExtSym_find_shim", "strExtBridgeFuncTable_sym",
    "strExtBridgeFuncTable_shim", "funcsRel_strext", "lowerRealLCNFDecl_sound_strext",
    "rtBaStrBridgeFuncTable_strext_none", "funcsRel_rt_strext",
    "lowerRealLCNFDecl_sound_rt_strext", "libSymbol_ne_strExt", "rtStrExtBridgeFuncTable_lib_none",
    "lowerRealLCNFDecl_sound_lib_rt_strext", "strExtLCNF_closed", "strExtLCNF_shims",
    "strExt_ownership_mutant_rejected", "strExt_symbol_mutant_rejected",
    "strExt_erased_shape_required", "strExt_admit_exact", "strExt_hosted_and_slice_guards",
    "strExt_retTy_exact", "strExt_readOnly_pure", "strExt_byteArrayGet_oob_zero",
    "strExt_arrayGet_bad_default_rejected", "strExt_ctorFieldTypeAt_rejects_loose",
    "strExt_arrayReadArgIndex_arrayGet", "strExt_arity_rejected" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.StrExtBridge." ++ n)

/-! ## Table closure & disjointness -/

#guard StrExtSym.all.length == 20
#guard StrExtSym.all.all fun r => inInitRuntimeTable r.sym
#guard StrExtSym.all.all fun r =>
  !inRuntimeTable r.sym && !inNatRuntimeTable r.sym && (StrSym.ofSym? r.sym).isNone &&
    (ArrSym.ofSym? r.sym).isNone && (BaSym.ofSym? r.sym).isNone && !inIntRuntimeTable r.sym &&
    !inMixHashRuntimeTable r.sym && !inReprNameRuntimeTable r.sym && !inConvBaEmptyRuntimeTable r.sym &&
    !inPanicRuntimeTable r.sym && !inExprDataRuntimeTable r.sym && !inBaStrRuntimeTable r.sym
#guard (strExtLCNFTable.map Prod.fst).all LeanNative.IR.libServedByShim
-- M1: deferred Batch-2B symbols stay out of `libServedByShim`; `IO.getStdout`/`IO.getStderr`
-- stay out of `strExtRuntimeCalleeShim?` (served by Slice 37 `HostedIoFsLowering`).
#guard ![``Runtime.markPersistent, ``ByteArray.mk,
    ``ByteArray.data, ``String.toList, ``ptrAddrUnsafe].any LeanNative.IR.libServedByShim
#guard ![``IO.getStdout, ``IO.getStderr, ``Runtime.markPersistent, ``ByteArray.mk,
    ``ByteArray.data, ``String.toList, ``ptrAddrUnsafe].any fun n =>
  (strExtRuntimeCalleeShim? n).isSome

/-! ## Reference model checks -/

#guard
  let (sid1, st1) := (HeapState.empty).allocStr "abc"
  let (sid2, st2) := st1.allocStr "abd"
  match rtStringCompare [.objPtr sid1, .objPtr sid2] st2,
        rtStringCompare [.objPtr sid1, .objPtr sid1] st2,
        rtStringCompare [.objPtr sid2, .objPtr sid1] st2,
        rtStringUtf8AtEnd .x86_64 [.objPtr sid1, .u64 (tagSmallWord 2)] st2,
        rtStringUtf8AtEnd .x86_64 [.objPtr sid1, .u64 (tagSmallWord 3)] st2,
        rtStringGetByteFast .x86_64 [.objPtr sid1, .u64 (tagSmallWord 1)] st2 with
  | .ok (.u64 0, _), .ok (.u64 1, _), .ok (.u64 2, _),
    .ok (.u64 0, _), .ok (.u64 1, _), .ok (.u64 0x62, _) => true
  | _, _, _, _, _, _ => false

#guard
  let st0 := HeapState.empty
  match rtNatGcd .x86_64 [.u64 (tagSmallWord 48), .u64 (tagSmallWord 18)] st0,
        rtUInt32OfNat .x86_64 [.u64 (tagSmallWord 0x1234)] st0,
        rtUInt32OfNatMk .x86_64 [.u64 (tagSmallWord 99)] st0 with
  | .ok (.u64 g, _), .ok (.u64 0x1234, _), .ok (.u64 99, _) => g == tagSmallWord 6
  | _, _, _ => false

/-! ## End-to-end bridge ingestion & mutant kills -/

#eval show CoreM Unit from do
  let env ← getEnv
  -- M2: every one of the 20 constants matches its exact pinned v4.35.0 reason & impure signature.
  for (n, r) in strExtLCNFTable do
    expect (initReasonOf env n == .runtimeTable r.sym) s!"{n}: expected runtimeTable {r.sym}"
    let some sig ← getImpureSignature? n | throwError s!"no impure signature for {n}"
    let paramInfo := sig.params.toList.map fun p =>
      (p.type.isErased, p.borrow, p.type.consumeMData == .const ``lcVoid [])
    expect (strExtCalleeAdmit? n (initReasonOf env n) (some paramInfo) == some r.shim)
      s!"{n}: strExtCalleeAdmit? failed on real paramInfo {reprStr paramInfo}"

  -- Positive end-to-end checks for all 20 shims (exact shim name + exact runtime arg count).
  let positiveCases : List (Name × String × Nat) :=
    [ (``tStrIsEmpty,   "lean_native_rt_string_isempty",                    1)
    , (``tStrFoldl,     "lean_native_rt_string_foldl",                      3)
    , (``tStrExtract,   "lean_native_rt_string_utf8_extract_fast",          3)
    , (``tRawExtract,   "lean_native_rt_string_utf8_extract",               3)
    , (``tRawGet,       "lean_native_rt_string_utf8_get",                   2)
    , (``tRawNext,      "lean_native_rt_string_utf8_next",                  2)
    , (``tRawSet,       "lean_native_rt_string_utf8_set",                   3)
    , (``tMemcmp,       "lean_native_rt_string_memcmp",                     5)
    , (``tStrCompare,   "lean_native_rt_string_compare",                    2)
    , (``tNatGcd,       "lean_native_rt_nat_gcd",                           2)
    , (``tMonoMs,       "lean_native_rt_io_mono_ms_now",                    0)
    , (``tMonoNanos,    "lean_native_rt_io_mono_nanos_now",                 0)
    , (``tHwConc,       "lean_native_rt_internal_get_hardware_concurrency", 1)
    , (``tRawAtEnd,     "lean_native_rt_string_utf8_at_end",                2)
    , (``tGetUtf8Byte,  "lean_native_rt_string_get_byte_fast",              2)
    , (``tExprData,     "lean_native_rt_expr_data",                         1)
    , (``tBaGetHosted,  "lean_native_rt_byte_array_get",                    2)
    , (``tArrGetStr,    "lean_native_rt_array_get",                         3)
    , (``tCharOfNatAux, "lean_native_rt_uint32_of_nat",                     1)
    , (``tU32OfBitVec,  "lean_native_rt_uint32_of_nat_mk",                  1)
    ]
  for (fn, shim, k) in positiveCases do
    match ← ingestWith .x86_64 fn with
    | .ok (d, _) =>
      expect ((calls d.body).contains shim) s!"{fn}: expected {shim}, got {calls d.body}"
      expect (callArgs shim d.body == [k]) s!"{fn}: expected {k} runtime args for {shim}, got {callArgs shim d.body}"
    | .error e => throwError s!"{fn} rejected: {e}"

  -- M3: hosted-only ops stay rejected on freestanding embedded targets.
  for fn in [``tMonoMs, ``tMonoNanos, ``tHwConc, ``tBaGetHosted] do
    match ← ingestWith .thumbv8mMain fn with
    | .ok _ => throwError s!"M3 failed: {fn} must be rejected on freestanding thumbv8mMain"
    | .error _ => pure ()

  -- M4a/M4b: `Array.get!Internal` rejects scalar-element (`UInt8`, `.box` default + unbox)
  -- and nullary-default (`Option Nat`, untagged `none`) callers fail-closed.
  match ← ingestWith .x86_64 ``tArrGetU8 with
  | .ok _ => throwError "M4a failed: Array.get!Internal on UInt8 must stay rejected"
  | .error _ => pure ()
  match ← ingestWith .x86_64 ``tArrGetOpt with
  | .ok _ => throwError "M4b failed: Array.get!Internal on Option Nat (nullary default) must stay rejected"
  | .error _ => pure ()

  -- M5 (Part 3): `cases` on closed `Option MyRec` (universe-polymorphic with erased mono levels)
  -- and loose-bvar saturated `.fap` returning `PolyBox α`.
  expect (ctorFieldTypeAt? env (.app (.const ``Option []) (.const ``MyRec [])) ``Option.some 0 ==
    some (.const ``MyRec [])) "Option MyRec mono (erased levels) resolves field 0 to MyRec"
  expect (ctorFieldTypeAt? env (.app (.const ``Option []) (.bvar 0)) ``Option.some 0 == none)
    "Option #0 (loose bvar) fails closed"
  expect (ctorFieldTypeAt? env (.const ``lcErased []) ``MyRec.mk 0 == none)
    "generic/erased scrutinee type fails closed"
  match ← ingestWith .x86_64 ``casesOptMyRec with
  | .ok _ => pure ()
  | .error e => throwError s!"casesOptMyRec rejected: {e}"
  match ← ingestWith .x86_64 ``looseFapPolyBox #[``mkPolyBox] with
  | .ok _ => pure ()
  | .error e => throwError s!"looseFapPolyBox rejected: {e}"

  IO.println "H3StrExtTests: all Slice 35 checks and mutants passed"

end LeanNative.Tests.H3StrExtTests
