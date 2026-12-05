import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.LibClosure

/-!
# H3.2-X (Slice 10) bridge tests: `mixHash`, `String` callee shims, library closure

Each mutant M1–M7 of the Slice 10 design is killed by a registered theorem (checked below with
`isRegisteredTheorem`) and, where it concerns the ingest pipeline, by an end-to-end run of
`ingestImpureDeclWithLibM` on a declaration compiled in this file.
-/

namespace LeanNative.Tests.H3LibClosureTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.Runtime

def kw : List String := ["alpha", "beta"]
def kwLen (_ : Unit) : Nat := kw.length
def rng (n : Nat) : List Nat := List.range n
def rep (n : Nat) : String := Nat.repr n
def gcd' (a b : Nat) : Nat := Nat.gcd a b
def log2' (a : Nat) : Nat := Nat.log2 a
def bs (s : String) : Nat := s.utf8ByteSize
def ap (a b : String) : String := a ++ b
def mh (a b : UInt64) : UInt64 := mixHash a b

private partial def calls : LNIRCode → List String
  | .letBind _ _ (.call f _ _) k => f :: calls k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => calls k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => calls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => calls t ++ calls e
  | _ => []

/-- Ingest `n` with library closure; `none` when rejected. -/
private def ingest (n : Name) : CoreM (Option (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try some <$> ingestImpureDeclWithLibM d #[] .x86_64 true true catch _ => pure none

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3LibClosureTests: {msg}"

/-! ## Registered theorems (one per mutant, plus the declaration theorems) -/

#guard [ "MixHashBridge.lowerRealLCNFDecl_sound_mixHash", "MixHashBridge.mixHash_r48_mutant_killed",
    "MixHashBridge.mixHash_swap_mutant_killed", "StrBridge.lowerRealLCNFDecl_sound_str_mix",
    "StrBridge.lowerRealLCNFDecl_sound_rt_all", "StrBridge.utf8ByteSize_i64_mutant_rejected",
    "StrBridge.append_owned_mutant_rejected", "LibClosure.lowerRealLCNFDecl_sound_lib_rt",
    "LibClosure.transitive_mutant_killed", "LibClosure.open_closure_rejected",
    "LibClosure.implementedBy_not_admitted", "LibClosure.implementedBy_member_rejected",
    "LibClosure.stock_symbol_mutant_killed", "LibClosure.libCopyMetadata_fresh",
    "LibClosure.closed_copy_not_global", "LibClosure.rtBridgeFuncTable_lib_none" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3." ++ n)

/-! ## 10b: `mixHash` (M5) -/

#guard mixHashCalleeShim? ``mixHash == some "lean_native_rt_uint64_mix_hash"
#eval show CoreM Unit from do
  expect (initReasonOf (← getEnv) ``mixHash == .runtimeTable "lean_uint64_mix_hash") "mixHash is runtime_table"
  let some (d, cs) ← ingest ``mh | throwError "mh rejected"
  expect (calls d.body == ["lean_native_rt_uint64_mix_hash"] && cs.isEmpty) "mh calls the exact mixHash shim"
  expect (d.retTy == .i64) "mh returns i64"

/-! ## 10a′: `String` callee shims (M3, M4) -/

#eval show CoreM Unit from do
  let some (d, cs) ← ingest ``bs | throwError "bs rejected"
  expect (calls d.body == ["lean_native_rt_string_utf8_byte_size"] && cs.isEmpty) "bs calls the shim"
  -- M3: the result is a boxed (tagged) `Nat`, not a raw `i64`.
  expect (d.retTy == .taggedPtr) "utf8ByteSize returns taggedPtr"
  let some (d, _) ← ingest ``ap | throwError "ap rejected"
  expect (calls d.body == ["lean_native_rt_string_append"]) "ap calls the append shim"
-- M4: `append` consumes its first argument and borrows its second.
#guard strSigBorrows .append == [false, true]
#guard strCalleeRetTy .utf8ByteSize == .taggedPtr && strCalleeRetTy .length == .taggedPtr
#guard strCalleeRetTy .decEq == .i8 && strCalleeRetTy .hash == .i64

/-! ## 10a: library closure (M1, M2, M6, M7) -/

#eval show CoreM Unit from do
  let some (d, cs) ← ingest ``rng | throwError "rng rejected"
  -- M6: copies live under private `_lean_native_lib_*` symbols, never the stock `l_*` symbol.
  expect (calls d.body == ["_lean_native_lib_List_range"]) "rng calls its private copy"
  expect (cs.map (·.name) == ["_lean_native_lib_List_range", "_lean_native_lib_List_range_loop"])
    "rng copies the whole transitive closure (M1)"
  expect (cs.all fun c => c.name.startsWith libSymbolPrefix) "every copy is private"
  expect (cs.all fun c => (calls c.body).all fun f =>
    f.startsWith libSymbolPrefix || f.startsWith "lean_native_") "copies only call copies or runtime shims"
  let some (d, cs) ← ingest ``kwLen | throwError "kwLen rejected"
  -- M7: the closed term is a fresh copy recomputed on use, not a shared global.
  expect (match calls d.body with
    | [f] => f.startsWith libSymbolPrefix && f.endsWith "kwLen___closed__0" | _ => false) "kwLen calls its closed copy"
  expect (cs.length == 5) "kwLen copies five declarations"
  -- M2: `Nat.repr` is `implemented_by` (`Nat.reprFast`): its own body is never copied. Since
  -- H3.2-REPR-NAME (Slice 24) the `Nat.reprFast` closure is fully served by shims, so `rep` calls
  -- the copy of the implementation, never a copy of `Nat.repr`.
  expect (initReasonOf (← getEnv) ``Nat.repr != .leanBody) "Nat.repr is not a leanBody"
  let some (d, cs) ← ingest ``rep | throwError "rep rejected"
  expect (calls d.body == [libSymbol ``Nat.reprFast]) "rep calls the Nat.reprFast copy"
  expect (!(cs.any fun c => c.name == libSymbol ``Nat.repr)) "Nat.repr itself is never copied"
  -- `Nat.gcd` is now admitted by Slice 35 (`H3.2-STR-BASEIO-C12`); an unshimmed extern (`Nat.log2`)
  -- still keeps its caller fail-closed.
  expect (← ingest ``gcd').isSome "gcd' lowered via Slice 35 shim"
  expect (← ingest ``log2').isNone "log2' stays fail-closed"

#guard !libCalleeAdmit (.implementedBy ``Nat.reprFast)
#guard libCalleeAdmit .leanBody
#guard libClosureMaxSize == 96
#guard (libSymbol ``List.range).startsWith "_lean_native_lib_"

end LeanNative.Tests.H3LibClosureTests
