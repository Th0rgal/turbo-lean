import LeanNative.Proofs.H3.NatConvLoweringProofs

/-!
# H3.2-N2 conversion tests (`docs/H3_RUNTIME_OBJECTS.md` §3.1)

Kernel theorems for the table, the ABI, and the two named vectors (`2^64 + 5 → 5`,
`2^64 - 1` round trip), plus `#guard` differentials of the lowered conversions against the
pure `Init` semantics on LP64 and ILP32.
-/

namespace LeanNative.Tests.H3NatConvTests

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.Nat
open LeanNative.Proofs.H3.NatConv

def isOkEq {α : Type} [BEq α] (e : Except UBError α) (expected : α) : Bool :=
  match e with | .ok v => v == expected | .error _ => false

/-! ## Table, ABI, and shim -/

theorem conv_table_size : NatConvSym.all.length = 4 := by decide

theorem conv_uint64_of_nat_hit :
    natConvRuntimeTable .x86_64 "lean_uint64_of_nat" =
      some (NatConvSym.uint64OfNat.entry .x86_64) :=
  natConvRuntimeTable_sym .x86_64 .uint64OfNat

theorem conv_of_nat_borrowed :
    ([NatConvSym.uint64OfNat, .usizeOfNat]).all (·.sig.args == [.borrowed]) = true := by decide

theorem conv_to_nat_scalar :
    NatConvSym.uint64ToNat.sig = ⟨[.scalar .u64], .owned⟩ ∧
    NatConvSym.usizeToNat.sig = ⟨[.scalar .usize], .owned⟩ := by decide

theorem conv_returns :
    NatConvSym.uint64OfNat.sig.ret = .scalar .u64 ∧
    NatConvSym.usizeOfNat.sig.ret = .scalar .usize := by decide

theorem conv_shim_not_key :
    inNatConvRuntimeTable NatConvSym.uint64OfNat.shim = false := by decide

/-! ## The two §3.1 vectors, kernel-checked -/

def runUInt (arch : TargetArch) (c : NatConvCode) : Except UBError UInt64 :=
  match evalCodeRt (natConvRuntimeTableFull arch) 64 VarEnv.empty HeapState.empty
      (lowerNatConvCode arch c) with
  | .ok (.u64 w, _) => .ok w
  | .ok _ => .error (.typeError "expected u64")
  | .error e => .error e

def runNat (arch : TargetArch) (c : NatConvCode) : Except UBError Nat :=
  match evalCodeRt (natConvRuntimeTableFull arch) 64 VarEnv.empty HeapState.empty
      (lowerNatConvCode arch c) with
  | .ok (v, st) => decodeNat arch st v
  | .error e => .error e

/-- `Nat.toUInt64 (2^64 + 5) = 5`, on both word widths. -/
theorem wrap_five_lp64 : runUInt .x86_64 witnessWrapCode = .ok 5 := by
  obtain ⟨v, st', he, hr, _, _⟩ :=
    lowerNatConvCode_sound .x86_64 64 (NatConvSrcEnv.empty .x86_64) VarEnv.empty HeapState.empty
      witnessWrapCode (.uint 5) heapIdsBounded_empty
      (envRefinesNatConvSrc_empty .x86_64 HeapState.empty) (witnessWrap_src .x86_64)
  have hv : v = .u64 5 := hr
  simp [runUInt, he, hv]

theorem wrap_five_ilp32 : runUInt .wasm32 witnessWrapCode = .ok 5 := by
  obtain ⟨v, st', he, hr, _, _⟩ :=
    lowerNatConvCode_sound .wasm32 64 (NatConvSrcEnv.empty .wasm32) VarEnv.empty HeapState.empty
      witnessWrapCode (.uint 5) heapIdsBounded_empty
      (envRefinesNatConvSrc_empty .wasm32 HeapState.empty) (witnessWrap_src .wasm32)
  have hv : v = .u64 5 := hr
  simp [runUInt, he, hv]

/-- `2^64 - 1` survives `Nat.toUInt64` and comes back through `UInt64.toNat`. -/
def roundTripMaxCode : NatConvCode :=
  .letBind 0 (.natLit (2 ^ 64 - 1))
    (.letBind 1 (.conv .toUInt64 0)
      (.letBind 2 (.conv .ofUInt64 1) (.ret 2)))

theorem round_trip_max_src (arch : TargetArch) :
    evalNatConvCode (NatConvSrcEnv.empty arch) roundTripMaxCode = .ok (.nat (2 ^ 64 - 1)) := by
  simp [roundTripMaxCode, evalNatConvCode, evalNatConvExpr, evalNatConv, NatConvSrcEnv.bind]

theorem round_trip_max_lp64 : runNat .x86_64 roundTripMaxCode = .ok (2 ^ 64 - 1) := by
  obtain ⟨v, st', he, hr, _, _⟩ :=
    lowerNatConvCode_sound .x86_64 64 (NatConvSrcEnv.empty .x86_64) VarEnv.empty HeapState.empty
      roundTripMaxCode (.nat (2 ^ 64 - 1)) heapIdsBounded_empty
      (envRefinesNatConvSrc_empty .x86_64 HeapState.empty) (round_trip_max_src .x86_64)
  simp [runNat, he, decodeNat_of_represents hr]

/-! ## Differentials over the §3.1 boundary vectors -/

def vectors : List Nat :=
  [0, 1, 5, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63,
   2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 5, 2 ^ 128 + 1, 10 ^ 40]

def toUIntCode (n : Nat) : NatConvCode :=
  .letBind 0 (.natLit n) (.letBind 1 (.conv .toUInt64 0) (.ret 1))

def ofUIntCode (w : UInt64) : NatConvCode :=
  .letBind 0 (.uintLit w) (.letBind 1 (.conv .ofUInt64 0) (.ret 1))

def toUSizeCode (n : Nat) : NatConvCode :=
  .letBind 0 (.natLit n) (.letBind 1 (.conv .toUSize 0) (.ret 1))

def diffToUInt (arch : TargetArch) (n : Nat) : Bool :=
  isOkEq (runUInt arch (toUIntCode n)) n.toUInt64

def diffOfUInt (arch : TargetArch) (w : UInt64) : Bool :=
  isOkEq (runNat arch (ofUIntCode w)) w.toNat

def diffToUSize (arch : TargetArch) (n : Nat) : Bool :=
  isOkEq (runUInt arch (toUSizeCode n)) (wordToNat (wordOfNat arch n)).toUInt64

end LeanNative.Tests.H3NatConvTests

open LeanNative.Tests.H3NatConvTests
open LeanNative.Runtime

#guard NatConvSym.uint64OfNat.cDef ==
  "LEAN_EXPORT uint64_t lean_native_rt_uint64_of_nat(b_lean_obj_arg a0) { return lean_uint64_of_nat(a0); }"
#guard NatConvSym.usizeOfNat.cDef ==
  "LEAN_EXPORT size_t lean_native_rt_usize_of_nat(b_lean_obj_arg a0) { return lean_usize_of_nat(a0); }"
#guard NatConvSym.uint64ToNat.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_uint64_to_nat(uint64_t a0) { return lean_uint64_to_nat(a0); }"
#guard NatConvSym.usizeToNat.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_usize_to_nat(size_t a0) { return lean_usize_to_nat(a0); }"

#guard vectors.all (diffToUInt .x86_64)
#guard vectors.all (diffToUInt .wasm32)
#guard vectors.all fun n => diffOfUInt .x86_64 n.toUInt64
#guard vectors.all fun n => diffOfUInt .wasm32 n.toUInt64
#guard vectors.all (diffToUSize .x86_64)
#guard vectors.all (diffToUSize .wasm32)

#guard wordToNat (wordOfNat .wasm32 (2 ^ 64 + 5)) == 5
#guard wordToNat (wordOfNat .x86_64 (2 ^ 32 + 5)) == 2 ^ 32 + 5
