import LeanNative.Proofs.H3.NatLoweringProofs
import LeanNative.Proofs.H3.NatBridge

/-!
# H3.2-N3 bitwise `Nat` entries (`H3NatBitwiseTests.lean`)

Kernel-checked (`decide` / `rfl`) and `#guard` tests for `lean_nat_shiftr`, `lean_nat_shiftl`,
`lean_nat_land`, `lean_nat_lor` and `lean_nat_lxor` (`lean.h:1780-1820`, v4.35.0). Each check
pins one mutant:

* M1 `shiftr` computed as `<<<`;
* M2 `land` / `lor` swapped;
* M3 a borrow flag flipped (also caught by `scripts/h3_runtime_sig_check.py`);
* M4 `Nat.pow` admitted without a `NatRtSym`;
* M5 an unknown extern returning `taggedPtr` admitted by the bridge;
* M6 `shiftr` by `≥ 64` masked instead of returning `0`;
* M7 `shiftl` past `maxSmallNat` truncated instead of allocating an owned `LeanMPZ`.
-/

namespace LeanNative.Tests.H3NatBitwiseTests

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime

/-- Run a binary entry on two encoded operands and decode the result (`none` on any error). -/
def run2 (arch : TargetArch) (f : FnSem) (a b : Nat) : Option Nat :=
  let (va, st1) := encodeNat arch HeapState.empty a
  let (vb, st2) := encodeNat arch st1 b
  match f [va, vb] st2 with
  | .ok (v, st') =>
    match decodeNat arch st' v with
    | .ok n => some n
    | .error _ => none
  | .error _ => none

/-- The result is a fresh `LeanMPZ` heap cell (an owned big `Nat`). -/
def run2Boxed (arch : TargetArch) (f : FnSem) (a b : Nat) : Bool :=
  let (va, st1) := encodeNat arch HeapState.empty a
  let (vb, st2) := encodeNat arch st1 b
  match f [va, vb] st2 with
  | .ok (.objPtr id, st') =>
    match st'.liveHeapObj id with
    | .ok o => o.tag == leanMPZTag && o.objFields.isEmpty && st'.getObjRefCount id == 1
    | .error _ => false
  | _ => false

/-- The heap holding the inputs is unchanged by the call (both arguments are borrowed). -/
def run2HeapUnchanged (arch : TargetArch) (f : FnSem) (a b : Nat) : Bool :=
  let (va, st1) := encodeNat arch HeapState.empty a
  let (vb, st2) := encodeNat arch st1 b
  match f [va, vb] st2 with
  | .ok (_, st') =>
    st2.heapObjs.all fun o =>
      (match st'.liveHeapObj o.id with | .ok o' => o' == o | .error _ => false) &&
        st'.getObjRefCount o.id == st2.getObjRefCount o.id
  | .error _ => false

/-! ## 1. Table closure, ABI signatures, C shim golden output -/

theorem bitwise_syms :
    NatRtSym.shiftr.sym = "lean_nat_shiftr" ∧ NatRtSym.shiftl.sym = "lean_nat_shiftl" ∧
    NatRtSym.land.sym = "lean_nat_land" ∧ NatRtSym.lor.sym = "lean_nat_lor" ∧
    NatRtSym.lxor.sym = "lean_nat_lxor" := by decide

-- M3: every bitwise entry is `[b_lean_obj_arg, b_lean_obj_arg] → lean_obj_res`.
theorem bitwise_sigs :
    [NatRtSym.shiftr, .shiftl, .land, .lor, .lxor].all
      (·.sig == ⟨[.borrowed, .borrowed], .owned⟩) = true := by decide

#guard NatRtSym.shiftr.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftr(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_shiftr(a0, a1); }"
#guard NatRtSym.shiftl.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_shiftl(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_shiftl(a0, a1); }"
#guard NatRtSym.land.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_land(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_land(a0, a1); }"
#guard NatRtSym.lor.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_lor(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_lor(a0, a1); }"
#guard NatRtSym.lxor.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_lxor(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_lxor(a0, a1); }"
#guard NatRtSym.shiftr.json ==
  "{\"sym\": \"lean_nat_shiftr\", \"shim\": \"lean_native_rt_nat_shiftr\", " ++
  "\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"lean_obj_res\"}"

/-! ## 2. LCNF classification (M4) and fail-closed bridge (M5) -/

#guard natRuntimeCalleeShim? ``Nat.shiftRight == some "lean_native_rt_nat_shiftr"
#guard natRuntimeCalleeShim? ``Nat.shiftLeft == some "lean_native_rt_nat_shiftl"
#guard natRuntimeCalleeShim? ``Nat.land == some "lean_native_rt_nat_land"
#guard natRuntimeCalleeShim? ``Nat.lor == some "lean_native_rt_nat_lor"
#guard natRuntimeCalleeShim? ``Nat.xor == some "lean_native_rt_nat_lxor"

-- M4: `Nat.pow` (and other non-admitted operations) have no `NatRtSym` and no shim.
theorem pow_not_admitted :
    natRtSymOfLCNFName? ``Nat.pow = none ∧ natRuntimeCalleeShim? ``Nat.pow = none ∧
    inNatRuntimeTable "lean_nat_pow" = false := by decide

-- M5: an unknown extern stays outside every `Nat` table, so the bridge reaches the fail-closed
-- `Unsupported external or non-scalar call` branch (`RealLCNFBridge.lean:878`).
theorem unknown_extern_rejected :
    natRuntimeCalleeShim? `Nat.unknownExtern = none ∧
    inNatRuntimeTable "lean_nat_unknown" = false ∧
    (natBridgeFuncTable .x86_64 "lean_native_rt_nat_unknown").isNone = true := by decide

-- Every bitwise shim resolves in the bridge table to its own reference semantics.
theorem bitwise_bridge_table (arch : TargetArch) :
    natBridgeFuncTable arch NatRtSym.shiftr.shim = some (rtNatShiftr arch) ∧
    natBridgeFuncTable arch NatRtSym.shiftl.shim = some (rtNatShiftl arch) ∧
    natBridgeFuncTable arch NatRtSym.land.shim = some (rtNatLand arch) ∧
    natBridgeFuncTable arch NatRtSym.lor.shim = some (rtNatLor arch) ∧
    natBridgeFuncTable arch NatRtSym.lxor.shim = some (rtNatLxor arch) :=
  ⟨Proofs.H3.NatBridge.natBridgeFuncTable_rt arch .shiftr,
   Proofs.H3.NatBridge.natBridgeFuncTable_rt arch .shiftl,
   Proofs.H3.NatBridge.natBridgeFuncTable_rt arch .land,
   Proofs.H3.NatBridge.natBridgeFuncTable_rt arch .lor,
   Proofs.H3.NatBridge.natBridgeFuncTable_rt arch .lxor⟩

/-! ## 3. Small-path semantics (M1, M2) -/

-- M1: `shiftr` is a right shift.
#guard run2 .x86_64 (rtNatShiftr .x86_64) 40 3 == some 5
#guard run2 .x86_64 (rtNatShiftr .x86_64) 1 1 == some 0
#guard run2 .x86_64 (rtNatShiftl .x86_64) 5 3 == some 40

-- M2: `land` and `lor` differ (12 = 0b1100, 10 = 0b1010).
#guard run2 .x86_64 (rtNatLand .x86_64) 12 10 == some 8
#guard run2 .x86_64 (rtNatLor .x86_64) 12 10 == some 14
#guard run2 .x86_64 (rtNatLxor .x86_64) 12 10 == some 6
#guard run2 .wasm32 (rtNatLand .wasm32) 12 10 == some 8
#guard run2 .wasm32 (rtNatLor .wasm32) 12 10 == some 14
#guard run2 .wasm32 (rtNatLxor .wasm32) 12 10 == some 6

/-! ## 4. Word-width boundaries (M6, M7) -/

-- M6: a small value shifted right by 63, 64 or 65 (LP64) and by 32/33 (ILP32) is 0, not masked.
#guard run2 .x86_64 (rtNatShiftr .x86_64) (2 ^ 63 - 1) 62 == some 1
#guard run2 .x86_64 (rtNatShiftr .x86_64) (2 ^ 63 - 1) 63 == some 0
#guard run2 .x86_64 (rtNatShiftr .x86_64) (2 ^ 63 - 1) 64 == some 0
#guard run2 .x86_64 (rtNatShiftr .x86_64) (2 ^ 63 - 1) 65 == some 0
#guard run2 .x86_64 (rtNatShiftr .x86_64) 7 128 == some 0
#guard run2 .wasm32 (rtNatShiftr .wasm32) (2 ^ 31 - 1) 32 == some 0
#guard run2 .wasm32 (rtNatShiftr .wasm32) (2 ^ 31 - 1) 33 == some 0

-- The guarded fast path agrees with the mathematical shift at and past the word width.
theorem shiftr_fast_64 : natShiftrFast .x86_64 5 64 = 0 := by decide
theorem shiftr_fast_65 : natShiftrFast .x86_64 5 65 = 0 := by decide
theorem shiftr_fast_63 : natShiftrFast .x86_64 (2 ^ 62) 62 = 1 := by decide

-- Big operands take the `lean_nat_big_shiftr` path.
#guard run2 .x86_64 (rtNatShiftr .x86_64) (2 ^ 100) 37 == some (2 ^ 63)
#guard run2 .x86_64 (rtNatShiftr .x86_64) (2 ^ 100) 38 == some (2 ^ 62)
#guard run2 .x86_64 (rtNatShiftr .x86_64) (2 ^ 100) 200 == some 0

-- M7: `shiftl` crossing `maxSmallNat` allocates an owned `LeanMPZ` with the exact value.
#guard run2 .x86_64 (rtNatShiftl .x86_64) 1 62 == some (2 ^ 62)
#guard run2 .x86_64 (rtNatShiftl .x86_64) 1 63 == some (2 ^ 63)
#guard run2Boxed .x86_64 (rtNatShiftl .x86_64) 1 63
#guard run2 .x86_64 (rtNatShiftl .x86_64) 3 64 == some (3 * 2 ^ 64)
#guard run2Boxed .x86_64 (rtNatShiftl .x86_64) 3 64
#guard run2 .x86_64 (rtNatShiftl .x86_64) (2 ^ 63 - 1) 1 == some (2 ^ 64 - 2)
#guard run2 .wasm32 (rtNatShiftl .wasm32) 1 31 == some (2 ^ 31)
#guard run2Boxed .wasm32 (rtNatShiftl .wasm32) 1 31

-- Big bitwise operands go through `lean_nat_big_{land,lor,xor}`; `land` demotes to small.
#guard run2 .x86_64 (rtNatLand .x86_64) (2 ^ 64 + 5) 7 == some 5
#guard run2 .x86_64 (rtNatLor .x86_64) (2 ^ 64) 1 == some (2 ^ 64 + 1)
#guard run2 .x86_64 (rtNatLxor .x86_64) (2 ^ 64 + 1) (2 ^ 64) == some 1

/-! ## 5. Borrowed arguments: the input heap is unchanged -/

#guard run2HeapUnchanged .x86_64 (rtNatShiftr .x86_64) (2 ^ 100) 3
#guard run2HeapUnchanged .x86_64 (rtNatShiftl .x86_64) (2 ^ 100) 3
#guard run2HeapUnchanged .x86_64 (rtNatLand .x86_64) (2 ^ 100) (2 ^ 70)
#guard run2HeapUnchanged .x86_64 (rtNatLor .x86_64) (2 ^ 100) (2 ^ 70)
#guard run2HeapUnchanged .x86_64 (rtNatLxor .x86_64) (2 ^ 100) (2 ^ 70)

end LeanNative.Tests.H3NatBitwiseTests
