import LeanNative.Proofs.H3.NatLoweringProofs

/-!
# H3.2-N1 `Nat` runtime, lowering, and differential unit tests (`H3NatTests.lean`)

Kernel-checked theorems (`rfl` / `decide` / `lowerNatCode_sound`, zero `native_decide`, zero `sorry`)
plus `#guard` differential checks over the `docs/H3_RUNTIME_OBJECTS.md` §3.1 operand vectors for
both LP64 (`TargetArch.x86_64`) and ILP32 (`TargetArch.wasm32`), covering:
* all small→big promotions and big→small demotions;
* `sub` underflow, `div`/`mod` by zero, and `mul` overflow detection;
* `Nat`-bearing constructors, field projections, and `ite` branching;
* `NatRtSym` closure, ABI signatures, and C shim golden output;
* `encodeNatDec` / `decodeNatDec?` decimal literal round-trips.
-/

namespace LeanNative.Tests.H3NatTests

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.Nat

/-! ## Helper for `Except` comparison in `#guard` -/

def isOkEq {α : Type} [BEq α] (e : Except UBError α) (expected : α) : Bool :=
  match e with
  | .ok v => v == expected
  | .error _ => false

/-! ## 1. Table closure, ABI signatures, and C shim golden checks -/

theorem nat_table_size : NatRtSym.all.length = 14 := by decide

theorem nat_add_hit :
    natRuntimeTable .x86_64 "lean_nat_add" = some (NatRtSym.add.entry .x86_64) :=
  natRuntimeTable_sym .x86_64 .add

theorem nat_all_borrowed :
    NatRtSym.all.all (fun r => r.sig.args.all (· == .borrowed)) = true := by decide

theorem nat_arith_returns_owned :
    ([NatRtSym.succ, .add, .sub, .mul, .div, .mod]).all (·.sig.ret == .owned) = true := by decide

theorem nat_cmp_returns_u8 :
    ([NatRtSym.decEq, .decLt, .decLe]).all (·.sig.ret == .scalar .u8) = true := by decide

theorem nat_shim_not_key :
    inNatRuntimeTable NatRtSym.add.shim = false := by decide

theorem nat_unsupported_absent :
    inNatRuntimeTable "lean_nat_pow" = false ∧
    inNatRuntimeTable "lean_nat_gcd" = false ∧
    inNatRuntimeTable "lean_nat_log2" = false := by decide

#guard NatRtSym.succ.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_succ(b_lean_obj_arg a0) { return lean_nat_succ(a0); }"
#guard NatRtSym.add.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_add(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_add(a0, a1); }"
#guard NatRtSym.sub.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_sub(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_sub(a0, a1); }"
#guard NatRtSym.mul.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_mul(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_mul(a0, a1); }"
#guard NatRtSym.div.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_div(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_div(a0, a1); }"
#guard NatRtSym.mod.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_nat_mod(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_mod(a0, a1); }"
#guard NatRtSym.decEq.cDef ==
  "LEAN_EXPORT uint8_t lean_native_rt_nat_dec_eq(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_dec_eq(a0, a1); }"
#guard NatRtSym.decLt.cDef ==
  "LEAN_EXPORT uint8_t lean_native_rt_nat_dec_lt(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_dec_lt(a0, a1); }"
#guard NatRtSym.decLe.cDef ==
  "LEAN_EXPORT uint8_t lean_native_rt_nat_dec_le(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_nat_dec_le(a0, a1); }"
#guard NatRtSym.add.json ==
  "{\"sym\": \"lean_nat_add\", \"shim\": \"lean_native_rt_nat_add\", " ++
  "\"args\": [\"b_lean_obj_arg\", \"b_lean_obj_arg\"], \"ret\": \"lean_obj_res\"}"

/-! ## 2. Representation boundary tests (small vs boxed `LeanMPZ`) -/

def isBoxedMPZ (st : HeapState) (v : Val) : Bool :=
  match v with
  | .objPtr id =>
    match st.liveHeapObj id with
    | .ok o => o.tag == leanMPZTag && o.objFields.isEmpty
    | .error _ => false
  | _ => false

def isTaggedSmallVal (v : Val) : Bool :=
  match v with
  | .u64 w => isTaggedScalarWord w
  | _ => false

-- LP64 boundary: 2^63 - 1 is tagged scalar; 2^63 is boxed LeanMPZ
#guard
  let (v, st) := encodeNat .x86_64 HeapState.empty (2 ^ 63 - 1)
  isTaggedSmallVal v && st.heapObjs.isEmpty && isOkEq (decodeNat .x86_64 st v) (2 ^ 63 - 1)

#guard
  let (v, st) := encodeNat .x86_64 HeapState.empty (2 ^ 63)
  isBoxedMPZ st v && isOkEq (decodeNat .x86_64 st v) (2 ^ 63)

-- ILP32 boundary: 2^31 - 1 is tagged scalar; 2^31 is boxed LeanMPZ
#guard
  let (v, st) := encodeNat .wasm32 HeapState.empty (2 ^ 31 - 1)
  isTaggedSmallVal v && st.heapObjs.isEmpty && isOkEq (decodeNat .wasm32 st v) (2 ^ 31 - 1)

#guard
  let (v, st) := encodeNat .wasm32 HeapState.empty (2 ^ 31)
  isBoxedMPZ st v && isOkEq (decodeNat .wasm32 st v) (2 ^ 31)

-- Small→big promotion on add: (2^63 - 1) + 1 = 2^63 (boxed)
#guard
  let (v1, st1) := encodeNat .x86_64 HeapState.empty (2 ^ 63 - 1)
  let (v2, st2) := encodeNat .x86_64 st1 1
  match rtNatAdd .x86_64 [v1, v2] st2 with
  | .ok (vr, str) => isBoxedMPZ str vr && isOkEq (decodeNat .x86_64 str vr) (2 ^ 63)
  | .error _ => false

-- Big→small demotion on sub: (2^63) - 1 = 2^63 - 1 (tagged scalar)
#guard
  let (v1, st1) := encodeNat .x86_64 HeapState.empty (2 ^ 63)
  let (v2, st2) := encodeNat .x86_64 st1 1
  match rtNatSub .x86_64 [v1, v2] st2 with
  | .ok (vr, str) => isTaggedSmallVal vr && isOkEq (decodeNat .x86_64 str vr) (2 ^ 63 - 1)
  | .error _ => false

-- Small×small overflow→big on mul: 2^32 * 2^31 = 2^63 (boxed via overflow guard)
#guard
  let (v1, st1) := encodeNat .x86_64 HeapState.empty (2 ^ 32)
  let (v2, st2) := encodeNat .x86_64 st1 (2 ^ 31)
  match rtNatMul .x86_64 [v1, v2] st2 with
  | .ok (vr, str) => isBoxedMPZ str vr && isOkEq (decodeNat .x86_64 str vr) (2 ^ 63)
  | .error _ => false

-- Big÷big demotion to small: 2^64 / 2^64 = 1 (tagged scalar)
#guard
  let (v1, st1) := encodeNat .x86_64 HeapState.empty (2 ^ 64)
  let (v2, st2) := encodeNat .x86_64 st1 (2 ^ 64)
  match rtNatDiv .x86_64 [v1, v2] st2 with
  | .ok (vr, str) => isTaggedSmallVal vr && isOkEq (decodeNat .x86_64 str vr) 1
  | .error _ => false

-- Big%small demotion to small: (2^64 + 7) % 10 = 3 (tagged scalar)
#guard
  let (v1, st1) := encodeNat .x86_64 HeapState.empty (2 ^ 64 + 7)
  let (v2, st2) := encodeNat .x86_64 st1 10
  match rtNatMod .x86_64 [v1, v2] st2 with
  | .ok (vr, str) => isTaggedSmallVal vr && isOkEq (decodeNat .x86_64 str vr) 3
  | .error _ => false

/-! ## 3. Full differential matrix over `docs/H3_RUNTIME_OBJECTS.md` §3.1 operand vectors -/

def lp64Vectors : List Nat :=
  [0, 1, 2 ^ 63 - 2, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 128 + 1, 10 ^ 40]

def ilp32Vectors : List Nat :=
  [0, 1, 2 ^ 31 - 2, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 64]

def runLoweredNat (arch : TargetArch) (c : NatCode) : Except UBError Nat :=
  match evalCodeRt (natRuntimeTableFull arch) 64 VarEnv.empty HeapState.empty (lowerNatCode arch c) with
  | .ok (v, st) => decodeNat arch st v
  | .error e => .error e

def runLoweredBool (arch : TargetArch) (c : NatCode) : Except UBError Bool :=
  match evalCodeRt (natRuntimeTableFull arch) 64 VarEnv.empty HeapState.empty (lowerNatCode arch c) with
  | .ok (.bool b, _) => .ok b
  | .ok _ => .error (.typeError "expected bool")
  | .error e => .error e

def diffBinOp (arch : TargetArch) (op : NatOp) (a b : Nat) : Bool :=
  let code : NatCode :=
    .letBind 0 (.lit a) (.letBind 1 (.lit b) (.letBind 2 (.binOp op 0 1) (.ret 2)))
  isOkEq (runLoweredNat arch code) (evalNatOp op a b)

def diffCmpOp (arch : TargetArch) (op : NatCmp) (a b : Nat) : Bool :=
  let code : NatCode :=
    .letBind 0 (.lit a) (.letBind 1 (.lit b) (.letBind 2 (.cmp op 0 1) (.ret 2)))
  isOkEq (runLoweredBool arch code) (evalNatCmp op a b)

def diffSucc (arch : TargetArch) (a : Nat) : Bool :=
  let code : NatCode :=
    .letBind 0 (.lit a) (.letBind 1 (.unary .succ 0) (.ret 1))
  isOkEq (runLoweredNat arch code) (a + 1)

def allBinOps : List NatOp := [.add, .sub, .mul, .div, .mod]
def allCmpOps : List NatCmp := [.eq, .lt, .le]

-- 9×9×5 = 405 arithmetic differential checks on LP64
#guard lp64Vectors.all fun a => lp64Vectors.all fun b => allBinOps.all fun op => diffBinOp .x86_64 op a b
-- 9×9×3 = 243 comparison differential checks on LP64
#guard lp64Vectors.all fun a => lp64Vectors.all fun b => allCmpOps.all fun op => diffCmpOp .x86_64 op a b
-- 9 succ differential checks on LP64
#guard lp64Vectors.all fun a => diffSucc .x86_64 a

-- 8×8×5 = 320 arithmetic differential checks on ILP32 (wasm32)
#guard ilp32Vectors.all fun a => ilp32Vectors.all fun b => allBinOps.all fun op => diffBinOp .wasm32 op a b
-- 8×8×3 = 192 comparison differential checks on ILP32 (wasm32)
#guard ilp32Vectors.all fun a => ilp32Vectors.all fun b => allCmpOps.all fun op => diffCmpOp .wasm32 op a b
-- 8 succ differential checks on ILP32 (wasm32)
#guard ilp32Vectors.all fun a => diffSucc .wasm32 a

/-! ## 4. Constructor carrying two `Nat` fields + projection + `ite` branching -/

/-- Build a 2-field struct `Pair a b` (tag 0), project both fields, and return
    `if a < b then a + b else a - b`. Exercises `Nat` fields in constructors + `ite`. -/
def pairBranchCode (a b : Nat) : NatCode :=
  .letBind 0 (.lit a)
    (.letBind 1 (.lit b)
      (.letBind 2 (.mkCtor 0 [0, 1])
        (.letBind 3 (.projCtor 2 0)
          (.letBind 4 (.projCtor 2 1)
            (.letBind 5 (.cmp .lt 3 4)
              (.ite 5
                (.letBind 6 (.binOp .add 3 4) (.ret 6))
                (.letBind 7 (.binOp .sub 3 4) (.ret 7))))))))

def checkPairBranch (arch : TargetArch) (a b : Nat) : Bool :=
  let expected := if a < b then a + b else a - b
  isOkEq (runLoweredNat arch (pairBranchCode a b)) expected

#guard checkPairBranch .x86_64 10 25
#guard checkPairBranch .x86_64 25 10
#guard checkPairBranch .x86_64 (2 ^ 63 - 1) (2 ^ 63)
#guard checkPairBranch .x86_64 (2 ^ 63) (2 ^ 63 - 1)
#guard checkPairBranch .x86_64 (2 ^ 128 + 1) (10 ^ 40)
#guard checkPairBranch .x86_64 (10 ^ 40) (2 ^ 128 + 1)
#guard checkPairBranch .wasm32 (2 ^ 31 - 1) (2 ^ 31)
#guard checkPairBranch .wasm32 (2 ^ 31) (2 ^ 31 - 1)

/-! ## 5. Decimal codec & limb round-trips -/

#guard lp64Vectors.all fun n => decodeNatDec? (encodeNatDec n) == some n
#guard ilp32Vectors.all fun n => decodeNatDec? (encodeNatDec n) == some n
#guard lp64Vectors.all fun n => limbsToNat (natToLimbs n) == n && canonicalLimbsBool (natToLimbs n)

/-! ## 6. Kernel-checked end-to-end theorems via `lowerNatCode_sound` -/

theorem pairBranchCode_tagsValid (a b : Nat) : (pairBranchCode a b).tagsValid :=
  ⟨trivial, trivial, Nat.zero_le _, trivial, trivial, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

theorem pair_small_big_lp64 :
    runLoweredNat .x86_64 (pairBranchCode (2 ^ 63 - 1) (2 ^ 63)) = .ok (2 ^ 64 - 1) := by
  have heval : evalNatCode NatSrcEnv.empty (pairBranchCode (2 ^ 63 - 1) (2 ^ 63)) =
      .ok (.nat (2 ^ 64 - 1)) := rfl
  obtain ⟨v, st', he, hr, _, _⟩ :=
    lowerNatCode_sound .x86_64 64 NatSrcEnv.empty VarEnv.empty HeapState.empty
      (pairBranchCode (2 ^ 63 - 1) (2 ^ 63)) (.nat (2 ^ 64 - 1))
      (pairBranchCode_tagsValid _ _) heapIdsBounded_empty
      (envRefinesNatSrc_empty .x86_64 HeapState.empty) heval
  simp [runLoweredNat, he, decodeNat_of_represents hr]

theorem pair_big_small_demote_lp64 :
    runLoweredNat .x86_64 (pairBranchCode (2 ^ 63) (2 ^ 63 - 1)) = .ok 1 := by
  have heval : evalNatCode NatSrcEnv.empty (pairBranchCode (2 ^ 63) (2 ^ 63 - 1)) =
      .ok (.nat 1) := rfl
  obtain ⟨v, st', he, hr, _, _⟩ :=
    lowerNatCode_sound .x86_64 64 NatSrcEnv.empty VarEnv.empty HeapState.empty
      (pairBranchCode (2 ^ 63) (2 ^ 63 - 1)) (.nat 1)
      (pairBranchCode_tagsValid _ _) heapIdsBounded_empty
      (envRefinesNatSrc_empty .x86_64 HeapState.empty) heval
  simp [runLoweredNat, he, decodeNat_of_represents hr]

theorem pair_small_big_ilp32 :
    runLoweredNat .wasm32 (pairBranchCode (2 ^ 31 - 1) (2 ^ 31)) = .ok (2 ^ 32 - 1) := by
  have heval : evalNatCode NatSrcEnv.empty (pairBranchCode (2 ^ 31 - 1) (2 ^ 31)) =
      .ok (.nat (2 ^ 32 - 1)) := rfl
  obtain ⟨v, st', he, hr, _, _⟩ :=
    lowerNatCode_sound .wasm32 64 NatSrcEnv.empty VarEnv.empty HeapState.empty
      (pairBranchCode (2 ^ 31 - 1) (2 ^ 31)) (.nat (2 ^ 32 - 1))
      (pairBranchCode_tagsValid _ _) heapIdsBounded_empty
      (envRefinesNatSrc_empty .wasm32 HeapState.empty) heval
  simp [runLoweredNat, he, decodeNat_of_represents hr]

theorem pair_big_10_40_arch_eq :
    runLoweredNat .x86_64 (pairBranchCode (2 ^ 128 + 1) (10 ^ 40)) =
      runLoweredNat .wasm32 (pairBranchCode (2 ^ 128 + 1) (10 ^ 40)) := by
  have heval : evalNatCode NatSrcEnv.empty (pairBranchCode (2 ^ 128 + 1) (10 ^ 40)) =
      .ok (.nat ((2 ^ 128 + 1) + 10 ^ 40)) := rfl
  obtain ⟨v1, st1, v2, st2, he1, he2, hd1, hd2⟩ :=
    lowerNatCode_arch_observational_eq .x86_64 .wasm32 64
      (pairBranchCode (2 ^ 128 + 1) (10 ^ 40)) ((2 ^ 128 + 1) + 10 ^ 40)
      (pairBranchCode_tagsValid _ _) heval
  simp [runLoweredNat, he1, he2, hd1, hd2]

end LeanNative.Tests.H3NatTests
