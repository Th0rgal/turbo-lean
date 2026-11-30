import LeanNative.Proofs.H3.ClosureSoundness

/-!
# H3.3 Step 1: Closure & Partial Application Differential & Unit Tests (`H3ClosureTests.lean`)

Kernel-checked theorems (`rfl` / `decide` / `lowerClosureCode_sound`, zero `native_decide`,
zero `sorry`) plus `#guard` differential checks verifying `evalClosureCode` against lowered
LNIR execution (`evalCodeRt ∘ lowerClosureCode`) across:
* `ClosureRtSym` closure (21 entries), ABI signatures, H3.2-0 agreement, disjointness from
  `RtSym` and `NatRtSym`, and C shim golden text;
* exact `lean_closure_object` layout (`tag = 245`, `m_fun`, `m_arity`, `m_num_fixed`, `m_objs[]`,
  LP64/ILP32 `closureByteSize`);
* two-phase `lean_alloc_closure` + `lean_closure_set` + `lean_closure_get` round-trip and
  non-exclusive write rejection (`u_lean_obj_arg`);
* exclusive (`rc = 1`) vs shared (`rc > 1`) closure release and nested closure RC preservation;
* under-application (`1+1+1`, `2+1`, `1+2`, PAP-of-PAP), exact-application, and 2- and 3-stage
  over-application (`mkAdder`, `mkCurried3`);
* direct `lean_apply_16` (`sum16`), staged `16+2` `sum18`, direct `n > 16` `lean_apply_m`
  (`sum18`), range-guarded `lean_apply_n`/`lean_apply_m` rejection, and fail-closed
  `n > leanClosureMaxArity` lowering rejection;
* heap-capturing & heap-consuming closures (`demoSrcFnTable`/`demoRtFnTable`, `mkCaptureApp`,
  `applyCaptured`, `nestedCaptureReuseCode`, `witnessCaptureAndApplyCode`);
* known-closure direct call (`directCall`), `ite` closure branching, and `let x := pap f [x]`
  self-shadowing safety.
-/

namespace LeanNative.Tests.H3ClosureTests

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs.H3.Closure

/-! ## Helper for `Except` comparison in `#guard` -/

def isOkEq {α : Type} [BEq α] (e : Except UBError α) (expected : α) : Bool :=
  match e with
  | .ok v => v == expected
  | .error _ => false

def isErrEq {α : Type} (e : Except UBError α) (expected : UBError) : Bool :=
  match e with
  | .ok _ => false
  | .error err => err == expected

/-! ## 1. Table closure, ABI signatures, and C shim golden checks -/

theorem closure_table_size : ClosureRtSym.all.length = 21 := closureRtSym_count

theorem closure_apply1_hit :
    closureRuntimeTable 8 coreRtFnTable "lean_apply_1" =
      some (ClosureRtSym.apply1.entry 8 coreRtFnTable) :=
  closureRuntimeTable_sym 8 coreRtFnTable .apply1

theorem closure_apply16_hit :
    closureRuntimeTable 8 coreRtFnTable "lean_apply_16" =
      some (ClosureRtSym.apply16.entry 8 coreRtFnTable) :=
  closureRuntimeTable_sym 8 coreRtFnTable .apply16

theorem closure_applyM_hit :
    closureRuntimeTable 8 coreRtFnTable "lean_apply_m" =
      some (ClosureRtSym.applyM.entry 8 coreRtFnTable) :=
  closureRuntimeTable_sym 8 coreRtFnTable .applyM

theorem closure_shim_not_key :
    inClosureRuntimeTable ClosureRtSym.apply1.shim = false := by decide

theorem closure_apply0_and_17_absent :
    inClosureRuntimeTable "lean_apply_0" = false ∧
    inClosureRuntimeTable "lean_apply_17" = false ∧
    inClosureRuntimeTable "lean_apply_99" = false := by decide

theorem closure_all_applyK_owned :
    ([ClosureRtSym.apply1, .apply2, .apply3, .apply4, .apply5, .apply6, .apply7, .apply8,
      .apply9, .apply10, .apply11, .apply12, .apply13, .apply14, .apply15, .apply16]).all
      (fun r => r.sig.ret == .owned && r.sig.args.all (· == .owned)) = true := by decide

#guard ClosureRtSym.allocClosure.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_alloc_closure(void * a0, unsigned a1, unsigned a2) { return lean_alloc_closure(a0, a1, a2); }"
#guard ClosureRtSym.closureSet.cDef ==
  "LEAN_EXPORT void lean_native_rt_closure_set(u_lean_obj_arg a0, unsigned a1, lean_obj_arg a2) { lean_closure_set(a0, a1, a2); }"
#guard ClosureRtSym.closureGet.cDef ==
  "LEAN_EXPORT b_lean_obj_res lean_native_rt_closure_get(b_lean_obj_arg a0, unsigned a1) { return lean_closure_get(a0, a1); }"
#guard ClosureRtSym.apply1.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_apply_1(lean_obj_arg a0, lean_obj_arg a1) { return lean_apply_1(a0, a1); }"
#guard ClosureRtSym.apply2.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_apply_2(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) { return lean_apply_2(a0, a1, a2); }"
#guard ClosureRtSym.applyN.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_apply_n(lean_obj_arg a0, unsigned a1, void * a2) { return lean_apply_n(a0, a1, a2); }"
#guard ClosureRtSym.applyM.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_apply_m(lean_obj_arg a0, unsigned a1, void * a2) { return lean_apply_m(a0, a1, a2); }"
#guard ClosureRtSym.apply1.json ==
  "{\"sym\": \"lean_apply_1\", \"shim\": \"lean_native_rt_apply_1\", " ++
  "\"args\": [\"lean_obj_arg\", \"lean_obj_arg\"], \"ret\": \"lean_obj_res\"}"

/-! ## 2. Exact `lean_closure_object` layout, two-phase init, and exclusive/shared RC checks -/

#guard leanClosureTag == 245 && leanClosureMaxArgs == 16 && leanClosureMaxArity == 65535
#guard closureByteSize .x86_64 0 == 24 && closureByteSize .x86_64 3 == 48
#guard closureByteSize .wasm32 0 == 16 && closureByteSize .wasm32 3 == 28

-- Two-phase lean_alloc_closure + lean_closure_set + lean_closure_get round-trip
#guard
  match allocClosureRaw HeapState.empty 1 3 2 with
  | .ok (id, st1) =>
    match closureSetLoop st1 (.objPtr id) 0 [.u64 42, .u64 99] with
    | .ok st2 =>
      match decodeClosure st2 (.objPtr id), closureGetSlot st2 (.objPtr id) 0,
            closureGetSlot st2 (.objPtr id) 1 with
      | .ok cv, .ok v0, .ok v1 =>
        cv.funId == 1 && cv.arity == 3 && cv.numFixed == 2 &&
        v0 == .u64 42 && v1 == .u64 99 && st2.getObjRefCount id == 1
      | _, _, _ => false
    | .error _ => false
  | .error _ => false

-- lean_closure_set rejects shared closure (rc = 2) with nonExclusiveWrite
#guard
  match allocClosureWithFixed HeapState.empty 1 3 [.u64 10] with
  | .ok (id, st1) =>
    match st1.incRefObj id 1 with
    | .ok st2 => isErrEq (closureSetSlot st2 (.objPtr id) 0 (.u64 20)) (.nonExclusiveWrite id)
    | .error _ => false
  | .error _ => false

-- Exclusive closure release frees shell (rc = 0); shared closure release keeps alive (rc = 1)
-- and increments fixed owning edges
#guard
  match allocClosureWithFixed HeapState.empty 3 2 [.u64 10] with
  | .ok (innerId, st1) =>
    match allocClosureWithFixed st1 7 2 [.objPtr innerId] with
    | .ok (outerId, st2) =>
      -- Exclusive release of outerId frees outerId and leaves innerId rc unchanged (= 1)
      let exclOk :=
        match releaseClosureForApply st2 outerId [.objPtr innerId] with
        | .ok stExcl => stExcl.getObjRefCount outerId == 0 && stExcl.getObjRefCount innerId == 1
        | .error _ => false
      -- Shared release of outerId (rc = 2) decrements outerId to 1 and increments innerId to 2
      let sharedOk :=
        match st2.incRefObj outerId 1 with
        | .ok stShared =>
          match releaseClosureForApply stShared outerId [.objPtr innerId] with
          | .ok stRel => stRel.getObjRefCount outerId == 1 && stRel.getObjRefCount innerId == 2
          | .error _ => false
        | .error _ => false
      exclOk && sharedOk
    | .error _ => false
  | .error _ => false

-- H3.3-C2: lean_apply_n is admitted for 1 ≤ n ≤ 16 and refused outside that range;
-- lean_apply_m is admitted only for n > 16.
#guard
  match allocClosureWithFixed HeapState.empty 8 16 [] with
  | .ok (id, st1) =>
    isErrEq (rtApplyM 8 coreRtFnTable [.objPtr id, .u64 16, .tuple (List.replicate 16 (.u64 1))] st1)
      (.unsupportedCall "lean_apply_m") &&
    isErrEq (rtApplyN 8 coreRtFnTable [.objPtr id, .u64 0, .tuple []] st1)
      (.unsupportedCall "lean_apply_n") &&
    isErrEq (rtApplyN 8 coreRtFnTable [.objPtr id, .u64 17, .tuple (List.replicate 17 (.u64 1))] st1)
      (.unsupportedCall "lean_apply_n")
  | .error _ => false

/-! ## 3. Differential `#guard` harness (`evalClosureCode` vs `evalCodeRt ∘ lowerClosureCode`) -/

def runLoweredU64 (sfns : ClosureSrcFnTable) (rfns : ClosureFnTable) (bound : VarId)
    (c : ClosureCode) : Except UBError UInt64 :=
  let _ := sfns
  match lowerClosureCode bound c with
  | .error err => .error err
  | .ok lc =>
    match evalCodeRt (closureRuntimeTableFull 8 rfns) 8 VarEnv.empty HeapState.empty
        lc (closureDirectFuncs rfns) with
    | .ok (.u64 w, _) => .ok w
    | .ok _ => .error (.typeError "expected u64")
    | .error err => .error err

def diffClosureU64 (sfns : ClosureSrcFnTable) (rfns : ClosureFnTable) (bound : VarId)
    (c : ClosureCode) (expected : UInt64) : Bool :=
  isOkEq (evalClosureCode 8 sfns ClosureSrcEnv.empty c) (.u64 expected) &&
  isOkEq (runLoweredU64 sfns rfns bound c) expected

-- Curried 3-arg poly3(a, b, c) = 100a + 10b + c applied 1+1+1 (PAP of PAP)
def poly3_1_1_1 (a b c : UInt64) : ClosureCode :=
  .letBind 0 (.u64Lit a) (.letBind 1 (.u64Lit b) (.letBind 2 (.u64Lit c)
    (.letBind 3 (.pap 1 3 [])
      (.letBind 4 (.app 3 [0])
        (.letBind 5 (.app 4 [1])
          (.letBind 6 (.app 5 [2]) (.ret 6)))))))

-- Curried 3-arg poly3 applied 2+1
def poly3_2_1 (a b c : UInt64) : ClosureCode :=
  .letBind 0 (.u64Lit a) (.letBind 1 (.u64Lit b) (.letBind 2 (.u64Lit c)
    (.letBind 3 (.pap 1 3 [])
      (.letBind 4 (.app 3 [0, 1])
        (.letBind 5 (.app 4 [2]) (.ret 5))))))

-- Curried 3-arg poly3 applied 1+2
def poly3_1_2 (a b c : UInt64) : ClosureCode :=
  .letBind 0 (.u64Lit a) (.letBind 1 (.u64Lit b) (.letBind 2 (.u64Lit c)
    (.letBind 3 (.pap 1 3 [0])
      (.letBind 4 (.app 3 [1, 2]) (.ret 4)))))

-- Curried 3-arg poly3 exact application (0+3)
def poly3_exact (a b c : UInt64) : ClosureCode :=
  .letBind 0 (.u64Lit a) (.letBind 1 (.u64Lit b) (.letBind 2 (.u64Lit c)
    (.letBind 3 (.pap 1 3 [])
      (.letBind 4 (.app 3 [0, 1, 2]) (.ret 4)))))

-- Known closure direct call (`directCall`)
def poly3_direct (a b c : UInt64) : ClosureCode :=
  .letBind 0 (.u64Lit a) (.letBind 1 (.u64Lit b) (.letBind 2 (.u64Lit c)
    (.letBind 3 (.directCall 1 [0, 1, 2]) (.ret 3))))

def testTriples : List (UInt64 × UInt64 × UInt64) :=
  [(0, 0, 0), (1, 2, 3), (3, 4, 5), (7, 8, 9), (12, 34, 56)]

#guard testTriples.all fun (a, b, c) =>
  let exp := a * 100 + b * 10 + c
  diffClosureU64 coreSrcFnTable coreRtFnTable 16 (poly3_1_1_1 a b c) exp &&
  diffClosureU64 coreSrcFnTable coreRtFnTable 16 (poly3_2_1 a b c) exp &&
  diffClosureU64 coreSrcFnTable coreRtFnTable 16 (poly3_1_2 a b c) exp &&
  diffClosureU64 coreSrcFnTable coreRtFnTable 16 (poly3_exact a b c) exp &&
  diffClosureU64 coreSrcFnTable coreRtFnTable 16 (poly3_direct a b c) exp

-- Non-commutative sub(a, b) = a - b verifying argument order on PAP extension
def subPap (a b : UInt64) : ClosureCode :=
  .letBind 0 (.u64Lit a) (.letBind 1 (.u64Lit b)
    (.letBind 2 (.pap 0 2 []) (.letBind 3 (.app 2 [0]) (.letBind 4 (.app 3 [1]) (.ret 4)))))

#guard ([(10, 3), (100, 37), (0, 1), (5, 5), (42, 17)] : List (UInt64 × UInt64)).all fun (a, b) =>
  diffClosureU64 coreSrcFnTable coreRtFnTable 16 (subPap a b) (a - b)

-- 2-stage over-application: mkAdder(x)(y) applied to [x, y] at once
def overApp2 (x y : UInt64) : ClosureCode :=
  .letBind 0 (.u64Lit x) (.letBind 1 (.u64Lit y)
    (.letBind 2 (.pap 2 1 []) (.letBind 3 (.app 2 [0, 1]) (.ret 3))))

-- 3-stage over-application: mkCurried3(a)(b)(c) applied to [a, b, c] all at once!
def overApp3 (a b c : UInt64) : ClosureCode :=
  .letBind 0 (.u64Lit a) (.letBind 1 (.u64Lit b) (.letBind 2 (.u64Lit c)
    (.letBind 3 (.pap 4 1 []) (.letBind 4 (.app 3 [0, 1, 2]) (.ret 4)))))

-- 3-stage mixed over+under: mkCurried3 applied to [a, b] (over-app returning 1-arg PAP) then [c]
def overApp2Then1 (a b c : UInt64) : ClosureCode :=
  .letBind 0 (.u64Lit a) (.letBind 1 (.u64Lit b) (.letBind 2 (.u64Lit c)
    (.letBind 3 (.pap 4 1 [])
      (.letBind 4 (.app 3 [0, 1])
        (.letBind 5 (.app 4 [2]) (.ret 5))))))

#guard testTriples.all fun (a, b, c) =>
  let exp := a * 100 + b * 10 + c
  diffClosureU64 coreSrcFnTable coreRtFnTable 16 (overApp2 a b) (a + b) &&
  diffClosureU64 coreSrcFnTable coreRtFnTable 16 (overApp3 a b c) exp &&
  diffClosureU64 coreSrcFnTable coreRtFnTable 16 (overApp2Then1 a b c) exp

-- Shared closure reuse + nested captured closure reuse
#guard diffClosureU64 coreSrcFnTable coreRtFnTable 16 witnessClosureFullCode 405
#guard diffClosureU64 coreSrcFnTable coreRtFnTable 16 witnessSharedReuseCode 30

def nestedCaptureReuseCode : ClosureCode :=
  .letBind 0 (.u64Lit 10)
    (.letBind 1 (.u64Lit 5)
      (.letBind 2 (.u64Lit 25)
        (.letBind 3 (.pap 3 2 [0])           -- add10
          (.letBind 4 (.pap 7 2 [3])         -- outer = applyCaptured(add10, _)
            (.letBind 5 (.app 4 [1])         -- 15
              (.letBind 6 (.app 4 [2])       -- 35
                (.letBind 7 (.app 4 [5])     -- 25
                  (.ret 7))))))))

#guard diffClosureU64 (demoSrcFnTable 8) (demoRtFnTable 8) 16 nestedCaptureReuseCode 25
#guard diffClosureU64 (demoSrcFnTable 8) (demoRtFnTable 8) 16 witnessCaptureAndApplyCode 25

-- Self-shadowing pap (`let x := pap 3 2 [x]`): verifies `tClosure := bound + 5` non-aliasing
def selfShadowPapCode : ClosureCode :=
  .letBind 0 (.u64Lit 10)
    (.letBind 1 (.u64Lit 7)
      (.letBind 0 (.pap 3 2 [0])
        (.letBind 2 (.app 0 [1])
          (.ret 2))))

#guard diffClosureU64 coreSrcFnTable coreRtFnTable 16 selfShadowPapCode 17

-- `ite` branching selecting between `add(10, _)` and `sub(10, _)` closures
def iteClosureCode (flag : Bool) : ClosureCode :=
  .letBind 0 (.boolLit flag)
    (.letBind 1 (.u64Lit 10)
      (.letBind 2 (.u64Lit 4)
        (.ite 0
          (.letBind 3 (.pap 3 2 [1]) (.letBind 4 (.app 3 [2]) (.ret 4)))
          (.letBind 3 (.pap 0 2 [1]) (.letBind 4 (.app 3 [2]) (.ret 4))))))

#guard diffClosureU64 coreSrcFnTable coreRtFnTable 16 (iteClosureCode true) 14
#guard diffClosureU64 coreSrcFnTable coreRtFnTable 16 (iteClosureCode false) 6

-- Arity 16 (`lean_apply_16`), staged `16+2` and direct `lean_apply_m` application for arity 18,
-- and fail-closed `n > leanClosureMaxArity` lowering rejection
def mkSumArgsCode (funId arity n : Nat) : ClosureCode :=
  let rec bindLits : Nat → ClosureCode → ClosureCode
    | 0, k => k
    | i + 1, k => .letBind i (.u64Lit (i + 1).toUInt64) (bindLits i k)
  let vars := List.range n
  bindLits n
    (.letBind n (.pap funId arity [])
      (.letBind (n + 1) (.app n vars)
        (.ret (n + 1))))

def sum18StagedCode : ClosureCode :=
  let rec bindLits : Nat → ClosureCode → ClosureCode
    | 0, k => k
    | i + 1, k => .letBind i (.u64Lit (i + 1).toUInt64) (bindLits i k)
  let vars16 := List.range 16
  bindLits 18
    (.letBind 18 (.pap 9 18 [])
      (.letBind 19 (.app 18 vars16)
        (.letBind 20 (.app 19 [16, 17])
          (.ret 20))))

-- sum(1..16) = 136 via lean_apply_16; sum(1..18) = 171 via staged lean_apply_16 + lean_apply_2
-- and, since H3.3-C2, also via one lean_apply_m of 18 arguments.
#guard diffClosureU64 coreSrcFnTable coreRtFnTable 32 (mkSumArgsCode 8 16 16) 136
#guard diffClosureU64 coreSrcFnTable coreRtFnTable 32 sum18StagedCode 171
#guard diffClosureU64 coreSrcFnTable coreRtFnTable 40 (mkSumArgsCode 9 18 18) 171
#guard isErrEq (lowerClosureCode 8 (.letBind 0 (.app 0 (List.range (leanClosureMaxArity + 1))) (.ret 0)))
  (.unsupportedCall "lean_apply_n")

/-! ## 4. Kernel-checked end-to-end theorems via `lowerClosureCode_sound` -/

theorem poly3_pap_1_1_1_sound_witness :
    runLoweredU64 coreSrcFnTable coreRtFnTable 16 (poly3_1_1_1 3 4 5) = .ok 345 := by
  have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty (poly3_1_1_1 3 4 5) =
      .ok (.u64 345) := rfl
  have hvars : (poly3_1_1_1 3 4 5).varsLt 16 := by
    simp [poly3_1_1_1, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
  cases hlc : lowerClosureCode 16 (poly3_1_1_1 3 4 5) with
  | error _ => cases hlc
  | ok lc =>
    obtain ⟨v, st', he, hr, _, _, _, _⟩ :=
      lowerClosureCode_sound (fuel := 8) (bound := 16) coreFnTableRefines
        ClosureSrcEnv.empty VarEnv.empty HeapState.empty (poly3_1_1_1 3 4 5) lc (.u64 345)
        hvars hlc heapIdsBounded_empty_cl heapAcyclic_empty heapClosed_empty
        (envRefinesClosureSrc_empty 16 HeapState.empty) heval
    have hv : v = .u64 345 := hr
    subst hv
    simp [runLoweredU64, hlc, he]

theorem overApp3_curried_sound_witness :
    runLoweredU64 coreSrcFnTable coreRtFnTable 16 (overApp3 7 8 9) = .ok 789 := by
  have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty (overApp3 7 8 9) =
      .ok (.u64 789) := rfl
  have hvars : (overApp3 7 8 9).varsLt 16 := by
    simp [overApp3, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
  cases hlc : lowerClosureCode 16 (overApp3 7 8 9) with
  | error _ => cases hlc
  | ok lc =>
    obtain ⟨v, st', he, hr, _, _, _, _⟩ :=
      lowerClosureCode_sound (fuel := 8) (bound := 16) coreFnTableRefines
        ClosureSrcEnv.empty VarEnv.empty HeapState.empty (overApp3 7 8 9) lc (.u64 789)
        hvars hlc heapIdsBounded_empty_cl heapAcyclic_empty heapClosed_empty
        (envRefinesClosureSrc_empty 16 HeapState.empty) heval
    have hv : v = .u64 789 := hr
    subst hv
    simp [runLoweredU64, hlc, he]

theorem apply16_sound_and_applyM_witness :
    runLoweredU64 coreSrcFnTable coreRtFnTable 32 (mkSumArgsCode 8 16 16) = .ok 136 ∧
    runLoweredU64 coreSrcFnTable coreRtFnTable 40 (mkSumArgsCode 9 18 18) = .ok 171 ∧
    runLoweredU64 coreSrcFnTable coreRtFnTable 32 sum18StagedCode = .ok 171 := by
  refine ⟨?_, ?_, ?_⟩
  · have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty (mkSumArgsCode 8 16 16) =
        .ok (.u64 136) := rfl
    have hvars : (mkSumArgsCode 8 16 16).varsLt 32 := by
      simp [mkSumArgsCode, mkSumArgsCode.bindLits, ClosureCode.varsLt, ClosureExpr.varsLt,
            varsAllLt, List.range, List.range.loop]
    cases hlc : lowerClosureCode 32 (mkSumArgsCode 8 16 16) with
    | error _ => cases hlc
    | ok lc =>
      obtain ⟨v, st', he, hr, _, _, _, _⟩ :=
        lowerClosureCode_sound (fuel := 8) (bound := 32) coreFnTableRefines
          ClosureSrcEnv.empty VarEnv.empty HeapState.empty (mkSumArgsCode 8 16 16) lc (.u64 136)
          hvars hlc heapIdsBounded_empty_cl heapAcyclic_empty heapClosed_empty
          (envRefinesClosureSrc_empty 32 HeapState.empty) heval
      have hv : v = .u64 136 := hr
      subst hv
      simp [runLoweredU64, hlc, he]
  · have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty (mkSumArgsCode 9 18 18) =
        .ok (.u64 171) := rfl
    have hvars : (mkSumArgsCode 9 18 18).varsLt 40 := by
      simp [mkSumArgsCode, mkSumArgsCode.bindLits, ClosureCode.varsLt, ClosureExpr.varsLt,
            varsAllLt, List.range, List.range.loop]
    cases hlc : lowerClosureCode 40 (mkSumArgsCode 9 18 18) with
    | error _ => cases hlc
    | ok lc =>
      obtain ⟨v, st', he, hr, _, _, _, _⟩ :=
        lowerClosureCode_sound (fuel := 8) (bound := 40) coreFnTableRefines
          ClosureSrcEnv.empty VarEnv.empty HeapState.empty (mkSumArgsCode 9 18 18) lc (.u64 171)
          hvars hlc heapIdsBounded_empty_cl heapAcyclic_empty heapClosed_empty
          (envRefinesClosureSrc_empty 40 HeapState.empty) heval
      have hv : v = .u64 171 := hr
      subst hv
      simp [runLoweredU64, hlc, he]
  · have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty sum18StagedCode =
        .ok (.u64 171) := rfl
    have hvars : sum18StagedCode.varsLt 32 := by
      simp [sum18StagedCode, sum18StagedCode.bindLits, ClosureCode.varsLt, ClosureExpr.varsLt,
            varsAllLt, List.range, List.range.loop]
    cases hlc : lowerClosureCode 32 sum18StagedCode with
    | error _ => cases hlc
    | ok lc =>
      obtain ⟨v, st', he, hr, _, _, _, _⟩ :=
        lowerClosureCode_sound (fuel := 8) (bound := 32) coreFnTableRefines
          ClosureSrcEnv.empty VarEnv.empty HeapState.empty sum18StagedCode lc (.u64 171)
          hvars hlc heapIdsBounded_empty_cl heapAcyclic_empty heapClosed_empty
          (envRefinesClosureSrc_empty 32 HeapState.empty) heval
      have hv : v = .u64 171 := hr
      subst hv
      simp [runLoweredU64, hlc, he]

theorem selfShadowPap_sound_witness :
    runLoweredU64 coreSrcFnTable coreRtFnTable 16 selfShadowPapCode = .ok 17 := by
  have heval : evalClosureCode 8 coreSrcFnTable ClosureSrcEnv.empty selfShadowPapCode =
      .ok (.u64 17) := rfl
  have hvars : selfShadowPapCode.varsLt 16 := by
    simp [selfShadowPapCode, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
  cases hlc : lowerClosureCode 16 selfShadowPapCode with
  | error _ => cases hlc
  | ok lc =>
    obtain ⟨v, st', he, hr, _, _, _, _⟩ :=
      lowerClosureCode_sound (fuel := 8) (bound := 16) coreFnTableRefines
        ClosureSrcEnv.empty VarEnv.empty HeapState.empty selfShadowPapCode lc (.u64 17)
        hvars hlc heapIdsBounded_empty_cl heapAcyclic_empty heapClosed_empty
        (envRefinesClosureSrc_empty 16 HeapState.empty) heval
    have hv : v = .u64 17 := hr
    subst hv
    simp [runLoweredU64, hlc, he]

theorem demoHeapCapture_sound_witness :
    runLoweredU64 (demoSrcFnTable 8) (demoRtFnTable 8) 16 nestedCaptureReuseCode = .ok 25 ∧
    runLoweredU64 (demoSrcFnTable 8) (demoRtFnTable 8) 16 witnessCaptureAndApplyCode = .ok 25 := by
  constructor
  · have heval : evalClosureCode 8 (demoSrcFnTable 8) ClosureSrcEnv.empty nestedCaptureReuseCode =
        .ok (.u64 25) := rfl
    have hvars : nestedCaptureReuseCode.varsLt 16 := by
      simp [nestedCaptureReuseCode, ClosureCode.varsLt, ClosureExpr.varsLt, varsAllLt]
    cases hlc : lowerClosureCode 16 nestedCaptureReuseCode with
    | error _ => cases hlc
    | ok lc =>
      obtain ⟨v, st', he, hr, _, _, _, _⟩ :=
        lowerClosureCode_sound (fuel := 8) (bound := 16) (demoFnTableRefines 8)
          ClosureSrcEnv.empty VarEnv.empty HeapState.empty nestedCaptureReuseCode lc (.u64 25)
          hvars hlc heapIdsBounded_empty_cl heapAcyclic_empty heapClosed_empty
          (envRefinesClosureSrc_empty 16 HeapState.empty) heval
      have hv : v = .u64 25 := hr
      subst hv
      simp [runLoweredU64, hlc, he]
  · obtain ⟨lc, st', hlc, _, he⟩ := demoClosureLowering_posWitness
    simp [runLoweredU64, hlc, he]

end LeanNative.Tests.H3ClosureTests
