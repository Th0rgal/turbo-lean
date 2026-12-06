import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.IR.RealLCNFSemantics
import LeanNative.Backend.LLVM
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.PtrEqBridge
import LeanNative.Runtime.ArrayRuntime

/-!
# H3.2-P1 (Slice 13b) tests: fused `ptrEq` on `ptrAddrUnsafe`

Mutants of the Slice 13b design, each killed below:

* M1 an escaping address (returned, `toUInt64`, reused after the comparison) is fused anyway;
* M2 same/distinct objects do not give `1`/`0`, or the comparison touches reference counts;
* M3 equal/unequal boxed scalars do not give `1`/`0`;
* M4 an object compares equal to a scalar;
* M5 a wrong arity or a non-`decEq` consumer (`decLt`) is fused;
* M6 the LLVM backend accepts the shim call (it must stay fail-closed).
-/

namespace LeanNative.Tests.H3PtrEqTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.IR.RealLCNFSemantics LeanNative.IR.PtrEqFusion
open LeanNative.Semantics LeanNative.Runtime

/-! ## Registered theorems -/

#guard [ "lowerRealLCNFDecl_sound_ptrEq", "lowerRealLCNFDecl_sound_rt_ptrEq", "lowerRealLCNFDecl_sound_lib_rt_ptrEq",
    "funcsRel_ptrEq", "strSym_shim_ne_ptrEq", "mixHashShim_ne_ptrEq", "libSymbol_ne_ptrEq",
    "rtBridgeFuncTable_ptrEq_none", "ptrEqSem_same", "ptrEqSem_distinct", "ptrEqSem_u64", "ptrEqSem_obj_scalar",
    "ptrEq_const_mutant_killed", "fuseTriple?_escape_left", "fuseTriple?_escape_right",
    "fuseTriple?_non_decEq", "decEqOf?_arity", "ptrAddrUnsafe_not_ptrEqCallee" ].all
  fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.PtrEqBridge." ++ n)

-- `ptrAddrUnsafe` itself is still never admitted (ArrayBridge/ArrayBridgeA2 exclusions hold).
example (arch : TargetArch) : arrRuntimeCalleeShim? ``ptrAddrUnsafe = none :=
  (LeanNative.Proofs.H3.ArrayBridge.ptrAddrUnsafe_not_admitted arch).1
#guard ptrEqCalleeShim? ``ptrAddrUnsafe == none
#guard ptrEqCalleeShim? ptrEqCallee == some "lean_native_rt_ptr_eq"
#guard !builtinCallNames.contains ptrEqShim

/-! ## Hand-built impure declaration helpers -/

private def fv (n : Nat) : FVarId := { name := .num `x n }

private def mkParam (n : Nat) (ty : Expr) : Param .impure :=
  { fvarId := fv n, binderName := .num `p n, type := ty, borrow := true }

private def mkLet (n : Nat) (ty : Expr) (val : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv n, binderName := .num `v n, type := ty, value := val }

private def addr (n a : Nat) : LetDecl .impure := mkLet n (mkConst ``USize) (.fap ``ptrAddrUnsafe #[.erased, .fvar (fv a)] rfl)
private def cmp (n x y : Nat) (f : Name := ``USize.decEq) : LetDecl .impure :=
  mkLet n (mkConst ``UInt8) (.fap f #[.fvar (fv x), .fvar (fv y)] rfl)

private def triple (k : Code .impure) (f : Name := ``USize.decEq) : Code .impure :=
  .let (addr 3 1) <| .let (addr 4 2) <| .let (cmp 5 3 4 f) k

/-! ## End-to-end ingest on impure declarations -/

private def peqImpure : Decl .impure :=
  { name := `H3PtrEqTests.peqSynth, levelParams := [], type := ImpureType.uint8,
    params := #[mkParam 1 ImpureType.tobject, mkParam 2 ImpureType.tobject],
    value := .code (triple (.return (fv 5))), inlineAttr? := none }

private def pescImpure : Decl .impure :=
  { name := `H3PtrEqTests.pescSynth, levelParams := [], type := mkConst ``USize,
    params := #[mkParam 1 ImpureType.tobject],
    value := .code (.let (addr 3 1) (.return (fv 3))), inlineAttr? := none }

private def pmixImpure : Decl .impure :=
  { name := `H3PtrEqTests.pmixSynth, levelParams := [], type := mkConst ``UInt64,
    params := #[mkParam 1 ImpureType.tobject, mkParam 2 ImpureType.tobject],
    value := .code (triple (.let (mkLet 6 (mkConst ``UInt64) (.fap ``USize.toUInt64 #[.fvar (fv 3)] rfl)) (.return (fv 6)))),
    inlineAttr? := none }

private def pltImpure : Decl .impure :=
  { name := `H3PtrEqTests.pltSynth, levelParams := [], type := ImpureType.uint8,
    params := #[mkParam 1 ImpureType.tobject, mkParam 2 ImpureType.tobject],
    value := .code (triple (.return (fv 5)) ``USize.decLt), inlineAttr? := none }

private partial def calls : LNIRCode → List String
  | .letBind _ _ (.call f _ _) k => f :: calls k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => calls k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => calls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => calls t ++ calls e
  | _ => []

private def ingest (d : Decl .impure) : CoreM (Option LNIRDecl) := do
  try some <$> (·.1) <$> ingestImpureDeclWithLibM d #[] .x86_64 true true catch _ => pure none

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3PtrEqTests: {msg}"

#eval show CoreM Unit from do
  let some d ← ingest peqImpure | throwError "peqImpure rejected"
  expect (calls d.body == ["lean_native_rt_ptr_eq"]) "peq calls the ptrEq shim once"
  expect (d.retTy == .i8) "peq returns the uint8_t of the comparison"
  -- M6: the LLVM backend stays fail-closed on the shim.
  expect (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] d).isSome "LLVM rejects ptr_eq"
  -- M1: an address that is returned, or reused by `toUInt64`, stays rejected.
  expect (← ingest pescImpure).isNone "pesc (returned address) is rejected"
  expect (← ingest pmixImpure).isNone "pmix (toUInt64 escape) is rejected"
  -- M5: a non-`decEq` consumer stays rejected.
  expect (← ingest pltImpure).isNone "plt (decLt consumer) is rejected"

/-! ## Recogniser and rewrite on hand-built code -/

private partial def countPtrAddr : Code .impure → Nat
  | .let d k => (match d.value with | .fap f _ _ => if f == ``ptrAddrUnsafe then 1 else 0 | _ => 0) + countPtrAddr k
  | .cases cs => cs.alts.foldl (fun acc alt => acc + countPtrAddr alt.getCode) 0
  | .jp d k | .fun d k _ => countPtrAddr d.value + countPtrAddr k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ | .oset _ _ _ k _ | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => countPtrAddr k
  | _ => 0

private partial def fusedCalls : Code .impure → Nat
  | .let d k => (match d.value with | .fap f _ _ => if f == ptrEqCallee then 1 else 0 | _ => 0) + fusedCalls k
  | .cases cs => cs.alts.foldl (fun acc alt => acc + fusedCalls alt.getCode) 0
  | .jp d k | .fun d k _ => fusedCalls d.value + fusedCalls k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ | .oset _ _ _ k _ | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _ | .setTag _ _ k _ => fusedCalls k
  | _ => 0

-- Admitted: the triple becomes one fused let.
#guard let c := fusePtrEqCode (triple (.return (fv 5))); countPtrAddr c == 0 && fusedCalls c == 1
-- M1: an address returned / reused after the comparison blocks fusion.
#guard let c := fusePtrEqCode (triple (.return (fv 3))); countPtrAddr c == 2 && fusedCalls c == 0
#guard let c := fusePtrEqCode (triple (.let (mkLet 6 (mkConst ``UInt64) (.fap ``USize.toUInt64 #[.fvar (fv 4)] rfl))
    (.return (fv 6)))); countPtrAddr c == 2 && fusedCalls c == 0
-- M5: a non-`decEq` consumer, or a wrong arity, blocks fusion.
#guard let c := fusePtrEqCode (triple (.return (fv 5)) ``USize.decLt); countPtrAddr c == 2 && fusedCalls c == 0
#guard let c := fusePtrEqCode (.let (mkLet 3 (mkConst ``USize) (.fap ``ptrAddrUnsafe #[.fvar (fv 1)] rfl)) <|
    .let (addr 4 2) <| .let (cmp 5 3 4) (.return (fv 5))); fusedCalls c == 0
#guard let c := fusePtrEqCode (.let (addr 3 1) <| .let (addr 4 2) <|
    .let (mkLet 5 (mkConst ``UInt8) (.fap ``USize.decEq #[.fvar (fv 3), .fvar (fv 4), .erased] rfl)) (.return (fv 5)))
  fusedCalls c == 0
-- Swapped comparison operands (`decEq p2 p1`) are not the pattern: left unchanged.
#guard let c := fusePtrEqCode (.let (addr 3 1) <| .let (addr 4 2) <| .let (cmp 5 4 3) (.return (fv 5)))
  fusedCalls c == 0
-- Nested positions (inside `cases` alternatives) are fused too.
#guard let c := fusePtrEqCode (.cases ⟨``Bool, mkConst ``UInt8, fv 1,
    #[.ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } (triple (.return (fv 5))),
      .default (triple (.return (fv 3)))]⟩)
  fusedCalls c == 1 && countPtrAddr c == 2

/-! ## Source/LNIR parity on the fused declaration (M2–M4) -/

private def ptrCtx : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true, localCallees := [(ptrEqCallee, ptrEqShim)],
    calleeParamAbi := [(ptrEqCallee, [(true, true), (true, true)])] }

private def peqDecl : Decl .impure :=
  fusePtrEqDecl
    { name := `test_ptr_eq, levelParams := [], type := ImpureType.uint8,
      params := #[mkParam 1 ImpureType.tobject, mkParam 2 ImpureType.tobject],
      value := .code (triple (.return (fv 5))), inlineAttr? := none }

private def heap2 : Nat × Nat × HeapState :=
  let (i, h) := HeapState.empty.allocArr [] 0
  let (j, h) := h.allocArr [] 0
  (i, j, h)

/-- Both sides return `expected` and leave the heap (RC included) exactly as given. -/
private def parity (args : List Val) (expected : Val) : Bool :=
  let hst := heap2.2.2
  match lowerRealLCNFDecl 64 ptrCtx peqDecl, evalRealLCNFDecl 64 ptrCtx peqDecl args hst ptrEqCalleeSem? with
  | .ok d, .ok (vS, hS) =>
    match evalDeclWith 64 ptrEqBridgeFuncTable d args hst with
    | .ok (vT, hT) => vS == expected && vT == expected && hS == hst && hT == hst
    | .error _ => false
  | _, _ => false

#guard match lowerRealLCNFDecl 64 ptrCtx peqDecl with
  | .ok d => calls d.body == ["lean_native_rt_ptr_eq"] && d.retTy == .i8
  | .error _ => false
-- M2: same object → 1, distinct objects → 0, zero RC change.
#guard parity [.objPtr heap2.1, .objPtr heap2.1] (.u64 1)
#guard parity [.objPtr heap2.1, .objPtr heap2.2.1] (.u64 0)
-- M3: equal / unequal boxed scalars.
#guard parity [.u64 (tagSmallWord 5), .u64 (tagSmallWord 5)] (.u64 1)
#guard parity [.u64 (tagSmallWord 5), .u64 (tagSmallWord 6)] (.u64 0)
-- M4: object vs scalar, both orders.
#guard parity [.objPtr heap2.1, .u64 (tagSmallWord 5)] (.u64 0)
#guard parity [.u64 (tagSmallWord 5), .objPtr heap2.1] (.u64 0)
-- Mutant killers: a constant-`1` table, or an `inc` in the shim, breaks parity.
private def parityWith (tbl : String → Option FnSem) (args : List Val) (expected : Val) : Bool :=
  let hst := heap2.2.2
  match lowerRealLCNFDecl 64 ptrCtx peqDecl with
  | .ok d => match evalDeclWith 64 tbl d args hst with
    | .ok (v, h) => v == expected && h == hst
    | .error _ => false
  | .error _ => false
#guard !parityWith (fun s => if s == ptrEqShim then some (fun _ st => .ok (.u64 1, st)) else none)
  [.objPtr heap2.1, .objPtr heap2.2.1] (.u64 0)
#guard !parityWith (fun s => if s == ptrEqShim then some (fun args st =>
    match args with
    | [.objPtr i, _] => (st.incRefObj i 1).bind (ptrEqSem args ·) | _ => ptrEqSem args st) else none)
  [.objPtr heap2.1, .objPtr heap2.1] (.u64 1)
-- Without the fusion pre-pass the bare `ptrAddrUnsafe` is rejected (fail-closed).
#guard match lowerRealLCNFDecl 64 ptrCtx
    { peqDecl with value := .code (triple (.return (fv 5))) } with
  | .ok _ => false
  | .error _ => true

end LeanNative.Tests.H3PtrEqTests
