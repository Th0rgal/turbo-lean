import Lean.Compiler.LCNF.Main
import LeanNative.Backend.LLVM
import LeanNative.IR.RealLCNFBridge
import LeanNative.IR.RealLCNFSemantics
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.IntBridge
import LeanNative.Proofs.H3.SignedGate
import LeanNative.IR.Bridge

/-!
# H3.2-INT (Slice 20) tests: arbitrary-precision `Int` shims

Covers the six admitted operations (`intLCNFTable`: `Int.ofNat`, `add`, `sub`, `decEq`, `decLt`,
`decLe`) and kills the quorum mutants:
- M1: `Int.ofNat 2147483648` (a small `Nat` on LP64) stays a tagged word instead of a big `Int`.
- M2: `-1` is sign-extended instead of `lean_box((unsigned)-1) = 0x1_FFFF_FFFF`.
- M3: `ofNat` on a big `Nat` copies it instead of consuming and returning the same pointer.
- M4: `decodeNat` accepts a negative big `Int` (its magnitude).
- M5: `decLt`/`decLe` compare the tagged words unsigned.
- M6: `cases` on `Int` is admitted.
- M7: `Int8`/`ISize` are admitted, or `inc`/`dec` on a small `Int` touches the heap.
- M8: `ofNat` on a small `Nat` allocates or re-tags instead of returning the same word.
-/

namespace LeanNative.Tests.H3IntTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics LeanNative.Runtime
open LeanNative.Proofs.H3.IntBridge LeanNative.Proofs.H3.ByteArrayBridge

private def fv (n : Nat) : FVarId := { name := .num `_int n }

private def mkParam (id : Nat) (ty : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := fv id, binderName := .num `p id, type := ty, borrow := borrow }

private def mkLet (id : Nat) (ty : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv id, binderName := .num `x id, type := ty, value := v }

private def mkDecl (name : Name) (params : Array (Param .impure)) (ty : Expr)
    (body : Code .impure) : Decl .impure :=
  { name := name, levelParams := [], type := ty, params := params, value := .code body,
    inlineAttr? := none }

private def intNames : List Name := intLCNFTable.map Prod.fst

private def intCtx : RealBridgeCtx :=
  { arch := .x86_64
    allowStage1DHeap := true
    localCallees := intNames.filterMap fun n => (intRuntimeCalleeShim? n).map (n, ·)
    calleeParamAbi := intNames.filterMap fun n =>
      (intSymOfLCNFName? n).map fun r =>
        (n, r.sig.args.map fun m => (match m with | .scalar _ => false | _ => true, m == .borrowed)) }

private def checkIntParity (ctx : RealBridgeCtx) (decl : Decl .impure) (args : List Val)
    (st0 : HeapState) (ok : Val → HeapState → Bool) : Bool :=
  let funcsS := intRuntimeCalleeSem? ctx.arch
  let funcsT := intBridgeFuncTable ctx.arch
  match lowerRealLCNFDecl 64 ctx decl, evalRealLCNFDecl 64 ctx decl args st0 funcsS with
  | .ok d, .ok (vs, stS) =>
    match evalDeclWith 64 funcsT d args st0 with
    | .ok (vt, stT) => vs == vt && stS == stT && ok vt stT
    | .error _ => false
  | _, _ => false

/-- The source evaluation fails (fail-closed) and the lowering succeeds. -/
private def srcErrors (ctx : RealBridgeCtx) (decl : Decl .impure) (args : List Val) (st0 : HeapState) : Bool :=
  match lowerRealLCNFDecl 64 ctx decl, evalRealLCNFDecl 64 ctx decl args st0 (intRuntimeCalleeSem? ctx.arch) with
  | .ok _, .error _ => true
  | _, _ => false

-- Theorem registration checks
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.Int.encodeInt_represents"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.Int.decodeInt_encodeInt"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.Int.ofNat_represents"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.Int.rtIntAdd_sound"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.Int.rtIntDecLt_sound"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.Int.decodeNat_rejects_negInt"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.IntBridge.funcsRel_int"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.IntBridge.lowerRealLCNFDecl_sound_int"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.IntBridge.lowerRealLCNFDecl_sound_lib_rt_int"

-- Table & prototype checks
#guard intRuntimeCalleeShim? ``Int.ofNat == some "lean_native_rt_nat_to_int"
#guard intRuntimeCalleeShim? ``Int.add == some "lean_native_rt_int_add"
#guard intRuntimeCalleeShim? ``Int.decLe == some "lean_native_rt_int_dec_le"
#guard intRuntimeCalleeShim? ``Int.neg == none && intRuntimeCalleeShim? ``Int.mul == none
#guard intRuntimeCalleeShim? ``Int.natAbs == none && intRuntimeCalleeShim? ``Int.toNat == none
#guard intRuntimeCalleeShim? ``Int32.add == none && intRuntimeCalleeShim? ``ISize.add == none
#guard IntSym.natToInt.sig == ⟨[.owned], .owned⟩
#guard IntSym.all.all fun r => r == .natToInt || !r.sig.args.contains .owned
#guard IntSym.decLt.cDef ==
  "LEAN_EXPORT uint8_t lean_native_rt_int_dec_lt(b_lean_obj_arg a0, b_lean_obj_arg a1) " ++
    "{ return lean_int_dec_lt(a0, a1); }"
#guard IntSym.all.all fun r => !LeanNative.Semantics.builtinCallNames.contains r.shim
#guard IntSym.all.all fun r => (natArrBaBridgeFuncTable .x86_64 r.shim).isNone
#guard inInitRuntimeTable "lean_int_add" && inInitRuntimeTable "lean_nat_to_int"
#guard !inInitRuntimeTable "lean_int_mul" && !inInitRuntimeTable "lean_int_neg"

private def tw (n : Nat) : Val := .u64 (tagSmallWord n)
private def iw (i : Int) : Val := .u64 (intSmallWord .x86_64 i)
private def st0 : HeapState := HeapState.empty

private def isObj : Val → Bool | .objPtr _ => true | _ => false
private def decI (st : HeapState) (v : Val) : Option Int :=
  match decodeInt .x86_64 st v with | .ok i => some i | .error _ => none

-- Round trips through the encoding, both widths and both signs.
#guard [0, 1, -1, 2147483647, -2147483648, 2147483648, -2147483649, 2^70, -(2^70)].all fun (i : Int) =>
  let (v, st) := encodeInt .x86_64 st0 i
  decI st v == some i && (isObj v == !isSmallInt .x86_64 i)
#guard [1073741823, -1073741824, 1073741824, -1073741825].all fun (i : Int) =>
  let (v, st) := encodeInt .wasm32 st0 i
  (match decodeInt .wasm32 st v with | .ok j => j == i | _ => false) && (isObj v == !isSmallInt .wasm32 i)

-- M1: `Int.ofNat 2147483648`: a small `Nat` (LP64) that is a big `Int`.
#guard match IntSym.natToInt.sem .x86_64 [tw 2147483648] st0 with
  | .ok (v, st) => isObj v && decI st v == some 2147483648 | _ => false
#guard match IntSym.natToInt.sem .x86_64 [tw 2147483647] st0 with
  | .ok (v, st) => v == iw 2147483647 && st == st0 | _ => false
private def mutOfNatId : FnSem := fun args st => match args with
  | [v] => .ok (v, st) | _ => .error (.typeError "bad")
#guard match mutOfNatId [tw 2147483648] st0 with
  | .ok (v, st) => decI st v != some 2147483648 | _ => false

-- M2: `-1` is `lean_box((unsigned)-1)`; a sign-extended word is rejected.
#guard intSmallWord .x86_64 (-1) == 0x1FFFFFFFF
#guard intSmallWord .wasm32 (-1) == 0xFFFFFFFF
#guard (encodeInt .x86_64 st0 (-1)).1 == .u64 0x1FFFFFFFF
#guard decI st0 (.u64 0x1FFFFFFFF) == some (-1)
#guard decI st0 (.u64 0xFFFFFFFFFFFFFFFF) == none
#guard intSmallWord .x86_64 (-2147483648) == 0x100000001

-- M3: `ofNat` on a big `Nat` consumes it and returns the same pointer (no copy, no allocation).
private def bigNatHeap : Nat × HeapState :=
  st0.allocHeapCtor leanMPZTag [] ((natToLimbs (2^64)).map Val.u64)
#guard match IntSym.natToInt.sem .x86_64 [.objPtr bigNatHeap.1] bigNatHeap.2 with
  | .ok (v, st) => v == .objPtr bigNatHeap.1 && st == bigNatHeap.2 && decI st v == some (2^64)
  | _ => false
private def mutOfNatCopy : FnSem := fun args st => match args with
  | [v] => match decodeNat .x86_64 st v with
    | .ok n => .ok (encodeInt .x86_64 st n) | .error e => .error e
  | _ => .error (.typeError "bad")
#guard match mutOfNatCopy [.objPtr bigNatHeap.1] bigNatHeap.2 with
  | .ok (v, st) => v != .objPtr bigNatHeap.1 || st != bigNatHeap.2 | _ => false

-- M4: a negative big `Int` is never a `Nat`; a non-negative one is.
#guard let (v, st) := encodeInt .x86_64 st0 (-(2^70))
  match decodeNat .x86_64 st v with | .error _ => true | .ok _ => false
#guard let (v, st) := encodeInt .x86_64 st0 (2^70)
  match decodeNat .x86_64 st v with | .ok n => n == 2^70 | .error _ => false

-- M5: comparisons are signed (on tagged words `0 < -1` unsigned).
private def cmp (r : IntSym) (a b : Int) : Option Bool :=
  let (va, st1) := encodeInt .x86_64 st0 a
  let (vb, st2) := encodeInt .x86_64 st1 b
  match r.sem .x86_64 [va, vb] st2 with
  | .ok (.bool x, st) => if st == st2 then some x else none
  | _ => none
#guard cmp .decLt (-1) 0 == some true && cmp .decLt 0 (-1) == some false
#guard cmp .decLe (-1) (-1) == some true && cmp .decLe 1 (-1) == some false
#guard cmp .decLt (-(2^70)) (-1) == some true && cmp .decLt (2^70) (-(2^70)) == some false
#guard cmp .decEq (-(2^70)) (-(2^70)) == some true && cmp .decEq (-1) 1 == some false
private def mutLtUnsigned : FnSem := fun args st => match args with
  | [.u64 a, .u64 b] => .ok (.bool (decide (a < b)), st) | _ => .error (.typeError "bad")
#guard match mutLtUnsigned [iw (-1), iw 0] st0 with | .ok (.bool b, _) => !b | _ => false
-- Arithmetic crosses the small/big boundary in both directions.
private def bin (r : IntSym) (a b : Int) : Option Int :=
  let (va, st1) := encodeInt .x86_64 st0 a
  let (vb, st2) := encodeInt .x86_64 st1 b
  match r.sem .x86_64 [va, vb] st2 with
  | .ok (v, st) => decI st v | _ => none
#guard bin .add 2147483647 1 == some 2147483648 && bin .sub (-2147483648) 1 == some (-2147483649)
#guard bin .add (2^70) (-(2^70)) == some 0 && bin .sub (-5) 7 == some (-12)
#guard match IntSym.add.sem .x86_64 [iw 2147483647, iw 1] st0 with
  | .ok (v, _) => isObj v | _ => false
#guard match IntSym.add.sem .x86_64 [iw 1] st0 with | .error _ => true | _ => false

-- M6: `cases` on `Int` stays rejected by the signed gate.
#guard codeSignedLocal (pu := .impure)
  (.cases (.mk ``Int (.const ``Nat []) (fv 0) #[.default (.return (fv 0))])) (fun _ => false)

-- M7: `Int8`/`ISize` stay rejected; `inc`/`dec` on a small `Int` never touches the heap.
#guard exprUsesSignedScalarType (.const ``Int8 []) && exprUsesSignedScalarType (.const ``ISize [])
#guard !exprUsesSignedScalarType (.const ``Int [])
private def env1 (v : Val) : VarEnv := fun x => if x == 1 then some v else none
#guard match st0.evalIncRef (env1 (iw (-1))) 1 1 with | .ok st => st == st0 | .error _ => false
#guard match st0.evalDecRef (env1 (iw (-1))) 1 1 with | .ok st => st == st0 | .error _ => false

-- M8: `ofNat` on a small `Nat` returns the same word and leaves the heap unchanged.
#guard match IntSym.natToInt.sem .x86_64 [tw 5] st0 with
  | .ok (v, st) => v == tw 5 && st == st0 | _ => false
#guard match IntSym.natToInt.sem .x86_64 [tw 0] st0 with
  | .ok (v, st) => v == tw 0 && st == st0 | _ => false

/-! ## Bridge parity on synthetic LCNF -/

private def obj : Expr := ImpureType.object

private def addDecl : Decl .impure :=
  mkDecl `test_int_add #[mkParam 1 obj true, mkParam 2 obj true] obj <|
    .let (mkLet 3 obj (.fap ``Int.add #[.fvar (fv 1), .fvar (fv 2)] rfl)) <| .return (fv 3)

private def ltDecl : Decl .impure :=
  mkDecl `test_int_lt #[mkParam 1 obj true, mkParam 2 obj true] ImpureType.uint8 <|
    .let (mkLet 3 ImpureType.uint8 (.fap ``Int.decLt #[.fvar (fv 1), .fvar (fv 2)] rfl)) <| .return (fv 3)

private def ofNatDecl : Decl .impure :=
  mkDecl `test_int_ofNat #[mkParam 1 obj] obj <|
    .let (mkLet 2 obj (.fap ``Int.ofNat #[.fvar (fv 1)] rfl)) <| .return (fv 2)

#guard checkIntParity intCtx addDecl [iw (-3), iw 5] st0 fun v st => v == iw 2 && st == st0
#guard checkIntParity intCtx addDecl [iw 2147483647, iw 1] st0 fun v st => decI st v == some 2147483648
#guard checkIntParity intCtx ltDecl [iw (-1), iw 0] st0 fun v st => v == .bool true && st == st0
#guard checkIntParity intCtx ofNatDecl [tw 7] st0 fun v st => v == tw 7 && st == st0
#guard checkIntParity intCtx ofNatDecl [tw 2147483648] st0 fun v _ => isObj v
-- Malformed words fail closed.
#guard srcErrors intCtx addDecl [.u64 0xFFFFFFFFFFFFFFFF, iw 1] st0
#guard srcErrors intCtx ltDecl [.u64 4, iw 1] st0

-- Arity gate.
#guard intCallArityOk ``Int.add 2 && !intCallArityOk ``Int.add 3 && !intCallArityOk ``Int.ofNat 2

-- Fail-closed regression: a non-admitted `Int` call stays a rejection.
private def negDecl : Decl .impure :=
  mkDecl `test_int_neg #[mkParam 1 obj true] obj <|
    .let (mkLet 2 obj (.fap ``Int.neg #[.fvar (fv 1)] rfl)) <| .return (fv 2)
#guard match lowerRealLCNFDecl 64 intCtx negDecl with
  | .error e => e.contains "[lean-native] Unsupported" | .ok _ => false

-- The LLVM backend stays fail-closed on the new shims (forwarders are C-only).
#guard [addDecl, ltDecl, ofNatDecl].all fun decl =>
  match lowerRealLCNFDecl 64 intCtx decl with
  | .ok d => (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] d).isSome
  | .error _ => false

/-! ## End to end: compiled declarations through `buildRealBridgeCtxM` -/

/-- `Int.add` and `Int.sub` on borrowed arguments. -/
def intAddSub (a b : Int) : Int := a + b - a

/-- `Int.decLt` on borrowed arguments. -/
def intLt (a b : Int) : Bool := decide (a < b)

/-- `Int.ofNat` consumes its argument. -/
def intOfNat (n : Nat) : Int := Int.ofNat n

/-- M6 (end to end): `Int.neg` is not admitted. -/
def intNeg (a : Int) : Int := -a

/-- M7 (end to end): a fixed-width signed type is not admitted. -/
def int8Id (a : Int8) : Int8 := a

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3IntTests: {msg}"

private def lowerReal? (n : Name) : CoreM (Except String String) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try
    return .ok (toString (repr (← ingestImpureDeclViaReal d #[n, n ++ `_redArg] .x86_64 true false)))
  catch e => return .error (← e.toMessageData.toString)

#eval show CoreM Unit from do
  match ← lowerReal? ``intAddSub with
  | .ok r =>
    expect (r.contains "lean_native_rt_int_add" && r.contains "lean_native_rt_int_sub")
      "intAddSub calls the add and sub shims"
  | .error e => throwError "H3IntTests: intAddSub rejected: {e}"
  match ← lowerReal? ``intLt with
  | .ok r => expect (r.contains "lean_native_rt_int_dec_lt") "intLt calls the dec_lt shim"
  | .error e => throwError "H3IntTests: intLt rejected: {e}"
  match ← lowerReal? ``intOfNat with
  | .ok r => expect (r.contains "lean_native_rt_nat_to_int") "intOfNat calls the nat_to_int shim"
  | .error e => throwError "H3IntTests: intOfNat rejected: {e}"
  match ← lowerReal? ``intNeg with
  | .ok _ => throwError "H3IntTests: intNeg (Int.neg) was admitted"
  | .error _ => pure ()
  match ← lowerReal? ``int8Id with
  | .ok _ => throwError "H3IntTests: M7: int8Id was admitted"
  | .error e => expect (e.contains "signed integer") s!"M7: int8Id rejected by the signed gate: {e}"

end LeanNative.Tests.H3IntTests
