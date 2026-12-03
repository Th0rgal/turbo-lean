import LeanNative.IR.RealLCNFCallSemantics
import LeanNative.IR.RealLCNFRecSemantics
import LeanNative.Semantics.EvalCalls
import LeanNative.Semantics.EvalRec

/-!
# Environment evaluators: intrinsic order, concrete environments, agreement with `evalStep`

`evalCodeF` and `evalCodeR` (LNIR) and `evalStepF` and `evalStepR` (real LCNF) copy the
clauses of `evalCode` and `evalStep` and add a call rule. The checks here run them.

1. Runtime intrinsics win. `evalExpr` interprets the `builtinCallNames` intrinsics before it
   consults a call table, so an environment entry named after an intrinsic must never be
   entered. `lean_native_ctor_tag` returns an unboxed tag unchanged; the entry of that name
   returns 999.
2. Concrete environments. A two-declaration environment runs through both LNIR evaluators
   and through `evalCode` with the matching call table, and `evalCodeR` at depth 0 reports
   `fuelExhausted` at a resolved call.
3. Agreement with `evalStep`. At an empty environment the two real-LCNF evaluators and
   `evalStep` give the same result on a `cases` whose alternatives are `Bool` constructors
   under another type name. On a `ctx`-local call that returns a heap pointer `evalStepF`
   gives `evalStep`'s result; `evalStepR` resolves local callees only in its own
   environment and reports a miss.
4. Two-declaration real-LCNF environments run through `evalRealLCNFDeclF` and
   `evalRealLCNFDeclR`.
5. A join point whose body jumps back to it. Both real-LCNF evaluators refuse it, and
   `evalStep` does not.
-/

namespace LeanNative.Tests.EvalCalls

open Lean Compiler LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics LeanNative.IR.RealLCNFCallSemantics LeanNative.IR.RealLCNFRecSemantics

/-- The returned value of a run, `none` on any error. -/
def okVal (r : Except UBError (Val × HeapState)) : Option Val :=
  match r with
  | .ok (v, _) => some v
  | .error _ => none

def isFuelExhausted (r : Except UBError (Val × HeapState)) : Bool :=
  match r with
  | .error .fuelExhausted => true
  | _ => false

def isUnsupportedCall (r : Except UBError (Val × HeapState)) : Bool :=
  match r with
  | .error (.unsupportedCall _) => true
  | _ => false

def st0 : HeapState := HeapState.empty

def env5 : VarEnv := VarEnv.empty.bind 0 (.u64 5)

/-- `r := name(x)` with `x` bound to `u64 5` in `env5`; returns `r`. -/
def callProg (name : String) : LNIRCode :=
  .letBind 1 .i64 (.call name [0] .i64 false) (.ret 1)

/-- An entry named after the intrinsic `lean_native_ctor_tag`; entering it returns 999. -/
def shadowEntry : LNIRDecl :=
  { name := "lean_native_ctor_tag"
    params := [{ id := 10, name := "x", ty := .i64 }]
    retTy := .i64
    body := .letBind 11 .i64 (.scalar (.constU64 999)) (.ret 11) }

/-- `l_helper(a) := a + 1`. -/
def helperEntry : LNIRDecl :=
  { name := "l_helper"
    params := [{ id := 20, name := "a", ty := .i64 }]
    retTy := .i64
    body := .letBind 21 .i64 (.scalar (.binOp .add (.var 20) (.constU64 1))) (.ret 21) }

/-- `l_main(x) := l_helper(x)`. -/
def mainEntry : LNIRDecl :=
  { name := "l_main"
    params := [{ id := 0, name := "x", ty := .i64 }]
    retTy := .i64
    body := callProg "l_helper" }

/-! ### 1. Runtime intrinsics win over environment entries -/

-- The intrinsic alone, and `evalCode` with a table that holds the shadowing entry: the
-- intrinsic's result (the tag 5 unchanged), never the entry's 999.
#guard okVal (evalCode 8 env5 st0 (callProg "lean_native_ctor_tag")) == some (.u64 5)
#guard okVal (evalCode 8 env5 st0 (callProg "lean_native_ctor_tag")
    (moduleFuncTable 8 [shadowEntry])) == some (.u64 5)
-- Both environment evaluators agree with it.
#guard okVal (evalCodeF [(shadowEntry, 8)] 8 env5 st0 (callProg "lean_native_ctor_tag"))
    == some (.u64 5)
#guard okVal (evalCodeR [shadowEntry] 8 env5 st0 (callProg "lean_native_ctor_tag"))
    == some (.u64 5)

/-! ### 2. Two-declaration environments -/

#guard okVal (evalCode 8 env5 st0 mainEntry.body (moduleFuncTable 8 [helperEntry]))
    == some (.u64 6)
#guard okVal (evalCodeF [(mainEntry, 8), (helperEntry, 8)] 8 env5 st0 mainEntry.body)
    == some (.u64 6)
#guard okVal (evalCodeR [mainEntry, helperEntry] 8 env5 st0 mainEntry.body) == some (.u64 6)
-- `evalCodeR`: one level of call nesting is enough here, none is not.
#guard okVal (evalCodeR [mainEntry, helperEntry] 1 env5 st0 mainEntry.body) == some (.u64 6)
#guard isFuelExhausted (evalCodeR [mainEntry, helperEntry] 0 env5 st0 mainEntry.body)
-- A name bound by no entry keeps `evalExpr`'s error in both evaluators.
#guard isUnsupportedCall (evalCodeF [(helperEntry, 8)] 8 env5 st0 (callProg "l_other"))
#guard isUnsupportedCall (evalCodeR [helperEntry] 8 env5 st0 (callProg "l_other"))
-- Call-free code never consults the environment: `evalCodeF` runs it as `evalCode` does.
#guard (LNIRExpr.call "l_helper" [0] .i64 false).isCall
#guard callFreeCode helperEntry.body
#guard !callFreeCode mainEntry.body
#guard okVal (evalCodeF [(mainEntry, 8), (helperEntry, 8)] 8
    (VarEnv.empty.bind 20 (.u64 5)) st0 helperEntry.body)
    == okVal (evalCode 8 (VarEnv.empty.bind 20 (.u64 5)) st0 helperEntry.body)
-- The empty environment resolves nothing by `rfl`: the intrinsic test follows the lookup.
example (fn : String) (args : List VarId) (ty : LNIRType) (ext : Bool) :
    FuncEnv.callTarget? [] (.call fn args ty ext) = none := by
  cases ext <;> rfl
example (fn : String) : lookupFuncRecCall? [] fn = none := rfl

/-! ### 3. Agreement with `evalStep` at an empty environment -/

def fv (n : Nat) : FVarId := ⟨Name.num `probe n⟩

def mkInfo (n : Name) (cidx : Nat) : CtorInfo :=
  { name := n, cidx := cidx, size := 0, usize := 0, ssize := 0 }

/-- `cases x : typeName { Bool.false => return a | Bool.true => return b }`. -/
def boolAlts (typeName : Name) : Code .impure :=
  .cases (.mk typeName (.const ``UInt8 []) (fv 1)
    #[.ctorAlt (mkInfo ``Bool.false 0) (.return (fv 2)),
      .ctorAlt (mkInfo ``Bool.true 1) (.return (fv 3))])

/-- `x` is `flag`, `a` is `u64 10`, `b` is `u64 20`. -/
def flagEnv (flag : Val) : LEnv :=
  ((({} : LEnv).bind (fv 1) flag none (some .i64)).bind (fv 2) (.u64 10) none (some .i64)).bind
    (fv 3) (.u64 20) none (some .i64)

def showRun (r : Except UBError (Val × HeapState)) : String :=
  match r with
  | .ok (v, _) => s!"ok {repr v}"
  | .error e => s!"error {toString (repr e)}"

/-- `evalStep`, `evalStepF []` and `evalStepR []` give the same result on `code`. -/
def agree (ctx : RealBridgeCtx) (env : LEnv) (st : HeapState) (code : Code .impure) : Bool :=
  let a := showRun (evalStep 20 ctx env st (.inl code))
  a == showRun (evalStepF [] 20 ctx env st (.inl code)) &&
  a == showRun (evalStepR [] 20 ctx env st (.inl code))

-- `Bool`-typed `cases`: a boolean dispatch, the control that all three run.
#guard showRun (evalStep 20 {} (flagEnv (.bool true)) st0 (.inl (boolAlts ``Bool)))
    == "ok LeanNative.Semantics.Val.u64 20"
#guard agree {} (flagEnv (.bool true)) st0 (boolAlts ``Bool)
-- `UInt8`-typed `cases` over `Bool` constructors (the reset/reuse flag, a Stage 1D heap-path
-- shape): the flag as `.bool` or as `.u64`. Under the Stage 1D opt-in `evalStep` takes the
-- boolean dispatch (`casesOnBool ctx.allowStage1DHeap`), so it succeeds on a `.bool` flag,
-- and so do both mirrors; off the heap path all three keep the numeric-tag dispatch and agree.
#guard showRun (evalStep 20 { allowStage1DHeap := true } (flagEnv (.bool true)) st0 (.inl (boolAlts ``UInt8)))
    == "ok LeanNative.Semantics.Val.u64 20"
#guard showRun (evalStep 20 { allowStage1DHeap := true } (flagEnv (.bool false)) st0 (.inl (boolAlts ``UInt8)))
    == "ok LeanNative.Semantics.Val.u64 10"
#guard agree {} (flagEnv (.bool true)) st0 (boolAlts ``UInt8)
#guard agree {} (flagEnv (.bool false)) st0 (boolAlts ``UInt8)
#guard agree {} (flagEnv (.u64 1)) st0 (boolAlts ``UInt8)

/-- `let x : ProbeObj := probeFn(); cases x`: dispatches on the heap object's tag when `x` is
    recorded as a heap variable. -/
def callCases : Code .impure :=
  .let { fvarId := fv 4, binderName := `x, type := .const `ProbeObj [], value := .fap `probeFn #[] }
    (.cases (.mk `ProbeObj (.const ``UInt8 []) (fv 4)
      #[.ctorAlt (mkInfo `ProbeObj.a 0) (.return (fv 2)),
        .ctorAlt (mkInfo `ProbeObj.b 1) (.return (fv 3))]))

def probeFnSem : FnSem := fun _ st => .ok (.objPtr 7, st)

/-- `a` is `u64 10`, `b` is `u64 20`, `probeFn` returns the heap object 7. -/
def callEnv : LEnv :=
  { (({} : LEnv).bind (fv 2) (.u64 10) none (some .i64)).bind (fv 3) (.u64 20) none (some .i64)
    with funcs := fun n => if n == `probeFn then some probeFnSem else none }

/-- Heap object 7 is live with tag 1. -/
def callState : HeapState :=
  { HeapState.empty with
    heapObjs := [{ id := 7, tag := 1, objFields := [], scalarFields := [] }]
    refCounts := [(true, 7, 1)] }

def probeCtx (heap : Bool) : RealBridgeCtx :=
  { allowStage1DHeap := heap
    localCallees := [(`probeFn, "probe_sym")]
    typeOverrides := [(.const `ProbeObj [], .objPtr)] }

-- The local call that returns a heap pointer, with the heap opt-in on and off. `evalStepF`
-- leaves the call to `evalLetValue`, as `evalStep` does, so the two agree. `evalStepR`
-- resolves a local callee only in its own environment and reports a miss, although
-- `env.funcs` binds `probeFn`.
#guard isUnsupportedCall (evalStepR [] 20 (probeCtx false) callEnv callState (.inl callCases))
#guard isUnsupportedCall (evalStepR [] 20 (probeCtx true) callEnv callState (.inl callCases))
#guard showRun (evalStep 20 (probeCtx false) callEnv callState (.inl callCases))
    == showRun (evalStepF [] 20 (probeCtx false) callEnv callState (.inl callCases))
#guard showRun (evalStep 20 (probeCtx true) callEnv callState (.inl callCases))
    == showRun (evalStepF [] 20 (probeCtx true) callEnv callState (.inl callCases))
-- With the heap opt-in on, `evalStep` binds the call's result as a heap variable
-- (`localCallRetOk`), so the `cases` dispatches on the object's tag.
#guard showRun (evalStep 20 (probeCtx true) callEnv callState (.inl callCases))
    == "ok LeanNative.Semantics.Val.u64 20"

/-! ### 4. Two-declaration real-LCNF environments -/

def u64E : Expr := .const ``UInt64 []

def param (n : Nat) (name : Name) : Param .impure :=
  { fvarId := fv n, binderName := name, type := u64E, borrow := false }

/-- `helper (a b : UInt64) : UInt64 := b`. -/
def helperDecl : Decl .impure :=
  { name := `helper, levelParams := [], type := u64E
    params := #[param 30 `a, param 31 `b]
    value := .code (.return (fv 31))
    inlineAttr? := none }

/-- `main (x y : UInt64) : UInt64 := let r := helper x y; r`. -/
def mainDecl : Decl .impure :=
  { name := `main, levelParams := [], type := u64E
    params := #[param 40 `x, param 41 `y]
    value := .code (.let { fvarId := fv 42, binderName := `r, type := u64E,
                           value := .fap `helper #[.fvar (fv 40), .fvar (fv 41)] }
      (.return (fv 42)))
    inlineAttr? := none }

/-- `main`'s caller context: `helper` is a local callee. -/
def mainCtx : RealBridgeCtx := { localCallees := [(`helper, "l_helper")] }

-- With `helper` in the environment, `main 7 9` returns `helper 7 9 = 9`, in both new
-- evaluators and under the existing module call table.
#guard okVal (evalRealLCNFDeclF [(helperDecl, {}, 8)] 8 mainCtx mainDecl [.u64 7, .u64 9] st0)
    == some (.u64 9)
#guard okVal (evalRealLCNFDeclR [(helperDecl, {})] 8 mainCtx mainDecl [.u64 7, .u64 9] st0)
    == some (.u64 9)
#guard okVal (evalRealLCNFDecl 8 mainCtx mainDecl [.u64 7, .u64 9] st0
    (moduleFuncEnv 8 mainCtx [helperDecl])) == some (.u64 9)
-- Without it the local call is unsupported, in the old evaluator and in both new ones.
#guard isUnsupportedCall (evalRealLCNFDecl 8 mainCtx mainDecl [.u64 7, .u64 9] st0)
#guard isUnsupportedCall (evalRealLCNFDeclF [] 8 mainCtx mainDecl [.u64 7, .u64 9] st0)
#guard isUnsupportedCall (evalRealLCNFDeclR [] 8 mainCtx mainDecl [.u64 7, .u64 9] st0)

/-- The body of `main`. -/
def mainCode : Code .impure :=
  match mainDecl.value with
  | .code c => c
  | .extern _ => .unreach u64E

/-- `main 7 9` stepped by `step` from an environment whose call table is the one
    `moduleFuncEnv` builds from `helper`. -/
def runMainWithTable
    (step : RealBridgeCtx → LEnv → HeapState → Code .impure → Except UBError (Val × HeapState)) :
    Except UBError (Val × HeapState) :=
  match bindParams mainCtx true (LEnv.ofFuncs (moduleFuncEnv 8 mainCtx [helperDecl]))
      mainDecl.params.toList [.u64 7, .u64 9] with
  | .ok env => step mainCtx env st0 mainCode
  | .error e => .error e

-- `evalStep` and `evalStepF []` run `helper` from that table. `evalStepR []` resolves a local
-- callee only in its own environment, so it reports a miss.
#guard okVal (runMainWithTable fun ctx env st c => evalStep 20 ctx env st (.inl c))
    == some (.u64 9)
#guard okVal (runMainWithTable fun ctx env st c => evalStepF [] 20 ctx env st (.inl c))
    == some (.u64 9)
#guard isUnsupportedCall
    (runMainWithTable fun ctx env st c => evalStepR [] 20 ctx env st (.inl c))

/-! ### 5. A join point that jumps to itself -/

/-- `jp j () := jmp j (); jmp j ()`. -/
def loopJp : FunDecl .impure := .mk (fv 9) `j #[] u64E (.jmp (fv 9) #[])

def loopCode : Code .impure := .jp loopJp (.jmp (fv 9) #[])

/-- `jp j () := return a; jmp j ()`, with `a` bound to `u64 10`. -/
def plainJp : FunDecl .impure := .mk (fv 9) `j #[] u64E (.return (fv 2))

def plainCode : Code .impure := .jp plainJp (.jmp (fv 9) #[])

-- Both new evaluators refuse a join point whose body jumps back to it, as the lowerer does.
-- `evalStep` binds it and unfolds it once per `jmp`, so this one clause differs from it.
#guard showRun (evalStepF [] 20 {} {} st0 (.inl loopCode))
    == "error LeanNative.Semantics.UBError.unsupportedCall \"recursive join point\""
#guard showRun (evalStepR [] 20 {} {} st0 (.inl loopCode))
    == "error LeanNative.Semantics.UBError.unsupportedCall \"recursive join point\""
-- A join point that does not jump back to itself runs, and the three evaluators agree.
#guard showRun (evalStep 20 {} (flagEnv (.u64 1)) st0 (.inl plainCode))
    == "ok LeanNative.Semantics.Val.u64 10"
#guard agree {} (flagEnv (.u64 1)) st0 plainCode

end LeanNative.Tests.EvalCalls
