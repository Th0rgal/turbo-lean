import LeanNative.Proofs.RealLCNFBridge.LocalCall
import LeanNative.Runtime.ArrayRuntime

/-!
# H3.2-A2: the `let x := fn args` step for an admitted raw-`size_t` / allocation `Array` call

An H3.2-A2 operation (`Array.mkEmpty`/`emptyWithCapacity`/`usize`/`uget`/`ugetBorrowed`/`uset`/
`replicate`/`pop`) is an `arrLCNFTable` local callee in `erasedDropCallees`: `localCallArgs` keeps
only its runtime arguments, and the BridgeM gate `arrCallArityOk` admits the call only when their
number is the `lean.h` arity of its `ArrSym` entry. `localCallArgs_arr_length` turns the gate into
the arity equation, and `lowerArrA2Call_sound` is the step theorem `lowerLocalCall_sound` at such
a callee.
-/

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime

/-- The H3.2-A2 entries. -/
def _root_.LeanNative.Runtime.ArrSym.isA2 : ArrSym → Bool
  | .mkEmptyCap | .usize | .uget | .ugetBorrowed | .uset | .mkArray | .pop => true
  | _ => false

/-- The gate passes exactly when the runtime argument count is the `lean.h` arity. -/
theorem arrCallArityOk_iff {fn : Lean.Name} {r : ArrSym} (hr : arrSymOfLCNFName? fn = some r)
    (n : Nat) : arrCallArityOk fn n = true ↔ n = r.sig.args.length := by
  simp [arrCallArityOk, arrRuntimeArity?, hr]

/-- For a dropping admitted callee that passed the gate, the lowered call carries the `lean.h` arity. -/
theorem localCallArgs_arr_length (ctx : RealBridgeCtx) {fn : Lean.Name} {r : ArrSym}
    (hr : arrSymOfLCNFName? fn = some r) (hd : ctx.dropsErasedArgs fn = true)
    (args : List (Lean.Compiler.LCNF.Arg .impure))
    (hg : arrCallArityOk fn (args.filter isRuntimeArg).length = true) :
    (localCallArgs ctx fn args).length = r.sig.args.length := by
  rw [← (arrCallArityOk_iff hr _).mp hg]
  simp [localCallArgs, hd]

/-- The capacity, size and `size_t` index operands are `.fvar`s and are never dropped. -/
theorem localCallArgs_keeps_fvar (ctx : RealBridgeCtx) (fn : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (x : Lean.FVarId)
    (hx : Lean.Compiler.LCNF.Arg.fvar x ∈ args) :
    Lean.Compiler.LCNF.Arg.fvar x ∈ localCallArgs ctx fn args := by
  unfold localCallArgs
  split
  · exact List.mem_filter.mpr ⟨hx, rfl⟩
  · exact hx

/-- An erased argument never reaches an admitted shim. -/
theorem localCallArgs_drops_erased (ctx : RealBridgeCtx) (fn : Lean.Name)
    (hd : ctx.dropsErasedArgs fn = true) (args : List (Lean.Compiler.LCNF.Arg .impure)) :
    Lean.Compiler.LCNF.Arg.erased ∉ localCallArgs ctx fn args := by
  intro h
  simp only [localCallArgs, hd, ↓reduceIte, List.mem_filter] at h
  exact Bool.false_ne_true h.2

/-- Step soundness at an H3.2-A2 callee: the lowered non-extern `.call` of its shim reproduces the
source step whenever the call tables are related. -/
theorem lowerArrA2Call_sound {tf : FuncTable} (fuel : Nat) (ctx : RealBridgeCtx)
    (ih : StepSimIH fuel ctx tf) (st st' : RealBridgeState) (lenv : LEnv) (venv : VarEnv)
    (hst hst' : HeapState) (v : Val) (fvarId : Lean.FVarId) (binderName : Lean.Name)
    (declTy : Lean.Expr) (fn : Lean.Name) (args : Array (Lean.Compiler.LCNF.Arg .impure))
    (himp : Lean.Compiler.LCNF.Purity.impure = .impure) (k : Lean.Compiler.LCNF.Code .impure)
    (code : LNIRCode) (r : ArrSym) (_hr : arrSymOfLCNFName? fn = some r) (_ha2 : r.isA2 = true)
    (hinv : BridgeStateInv st lenv venv) (hloc : ctx.findLocalCallee? fn = some r.shim)
    (h_lower : lowerLocalCallStep fuel ctx st fvarId declTy fn args k r.shim = .ok (code, st'))
    (h_eval : evalStep (fuel + 1) ctx lenv hst
      (.inl (.let ⟨fvarId, binderName, declTy, .fap fn args himp⟩ k)) = .ok (v, hst'))
    (hrel : FuncsRel ctx lenv.funcs tf) :
    evalCode (fuel + 1) venv hst code tf = .ok (v, hst') :=
  lowerLocalCall_sound fuel ctx ih st st' lenv venv hst hst' v fvarId binderName declTy fn args himp k
    code r.shim hinv hloc h_lower h_eval hrel

end LeanNative.Proofs
