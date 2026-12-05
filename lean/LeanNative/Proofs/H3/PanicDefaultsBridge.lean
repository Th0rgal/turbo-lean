import LeanNative.Proofs.H3.ExprDataBridge
import LeanNative.IR.BridgeHelpers.PanicNullaryFusion
import LeanNative.IR.BridgeHelpers.RealBridgeCtxAndSlices

/-!
# H3.2-PANIC-DEFAULTS (Slice 31): `panicCore` defaults of the `Lean.addMacroScope` closure

Two shapes were rejected by the H3.2-PANIC default gate:

* an `obj`-typed default bound by a full application (`Lean.instInhabitedMacroScopesView`): now
  admitted by `checkPanicDefaultsM` through `panicObjDefaultOk` (a binder of LCNF type exactly
  `obj` is never a tagged scalar, and a `.fap`, a constructor with fields or a `String` literal is a
  heap object); the call keeps `lean_native_rt_panic_fn_borrowed`, so its soundness is H3.2-PANIC's.
* a `cidx = 0` nullary-constructor default (`Lean.Name.anonymous`): the bridge lowers it to the
  untagged word `0`, which `lean_panic_fn_borrowed` must not `lean_inc`. The trusted pre-pass
  `PanicNullaryFusion` rewrites the call to the synthetic local callee `panicNullaryCallee`, mapped to
  the derived shim `lean_native_rt_panic_fn_nullary` (`panicNullaryCalleeShim?`).

The source table `panicNullaryCalleeSem?` and the LNIR table `panicNullaryBridgeFuncTable` give the
fused callee the same `FnSem` (`rtPanicFnNullary`), so the refinement is reflexive. The declaration
theorems derive from `lowerRealLCNFDecl_sound_with`: alone, on top of every runtime family up to
H3.2-EXPRDATA (`rtExprData`), and with library copies (`lowerRealLCNFDecl_sound_lib_rt_panicNullary`).

Proved about the trusted pre-pass: the recogniser `fusePanicLet?` fires only on
`panicCore ◾ d msg` with `d` a recorded `cidx = 0` nullary binder (`fusePanicLet?_some`), never on an
unrecorded default, another callee or another arity; `isNullaryZeroCtor` rejects every `cidx > 0`
and every constructor with arguments or fields. The correspondence between `rtPanicFnNullary` and
`lean_panic_fn(lean_box(0), msg); return a0` is the documented trust boundary.
-/

namespace LeanNative.Proofs.H3.PanicDefaultsBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.IR.PanicNullaryFusion
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs (FuncsRel lowerRealLCNFDecl_sound_with)
open LeanNative.Proofs.H3.NatBridge LeanNative.Proofs.H3.ArrayBridge LeanNative.Proofs.H3.ClosureBridge
open LeanNative.Proofs.H3.StrBridge LeanNative.Proofs.H3.LibClosure LeanNative.Proofs.H3.PtrEqBridge
open LeanNative.Proofs.H3.ByteArrayBridge LeanNative.Proofs.H3.IntBridge LeanNative.Proofs.H3.ReprNameBridge
open LeanNative.Proofs.H3.ConvBaEmptyBridge LeanNative.Proofs.H3.PanicBridge
open LeanNative.Proofs.H3.ExprDataBridge

/-! ### The fused nullary-default table alone -/

/-- The context maps the fused callee to its derived shim. -/
def PanicNullaryCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (panicNullaryCalleeSem? fn).isSome →
    panicNullaryCalleeShim? fn = some sym

theorem panicNullaryShim_not_builtin : panicNullaryShim ∉ builtinCallNames := by
  simp [panicNullaryShim, builtinCallNames]

theorem funcsRel_panicNullary (ctx : RealBridgeCtx) (hwf : PanicNullaryCalleesWF ctx) :
    FuncsRel ctx panicNullaryCalleeSem? panicNullaryBridgeFuncTable := by
  intro fn sym f hloc hsf
  have hsome : (panicNullaryCalleeSem? fn).isSome := by
    rw [hsf]
    rfl
  have hshim := hwf fn sym hloc hsome
  unfold panicNullaryCalleeSem? at hsf
  unfold panicNullaryCalleeShim? at hshim
  split at hsf
  · rename_i hc
    simp only [hc, ↓reduceIte] at hshim
    injection hsf with hf
    injection hshim with hs
    subst hf
    subst hs
    exact ⟨panicNullaryShim_not_builtin, _, by simp [panicNullaryBridgeFuncTable], fun _ _ _ h => h⟩
  · exact nomatch hsf

/-- H3.2-PANIC-DEFAULTS declaration theorem under the fused-callee tables. -/
theorem lowerRealLCNFDecl_sound_panicNullary (fuel : Nat) (ctx : RealBridgeCtx)
    (hwf : PanicNullaryCalleesWF ctx) (decl : Decl .impure) (args : List Val) (hst hst' : HeapState)
    (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst panicNullaryCalleeSem? = .ok (v, hst')) :
    evalDeclWith fuel panicNullaryBridgeFuncTable d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_panicNullary ctx hwf)
    h_lower h_eval

/-! ### With every runtime shim family (H3.2-EXPRDATA included) and library copies -/

/-- No other runtime shim symbol is the derived nullary-default shim. -/
theorem rtExprDataBridgeFuncTable_panicNullary_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) : rtExprDataBridgeFuncTable arch cfuel fns o panicNullaryShim = none := by
  have h0 : notOldShim panicNullaryShim := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide
  have h5 : StrSym.all.find? (·.shim == panicNullaryShim) = none := by decide
  have h6 : (panicNullaryShim == mixHashShim) = false := by decide
  have h7 : (panicNullaryShim == ptrEqShim) = false := by decide
  have h8 : BaSym.all.find? (·.shim == panicNullaryShim) = none := by decide
  have h9 : IntSym.all.find? (·.shim == panicNullaryShim) = none := by decide
  have h10 : RnSym.all.find? (·.shim == panicNullaryShim) = none := by decide
  have h11 : CbSym.all.find? (·.shim == panicNullaryShim) = none := by decide
  have h12 : PanicSym.all.find? (·.shim == panicNullaryShim) = none := by decide
  have h13 : ExprDataSym.all.find? (·.shim == panicNullaryShim) = none := by decide
  simp only [rtExprDataBridgeFuncTable, rtPanicBridgeFuncTable, rtCbBridgeFuncTable, rtRnBridgeFuncTable,
    rtIntBridgeFuncTable, rtBaBridgeFuncTable, rtPtrBridgeFuncTable, rtBridgeFuncTable,
    natArrClosureBridgeFuncTable_none_of arch cfuel fns h0,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable, baBridgeFuncTable,
    intBridgeFuncTable, reprNameBridgeFuncTable, convBaEmptyBridgeFuncTable, panicBridgeFuncTable,
    exprDataBridgeFuncTable, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every runtime callee up to H3.2-EXPRDATA and the fused nullary-default panic. -/
def rtPanicNullaryCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (fn : Name) : Option FnSem :=
  (rtExprDataCalleeSem? arch cfuel fns o fn).or (panicNullaryCalleeSem? fn)

/-- LNIR table: every runtime shim and `lean_native_rt_panic_fn_nullary` (disjoint symbols). -/
def rtPanicNullaryBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (s : String) : Option FnSem :=
  (rtExprDataBridgeFuncTable arch cfuel fns o s).or (panicNullaryBridgeFuncTable s)

theorem funcsRel_rt_panicNullary (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) (hpn : PanicNullaryCalleesWF ctx) :
    FuncsRel ctx (rtPanicNullaryCalleeSem? ctx.arch cfuel fns o)
      (rtPanicNullaryBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or (funcsRel_rt_exprdata ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa hed)
    (funcsRel_panicNullary ctx hpn)
    fun s h₁ h₂ => by
      unfold panicNullaryBridgeFuncTable at h₂
      split at h₂
      · rename_i he
        rw [beq_iff_eq.mp he, rtExprDataBridgeFuncTable_panicNullary_none] at h₁
        exact nomatch h₁
      · exact nomatch h₂

/-- H3.2-PANIC-DEFAULTS declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_panicNullary (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx)
    (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx) (hed : ExprDataCalleesWF ctx)
    (hpn : PanicNullaryCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtPanicNullaryCalleeSem? ctx.arch cfuel fns o) =
      .ok (v, hst')) :
    evalDeclWith fuel (rtPanicNullaryBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_panicNullary ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa hed hpn) h_lower h_eval

/-- A library copy symbol is never the derived nullary-default shim. -/
theorem libSymbol_ne_panicNullary (n : Name) : libSymbol n ≠ panicNullaryShim := by
  intro he
  have := congrArg (fun s => s.toList.head?) he
  simp only [libSymbol_head, panicNullaryShim] at this
  exact nomatch this

/-- No runtime shim symbol, the nullary-default shim included, is a library copy symbol. -/
theorem rtPanicNullaryBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (n : Name) : rtPanicNullaryBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h : (libSymbol n == panicNullaryShim) = false := beq_eq_false_iff_ne.mpr (libSymbol_ne_panicNullary n)
  simp only [rtPanicNullaryBridgeFuncTable, rtExprDataBridgeFuncTable_lib_none, panicNullaryBridgeFuncTable, h,
    Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- H3.2-PANIC-DEFAULTS + library closure: a caller of copied library constants (the
    `Lean.addMacroScope` closure, whose `panic` specialisations fuse to the nullary-default shim) and
    of every runtime shim family is reproduced, at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_panicNullary (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx)
    (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx) (hed : ExprDataCalleesWF ctx)
    (hpn : PanicNullaryCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtPanicNullaryCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtPanicNullaryBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_panicNullary ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa hed hpn)
    hwf hmod (rtPanicNullaryBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd
    h_eval

/-! ### The fused callee: name, shim, signature -/

/-- The synthetic callee is not `panicCore` and is served only by the derived shim. -/
theorem panicNullaryCallee_closed :
    panicNullaryCalleeShim? panicNullaryCallee = some "lean_native_rt_panic_fn_nullary" ∧
      panicNullaryCalleeShim? ``panicCore = none ∧ panicRuntimeCalleeShim? panicNullaryCallee = none := by
  decide

/-- The derived shim borrows the default and consumes the message (`[true, false]`). -/
theorem panicNullarySig_borrows :
    panicNullarySig = ⟨[.borrowed, .owned], .owned⟩ ∧ panicNullaryBorrows = [true, false] := by
  decide

/-- Symbol mutant: the derived shim is not the H3.2-PANIC forwarder, and its table answers only for
    its own symbol (`lean_panic_fn_borrowed` / `lean_panic_fn` are not served). -/
theorem panicNullary_symbol_mutant_rejected :
    panicNullaryShim ≠ PanicSym.panicFnBorrowed.shim ∧
      (panicNullaryBridgeFuncTable "lean_native_rt_panic_fn_borrowed").isNone ∧
      (panicNullaryBridgeFuncTable "lean_panic_fn").isNone ∧
      (panicNullaryBridgeFuncTable "lean_native_rt_panic_fn").isNone := by
  decide

/-- Ownership mutant: an owned default or a borrowed message are not the derived shim's flags. -/
theorem panicNullary_ownership_mutant_rejected :
    panicNullaryBorrows ≠ [false, false] ∧ panicNullaryBorrows ≠ [true, true] ∧
      panicNullaryBorrows ≠ [false, true] ∧ panicNullaryBorrows ≠ [false, true, false] := by
  decide

/-! ### `rtPanicFnNullary`: the heap part of `lean_panic_fn(lean_box(0), msg); return a0` -/

/-- The nullary default word `0` is returned unchanged (no `inc`), the message is consumed. -/
theorem panicFnNullary_spec (st st₁ : HeapState) (m : Nat) (h : st.decRefObj m 1 = .ok st₁) :
    rtPanicFnNullary [.u64 0, .objPtr m] st = .ok (.u64 0, st₁) := by
  simp [rtPanicFnNullary, decRefVal, h]

/-- Any default word other than `0` (a `cidx > 0` constructor, a tagged scalar) fails closed. -/
theorem panicFnNullary_nonzero_rejected (st : HeapState) (w : UInt64) (m : Nat) (hw : w ≠ 0) :
    ∃ e, rtPanicFnNullary [.u64 w, .objPtr m] st = .error e := by
  have hb : (w == 0) = false := beq_eq_false_iff_ne.mpr hw
  simp [rtPanicFnNullary, hb]

/-- A heap default is never accepted by the nullary shim (that is the H3.2-PANIC forwarder). -/
theorem panicFnNullary_obj_rejected (st : HeapState) (d m : Nat) :
    ∃ e, rtPanicFnNullary [.objPtr d, .objPtr m] st = .error e := by
  simp [rtPanicFnNullary]

/-- A non-object message fails closed. -/
theorem panicFnNullary_bad_msg_rejected (st : HeapState) (w x : UInt64) :
    ∃ e, rtPanicFnNullary [.u64 w, .u64 x] st = .error e := by
  simp [rtPanicFnNullary]

/-- Any arity other than two fails closed. -/
theorem panicFnNullary_arity_rejected (st : HeapState) (m : Nat) :
    (∃ e, rtPanicFnNullary [] st = .error e) ∧ (∃ e, rtPanicFnNullary [.objPtr m] st = .error e) ∧
      (∃ e, rtPanicFnNullary [.u64 0, .objPtr m, .objPtr m] st = .error e) := by
  simp [rtPanicFnNullary]

/-- The result is always the default word `0`. -/
theorem panicFnNullary_returns_zero (args : List Val) (st st' : HeapState) (v : Val)
    (h : rtPanicFnNullary args st = .ok (v, st')) : v = .u64 0 := by
  unfold rtPanicFnNullary at h
  split at h
  · split at h
    · split at h
      · injection h with h
        injection h with h
        exact h.symm
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h

/-! ### The trusted pre-pass recogniser -/

/-- The constructor gate admits exactly `cidx = 0` with no fields and no arguments. -/
theorem panicNullaryCtorOk_iff (cidx size usize ssize nargs : Nat) :
    panicNullaryCtorOk cidx size usize ssize nargs = true ↔
      cidx = 0 ∧ size = 0 ∧ usize = 0 ∧ ssize = 0 ∧ nargs = 0 := by
  simp [panicNullaryCtorOk, and_assoc]

/-- A `cidx > 0` nullary constructor (`Bool.true`, `Option.some`-free tags) is never fused. -/
theorem isNullaryZeroCtor_cidx_pos (info : CtorInfo) (args : Array (Arg .impure)) (h : 0 < info.cidx) :
    isNullaryZeroCtor (.ctor info args) = false := by
  have hc : (info.cidx == 0) = false := beq_eq_false_iff_ne.mpr (Nat.pos_iff_ne_zero.mp h)
  simp [isNullaryZeroCtor, panicNullaryCtorOk, hc]

/-- A constructor applied to arguments is never fused. -/
theorem isNullaryZeroCtor_args (info : CtorInfo) (args : Array (Arg .impure)) (h : 0 < args.size) :
    isNullaryZeroCtor (.ctor info args) = false := by
  have hc : (args.size == 0) = false := beq_eq_false_iff_ne.mpr (Nat.pos_iff_ne_zero.mp h)
  simp [isNullaryZeroCtor, panicNullaryCtorOk, hc]

/-- Only constructors are recognised (a `box`, a literal, a call result or an alias never are). -/
theorem isNullaryZeroCtor_box (ty : Expr) (x : FVarId) : isNullaryZeroCtor (.box ty x) = false := rfl

theorem isNullaryZeroCtor_fap (f : Name) (args : Array (Arg .impure)) :
    isNullaryZeroCtor (.fap f args) = false := rfl

theorem isNullaryZeroCtor_fvar (x : FVarId) (args : Array (Arg .impure)) :
    isNullaryZeroCtor (.fvar x args) = false := rfl

/-- `fusePanicLet?` fires only on `panicCore ◾ d msg` with `d` a recorded nullary binder, and then
    produces exactly `panicNullaryCallee d msg`. -/
theorem fusePanicLet?_some {zs : FVarIdSet} {v w : LetValue .impure} (h : fusePanicLet? zs v = some w) :
    ∃ d m, v = .fap ``panicCore #[.erased, .fvar d, .fvar m] ∧ zs.contains d = true ∧
      w = .fap panicNullaryCallee #[.fvar d, .fvar m] := by
  unfold fusePanicLet? at h
  split at h
  · rename_i f args _
    split at h
    · rename_i hf
      split at h
      · rename_i d m hargs
        split at h
        · rename_i hz
          injection h with h
          subst h
          have hf' : f = ``panicCore := beq_iff_eq.mp hf
          subst hf'
          have ha : args = #[.erased, .fvar d, .fvar m] := by
            rw [← Array.toArray_toList (xs := args), hargs]
          subst ha
          exact ⟨d, m, rfl, hz, rfl⟩
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- An unrecorded default (a parameter, a `cidx > 0` constructor, a heap value) is not fused. -/
theorem fusePanicLet?_unrecorded (zs : FVarIdSet) (d m : FVarId) (h : zs.contains d = false) :
    fusePanicLet? zs (.fap ``panicCore #[.erased, .fvar d, .fvar m]) = none := by
  simp [fusePanicLet?, h]

/-- Another callee (`panic`, `panicWithPos`, ...) is never fused. -/
theorem fusePanicLet?_other_callee (zs : FVarIdSet) (f : Name) (args : Array (Arg .impure))
    (hf : f ≠ ``panicCore) : fusePanicLet? zs (.fap f args) = none := by
  have hb : (f == ``panicCore) = false := beq_eq_false_iff_ne.mpr hf
  simp [fusePanicLet?, hb]

/-- A `panicCore` call without the erased `α` (a different arity) is never fused. -/
theorem fusePanicLet?_arity (zs : FVarIdSet) (d m : FVarId) :
    fusePanicLet? zs (.fap ``panicCore #[.fvar d, .fvar m]) = none := by
  simp [fusePanicLet?]

/-! ### The `obj`-typed default gate (`checkPanicDefaultsM`) -/

/-- Admitted `obj` defaults: a constructor with fields and arguments, a full application, a
    `String` literal. -/
theorem panicObjDefault_admits (info : CtorInfo) (a : Arg .impure) (f : Name) (args : Array (Arg .impure))
    (s : String) (hs : 0 < info.size) :
    panicObjDefaultOk (.ctor info #[a]) = true ∧ panicObjDefaultOk (.fap f args) = true ∧
      panicObjDefaultOk (.lit (.str s)) = true := by
  simp [panicObjDefaultOk, hs]

/-- Mutant (a): `box` of a scalar (the identity in the bridge, an untagged word) is not admitted;
    neither are `unbox`, erased values and aliases. -/
theorem panicObjDefault_box_rejected (ty : Expr) (x : FVarId) (args : Array (Arg .impure)) :
    panicObjDefaultOk (.box ty x) = false ∧ panicObjDefaultOk (.unbox x) = false ∧
      panicObjDefaultOk .erased = false ∧ panicObjDefaultOk (.fvar x args) = false := by
  simp [panicObjDefaultOk]

/-- Mutant (b): a nullary constructor (any `cidx`) is not an `obj` default: it is an untagged word
    in the bridge. Only `PanicNullaryFusion` serves the `cidx = 0` case. -/
theorem panicObjDefault_nullary_rejected (info : CtorInfo) :
    panicObjDefaultOk (.ctor info #[]) = false := by
  simp [panicObjDefaultOk]

/-- A `Nat` literal or a projection is not an `obj` default (a `Nat` literal stays a `tobj` case). -/
theorem panicObjDefault_nat_proj_rejected (n : Nat) (i : Nat) (x : FVarId) :
    panicObjDefaultOk (.lit (.nat n)) = false ∧ panicObjDefaultOk (.oproj i x) = false := by
  simp [panicObjDefaultOk]

end LeanNative.Proofs.H3.PanicDefaultsBridge
