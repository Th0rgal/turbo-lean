import LeanNative.Proofs.H3.ConvBaEmptyBridge
import LeanNative.Runtime.PanicLowering

/-!
# H3.2-PANIC: `panicCore` → `lean_panic_fn_borrowed`

An admitted `panicCore` call is a local callee `panicCore ↦ lean_native_rt_panic_fn_borrowed`
(`buildRealBridgeCtxM`, behind `panicCalleeAdmit?`: the `runtime_table` reason for
`lean_panic_fn_borrowed` and the runtime borrow flags `[true, false]`) that also sits in
`erasedDropCallees`, so `localCallArgs` passes only the runtime arguments (the erased `α` is dropped)
and the source and the lowered call evaluate the same two-argument list.

The source table `panicRuntimeCalleeSem?` and the LNIR table `panicBridgeFuncTable` give the name and
its shim the same `FnSem` (`PanicSym.sem`), so the refinement is reflexive. The declaration theorems
derive from `lowerRealLCNFDecl_sound_with`: alone, on top of every runtime family including
H3.2-CONV-BA-EMPTY (`rtCb`), and with library copies (`lowerRealLCNFDecl_sound_lib_rt_panic`).

About `PanicSym.sem` (`object.cpp:198-207`): the borrowed default is returned with one more
reference (`panicFn_obj_spec`), the owned message is consumed, a tagged scalar default needs no
`inc` (`panicFn_scalar_spec`), and a non-`tobj` default or a non-object message fails closed. The
stderr / `LEAN_ABORT_ON_PANIC` / exit-on-panic effects are not modelled (trusted base T9).
-/

namespace LeanNative.Proofs.H3.PanicBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs (FuncsRel FnRefines lowerRealLCNFDecl_sound_with)
open LeanNative.Proofs.H3.NatBridge LeanNative.Proofs.H3.ArrayBridge LeanNative.Proofs.H3.ClosureBridge
open LeanNative.Proofs.H3.StrBridge LeanNative.Proofs.H3.LibClosure LeanNative.Proofs.H3.PtrEqBridge
open LeanNative.Proofs.H3.ByteArrayBridge LeanNative.Proofs.H3.IntBridge LeanNative.Proofs.H3.ReprNameBridge
open LeanNative.Proofs.H3.ConvBaEmptyBridge

/-! ### The H3.2-PANIC table alone -/

/-- The context maps `panicCore`, when it calls it, to its shim. -/
def PanicCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (panicRuntimeCalleeSem? fn).isSome →
    panicRuntimeCalleeShim? fn = some sym

theorem panicSym_shim_not_builtin (r : PanicSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [PanicSym.shim, PanicSym.stem, builtinCallNames]

theorem panicSym_find_shim (r : PanicSym) : PanicSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem panicBridgeFuncTable_sym (r : PanicSym) : panicBridgeFuncTable r.shim = some r.sem := by
  simp only [panicBridgeFuncTable, panicSym_find_shim, Option.map_some]

theorem panicBridgeFuncTable_shim {s : String} (h : (panicBridgeFuncTable s).isSome) :
    ∃ r : PanicSym, s = r.shim := by
  unfold panicBridgeFuncTable at h
  cases hf : PanicSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `panicBridgeFuncTable` refines `panicRuntimeCalleeSem?` (equal semantics) at every local callee. -/
theorem funcsRel_panic (ctx : RealBridgeCtx) (hwf : PanicCalleesWF ctx) :
    FuncsRel ctx panicRuntimeCalleeSem? panicBridgeFuncTable := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold panicRuntimeCalleeSem? at hsf
  unfold panicRuntimeCalleeShim? at hshim
  cases hr : panicSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨panicSym_shim_not_builtin r, _, panicBridgeFuncTable_sym r, fun _ _ _ h => h⟩

/-- H3.2-PANIC declaration theorem under its own tables. -/
theorem lowerRealLCNFDecl_sound_panic (fuel : Nat) (ctx : RealBridgeCtx) (hwf : PanicCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst panicRuntimeCalleeSem? = .ok (v, hst')) :
    evalDeclWith fuel panicBridgeFuncTable d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_panic ctx hwf) h_lower h_eval

/-! ### With every runtime shim family (H3.2-CONV-BA-EMPTY included) and library copies -/

/-- No other runtime shim symbol is an H3.2-PANIC shim. -/
theorem rtCbBridgeFuncTable_panic_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (r : PanicSym) : rtCbBridgeFuncTable arch cfuel fns o r.shim = none := by
  have h0 : notOldShim r.shim := by cases r <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have h5 : StrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h6 : (r.shim == mixHashShim) = false := by cases r <;> decide
  have h7 : (r.shim == ptrEqShim) = false := by cases r <;> decide
  have h8 : BaSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h9 : IntSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h10 : RnSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h11 : CbSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  simp only [rtCbBridgeFuncTable, rtRnBridgeFuncTable, rtIntBridgeFuncTable, rtBaBridgeFuncTable,
    rtPtrBridgeFuncTable, rtBridgeFuncTable, natArrClosureBridgeFuncTable_none_of arch cfuel fns h0,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable, baBridgeFuncTable,
    intBridgeFuncTable, reprNameBridgeFuncTable, convBaEmptyBridgeFuncTable, h5, h6, h7, h8, h9, h10, h11,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every runtime callee, H3.2-CONV-BA-EMPTY and H3.2-PANIC. -/
def rtPanicCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (fn : Name) :
    Option FnSem :=
  (rtCbCalleeSem? arch cfuel fns o fn).or (panicRuntimeCalleeSem? fn)

/-- LNIR table: every runtime shim and the H3.2-PANIC shim (disjoint symbols). -/
def rtPanicBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (s : String) :
    Option FnSem :=
  (rtCbBridgeFuncTable arch cfuel fns o s).or (panicBridgeFuncTable s)

theorem funcsRel_rt_panic (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx) :
    FuncsRel ctx (rtPanicCalleeSem? ctx.arch cfuel fns o) (rtPanicBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or (funcsRel_rt_cb ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb) (funcsRel_panic ctx hpa)
    fun s h₁ h₂ => by
      obtain ⟨r, rfl⟩ := panicBridgeFuncTable_shim h₂
      rw [rtCbBridgeFuncTable_panic_none] at h₁; exact nomatch h₁

/-- H3.2-PANIC declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_panic (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx)
    (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx)
    (hpa : PanicCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtPanicCalleeSem? ctx.arch cfuel fns o) = .ok (v, hst')) :
    evalDeclWith fuel (rtPanicBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_panic ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa) h_lower h_eval

/-- No runtime shim symbol, H3.2-PANIC included, is a library copy symbol. -/
theorem rtPanicBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (n : Name) : rtPanicBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h := shim_find_none PanicSym.shim PanicSym.all (fun _ _ => rtPrefix_head _) n
  simp only [rtPanicBridgeFuncTable, rtCbBridgeFuncTable_lib_none, panicBridgeFuncTable, h,
    Option.map_none, Option.none_or]

/-- H3.2-PANIC + library closure: a caller of copied library constants (e.g. `panic._redArg`, whose
    body is a `panicCore` call) and of every runtime shim family is reproduced, at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_panic (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx)
    (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtPanicCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtPanicBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_panic ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa)
    hwf hmod (rtPanicBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd h_eval

/-! ### Erased-argument drop -/

/-- An `erasedDropCallees` entry (`panicCore`) receives only runtime arguments: the erased `α` never
    reaches `PanicSym.sem`. Omitting the registration keeps the erased placeholder (`localCallArgs`
    is the identity), which the arity gate then rejects (`panicCallArity_exact`). -/
theorem panic_localCallArgs_runtime (ctx : RealBridgeCtx) (args : List (Lean.Compiler.LCNF.Arg .impure))
    (h : ctx.dropsErasedArgs ``panicCore = true) :
    ∀ a ∈ localCallArgs ctx ``panicCore args, isRuntimeArg a = true :=
  localCallArgs_drop_runtime ctx ``panicCore args h

theorem panic_localCallArgs_of_not_drop (ctx : RealBridgeCtx) (args : List (Lean.Compiler.LCNF.Arg .impure))
    (h : ctx.dropsErasedArgs ``panicCore = false) : localCallArgs ctx ``panicCore args = args :=
  localCallArgs_of_not_drop ctx ``panicCore args h

/-! ### The closed LCNF table and admission -/

/-- Name gate: only `panicCore`; `panic`, `panicWithPos`, `panicWithPosWithDecl`, `outOfBounds` and
    `Array.get!Internal` stay unadmitted (fail-closed or library copies). -/
theorem panicLCNF_closed :
    panicRuntimeCalleeShim? ``panic = none ∧ panicRuntimeCalleeShim? ``panicWithPos = none ∧
      panicRuntimeCalleeShim? ``panicWithPosWithDecl = none ∧ panicRuntimeCalleeShim? ``outOfBounds = none ∧
      panicRuntimeCalleeShim? ``Array.get!Internal = none := by
  decide

theorem panicLCNF_shim :
    panicRuntimeCalleeShim? ``panicCore = some "lean_native_rt_panic_fn_borrowed" := by
  decide

/-- The `lean.h` prototype: borrowed default, owned message, owned result. -/
theorem panicSig :
    PanicSym.panicFnBorrowed.sig = ⟨[.borrowed, .owned], .owned⟩ ∧
      PanicSym.panicFnBorrowed.sym = "lean_panic_fn_borrowed" ∧
      panicSigBorrows .panicFnBorrowed = [true, false] := by
  decide

/-- The arity gate admits exactly two runtime arguments (an un-dropped erased `α` makes three). -/
theorem panicCallArity_exact :
    panicCallArityOk ``panicCore 2 = true ∧ panicCallArityOk ``panicCore 3 = false ∧
      panicCallArityOk ``panicCore 1 = false := by
  decide

/-- Ownership mutant: an owned default, a borrowed message, or a kept erased flag is not admitted. -/
theorem panic_ownership_mutant_rejected :
    panicCalleeAdmit? ``panicCore (.runtimeTable "lean_panic_fn_borrowed") (some [false, false]) = none ∧
      panicCalleeAdmit? ``panicCore (.runtimeTable "lean_panic_fn_borrowed") (some [true, true]) = none ∧
      panicCalleeAdmit? ``panicCore (.runtimeTable "lean_panic_fn_borrowed") (some [false, true, false]) = none ∧
      panicCalleeAdmit? ``panicCore (.runtimeTable "lean_panic_fn_borrowed") none = none := by
  decide

/-- Symbol mutant: the non-borrowed `lean_panic_fn`, an `externNotInTable` or `leanBody` reason, and
    the bare `panic` name are not admitted. -/
theorem panic_symbol_mutant_rejected :
    panicCalleeAdmit? ``panicCore (.runtimeTable "lean_panic_fn") (some [true, false]) = none ∧
      panicCalleeAdmit? ``panicCore (.externNotInTable "lean_panic_fn_borrowed") (some [true, false]) = none ∧
      panicCalleeAdmit? ``panicCore .leanBody (some [true, false]) = none ∧
      panicCalleeAdmit? ``panic (.runtimeTable "lean_panic_fn_borrowed") (some [true, false]) = none ∧
      inPanicRuntimeTable "lean_panic_fn" = false := by
  decide

theorem panic_admit_exact :
    panicCalleeAdmit? ``panicCore (.runtimeTable "lean_panic_fn_borrowed") (some [true, false]) =
      some "lean_native_rt_panic_fn_borrowed" := by
  decide

/-- Result gate: a scalar `α` (`UInt8`, `UInt64`, `Bool`, `Float`) stays rejected; only `tobj`/`obj`. -/
theorem panicRetTy_scalar_rejected :
    panicRetTyOk .i8 = false ∧ panicRetTyOk .i16 = false ∧ panicRetTyOk .i32 = false ∧
      panicRetTyOk .i64 = false ∧ panicRetTyOk .i1 = false ∧ panicRetTyOk .f64 = false ∧
      panicRetTyOk .taggedPtr = true ∧ panicRetTyOk .objPtr = true := by
  decide

/-! ### `PanicSym.sem` against `object.cpp` -/

/-- A heap default: `inc d`, then `dec msg`, and the result is `d` itself. -/
theorem panicFn_obj_spec (st st₁ st₂ : HeapState) (d m : Nat)
    (h₁ : st.incRefObj d 1 = .ok st₁) (h₂ : st₁.decRefObj m 1 = .ok st₂) :
    PanicSym.panicFnBorrowed.sem [.objPtr d, .objPtr m] st = .ok (.objPtr d, st₂) := by
  simp [PanicSym.sem, rtPanicFnBorrowed, panicDefaultOk, incRefVal, decRefVal, h₁, h₂]

/-- A tagged scalar default (`lean_box(n)`): `lean_inc` is a no-op, only the message is consumed. -/
theorem panicFn_scalar_spec (st st₂ : HeapState) (n m : Nat) (h₂ : st.decRefObj m 1 = .ok st₂) :
    PanicSym.panicFnBorrowed.sem [.u64 (tagSmallWord n), .objPtr m] st = .ok (.u64 (tagSmallWord n), st₂) := by
  have ht : tagSmallWord n &&& 1 = 1 := by
    apply UInt64.toBitVec_inj.mp
    simp only [tagSmallWord, UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
      UInt64.toBitVec_one]
    generalize n.toUInt64.toBitVec = x
    ext i hi
    simp [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_one]
    omega
  simp [PanicSym.sem, rtPanicFnBorrowed, panicDefaultOk, ht, incRefVal, decRefVal, h₂]

/-- The result is always the default value (the message never escapes). -/
theorem panicFn_returns_default (args : List Val) (st st' : HeapState) (v : Val)
    (h : PanicSym.panicFnBorrowed.sem args st = .ok (v, st')) : args.head? = some v := by
  simp only [PanicSym.sem, rtPanicFnBorrowed] at h
  split at h
  · rename_i d m
    split at h
    · split at h
      · split at h
        · injection h with h
          injection h with h
          subst h
          rfl
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h
  · exact nomatch h

/-- The default is borrowed: on a live heap default its reference count rises by one before the
    message is released (`lean_inc(default_val)` of `lean_panic_fn_borrowed`). -/
theorem panicFn_inc_default (st : HeapState) (d : Nat) (h : st.getObjRefCount d ≠ 0) :
    incRefVal st (.objPtr d) = .ok
      { st with refCounts := (true, d, st.getObjRefCount d + 1) ::
          st.refCounts.filter (fun (isObj, id, _) => !isObj || id != d) } := by
  simp [incRefVal, HeapState.incRefObj, h]

/-- A non-`tobj` default (an unboxed scalar `α`, or a nullary constructor lowered to an untagged `0`,
    i.e. `NULL` to the C shim) is rejected. -/
theorem panicFn_bad_default_rejected (st : HeapState) (w : UInt64) (m : Nat) (hw : w &&& 1 ≠ 1) :
    PanicSym.panicFnBorrowed.sem [.u64 w, .objPtr m] st =
      .error (.typeError "lean_panic_fn_borrowed: default is not a tobj") := by
  simp [PanicSym.sem, rtPanicFnBorrowed, panicDefaultOk, hw]

/-- A message that is not an object (e.g. a scalar) is rejected. -/
theorem panicFn_bad_msg_rejected (st : HeapState) (d : Val) (w : UInt64) :
    PanicSym.panicFnBorrowed.sem [d, .u64 w] st =
      .error (.typeError "lean_panic_fn_borrowed: message is not an object") := by
  simp [PanicSym.sem, rtPanicFnBorrowed]

/-- Wrong arity (the erased `α` kept) is rejected. -/
theorem panicFn_arity_rejected (st : HeapState) (a b c : Val) :
    PanicSym.panicFnBorrowed.sem [a, b, c] st =
      .error (.typeError "lean_panic_fn_borrowed expects 2 arguments") := by
  simp [PanicSym.sem, rtPanicFnBorrowed]

end LeanNative.Proofs.H3.PanicBridge
