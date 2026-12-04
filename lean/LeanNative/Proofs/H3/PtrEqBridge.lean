import LeanNative.Proofs.H3.LibClosure
import LeanNative.Runtime.PtrEq
import LeanNative.IR.BridgeHelpers.PtrEqFusion

/-!
# H3.2-P1 (Slice 13b): fused `ptrEq` in the real LCNF bridge

The trusted pre-pass `PtrEqFusion.fusePtrEqCode` rewrites an admitted
`ptrAddrUnsafe`/`ptrAddrUnsafe`/`USize.decEq` triple into a call of the synthetic local callee
`ptrEqCallee`, which `buildRealBridgeCtxM` maps to `lean_native_rt_ptr_eq` (`ptrEqCalleeShim?`).
The source table `ptrEqCalleeSem?` and the LNIR table `ptrEqBridgeFuncTable` give it the same
`FnSem` (`ptrEqSem`), so the refinement is reflexive; the declaration theorems are derived from
`lowerRealLCNFDecl_sound_with`, alone, with every runtime shim family, and with library copies.

Proved here about the trusted pre-pass: the recogniser `fuseTriple?` fires only on the exact
pattern (`fuseTriple?_some`), never when an address escapes into the continuation
(`fuseTriple?_escape_left`/`_right`), and never on a non-`decEq` consumer or another callee.
The correspondence between `ptrEqSem` and `lean_ptr_addr(a) == lean_ptr_addr(b)` is the
documented H3.2-P1 trust boundary (`docs/H3_RUNTIME_OBJECTS.md`).
-/

namespace LeanNative.Proofs.H3.PtrEqBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.IR.PtrEqFusion
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs (FuncsRel lowerRealLCNFDecl_sound_with)
open LeanNative.Proofs.H3.NatBridge LeanNative.Proofs.H3.ArrayBridge LeanNative.Proofs.H3.ClosureBridge
open LeanNative.Proofs.H3.StrBridge LeanNative.Proofs.H3.LibClosure

/-! ### The `ptrEq` table alone -/

/-- The context maps the fused callee to its shim. -/
def PtrEqCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (ptrEqCalleeSem? fn).isSome →
    ptrEqCalleeShim? fn = some sym

theorem ptrEqShim_not_builtin : ptrEqShim ∉ builtinCallNames := by
  simp [ptrEqShim, builtinCallNames]

theorem funcsRel_ptrEq (ctx : RealBridgeCtx) (hwf : PtrEqCalleesWF ctx) :
    FuncsRel ctx ptrEqCalleeSem? ptrEqBridgeFuncTable := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold ptrEqCalleeSem? at hsf
  unfold ptrEqCalleeShim? at hshim
  split at hsf
  · rename_i hc
    simp only [hc, ↓reduceIte] at hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨ptrEqShim_not_builtin, _, by simp [ptrEqBridgeFuncTable], fun _ _ _ h => h⟩
  · exact nomatch hsf

/-- H3.2-P1 declaration theorem under the `ptrEq` tables. -/
theorem lowerRealLCNFDecl_sound_ptrEq (fuel : Nat) (ctx : RealBridgeCtx) (hwf : PtrEqCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst ptrEqCalleeSem? = .ok (v, hst')) :
    evalDeclWith fuel ptrEqBridgeFuncTable d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_ptrEq ctx hwf)
    h_lower h_eval

/-! ### Disjointness from the other shim families -/

theorem notOldShim_ptrEq : notOldShim ptrEqShim := ⟨by decide, by decide, by decide, by decide⟩

theorem strSym_shim_ne_ptrEq (r : StrSym) : r.shim ≠ ptrEqShim := by
  cases r <;> decide

theorem mixHashShim_ne_ptrEq : mixHashShim ≠ ptrEqShim := by decide

theorem libSymbol_ne_ptrEq (n : Name) : libSymbol n ≠ ptrEqShim := by
  intro he
  have := congrArg (fun s => s.toList.head?) he
  simp only [libSymbol_head, ptrEqShim] at this
  exact nomatch this

/-- No other runtime shim symbol is the `ptrEq` shim. -/
theorem rtBridgeFuncTable_ptrEq_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) :
    rtBridgeFuncTable arch cfuel fns o ptrEqShim = none := by
  have h5 : StrSym.all.find? (·.shim == ptrEqShim) = none := by decide
  have h6 : (ptrEqShim == mixHashShim) = false := by decide
  simp only [rtBridgeFuncTable, natArrClosureBridgeFuncTable_none_of arch cfuel fns notOldShim_ptrEq,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, h5, h6, Option.map_none,
    Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-! ### Every runtime shim family with `ptrEq` -/

/-- Source table: every runtime callee and the fused `ptrEq`. -/
def rtPtrCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (fn : Name) :
    Option FnSem :=
  (rtCalleeSem? arch cfuel fns o fn).or (ptrEqCalleeSem? fn)

/-- LNIR table: every runtime shim and `lean_native_rt_ptr_eq` (disjoint symbols). -/
def rtPtrBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (s : String) :
    Option FnSem :=
  (rtBridgeFuncTable arch cfuel fns o s).or (ptrEqBridgeFuncTable s)

theorem funcsRel_rt_ptrEq (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) :
    FuncsRel ctx (rtPtrCalleeSem? ctx.arch cfuel fns o) (rtPtrBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or (funcsRel_rt ctx cfuel fns o hn ha hc hs hm) (funcsRel_ptrEq ctx hp)
    fun s h₁ h₂ => by
      unfold ptrEqBridgeFuncTable at h₂
      split at h₂
      · rename_i he
        rw [beq_iff_eq.mp he, rtBridgeFuncTable_ptrEq_none] at h₁; exact nomatch h₁
      · exact nomatch h₂

/-- H3.2-P1 declaration theorem over every runtime shim family and the fused `ptrEq`. -/
theorem lowerRealLCNFDecl_sound_rt_ptrEq (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtPtrCalleeSem? ctx.arch cfuel fns o) = .ok (v, hst')) :
    evalDeclWith fuel (rtPtrBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_ptrEq ctx cfuel fns o hn ha hc hs hm hp) h_lower h_eval

/-- No runtime shim symbol, `ptrEq` included, is a library copy symbol. -/
theorem rtPtrBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (n : Name) : rtPtrBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h : (libSymbol n == ptrEqShim) = false := beq_eq_false_iff_ne.mpr (libSymbol_ne_ptrEq n)
  simp only [rtPtrBridgeFuncTable, rtBridgeFuncTable_lib_none, ptrEqBridgeFuncTable, h, Option.none_or,
    Bool.false_eq_true, ↓reduceIte]

/-- H3.2-P1 + library closure: a caller of copied library constants, of every runtime shim family
    and of the fused `ptrEq` is reproduced, at every call depth, by its lowered body. -/
theorem lowerRealLCNFDecl_sound_lib_rt_ptrEq (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtPtrCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtPtrBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _ (funcsRel_rt_ptrEq ctx cfuel fns o hn ha hc hs hm hp)
    hwf hmod (rtPtrBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd h_eval

/-! ### `ptrEqSem`: the `lean_ptr_addr` word comparison (M2–M5) -/

/-- M2: the same object compares equal (`1`); the heap (RC included) is unchanged. -/
theorem ptrEqSem_same (i : Nat) (st : HeapState) :
    ptrEqSem [.objPtr i, .objPtr i] st = .ok (.u64 1, st) := by
  simp [ptrEqSem, ptrEqU8]

/-- M2: distinct objects compare unequal (`0`); the heap is unchanged. -/
theorem ptrEqSem_distinct (i j : Nat) (h : i ≠ j) (st : HeapState) :
    ptrEqSem [.objPtr i, .objPtr j] st = .ok (.u64 0, st) := by
  simp [ptrEqSem, ptrEqU8, h]

/-- M3: boxed scalars compare by word. -/
theorem ptrEqSem_u64 (x y : UInt64) (st : HeapState) :
    ptrEqSem [.u64 x, .u64 y] st = .ok (ptrEqU8 (x == y), st) := rfl

/-- M4: an object never equals a scalar (aligned pointer vs low bit `1`), in either order. -/
theorem ptrEqSem_obj_scalar (i : Nat) (x : UInt64) (st : HeapState) :
    ptrEqSem [.objPtr i, .u64 x] st = .ok (.u64 0, st) ∧ ptrEqSem [.u64 x, .objPtr i] st = .ok (.u64 0, st) :=
  ⟨rfl, rfl⟩

/-- Fail-closed arity: one argument is rejected. -/
theorem ptrEqSem_arity_rejected (v : Val) (st : HeapState) : ∃ e, ptrEqSem [v] st = .error e := by
  cases v <;> exact ⟨_, rfl⟩

/-- Fail-closed shape: a non-object word (e.g. `unit`) is rejected. -/
theorem ptrEqSem_unit_rejected (v : Val) (st : HeapState) : ∃ e, ptrEqSem [.unit, v] st = .error e :=
  ⟨_, rfl⟩

/-- Mutant: a comparison that ignores the arguments (always `1`) is killed by distinct objects. -/
theorem ptrEq_const_mutant_killed : ptrEqSem [.objPtr 0, .objPtr 1] HeapState.empty ≠ .ok (.u64 1, HeapState.empty) := by
  simp [ptrEqSem, ptrEqU8]

/-- The result is the `uint8_t` of a borrowed–borrowed shim. -/
theorem ptrEqSig_borrowed : ptrEqSig = ⟨[.borrowed, .borrowed], .scalar .u8⟩ := rfl

/-- Only the synthetic callee is admitted; `ptrAddrUnsafe` itself stays fail-closed. -/
theorem ptrEqCalleeShim_only (n : Name) (s : String) (h : ptrEqCalleeShim? n = some s) :
    n = ptrEqCallee ∧ s = ptrEqShim := by
  unfold ptrEqCalleeShim? at h
  split at h
  · injection h with h; exact ⟨by simpa using (by assumption : n == ptrEqCallee), h.symm⟩
  · exact nomatch h

theorem ptrAddrUnsafe_not_ptrEqCallee :
    ptrEqCalleeShim? ``ptrAddrUnsafe = none ∧ ptrEqCalleeSem? ``ptrAddrUnsafe = none := by
  constructor <;> decide

/-! ### The recogniser of the trusted pre-pass (M1, M5) -/

/-- `ptrAddrOf?` recognises exactly `ptrAddrUnsafe ◾ a`. -/
theorem ptrAddrOf?_some {v : LetValue .impure} {a : FVarId} (h : ptrAddrOf? v = some a) :
    ∃ args hp, v = .fap ``ptrAddrUnsafe args hp ∧ args.toList = [.erased, .fvar a] := by
  unfold ptrAddrOf? at h
  split at h
  · rename_i f args hp
    split at h
    · rename_i hf
      split at h
      · rename_i a' hl
        injection h with h; subst h
        exact ⟨args, hp, by rw [beq_iff_eq.mp hf], hl⟩
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- `decEqOf?` recognises exactly `USize.decEq x y`. -/
theorem decEqOf?_some {v : LetValue .impure} {x y : FVarId} (h : decEqOf? v = some (x, y)) :
    ∃ args hp, v = .fap ``USize.decEq args hp ∧ args.toList = [.fvar x, .fvar y] := by
  unfold decEqOf? at h
  split at h
  · rename_i f args hp
    split at h
    · rename_i hf
      split at h
      · rename_i x' y' hl
        injection h with h; cases h
        exact ⟨args, hp, by rw [beq_iff_eq.mp hf], hl⟩
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- M5: a consumer other than `USize.decEq` is not a comparison. -/
theorem decEqOf?_non_decEq (f : Name) (xs : Array (Arg .impure)) (hp) (hf : f ≠ ``USize.decEq) :
    decEqOf? (.fap f xs hp) = none := by
  simp [decEqOf?, hf]

/-- M5: a wrong arity is not a comparison. -/
theorem decEqOf?_arity (xs : Array (Arg .impure)) (hp) (hl : xs.toList.length ≠ 2) :
    decEqOf? (.fap ``USize.decEq xs hp) = none := by
  unfold decEqOf?
  simp only [beq_self_eq_true, ↓reduceIte]
  split
  · rename_i x y he; rw [he] at hl; exact (hl rfl).elim
  · rfl

/-- `fuseTriple?` fires only on the exact triple, with `p1`/`p2` unused in the continuation. -/
theorem fuseTriple?_some {d1 d2 d3 d : LetDecl .impure} {k : Code .impure}
    (h : fuseTriple? d1 d2 d3 k = some d) :
    ∃ a b, ptrAddrOf? d1.value = some a ∧ ptrAddrOf? d2.value = some b ∧
      decEqOf? d3.value = some (d1.fvarId, d2.fvarId) ∧
      usedIn d1.fvarId k = false ∧ usedIn d2.fvarId k = false ∧
      d = { d3 with value := .fap ptrEqCallee #[.fvar a, .fvar b] } := by
  unfold fuseTriple? at h
  split at h
  · rename_i a b x y e1 e2 e3
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨⟨hx, hy⟩, -⟩, -⟩, hu1⟩, hu2⟩ := hc
      subst hx hy
      injection h with h
      exact ⟨a, b, e1, e2, e3, hu1, hu2, h.symm⟩
    · exact nomatch h
  · exact nomatch h

/-- M1: an address used again in the continuation (returned, passed to `toUInt64`, …) blocks fusion. -/
theorem fuseTriple?_escape_left (d1 d2 d3 : LetDecl .impure) (k : Code .impure)
    (h : usedIn d1.fvarId k = true) : fuseTriple? d1 d2 d3 k = none := by
  cases hf : fuseTriple? d1 d2 d3 k with
  | none => rfl
  | some d =>
    obtain ⟨-, -, -, -, -, hu, -, -⟩ := fuseTriple?_some hf
    rw [h] at hu; exact nomatch hu

theorem fuseTriple?_escape_right (d1 d2 d3 : LetDecl .impure) (k : Code .impure)
    (h : usedIn d2.fvarId k = true) : fuseTriple? d1 d2 d3 k = none := by
  cases hf : fuseTriple? d1 d2 d3 k with
  | none => rfl
  | some d =>
    obtain ⟨-, -, -, -, -, -, hu, -⟩ := fuseTriple?_some hf
    rw [h] at hu; exact nomatch hu

/-- M5: a consumer other than `USize.decEq` blocks fusion. -/
theorem fuseTriple?_non_decEq (d1 d2 d3 : LetDecl .impure) (k : Code .impure) (f : Name)
    (xs : Array (Arg .impure)) (hp) (h3 : d3.value = .fap f xs hp) (hf : f ≠ ``USize.decEq) :
    fuseTriple? d1 d2 d3 k = none := by
  cases hr : fuseTriple? d1 d2 d3 k with
  | none => rfl
  | some d =>
    obtain ⟨-, -, -, -, e3, -, -, -⟩ := fuseTriple?_some hr
    rw [h3, decEqOf?_non_decEq f xs hp hf] at e3; exact nomatch e3

/-- The fused let always calls the synthetic callee on the two original objects. -/
theorem fuseTriple?_callee {d1 d2 d3 d : LetDecl .impure} {k : Code .impure}
    (h : fuseTriple? d1 d2 d3 k = some d) : ∃ a b, d.value = .fap ptrEqCallee #[.fvar a, .fvar b] := by
  obtain ⟨a, b, -, -, -, -, -, rfl⟩ := fuseTriple?_some h
  exact ⟨a, b, rfl⟩

end LeanNative.Proofs.H3.PtrEqBridge
