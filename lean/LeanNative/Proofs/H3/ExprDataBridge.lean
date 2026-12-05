import LeanNative.Proofs.H3.PanicBridge
import LeanNative.Runtime.ExprDataLowering

/-!
# H3.2-EXPRDATA: `Lean.Expr.mkData`, `Lean.Level.mkData`, `Lean.Expr.mkAppData`

An admitted constant (`exprDataLCNFTable`) is a local callee `fn ↦ r.shim` (`buildRealBridgeCtxM`,
behind `exprDataCalleeAdmit?`: the `runtime_table` reason for `r.sym` and all-owned borrow flags).
The source table `exprDataRuntimeCalleeSem? arch` and the LNIR table `exprDataBridgeFuncTable arch`
give each admitted name and its shim the same `FnSem` (`ExprDataSym.sem`), so the refinement is
reflexive. The declaration theorems derive from `lowerRealLCNFDecl_sound_with`: alone, on top of
every runtime family including H3.2-PANIC (`rtPanic`), and with library copies
(`lowerRealLCNFDecl_sound_lib_rt_exprdata`).

About `ExprDataSym.sem`: each entry packs the documented `Expr.Data` / `Level.Data` bit layout
(`exprMkData_fields`, `levelMkData_fields`, `exprMkAppData_depth`), never changes the heap
(`exprData_pure`), and fails closed exactly where the real function panics (a `looseBVarRange ≥ 2^20`,
a `depth ≥ 2^24`) or would mis-pack (a flag word above `1`, a non-scalar `Nat`).
-/

namespace LeanNative.Proofs.H3.ExprDataBridge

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
open LeanNative.Proofs.H3.ConvBaEmptyBridge LeanNative.Proofs.H3.PanicBridge

/-! ### The H3.2-EXPRDATA table alone -/

/-- The context maps every admitted constant it calls to that name's shim. -/
def ExprDataCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (exprDataRuntimeCalleeSem? ctx.arch fn).isSome →
    exprDataRuntimeCalleeShim? fn = some sym

theorem exprDataSym_shim_not_builtin (r : ExprDataSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [ExprDataSym.shim, ExprDataSym.stem, builtinCallNames]

theorem exprDataSym_find_shim (r : ExprDataSym) : ExprDataSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem exprDataBridgeFuncTable_sym (arch : TargetArch) (r : ExprDataSym) :
    exprDataBridgeFuncTable arch r.shim = some (r.sem arch) := by
  simp only [exprDataBridgeFuncTable, exprDataSym_find_shim, Option.map_some]

theorem exprDataBridgeFuncTable_shim {arch : TargetArch} {s : String}
    (h : (exprDataBridgeFuncTable arch s).isSome) : ∃ r : ExprDataSym, s = r.shim := by
  unfold exprDataBridgeFuncTable at h
  cases hf : ExprDataSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `exprDataBridgeFuncTable` refines `exprDataRuntimeCalleeSem?` (equal semantics) at every local
    callee. -/
theorem funcsRel_exprdata (ctx : RealBridgeCtx) (hwf : ExprDataCalleesWF ctx) :
    FuncsRel ctx (exprDataRuntimeCalleeSem? ctx.arch) (exprDataBridgeFuncTable ctx.arch) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold exprDataRuntimeCalleeSem? at hsf
  unfold exprDataRuntimeCalleeShim? at hshim
  cases hr : exprDataSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨exprDataSym_shim_not_builtin r, _, exprDataBridgeFuncTable_sym ctx.arch r, fun _ _ _ h => h⟩

/-- H3.2-EXPRDATA declaration theorem under its own tables. -/
theorem lowerRealLCNFDecl_sound_exprdata (fuel : Nat) (ctx : RealBridgeCtx) (hwf : ExprDataCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (exprDataRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (exprDataBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_exprdata ctx hwf)
    h_lower h_eval

/-! ### With every runtime shim family (H3.2-PANIC included) and library copies -/

/-- No other runtime shim symbol is an H3.2-EXPRDATA shim. -/
theorem rtPanicBridgeFuncTable_exprdata_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (r : ExprDataSym) : rtPanicBridgeFuncTable arch cfuel fns o r.shim = none := by
  have h0 : notOldShim r.shim := by cases r <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have h5 : StrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h6 : (r.shim == mixHashShim) = false := by cases r <;> decide
  have h7 : (r.shim == ptrEqShim) = false := by cases r <;> decide
  have h8 : BaSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h9 : IntSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h10 : RnSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h11 : CbSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h12 : PanicSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  simp only [rtPanicBridgeFuncTable, rtCbBridgeFuncTable, rtRnBridgeFuncTable, rtIntBridgeFuncTable,
    rtBaBridgeFuncTable, rtPtrBridgeFuncTable, rtBridgeFuncTable,
    natArrClosureBridgeFuncTable_none_of arch cfuel fns h0,
    strMixBridgeFuncTable, strBridgeFuncTable, mixHashBridgeFuncTable, ptrEqBridgeFuncTable, baBridgeFuncTable,
    intBridgeFuncTable, reprNameBridgeFuncTable, convBaEmptyBridgeFuncTable, panicBridgeFuncTable,
    h5, h6, h7, h8, h9, h10, h11, h12,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every runtime callee, H3.2-PANIC and H3.2-EXPRDATA. -/
def rtExprDataCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (fn : Name) :
    Option FnSem :=
  (rtPanicCalleeSem? arch cfuel fns o fn).or (exprDataRuntimeCalleeSem? arch fn)

/-- LNIR table: every runtime shim and the H3.2-EXPRDATA shims (disjoint symbols). -/
def rtExprDataBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (s : String) : Option FnSem :=
  (rtPanicBridgeFuncTable arch cfuel fns o s).or (exprDataBridgeFuncTable arch s)

theorem funcsRel_rt_exprdata (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx)
    (hed : ExprDataCalleesWF ctx) :
    FuncsRel ctx (rtExprDataCalleeSem? ctx.arch cfuel fns o) (rtExprDataBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or (funcsRel_rt_panic ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa)
    (funcsRel_exprdata ctx hed)
    fun s h₁ h₂ => by
      obtain ⟨r, rfl⟩ := exprDataBridgeFuncTable_shim h₂
      rw [rtPanicBridgeFuncTable_exprdata_none] at h₁; exact nomatch h₁

/-- H3.2-EXPRDATA declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_exprdata (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx)
    (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx) (hed : ExprDataCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtExprDataCalleeSem? ctx.arch cfuel fns o) = .ok (v, hst')) :
    evalDeclWith fuel (rtExprDataBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_exprdata ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa hed) h_lower h_eval

/-- No runtime shim symbol, H3.2-EXPRDATA included, is a library copy symbol. -/
theorem rtExprDataBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (n : Name) : rtExprDataBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h := shim_find_none ExprDataSym.shim ExprDataSym.all (fun _ _ => rtPrefix_head _) n
  simp only [rtExprDataBridgeFuncTable, rtPanicBridgeFuncTable_lib_none, exprDataBridgeFuncTable, h,
    Option.map_none, Option.none_or]

/-- H3.2-EXPRDATA + library closure: a caller of copied library constants (e.g. `Lean.mkConst`,
    `Lean.Level.succ`) and of every runtime shim family is reproduced, at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_exprdata (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx)
    (hcb : CbCalleesWF ctx) (hpa : PanicCalleesWF ctx) (hed : ExprDataCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtExprDataCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtExprDataBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_exprdata ctx cfuel fns o hn ha hc hs hm hp hb hi hr hcb hpa hed)
    hwf hmod (rtExprDataBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd h_eval

/-! ### The closed LCNF table and admission -/

/-- Neighbouring constants stay unadmitted: `Lean.Expr.data` (owned in `lean.h`, `@&` in Lean),
    the `leanBody` wrappers `mkDataForBinder`/`mkDataForLet`, and the `_override` constructors. -/
theorem exprDataLCNF_closed :
    exprDataRuntimeCalleeShim? ``Lean.Expr.data = none ∧
      exprDataRuntimeCalleeShim? ``Lean.Expr.mkDataForBinder = none ∧
      exprDataRuntimeCalleeShim? ``Lean.Expr.mkDataForLet = none ∧
      exprDataRuntimeCalleeShim? ``Lean.Expr.app = none ∧ exprDataRuntimeCalleeShim? ``Lean.Level.succ = none ∧
      inExprDataRuntimeTable "lean_expr_data" = false := by
  decide

theorem exprDataLCNF_shims :
    exprDataRuntimeCalleeShim? ``Lean.Expr.mkData = some "lean_native_rt_expr_mk_data" ∧
      exprDataRuntimeCalleeShim? ``Lean.Level.mkData = some "lean_native_rt_level_mk_data" ∧
      exprDataRuntimeCalleeShim? ``Lean.Expr.mkAppData = some "lean_native_rt_expr_mk_app_data" := by
  decide

/-- The C signatures: the `Nat` argument is owned, everything else is an unboxed scalar. -/
theorem exprDataSig :
    ExprDataSym.exprMkData.sig =
        ⟨[.scalar .u64, .owned, .scalar .u32, .scalar .u8, .scalar .u8, .scalar .u8, .scalar .u8], .scalar .u64⟩ ∧
      ExprDataSym.levelMkData.sig = ⟨[.scalar .u64, .owned, .scalar .u8, .scalar .u8], .scalar .u64⟩ ∧
      ExprDataSym.exprMkAppData.sig = ⟨[.scalar .u64, .scalar .u64], .scalar .u64⟩ ∧
      (∀ r : ExprDataSym, r.isDerived = true) := by
  refine ⟨rfl, rfl, rfl, fun r => rfl⟩

/-- The arity gate admits exactly the C arity. -/
theorem exprDataCallArity_exact :
    exprDataCallArityOk ``Lean.Expr.mkData 7 = true ∧ exprDataCallArityOk ``Lean.Expr.mkData 6 = false ∧
      exprDataCallArityOk ``Lean.Level.mkData 4 = true ∧ exprDataCallArityOk ``Lean.Level.mkData 5 = false ∧
      exprDataCallArityOk ``Lean.Expr.mkAppData 2 = true ∧ exprDataCallArityOk ``Lean.Expr.mkAppData 1 = false := by
  decide

/-- Ownership mutant: a borrowed `Nat` (or any borrowed argument, or a missing signature) is not
    admitted. -/
theorem exprData_ownership_mutant_rejected :
    exprDataCalleeAdmit? ``Lean.Expr.mkData (.runtimeTable "lean_expr_mk_data")
        (some [false, true, false, false, false, false, false]) = none ∧
      exprDataCalleeAdmit? ``Lean.Level.mkData (.runtimeTable "lean_level_mk_data")
        (some [false, true, false, false]) = none ∧
      exprDataCalleeAdmit? ``Lean.Expr.mkAppData (.runtimeTable "lean_expr_mk_app_data") (some [true, false]) = none ∧
      exprDataCalleeAdmit? ``Lean.Expr.mkAppData (.runtimeTable "lean_expr_mk_app_data") (some [false]) = none ∧
      exprDataCalleeAdmit? ``Lean.Expr.mkAppData (.runtimeTable "lean_expr_mk_app_data") none = none := by
  decide

/-- Symbol mutant: a reason for another symbol, an `externNotInTable`/`leanBody` reason, or
    `Lean.Expr.data` is not admitted. -/
theorem exprData_symbol_mutant_rejected :
    exprDataCalleeAdmit? ``Lean.Expr.mkData (.runtimeTable "lean_level_mk_data")
        (some [false, false, false, false, false, false, false]) = none ∧
      exprDataCalleeAdmit? ``Lean.Expr.mkAppData (.externNotInTable "lean_expr_mk_app_data")
        (some [false, false]) = none ∧
      exprDataCalleeAdmit? ``Lean.Level.mkData .leanBody (some [false, false, false, false]) = none ∧
      exprDataCalleeAdmit? ``Lean.Expr.data (.runtimeTable "lean_expr_data") (some [true]) = none ∧
      exprDataCalleeAdmit? ``Lean.Expr.data (.runtimeTable "lean_expr_data") (some [false]) = none := by
  decide

theorem exprData_admit_exact :
    exprDataCalleeAdmit? ``Lean.Expr.mkData (.runtimeTable "lean_expr_mk_data")
        (some [false, false, false, false, false, false, false]) = some "lean_native_rt_expr_mk_data" ∧
      exprDataCalleeAdmit? ``Lean.Level.mkData (.runtimeTable "lean_level_mk_data")
        (some [false, false, false, false]) = some "lean_native_rt_level_mk_data" ∧
      exprDataCalleeAdmit? ``Lean.Expr.mkAppData (.runtimeTable "lean_expr_mk_app_data")
        (some [false, false]) = some "lean_native_rt_expr_mk_app_data" := by
  decide

/-! ### `ExprDataSym.sem` against the bit layout -/

/-- `Expr.mkData` on in-range arguments is the packed word, heap unchanged. -/
theorem exprMkData_spec (arch : TargetArch) (st : HeapState) (h d : UInt64) (l : Val) (n : Nat)
    (f₀ f₁ f₂ f₃ : Val) (g₀ g₁ g₂ g₃ : UInt64) (hl : idxOf arch l = some n) (hn : n < 2 ^ 20)
    (hd : d.toNat < 2 ^ 32) (h₀ : edFlag? f₀ = some g₀) (h₁ : edFlag? f₁ = some g₁)
    (h₂ : edFlag? f₂ = some g₂) (h₃ : edFlag? f₃ = some g₃) :
    ExprDataSym.exprMkData.sem arch [.u64 h, l, .u64 d, f₀, f₁, f₂, f₃] st =
      .ok (.u64 (exprMkDataWord h n.toUInt64 d g₀ g₁ g₂ g₃), st) := by
  simp [ExprDataSym.sem, rtExprMkData, hl, hn, hd, h₀, h₁, h₂, h₃]

/-- `Level.mkData` on in-range arguments is the packed word, heap unchanged. -/
theorem levelMkData_spec (arch : TargetArch) (st : HeapState) (h : UInt64) (dp : Val) (n : Nat)
    (a b : Val) (m p : UInt64) (hl : idxOf arch dp = some n) (hn : n < 2 ^ 24)
    (ha : edFlag? a = some m) (hb : edFlag? b = some p) :
    ExprDataSym.levelMkData.sem arch [.u64 h, dp, a, b] st = .ok (.u64 (levelMkDataWord h n.toUInt64 m p), st) := by
  simp [ExprDataSym.sem, rtLevelMkData, hl, hn, ha, hb]

theorem exprMkAppData_spec (arch : TargetArch) (st : HeapState) (f a : UInt64) :
    ExprDataSym.exprMkAppData.sem arch [.u64 f, .u64 a] st = .ok (.u64 (exprMkAppDataWord f a), st) := rfl

/-- No entry changes the heap. -/
theorem exprData_pure (arch : TargetArch) (r : ExprDataSym) (args : List Val) (st st' : HeapState) (v : Val)
    (h : r.sem arch args st = .ok (v, st')) : st' = st := by
  cases r <;> simp only [ExprDataSym.sem, rtExprMkData, rtLevelMkData, rtExprMkAppData] at h <;>
    (repeat' split at h) <;>
    first
    | (injection h with h
       injection h with _ h
       exact h.symm)
    | exact nomatch h

/-- A flag word is `0` or `1`. -/
theorem edFlag_le_one {v : Val} {g : UInt64} (h : edFlag? v = some g) : g ≤ 1 := by
  unfold edFlag? at h
  split at h
  · split at h
    · injection h with h; subst h; assumption
    · exact nomatch h
  · injection h with h
    subst h
    split <;> decide
  · exact nomatch h

/-! ### Bit-level helpers for field read-back -/

/-- Split a bit index `i` into the 64 concrete cases `0 … 63` (and a residual `i + 64`). -/
local macro "interval_cases_64 " i:ident : tactic =>
  `(tactic| rcases $i:ident with
    (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|
     _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|$i:ident))

theorem ed_bit_hi {x : UInt64} {k : Nat} (h : x.toNat < 2 ^ k) (j : Nat) (_hj : j < 64) (hk : k ≤ j) :
    x.toBitVec[j] = false := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD, UInt64.toNat_toBitVec]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk))

theorem ed_mask_bit (n i : Nat) :
    (BitVec.ofNat 64 (2 ^ n - 1)).getLsbD i = decide (i < 64 ∧ i < n) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp

theorem ed_m32 (i : Nat) : (BitVec.ofNat 64 4294967295).getLsbD i = decide (i < 64 ∧ i < 32) :=
  ed_mask_bit 32 i
theorem ed_m255 (i : Nat) : (BitVec.ofNat 64 255).getLsbD i = decide (i < 64 ∧ i < 8) := ed_mask_bit 8 i
theorem ed_m1 (i : Nat) : (BitVec.ofNat 64 1).getLsbD i = decide (i < 64 ∧ i < 1) := ed_mask_bit 1 i

theorem ed_mflags (i : Nat) :
    (BitVec.ofNat 64 0x00000f0000000000).getLsbD i = decide (i < 64 ∧ 40 ≤ i ∧ i < 44) := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < 64
  · interval_cases_64 i <;> first | omega | decide
  · simp [hi]

theorem ed_toNat_le_one {x : UInt64} (h : x ≤ 1) : x.toNat < 2 ^ 1 := by
  have := UInt64.le_iff_toNat_le.mp h; simp at this; omega

set_option maxHeartbeats 2000000 in
/-- Field read-back: the `Expr.Data` accessors of `Lean/Expr.lean` recover every packed field. -/
theorem exprMkData_fields (h lbr d f₀ f₁ f₂ f₃ : UInt64) (hl : lbr.toNat < 2 ^ 20) (hd : d < 255)
    (h₀ : f₀ ≤ 1) (h₁ : f₁ ≤ 1) (h₂ : f₂ ≤ 1) (h₃ : f₃ ≤ 1) :
    let w := exprMkDataWord h lbr d f₀ f₁ f₂ f₃
    w &&& 0xffffffff = h &&& 0xffffffff ∧ (w >>> 32) &&& 255 = d ∧ (w >>> 40) &&& 1 = f₀ ∧
      (w >>> 41) &&& 1 = f₁ ∧ (w >>> 42) &&& 1 = f₂ ∧ (w >>> 43) &&& 1 = f₃ ∧ w >>> 44 = lbr := by
  have hd8 : d.toNat < 2 ^ 8 := by have := UInt64.lt_iff_toNat_lt.mp hd; simp at this; omega
  have g₀ := ed_toNat_le_one h₀
  have g₁ := ed_toNat_le_one h₁
  have g₂ := ed_toNat_le_one h₂
  have g₃ := ed_toNat_le_one h₃
  have s32 : ((32#64) % 64).toNat = 32 := rfl
  have s40 : ((40#64) % 64).toNat = 40 := rfl
  have s41 : ((41#64) % 64).toNat = 41 := rfl
  have s42 : ((42#64) % 64).toNat = 42 := rfl
  have s43 : ((43#64) % 64).toNat = 43 := rfl
  have s44 : ((44#64) % 64).toNat = 44 := rfl
  simp only [exprMkDataWord, hd, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt64.toBitVec_inj.mp <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro i hi <;>
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', s32, s40, s41, s42, s43, s44,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      UInt64.toBitVec_ofNat, ed_m32, ed_m1, ed_m255] <;>
    interval_cases_64 i <;> (try omega) <;>
    simp [ed_bit_hi hl, ed_bit_hi hd8, ed_bit_hi g₀, ed_bit_hi g₁, ed_bit_hi g₂, ed_bit_hi g₃]

set_option maxHeartbeats 2000000 in
/-- Field read-back for `Level.Data` (`hash`, `hasMVar`, `hasParam`, `depth`). -/
theorem levelMkData_fields (h depth m p : UInt64) (hd : depth.toNat < 2 ^ 24) (hm : m ≤ 1) (hp : p ≤ 1) :
    let w := levelMkDataWord h depth m p
    w &&& 0xffffffff = h &&& 0xffffffff ∧ (w >>> 32) &&& 1 = m ∧ (w >>> 33) &&& 1 = p ∧ w >>> 40 = depth := by
  have gm := ed_toNat_le_one hm
  have gp := ed_toNat_le_one hp
  have s32 : ((32#64) % 64).toNat = 32 := rfl
  have s33 : ((33#64) % 64).toNat = 33 := rfl
  have s40 : ((40#64) % 64).toNat = 40 := rfl
  simp only [levelMkDataWord]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt64.toBitVec_inj.mp <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro i hi <;>
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', s32, s33, s40,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      UInt64.toBitVec_ofNat, ed_m32, ed_m1] <;>
    interval_cases_64 i <;> (try omega) <;>
    simp [ed_bit_hi hd, ed_bit_hi gm, ed_bit_hi gp]

set_option maxHeartbeats 2000000 in
theorem ed_app_mid (A x B C : UInt64) (hx : x.toNat < 2 ^ 8) :
    (((A &&& (0xffffffff : UInt64)) ||| (x <<< 32) ||| (B &&& (0x00000f0000000000 : UInt64)) |||
      (C <<< 44)) >>> 32) &&& 0xff = x := by
  have s32 : ((32#64) % 64).toNat = 32 := rfl
  have s44 : ((44#64) % 64).toNat = 44 := rfl
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', s32, s44,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      UInt64.toBitVec_ofNat, ed_m32, ed_m255, ed_mflags]
  interval_cases_64 i <;> (try omega) <;> simp [ed_bit_hi hx]

/-- `approxDepth` of an application is one more than its deeper argument, saturating at 255. -/
theorem exprMkAppData_depth (f a : UInt64) :
    let df := (f >>> 32) &&& 0xff
    let da := (a >>> 32) &&& 0xff
    let d := if df < da then da else df
    (exprMkAppDataWord f a >>> 32) &&& 0xff = (if d < 254 then d else 254) + 1 := by
  intro df da d
  apply ed_app_mid
  show ((if d < 254 then d else 254) + 1).toNat < 2 ^ 8
  split <;> rename_i hh
  · have := UInt64.lt_iff_toNat_lt.mp hh
    have h254 : (254 : UInt64).toNat = 254 := rfl
    rw [UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · decide

/-! ### Fail-closed domain -/

/-- `looseBVarRange ≥ 2^20`: the real function panics ("too many bound variables"). -/
theorem exprMkData_range_rejected (arch : TargetArch) (st : HeapState) (h d : UInt64) (l : Val) (n : Nat)
    (f₀ f₁ f₂ f₃ : Val) (g₀ g₁ g₂ g₃ : UInt64) (hl : idxOf arch l = some n) (hn : 2 ^ 20 ≤ n)
    (h₀ : edFlag? f₀ = some g₀) (h₁ : edFlag? f₁ = some g₁)
    (h₂ : edFlag? f₂ = some g₂) (h₃ : edFlag? f₃ = some g₃) :
    ExprDataSym.exprMkData.sem arch [.u64 h, l, .u64 d, f₀, f₁, f₂, f₃] st =
      .error (.typeError "lean_expr_mk_data: too many bound variables") := by
  have hn' : ¬ n < 2 ^ 20 := Nat.not_lt.mpr hn
  simp [ExprDataSym.sem, rtExprMkData, hl, hn', h₀, h₁, h₂, h₃]

/-- A non-scalar `looseBVarRange` (a big `Nat` or a heap pointer) is rejected. -/
theorem exprMkData_nonscalar_rejected (arch : TargetArch) (st : HeapState) (h d : UInt64) (l : Val)
    (f₀ f₁ f₂ f₃ : Val) (hl : idxOf arch l = none) :
    ExprDataSym.exprMkData.sem arch [.u64 h, l, .u64 d, f₀, f₁, f₂, f₃] st =
      .error (.typeError "lean_expr_mk_data: non-scalar looseBVarRange") := by
  simp [ExprDataSym.sem, rtExprMkData, hl]

/-- A flag word `2` (not masked by the real function) is rejected. -/
theorem exprMkData_flag_rejected (arch : TargetArch) (st : HeapState) (h d : UInt64) (l : Val) (n : Nat)
    (hl : idxOf arch l = some n) :
    ExprDataSym.exprMkData.sem arch [.u64 h, l, .u64 d, .u64 2, .u64 0, .u64 0, .u64 0] st =
      .error (.typeError "lean_expr_mk_data: flag is not 0/1") := by
  simp [ExprDataSym.sem, rtExprMkData, hl, edFlag?]

/-- `depth ≥ 2^24`: the real function panics ("universe level depth is too big"). -/
theorem levelMkData_range_rejected (arch : TargetArch) (st : HeapState) (h : UInt64) (dp : Val) (n : Nat)
    (a b : Val) (m p : UInt64) (hl : idxOf arch dp = some n) (hn : 2 ^ 24 ≤ n)
    (ha : edFlag? a = some m) (hb : edFlag? b = some p) :
    ExprDataSym.levelMkData.sem arch [.u64 h, dp, a, b] st =
      .error (.typeError "lean_level_mk_data: universe level depth is too big") := by
  have hn' : ¬ n < 2 ^ 24 := Nat.not_lt.mpr hn
  simp [ExprDataSym.sem, rtLevelMkData, hl, hn', ha, hb]

theorem levelMkData_nonscalar_rejected (arch : TargetArch) (st : HeapState) (h : UInt64) (dp a b : Val)
    (hl : idxOf arch dp = none) :
    ExprDataSym.levelMkData.sem arch [.u64 h, dp, a, b] st =
      .error (.typeError "lean_level_mk_data: non-scalar depth") := by
  simp [ExprDataSym.sem, rtLevelMkData, hl]

/-- Wrong arity is rejected. -/
theorem exprData_arity_rejected (arch : TargetArch) (st : HeapState) (x : Val) :
    (∃ e, ExprDataSym.exprMkAppData.sem arch [x] st = .error e) ∧
      (∃ e, ExprDataSym.levelMkData.sem arch [x] st = .error e) ∧
      (∃ e, ExprDataSym.exprMkData.sem arch [x] st = .error e) := by
  refine ⟨?_, ?_, ?_⟩ <;> cases x <;> simp [ExprDataSym.sem, rtExprMkAppData, rtLevelMkData, rtExprMkData]

end LeanNative.Proofs.H3.ExprDataBridge
