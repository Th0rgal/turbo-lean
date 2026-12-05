import LeanNative.Proofs.H3.IntBridge
import LeanNative.Runtime.ReprNameLowering

/-!
# H3.2-REPR-NAME: `Nat.pow`, `String.ofList`, `USize.repr`, `Lean.Name.beq`, `getNumBits`

An admitted constant (`reprNameLCNFTable`) is a local callee `fn ↦ r.shim` (`buildRealBridgeCtxM`,
behind `reprNameCalleeAdmit?`: `runtime_table` reason for `r.sym` and the exact `lean.h` borrow
flags). The source table `reprNameRuntimeCalleeSem? arch` and the LNIR table
`reprNameBridgeFuncTable arch` give each admitted name and its shim the same `FnSem`
(`RnSym.sem`), so the refinement is reflexive. The declaration theorems derive from
`lowerRealLCNFDecl_sound_with`: alone, on top of every runtime family (`rtInt`), and with library
copies (`lowerRealLCNFDecl_sound_lib_rt_rn`), which covers the `Nat.reprFast` closure.

About `RnSym.sem`: the two borrowing entries leave the heap unchanged (`natPow_small_pure`,
`nameEq_pure`); `getNumBits` is `lean_box` of the pointer width (`nbits_ilp32`, `nbits_lp64`);
`Nat.pow` is the exact power below the `2^32` exponent limit (`natPow_spec`) and fails closed
above it for a base `≥ 2` (`natPow_huge_rejected`); `Name.beq` is `Lean.Name.beq` of the decoded
names (`nameEq_spec`).
-/

namespace LeanNative.Proofs.H3.ReprNameBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime
open LeanNative.Proofs (FuncsRel FnRefines lowerRealLCNFDecl_sound_with)
open LeanNative.Proofs.H3.NatBridge LeanNative.Proofs.H3.ArrayBridge LeanNative.Proofs.H3.ClosureBridge
open LeanNative.Proofs.H3.StrBridge LeanNative.Proofs.H3.LibClosure LeanNative.Proofs.H3.PtrEqBridge
open LeanNative.Proofs.H3.ByteArrayBridge LeanNative.Proofs.H3.IntBridge

/-! ### The H3.2-REPR-NAME table alone -/

/-- The context maps every admitted constant it calls to that name's shim. -/
def RnCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (reprNameRuntimeCalleeSem? ctx.arch fn).isSome →
    reprNameRuntimeCalleeShim? fn = some sym

theorem rnSym_shim_not_builtin (r : RnSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [RnSym.shim, RnSym.stem, builtinCallNames]

theorem rnSym_find_shim (r : RnSym) : RnSym.all.find? (·.shim == r.shim) = some r := by
  cases r <;> decide

theorem rnBridgeFuncTable_sym (arch : TargetArch) (r : RnSym) :
    reprNameBridgeFuncTable arch r.shim = some (r.sem arch) := by
  simp only [reprNameBridgeFuncTable, rnSym_find_shim, Option.map_some]

theorem rnBridgeFuncTable_shim {arch : TargetArch} {s : String}
    (h : (reprNameBridgeFuncTable arch s).isSome) : ∃ r : RnSym, s = r.shim := by
  unfold reprNameBridgeFuncTable at h
  cases hf : RnSym.all.find? (·.shim == s) with
  | none => rw [hf] at h; exact nomatch h
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, (beq_iff_eq.mp hp).symm⟩

/-- `reprNameBridgeFuncTable` refines `reprNameRuntimeCalleeSem?` (equal semantics) at every local
    callee. -/
theorem funcsRel_rn (ctx : RealBridgeCtx) (hwf : RnCalleesWF ctx) :
    FuncsRel ctx (reprNameRuntimeCalleeSem? ctx.arch) (reprNameBridgeFuncTable ctx.arch) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold reprNameRuntimeCalleeSem? at hsf
  unfold reprNameRuntimeCalleeShim? at hshim
  cases hr : reprNameSymOfLCNFName? fn with
  | none => rw [hr] at hsf; exact nomatch hsf
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨rnSym_shim_not_builtin r, _, rnBridgeFuncTable_sym ctx.arch r, fun _ _ _ h => h⟩

/-- H3.2-REPR-NAME declaration theorem under its own tables. -/
theorem lowerRealLCNFDecl_sound_rn (fuel : Nat) (ctx : RealBridgeCtx) (hwf : RnCalleesWF ctx)
    (decl : Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (reprNameRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (reprNameBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_rn ctx hwf) h_lower h_eval

/-! ### With every runtime shim family, `ptrEq`, `ByteArray`, `Int` and library copies -/

/-- No other runtime shim symbol is an H3.2-REPR-NAME shim. -/
theorem rtIntBridgeFuncTable_rn_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (r : RnSym) : rtIntBridgeFuncTable arch cfuel fns o r.shim = none := by
  have h0 : notOldShim r.shim := by cases r <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have h5 : StrSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h6 : (r.shim == mixHashShim) = false := by cases r <;> decide
  have h7 : (r.shim == ptrEqShim) = false := by cases r <;> decide
  have h8 : BaSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  have h9 : IntSym.all.find? (·.shim == r.shim) = none := by cases r <;> decide
  simp only [rtIntBridgeFuncTable, rtBaBridgeFuncTable, rtPtrBridgeFuncTable, rtBridgeFuncTable,
    natArrClosureBridgeFuncTable_none_of arch cfuel fns h0, strMixBridgeFuncTable, strBridgeFuncTable,
    mixHashBridgeFuncTable, ptrEqBridgeFuncTable, baBridgeFuncTable, intBridgeFuncTable, h5, h6, h7, h8, h9,
    Option.map_none, Option.none_or, Bool.false_eq_true, ↓reduceIte]

/-- Source table: every runtime callee, `ptrEq`, `ByteArray`, `Int` and H3.2-REPR-NAME. -/
def rtRnCalleeSem? (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (fn : Name) :
    Option FnSem :=
  (rtIntCalleeSem? arch cfuel fns o fn).or (reprNameRuntimeCalleeSem? arch fn)

/-- LNIR table: every runtime shim and the H3.2-REPR-NAME shims (disjoint symbols). -/
def rtRnBridgeFuncTable (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle) (s : String) :
    Option FnSem :=
  (rtIntBridgeFuncTable arch cfuel fns o s).or (reprNameBridgeFuncTable arch s)

theorem funcsRel_rt_rn (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx)
    (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx)
    (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) :
    FuncsRel ctx (rtRnCalleeSem? ctx.arch cfuel fns o) (rtRnBridgeFuncTable ctx.arch cfuel fns o) :=
  MixHashBridge.funcsRel_or (funcsRel_rt_int ctx cfuel fns o hn ha hc hs hm hp hb hi) (funcsRel_rn ctx hr)
    fun s h₁ h₂ => by
      obtain ⟨r, rfl⟩ := rnBridgeFuncTable_shim h₂
      rw [rtIntBridgeFuncTable_rn_none] at h₁; exact nomatch h₁

/-- H3.2-REPR-NAME declaration theorem over every runtime shim family. -/
theorem lowerRealLCNFDecl_sound_rt_rn (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat) (fns : ClosureFnTable)
    (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx) (hc : ClosureCalleesWF ctx)
    (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx) (hp : PtrEqCalleesWF ctx)
    (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx) (decl : Decl .impure)
    (args : List Val) (hst hst' : HeapState) (v : Val) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (rtRnCalleeSem? ctx.arch cfuel fns o) = .ok (v, hst')) :
    evalDeclWith fuel (rtRnBridgeFuncTable ctx.arch cfuel fns o) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _
    (funcsRel_rt_rn ctx cfuel fns o hn ha hc hs hm hp hb hi hr) h_lower h_eval

/-- No runtime shim symbol, H3.2-REPR-NAME included, is a library copy symbol. -/
theorem rtRnBridgeFuncTable_lib_none (arch : TargetArch) (cfuel : Nat) (fns : ClosureFnTable) (o : StrOracle)
    (n : Name) : rtRnBridgeFuncTable arch cfuel fns o (libSymbol n) = none := by
  have h := shim_find_none RnSym.shim RnSym.all (fun _ _ => rtPrefix_head _) n
  simp only [rtRnBridgeFuncTable, rtIntBridgeFuncTable_lib_none, reprNameBridgeFuncTable, h, Option.map_none,
    Option.none_or]

/-- H3.2-REPR-NAME + library closure: a caller of copied library constants (the `Nat.reprFast`
    closure) and of every runtime shim family is reproduced, at every call depth. -/
theorem lowerRealLCNFDecl_sound_lib_rt_rn (fuel : Nat) (ctx : RealBridgeCtx) (cfuel : Nat)
    (fns : ClosureFnTable) (o : StrOracle) (hn : NatCalleesWF ctx) (ha : ArrCalleesWF ctx)
    (hc : ClosureCalleesWF ctx) (hs : StrCalleesWF ctx) (hm : MixHashBridge.MixHashCalleesWF ctx)
    (hp : PtrEqCalleesWF ctx) (hb : BaCalleesWF ctx) (hi : IntCalleesWF ctx) (hr : RnCalleesWF ctx)
    (copies : List (Decl .impure)) (ds : List LNIRDecl) (hwf : LibCalleesWF ctx copies)
    (hmod : lowerRealLCNFModule fuel ctx (copies.map fun c => (c, libSymbol c.name)) = .ok ds) (k : Nat)
    (decl : Decl .impure) (mangled : String) (d : LNIRDecl) (args : List Val) (hst hst' : HeapState) (v : Val)
    (hd : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst
      (libRecEnv fuel ctx (rtRnCalleeSem? ctx.arch cfuel fns o) copies k) = .ok (v, hst')) :
    evalDeclWith fuel (libRecTable fuel (rtRnBridgeFuncTable ctx.arch cfuel fns o) ds k) d args hst =
      .ok (v, hst') :=
  lowerRealLCNFDecl_sound_lib_over fuel ctx copies ds _ _
    (funcsRel_rt_rn ctx cfuel fns o hn ha hc hs hm hp hb hi hr)
    hwf hmod (rtRnBridgeFuncTable_lib_none ctx.arch cfuel fns o) k decl mangled d args hst hst' v hd h_eval

/-! ### The closed LCNF table and admission -/

/-- Neighbouring externs stay unadmitted (fail-closed). -/
theorem rnLCNF_closed :
    reprNameRuntimeCalleeShim? ``String.toUTF8 = none ∧ reprNameRuntimeCalleeShim? ``Nat.gcd = none ∧
      reprNameRuntimeCalleeShim? ``Lean.Name.hash = none ∧ reprNameRuntimeCalleeShim? ``Nat.repr = none ∧
      reprNameRuntimeCalleeShim? ``Nat.log2 = none := by
  decide

/-- The five admitted names map to their own forwarders. -/
theorem rnLCNF_shims :
    reprNameRuntimeCalleeShim? ``Nat.pow = some "lean_native_rt_nat_pow" ∧
      reprNameRuntimeCalleeShim? ``String.ofList = some "lean_native_rt_string_mk" ∧
      reprNameRuntimeCalleeShim? ``USize.repr = some "lean_native_rt_string_of_usize" ∧
      reprNameRuntimeCalleeShim? ``Lean.Name.beq = some "lean_native_rt_name_eq" ∧
      reprNameRuntimeCalleeShim? ``System.Platform.getNumBits = some "lean_native_rt_system_platform_nbits" := by
  decide

/-- The arity gate admits exactly the `lean.h` arity (the `Unit` of `getNumBits` included). -/
theorem rnCallArity_exact :
    reprNameCallArityOk ``Nat.pow 2 = true ∧ reprNameCallArityOk ``Nat.pow 1 = false ∧
      reprNameCallArityOk ``String.ofList 1 = true ∧ reprNameCallArityOk ``Lean.Name.beq 3 = false ∧
      reprNameCallArityOk ``System.Platform.getNumBits 1 = true ∧
      reprNameCallArityOk ``System.Platform.getNumBits 0 = false := by
  decide

/-- Ownership mutant: `Nat.pow` with an owned argument (or `String.ofList` with a borrowed list) is
    not admitted. -/
theorem rn_ownership_mutant_rejected :
    reprNameCalleeAdmit? ``Nat.pow (.runtimeTable "lean_nat_pow") (some [false, true]) = none ∧
      reprNameCalleeAdmit? ``Nat.pow (.runtimeTable "lean_nat_pow") (some [true, false]) = none ∧
      reprNameCalleeAdmit? ``String.ofList (.runtimeTable "lean_string_mk") (some [true]) = none ∧
      reprNameCalleeAdmit? ``Lean.Name.beq (.runtimeTable "lean_name_eq") (some [false, false]) = none := by
  decide

/-- Symbol mutant: a `runtime_table` reason for another symbol is not admitted. -/
theorem rn_symbol_mutant_rejected :
    reprNameCalleeAdmit? ``Nat.pow (.runtimeTable "lean_nat_mul") (some [true, true]) = none ∧
      reprNameCalleeAdmit? ``Nat.pow .leanBody (some [true, true]) = none := by
  decide

theorem rn_admit_exact :
    reprNameCalleeAdmit? ``Nat.pow (.runtimeTable "lean_nat_pow") (some [true, true]) =
      some "lean_native_rt_nat_pow" ∧
    reprNameCalleeAdmit? ``System.Platform.getNumBits (.runtimeTable "lean_system_platform_nbits")
      (some [false]) = some "lean_native_rt_system_platform_nbits" := by
  decide

/-! ### `RnSym.sem` against `lean.h` -/

-- v4.36.0: naming `rtPlatformNBits` in a simp set diverges while its equation lemmas are
-- realized; rewrite `wordBits` propositionally and step the semantics definitionally instead.
/-- `getNumBits` on ILP32 is `lean_box(32)`. -/
theorem nbits_ilp32 (arch : TargetArch) (h : arch.isILP32 = true) (st : HeapState) :
    RnSym.platformNBits.sem arch [.u64 0] st = .ok (.u64 (tagSmallWord 32), st) := by
  have hw : wordBits arch = 32 := by simp [wordBits, h]
  show (Except.ok (Val.u64 (tagSmallWord (wordBits arch)), st) : Except UBError (Val × HeapState)) =
    Except.ok (Val.u64 (tagSmallWord 32), st)
  rw [hw]

/-- `getNumBits` on LP64 is `lean_box(64)` (`mov $0x81, %eax`). -/
theorem nbits_lp64 (arch : TargetArch) (h : arch.isILP32 = false) (st : HeapState) :
    RnSym.platformNBits.sem arch [.u64 0] st = .ok (.u64 0x81, st) := by
  have hw : wordBits arch = 64 := by simp [wordBits, h]
  have ht : tagSmallWord 64 = 0x81 := by decide
  show (Except.ok (Val.u64 (tagSmallWord (wordBits arch)), st) : Except UBError (Val × HeapState)) =
    Except.ok (Val.u64 0x81, st)
  rw [hw, ht]

/-- `Nat.pow` below the exponent limit is the exact power, encoded as a fresh `Nat`. -/
theorem natPow_spec (arch : TargetArch) (st : HeapState) (v₁ v₂ : Val) (a b : Nat)
    (h₁ : decodeNat arch st v₁ = .ok a) (h₂ : decodeNat arch st v₂ = .ok b) (hb : b < natPowExpLimit) :
    RnSym.natPow.sem arch [v₁, v₂] st = .ok (encodeNat arch st (a ^ b)) := by
  simp [RnSym.sem, rtNatPow, h₁, h₂, natPowResult?, hb]

/-- A small `Nat.pow` result allocates nothing: borrowed arguments, unchanged heap. -/
theorem natPow_small_pure (arch : TargetArch) (st : HeapState) (v₁ v₂ : Val) (a b : Nat)
    (h₁ : decodeNat arch st v₁ = .ok a) (h₂ : decodeNat arch st v₂ = .ok b) (hb : b < natPowExpLimit)
    (hs : isSmallNat arch (a ^ b) = true) :
    RnSym.natPow.sem arch [v₁, v₂] st = .ok (.u64 (tagSmallWord (a ^ b)), st) := by
  rw [natPow_spec arch st v₁ v₂ a b h₁ h₂ hb]
  have hle : a ^ b ≤ maxSmallNat arch := of_decide_eq_true hs
  simp [encodeNat, hle]

/-- Where `lean_nat_pow` panics (huge exponent, base `≥ 2`) the model fails closed. -/
theorem natPow_huge_rejected (arch : TargetArch) (st : HeapState) (v₁ v₂ : Val) (a b : Nat)
    (h₁ : decodeNat arch st v₁ = .ok a) (h₂ : decodeNat arch st v₂ = .ok b)
    (hb : natPowExpLimit ≤ b) (ha : 2 ≤ a) :
    RnSym.natPow.sem arch [v₁, v₂] st = .error (.arithmeticOverflow "lean_nat_pow: exponent too big") := by
  have hb' : ¬ b < natPowExpLimit := Nat.not_lt.mpr hb
  have ha' : ¬ a ≤ 1 := by omega
  simp [RnSym.sem, rtNatPow, h₁, h₂, natPowResult?, hb', ha']

/-- `Name.beq` is `Lean.Name.beq` of the decoded names, and leaves the heap unchanged. -/
theorem nameEq_spec (arch : TargetArch) (st : HeapState) (v₁ v₂ : Val) (n₁ n₂ : Lean.Name)
    (h₁ : decodeName arch st v₁ = .ok n₁) (h₂ : decodeName arch st v₂ = .ok n₂) :
    RnSym.nameEq.sem arch [v₁, v₂] st = .ok (rnU8Bool (Lean.Name.beq n₁ n₂), st) := by
  simp [RnSym.sem, rtNameEq, h₁, h₂]

/-- `Name.beq` never changes the heap (both arguments borrowed). -/
theorem nameEq_pure (arch : TargetArch) (args : List Val) (st st' : HeapState) (v : Val)
    (h : RnSym.nameEq.sem arch args st = .ok (v, st')) : st' = st := by
  simp only [RnSym.sem, rtNameEq] at h
  split at h
  · split at h
    · injection h with h; injection h with _ h; exact h.symm
    · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- `Name.anonymous` is the word `0` and equals itself. -/
theorem nameEq_anonymous (arch : TargetArch) (st : HeapState) :
    RnSym.nameEq.sem arch [.u64 0, .u64 0] st = .ok (.u64 1, st) := by
  simp [RnSym.sem, rtNameEq, decodeName, decodeNameFuel, rnU8Bool]
  decide

/-- `USize.repr` of an in-range `size_t` is a fresh string of its decimal digits. -/
theorem stringOfUSize_spec (arch : TargetArch) (st : HeapState) (w : UInt64) (h : w.toNat < sizeMod arch) :
    RnSym.stringOfUSize.sem arch [.u64 w] st =
      .ok (.objPtr (st.allocStr (Nat.repr w.toNat)).1, (st.allocStr (Nat.repr w.toNat)).2) := by
  simp [RnSym.sem, rtStringOfUSize, h]

end LeanNative.Proofs.H3.ReprNameBridge
