import LeanNative.Proofs.H3.StrLitBridge
import LeanNative.Runtime.NatConvLowering

/-!
# H3.2-N1: `Nat` in the real LCNF bridge

`Nat` values flow through the real bridge as `taggedPtr`/`objPtr` words:

* a literal `n ≤ maxSmallNat` is its tagged word `tagSmallWord n` (`lowerLitValuePure`/`evalLit`);
* a bigger literal is a fresh `rc = 1` `LeanMPZ` cell built in-IR (one `.i64` constant per limb of
  `natToLimbs n`, then `.allocCtor 250 [] limbs`), the step case `lowerLetBigNatLit_sound`;
* an admitted `Nat` operation (`natLCNFTable`) or conversion (`natConvLCNFTable`) is a local callee
  `fn ↦ shim` (`buildRealBridgeCtxM`), lowered to a non-extern `.call shim`.

The source table `natRuntimeCalleeSem? arch` gives each admitted name its reference semantics
(`NatRtSym.sem`, `NatConvSym.sem`); the LNIR table `natBridgeFuncTable arch` gives each shim the
same `FnSem`, so the refinement is reflexive. `lowerRealLCNFDecl_sound_nat` is the declaration theorem
under these two tables, derived from `lowerRealLCNFDecl_sound_with` without changing
`lowerRealLCNFDecl_sound`. The only side condition, `NatCalleesWF`, says the context maps each admitted
`Nat` name to its own shim, which `buildRealBridgeCtxM` establishes.
-/

namespace LeanNative.Proofs.H3.NatBridge

open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics
open LeanNative.Runtime

/-- The context maps every admitted `Nat` operation/conversion it calls to that name's shim. -/
def NatCalleesWF (ctx : RealBridgeCtx) : Prop :=
  ∀ fn sym, ctx.findLocalCallee? fn = some sym → (natRuntimeCalleeSem? ctx.arch fn).isSome →
    natRuntimeCalleeShim? fn = some sym

theorem natRtSym_shim_not_builtin (r : NatRtSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [NatRtSym.shim, NatRtSym.stem, builtinCallNames]

theorem natConvSym_shim_not_builtin (r : NatConvSym) : r.shim ∉ builtinCallNames := by
  cases r <;> simp [NatConvSym.shim, NatConvSym.stem, builtinCallNames]

theorem natBridgeFuncTable_rt (arch : TargetArch) (r : NatRtSym) :
    natBridgeFuncTable arch r.shim = some (r.sem arch) := by
  cases r <;> simp [natBridgeFuncTable, NatRtSym.all, NatRtSym.shim, NatRtSym.stem, List.find?]

theorem natBridgeFuncTable_conv (arch : TargetArch) (r : NatConvSym) :
    natBridgeFuncTable arch r.shim = some (r.sem arch) := by
  cases r <;> simp [natBridgeFuncTable, NatRtSym.all, NatRtSym.shim, NatRtSym.stem,
    NatConvSym.all, NatConvSym.shim, NatConvSym.stem, List.find?]

/-- `natBridgeFuncTable` refines `natRuntimeCalleeSem?` (with equal semantics) at every local callee. -/
theorem funcsRel_nat (ctx : RealBridgeCtx) (hwf : NatCalleesWF ctx) :
    FuncsRel ctx (natRuntimeCalleeSem? ctx.arch) (natBridgeFuncTable ctx.arch) := by
  intro fn sym f hloc hsf
  have hshim := hwf fn sym hloc (by rw [hsf]; rfl)
  unfold natRuntimeCalleeSem? at hsf
  unfold natRuntimeCalleeShim? at hshim
  cases hr : natRtSymOfLCNFName? fn with
  | some r =>
    rw [hr] at hsf hshim
    injection hsf with hf; injection hshim with hs
    subst hf; subst hs
    exact ⟨natRtSym_shim_not_builtin r, _, natBridgeFuncTable_rt ctx.arch r, fun _ _ _ h => h⟩
  | none =>
    rw [hr] at hsf hshim
    cases hc : natConvSymOfLCNFName? fn with
    | none => rw [hc] at hsf; exact nomatch hsf
    | some r =>
      rw [hc] at hsf hshim
      injection hsf with hf; injection hshim with hs
      subst hf; subst hs
      exact ⟨natConvSym_shim_not_builtin r, _, natBridgeFuncTable_conv ctx.arch r, fun _ _ _ h => h⟩

/-- H3.2-N1 declaration theorem: a declaration that lowers (with `Nat` literals and admitted `Nat`
    operation/conversion calls) and runs under the `Nat` reference semantics is reproduced by the
    lowered body under the shim table `natBridgeFuncTable`. -/
theorem lowerRealLCNFDecl_sound_nat (fuel : Nat) (ctx : RealBridgeCtx) (hwf : NatCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (args : List Val) (hst hst' : HeapState) (v : Val)
    (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalDeclWith fuel (natBridgeFuncTable ctx.arch) d args hst = .ok (v, hst') :=
  lowerRealLCNFDecl_sound_with fuel ctx decl args hst hst' v d mangled _ _ (funcsRel_nat ctx hwf) h_lower h_eval

/-- The runtime-table form: the same run under every runtime table `rt` (in particular the string
    tables of `H3.StrLit`), since the lowered body makes no extern call. -/
theorem lowerRealLCNFDecl_sound_nat_rt (fuel : Nat) (ctx : RealBridgeCtx) (hwf : NatCalleesWF ctx)
    (decl : Lean.Compiler.LCNF.Decl .impure) (d : LNIRDecl) (mangled : String)
    (h_lower : lowerRealLCNFDecl fuel ctx decl mangled = .ok d) (rt : RuntimeTable)
    (args : List Val) (hst hst' : HeapState) (v : Val)
    (h_eval : evalRealLCNFDecl fuel ctx decl args hst (natRuntimeCalleeSem? ctx.arch) = .ok (v, hst')) :
    evalCodeRt rt fuel ((d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty)
      hst d.body (natBridgeFuncTable ctx.arch) = .ok (v, hst') :=
  StrLit.lowerRealLCNFDecl_sound_str fuel ctx decl d mangled h_lower rt _ _ (funcsRel_nat ctx hwf)
    args hst hst' v h_eval

/-- A context with no `Nat` callee (in particular every `proved` declaration) is well formed. -/
theorem natCalleesWF_of_none (ctx : RealBridgeCtx)
    (h : ∀ fn, (natRuntimeCalleeSem? ctx.arch fn).isSome → ctx.findLocalCallee? fn = none) :
    NatCalleesWF ctx := by
  intro fn sym hloc hs; rw [h fn hs] at hloc; exact nomatch hloc

/-- A big `Nat` literal's bridge allocation is exactly `encodeNat`'s `LeanMPZ` cell. -/
theorem bigNatLit_alloc_eq_encodeNat (arch : TargetArch) (n : Nat) (st : HeapState)
    (hbig : ¬ n ≤ maxSmallNat arch) :
    (let r := st.allocHeapCtor leanMPZTag [] ((natToLimbs n).map Val.u64); (Val.objPtr r.1, r.2)) =
      encodeNat arch st n := by
  simp [encodeNat, hbig]

/-- A small `Nat` literal's bridge word is exactly `encodeNat`'s tagged word. -/
theorem smallNatLit_eq_encodeNat (arch : TargetArch) (n : Nat) (st : HeapState)
    (hsmall : n ≤ maxSmallNat arch) :
    (Val.u64 (tagSmallWord n), st) = encodeNat arch st n := by
  simp [encodeNat, hsmall]

end LeanNative.Proofs.H3.NatBridge
