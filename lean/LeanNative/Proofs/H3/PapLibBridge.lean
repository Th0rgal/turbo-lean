import LeanNative.IR.Bridge
import LeanNative.Proofs.H3.ClosureBridgeC1b
import LeanNative.Proofs.H3.ExprDataBridge

/-!
# H3.2-PAP-LIB (Slice 30): `pap` of copied `leanBody` library targets and zero-erased runtime shims

Option A extends closure target resolution (`BoxedWrapper.lean`, `RealBridgeCtxAndSlices.lean`,
`DeclIngestAndValidation.lean`, `LibClosureIngest.lean`) with two fail-closed tiers after local
declarations, parameterized by an explicit tier-0 offset `localBase` (`localNames.length ≤ localBase`):
1. Tier 1 — admitted positive-arity, zero-erased runtime-shim targets (`localBase + shimIdx`,
   completely independent of any root's library closure size),
2. Tier 2 — admitted copied `leanBody` library targets (`localBase + shimNames.length + libIdx`).

Module-wide assembly passes the module's `(moduleLocalDeclNames, moduleLibDeclNames)` to every root
(`papLibNames? := some moduleLibDeclNames`), every library copy (`localDeclNames := #[]`,
`papLocalBase := moduleLocalDeclNames.size`, `papLibNames? := some moduleLibDeclNames`), and
`boxedWrapperDeclsM`, so all three assign the exact same module-global `funId`s with zero collision
across roots, library copies, and `[0, moduleLocalDeclNames.size)`.

This module proves:
- **`funId` stability, range, copy-root agreement, shim invariance, and injectivity**
  (`papTargetFunId?_local_stable`, `papTargetEntryWithExt?_local_eq`,
  `papTargetEntryWithExt?_nil_ext`, `papTargetFunIdAt?_range`, `papTargetFunId?_range`,
  `papTargetFunIdAt?_injective`, `papTargetFunId?_injective`, `papTargetFunIdAt?_copy_eq_root`,
  `papTargetEntryWithExtAt?_copy_eq_root`, `papTargetFunIdAt?_copy_ge_localBase`,
  `papTargetFunIdAt?_shim_indep_lib`, `papTargetEntryWithExt?_inv`,
  `papTargetEntryWithExt?_injective`, `papTargetEntryWithExt?_boxed_alias_lib`,
  `papTargetEntryWithExt?_boxed_alias_shim`);
- **Zero-erased shim gate and `IO`/extern/`erasedDropCallees` exclusion**
  (`papZeroErasedShimTable_nodup`, `papZeroErasedShim_excludes_ofNatLT`,
  `papZeroErasedShim_excludes_erasedDrop`, `papZeroErasedShim_excludes_ptrEq_and_zero_unit`,
  `papZeroErasedShim_excludes_io_and_extern`, `papShimParamTysOk_rejects_unit`,
  `papShimParamTysOk_rejects_nil`, `papZeroErasedShim_admits_nat_core`);
- **`ByteArray` parameter exclusion across `BoxedWrapper`** (`isByteArrayParamExpr_zero`,
  `isByteArrayParamExpr_byteArray`, `papTargetNoBaParam_none_none`,
  `papTargetNoBaParam_mono_ba_rejected`, `papTargetNoBaParam_kernel_ba_rejected`,
  `papTargetNoBaParam_arity_mismatch_rejected`);
- **`allowClosures = false` non-interference** (`collectLibRootCallees_closures_off`,
  `stripBoxedSuffix_boxed`);
- **Arity and saturation bounds** (`papTargetEntryWithExt?_arity_bounds`,
  `papTargetEntryWithExt?_zero_arity_rejected`, `papTargetEntryWithExt?_over_max_arity_rejected`,
  `papLib_saturated_rejected`).
-/

namespace LeanNative.Proofs.H3.PapLibBridge

open Lean Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.Runtime
open LeanNative.Proofs.RealLCNFBridge.BoxedWrapper
open LeanNative.Proofs.H3.ClosureBridgeC1b

/-! ## `funId` stability, range, and injectivity -/

/-- Local targets keep `0 .. localNames.length - 1` bit-for-bit regardless of `libNames`/`shimNames`. -/
theorem papTargetFunId?_local_stable (localNames libNames shimNames : List Lean.Name) (fn base : Lean.Name)
    (h : papTargetBase? localNames fn = some base) :
    papTargetFunId? localNames libNames shimNames fn = some (.localDecl, base, localNames.idxOf base) := by
  simp [papTargetFunId?, papTargetFunIdAt?, h]

/-- On every local target, `papTargetEntryWithExt?` agrees bit-for-bit with `papTargetEntry?`. -/
theorem papTargetEntryWithExt?_local_eq (localNames libNames shimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (fn base : Lean.Name)
    (h : papTargetBase? localNames fn = some base) :
    papTargetEntryWithExt? localNames libNames shimNames arityOf fn =
      papTargetEntry? localNames arityOf fn := by
  simp [papTargetEntryWithExt?, papTargetEntryWithExtAt?, papTargetEntry?,
    papTargetFunIdAt?, h]

/-- Non-interference: with empty external target lists, `papTargetEntryWithExt?` equals `papTargetEntry?`. -/
theorem papTargetEntryWithExt?_nil_ext (localNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (fn : Lean.Name) :
    papTargetEntryWithExt? localNames [] [] arityOf fn = papTargetEntry? localNames arityOf fn := by
  unfold papTargetEntryWithExt? papTargetEntryWithExtAt? papTargetEntry? papTargetFunIdAt?
  cases h : papTargetBase? localNames fn with
  | some base => rfl
  | none =>
    have hnil : papTargetBase? [] fn = none := by
      unfold papTargetBase?
      cases fn with
      | str p s => by_cases hs : s = "_boxed" <;> simp [hs]
      | _ => rfl
    simp [hnil]

/-- Each tier of `papTargetFunIdAt?` occupies its disjoint `funId` interval relative to `localBase`
    in `(local, shim, lib)` order. -/
theorem papTargetFunIdAt?_range (localBase : Nat) (localNames libNames shimNames : List Lean.Name)
    (fn : Lean.Name) (tier : PapTargetTier) (base : Lean.Name) (funId : Nat)
    (h : papTargetFunIdAt? localBase localNames libNames shimNames fn = some (tier, base, funId)) :
    match tier with
    | .localDecl => base ∈ localNames ∧ funId = localNames.idxOf base ∧ funId < localNames.length
    | .rtShim =>
        base ∈ shimNames ∧ funId = localBase + shimNames.idxOf base ∧
        localBase ≤ funId ∧ funId < localBase + shimNames.length
    | .libCopy =>
        base ∈ libNames ∧ funId = localBase + shimNames.length + libNames.idxOf base ∧
        localBase + shimNames.length ≤ funId ∧
        funId < localBase + shimNames.length + libNames.length := by
  unfold papTargetFunIdAt? at h
  cases hl : papTargetBase? localNames fn with
  | some b =>
    rw [hl] at h
    injection h with h; injection h with ht h'; injection h' with hb hid
    subst ht; subst hb; subst hid
    have hm := papTargetBase?_mem localNames fn b hl
    exact ⟨hm, rfl, List.idxOf_lt_length_of_mem hm⟩
  | none =>
    rw [hl] at h
    cases hs : papTargetBase? shimNames fn with
    | some b =>
      rw [hs] at h
      injection h with h; injection h with ht h'; injection h' with hb hid
      subst ht; subst hb; subst hid
      have hm := papTargetBase?_mem shimNames fn b hs
      have hlt := List.idxOf_lt_length_of_mem hm
      exact ⟨hm, rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hlt _⟩
    | none =>
      rw [hs] at h
      cases hb1 : papTargetBase? libNames fn with
      | some b =>
        rw [hb1] at h
        injection h with h; injection h with ht h'; injection h' with hb hid
        subst ht; subst hb; subst hid
        have hm := papTargetBase?_mem libNames fn b hb1
        have hlt := List.idxOf_lt_length_of_mem hm
        exact ⟨hm, rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hlt _⟩
      | none =>
        rw [hb1] at h; exact nomatch h

/-- Each tier occupies a disjoint `funId` interval and records membership in that tier. -/
theorem papTargetFunId?_range (localNames libNames shimNames : List Lean.Name) (fn : Lean.Name)
    (tier : PapTargetTier) (base : Lean.Name) (funId : Nat)
    (h : papTargetFunId? localNames libNames shimNames fn = some (tier, base, funId)) :
    match tier with
    | .localDecl => base ∈ localNames ∧ funId = localNames.idxOf base ∧ funId < localNames.length
    | .rtShim =>
        base ∈ shimNames ∧ funId = localNames.length + shimNames.idxOf base ∧
        localNames.length ≤ funId ∧ funId < localNames.length + shimNames.length
    | .libCopy =>
        base ∈ libNames ∧ funId = localNames.length + shimNames.length + libNames.idxOf base ∧
        localNames.length + shimNames.length ≤ funId ∧
        funId < localNames.length + shimNames.length + libNames.length := by
  have r := papTargetFunIdAt?_range localNames.length localNames libNames shimNames fn tier base funId h
  cases tier <;> exact r

/-- `funId` injectivity across all three tiers with an explicit offset `localNames.length ≤ localBase`. -/
theorem papTargetFunIdAt?_injective (localBase : Nat) (localNames libNames shimNames : List Lean.Name)
    (hle : localNames.length ≤ localBase)
    (fn₁ fn₂ : Lean.Name) (t₁ t₂ : PapTargetTier) (b₁ b₂ : Lean.Name) (id : Nat)
    (h₁ : papTargetFunIdAt? localBase localNames libNames shimNames fn₁ = some (t₁, b₁, id))
    (h₂ : papTargetFunIdAt? localBase localNames libNames shimNames fn₂ = some (t₂, b₂, id)) :
    t₁ = t₂ ∧ b₁ = b₂ := by
  have r₁ := papTargetFunIdAt?_range localBase localNames libNames shimNames fn₁ t₁ b₁ id h₁
  have r₂ := papTargetFunIdAt?_range localBase localNames libNames shimNames fn₂ t₂ b₂ id h₂
  cases t₁ <;> cases t₂
  · rcases r₁ with ⟨m₁, e₁, l₁⟩
    rcases r₂ with ⟨m₂, e₂, _⟩
    have hidx : localNames.idxOf b₁ = localNames.idxOf b₂ := e₁.symm.trans e₂
    have g₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem m₁)
    have g₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem m₂)
    exact ⟨rfl, by rw [← g₁, ← g₂]; simp only [hidx]⟩
  · omega
  · omega
  · omega
  · rcases r₁ with ⟨m₁, e₁, _, _⟩
    rcases r₂ with ⟨m₂, e₂, _, _⟩
    have hidx : libNames.idxOf b₁ = libNames.idxOf b₂ := by omega
    have g₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem m₁)
    have g₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem m₂)
    exact ⟨rfl, by rw [← g₁, ← g₂]; simp only [hidx]⟩
  · omega
  · omega
  · omega
  · rcases r₁ with ⟨m₁, e₁, _, _⟩
    rcases r₂ with ⟨m₂, e₂, _, _⟩
    have hidx : shimNames.idxOf b₁ = shimNames.idxOf b₂ := by omega
    have g₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem m₁)
    have g₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem m₂)
    exact ⟨rfl, by rw [← g₁, ← g₂]; simp only [hidx]⟩

/-- `funId` injectivity across all three tiers: no two distinct bases (or tiers) ever share a `funId`. -/
theorem papTargetFunId?_injective (localNames libNames shimNames : List Lean.Name)
    (fn₁ fn₂ : Lean.Name) (t₁ t₂ : PapTargetTier) (b₁ b₂ : Lean.Name) (id : Nat)
    (h₁ : papTargetFunId? localNames libNames shimNames fn₁ = some (t₁, b₁, id))
    (h₂ : papTargetFunId? localNames libNames shimNames fn₂ = some (t₂, b₂, id)) :
    t₁ = t₂ ∧ b₁ = b₂ :=
  papTargetFunIdAt?_injective localNames.length localNames libNames shimNames (Nat.le_refl _)
    fn₁ fn₂ t₁ t₂ b₁ b₂ id h₁ h₂

/-- Library-copy / root `funId` agreement: a library copy lowered with `localNames = []` and
    `localBase = rootLocals.length` assigns the exact same `(tier, base, funId)` to every non-local
    (library or shim) `pap` target as the root (and `boxedWrapperDeclsM`). -/
theorem papTargetFunIdAt?_copy_eq_root (localNames libNames shimNames : List Lean.Name)
    (fn : Lean.Name) (hnotloc : papTargetBase? localNames fn = none) :
    papTargetFunIdAt? localNames.length [] libNames shimNames fn =
      papTargetFunId? localNames libNames shimNames fn := by
  have hnil : papTargetBase? [] fn = none := by
    unfold papTargetBase?
    cases fn with
    | str _ s => by_cases hs : s = "_boxed" <;> simp [hs]
    | _ => rfl
  simp [papTargetFunId?, papTargetFunIdAt?, hnil, hnotloc]

/-- Library-copy / root entry agreement: a library copy with `localBase = rootLocals.length`
    produces the exact same `(fn, funId, arity)` `papTargets` entry as the root. -/
theorem papTargetEntryWithExtAt?_copy_eq_root (localNames libNames shimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (fn : Lean.Name)
    (hnotloc : papTargetBase? localNames fn = none) :
    papTargetEntryWithExtAt? localNames.length [] libNames shimNames arityOf fn =
      papTargetEntryWithExt? localNames libNames shimNames arityOf fn := by
  unfold papTargetEntryWithExt? papTargetEntryWithExtAt?
  rw [papTargetFunIdAt?_copy_eq_root localNames libNames shimNames fn hnotloc]
  rfl

/-- Zero local-tier collision: every `pap` target resolved inside a library copy (`localNames = []`)
    has `tier ≠ .localDecl` and `funId ≥ localBase`, strictly outside `[0, localBase)`. -/
theorem papTargetFunIdAt?_copy_ge_localBase (localBase : Nat) (libNames shimNames : List Lean.Name)
    (fn : Lean.Name) (tier : PapTargetTier) (base : Lean.Name) (funId : Nat)
    (h : papTargetFunIdAt? localBase [] libNames shimNames fn = some (tier, base, funId)) :
    tier ≠ .localDecl ∧ localBase ≤ funId := by
  have r := papTargetFunIdAt?_range localBase [] libNames shimNames fn tier base funId h
  cases tier with
  | localDecl => rcases r with ⟨hm, _, _⟩; exact nomatch hm
  | libCopy => rcases r with ⟨_, _, hge, _⟩; exact ⟨by decide, by omega⟩
  | rtShim => rcases r with ⟨_, _, hge, _⟩; exact ⟨by decide, hge⟩

/-- Shim `funId` invariance: Tier 1 runtime-shim `funId`s depend only on `(localBase, shimNames)`
    and are completely independent of `libNames` (so roots with different library closures never
    shift or collide on shim `funId`s). -/
theorem papTargetFunIdAt?_shim_indep_lib (localBase : Nat)
    (localNames libNames₁ libNames₂ shimNames : List Lean.Name) (fn base : Lean.Name)
    (hnotloc : papTargetBase? localNames fn = none)
    (hshim : papTargetBase? shimNames fn = some base) :
    papTargetFunIdAt? localBase localNames libNames₁ shimNames fn =
      papTargetFunIdAt? localBase localNames libNames₂ shimNames fn := by
  simp [papTargetFunIdAt?, hnotloc, hshim]

/-- Inversion of `papTargetEntryWithExt?`. -/
theorem papTargetEntryWithExt?_inv (localNames libNames shimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (fn : Lean.Name) (e : Lean.Name × Nat × Nat)
    (h : papTargetEntryWithExt? localNames libNames shimNames arityOf fn = some e) :
    ∃ tier base funId arity,
      papTargetFunId? localNames libNames shimNames fn = some (tier, base, funId) ∧
      arityOf base = some arity ∧ 0 < arity ∧ arity ≤ 65535 ∧ e = (fn, funId, arity) := by
  unfold papTargetEntryWithExt? papTargetEntryWithExtAt? at h
  cases hf : papTargetFunIdAt? localNames.length localNames libNames shimNames fn with
  | none => rw [hf] at h; exact nomatch h
  | some p =>
    rcases p with ⟨tier, base, funId⟩
    rw [hf] at h; dsimp only at h
    cases ha : arityOf base with
    | none => rw [ha] at h; exact nomatch h
    | some arity =>
      rw [ha] at h; dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        injection h with he
        exact ⟨tier, base, funId, arity, hf, ha, hc.1, hc.2, he.symm⟩
      · exact nomatch h

/-- Two `papTargetEntryWithExt?` entries with the same `funId` name the exact same `(tier, base)`. -/
theorem papTargetEntryWithExt?_injective (localNames libNames shimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (fn₁ fn₂ : Lean.Name) (e₁ e₂ : Lean.Name × Nat × Nat)
    (h₁ : papTargetEntryWithExt? localNames libNames shimNames arityOf fn₁ = some e₁)
    (h₂ : papTargetEntryWithExt? localNames libNames shimNames arityOf fn₂ = some e₂)
    (hid : e₁.2.1 = e₂.2.1) :
    papTargetFunId? localNames libNames shimNames fn₁ =
      papTargetFunId? localNames libNames shimNames fn₂ := by
  rcases papTargetEntryWithExt?_inv localNames libNames shimNames arityOf fn₁ e₁ h₁ with
    ⟨t₁, b₁, id₁, _, hf₁, -, -, -, rfl⟩
  rcases papTargetEntryWithExt?_inv localNames libNames shimNames arityOf fn₂ e₂ h₂ with
    ⟨t₂, b₂, id₂, _, hf₂, -, -, -, rfl⟩
  dsimp only at hid; subst hid
  rcases papTargetFunId?_injective localNames libNames shimNames fn₁ fn₂ t₁ t₂ b₁ b₂ id₁ hf₁ hf₂ with
    ⟨rfl, rfl⟩
  rw [hf₁, hf₂]

/-- Library `F` and `F._boxed` alias the exact same `(funId, arity)`. -/
theorem papTargetEntryWithExt?_boxed_alias_lib (localNames libNames shimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (f : Lean.Name)
    (hloc1 : papTargetBase? localNames f = none)
    (hloc2 : papTargetBase? localNames (.str f "_boxed") = none)
    (hshim1 : papTargetBase? shimNames f = none)
    (hshim2 : papTargetBase? shimNames (.str f "_boxed") = none)
    (hlib : f ∈ libNames) (hplain : papTargetBase? libNames f = some f) :
    (papTargetEntryWithExt? localNames libNames shimNames arityOf (.str f "_boxed")).map (·.2) =
      (papTargetEntryWithExt? localNames libNames shimNames arityOf f).map (·.2) := by
  have hb : papTargetBase? libNames (.str f "_boxed") = some f :=
    papTargetBase?_boxed_local libNames f hlib
  simp only [papTargetEntryWithExt?, papTargetEntryWithExtAt?, papTargetFunIdAt?,
    hloc1, hloc2, hshim1, hshim2, hb, hplain]
  cases arityOf f with
  | none => rfl
  | some a => dsimp only; split <;> rfl

/-- Runtime-shim `F` and `F._boxed` alias the exact same `(funId, arity)`. -/
theorem papTargetEntryWithExt?_boxed_alias_shim (localNames libNames shimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (f : Lean.Name)
    (hloc1 : papTargetBase? localNames f = none)
    (hloc2 : papTargetBase? localNames (.str f "_boxed") = none)
    (hshim : f ∈ shimNames) (hplain : papTargetBase? shimNames f = some f) :
    (papTargetEntryWithExt? localNames libNames shimNames arityOf (.str f "_boxed")).map (·.2) =
      (papTargetEntryWithExt? localNames libNames shimNames arityOf f).map (·.2) := by
  have hb : papTargetBase? shimNames (.str f "_boxed") = some f :=
    papTargetBase?_boxed_local shimNames f hshim
  simp only [papTargetEntryWithExt?, papTargetEntryWithExtAt?, papTargetFunIdAt?,
    hloc1, hloc2, hb, hplain]
  cases arityOf f with
  | none => rfl
  | some a => dsimp only; split <;> rfl

/-! ## Zero-erased shim gate and `IO` / extern / `erasedDropCallees` exclusion -/

/-- The canonical zero-erased shim table has no duplicate names. -/
theorem papZeroErasedShimTable_nodup : papZeroErasedShimTable.Nodup := by
  decide

private theorem papZeroErasedShimAdmit?_none_of_not_contains (base : Lean.Name)
    (reason : InitReason) (borrows? : Option (List Bool))
    (h : papZeroErasedShimTable.contains base = false) :
    papZeroErasedShimAdmit? base reason borrows? = none := by
  unfold papZeroErasedShimAdmit?; rw [h]; rfl

/-- Proof-bearing `ofNatLT` / `ofNat32` conversions are never zero-erased `pap` shims. -/
theorem papZeroErasedShim_excludes_ofNatLT (reason : InitReason) (borrows? : Option (List Bool)) :
    papZeroErasedShimTable.contains ``UInt64.ofNatLT = false ∧
    papZeroErasedShimTable.contains ``USize.ofNatLT = false ∧
    papZeroErasedShimTable.contains ``USize.ofNat32 = false ∧
    papZeroErasedShimAdmit? ``UInt64.ofNatLT reason borrows? = none ∧
    papZeroErasedShimAdmit? ``USize.ofNatLT reason borrows? = none ∧
    papZeroErasedShimAdmit? ``USize.ofNat32 reason borrows? = none := by
  have h1 : papZeroErasedShimTable.contains ``UInt64.ofNatLT = false := by decide
  have h2 : papZeroErasedShimTable.contains ``USize.ofNatLT = false := by decide
  have h3 : papZeroErasedShimTable.contains ``USize.ofNat32 = false := by decide
  exact ⟨h1, h2, h3, papZeroErasedShimAdmit?_none_of_not_contains _ _ _ h1,
    papZeroErasedShimAdmit?_none_of_not_contains _ _ _ h2,
    papZeroErasedShimAdmit?_none_of_not_contains _ _ _ h3⟩

/-- `erasedDropCallees` families (`Array.*`, `ByteArray.*`, `panicCore`) are never shim `pap` targets. -/
theorem papZeroErasedShim_excludes_erasedDrop (reason : InitReason) (borrows? : Option (List Bool)) :
    papZeroErasedShimAdmit? ``Array.size reason borrows? = none ∧
    papZeroErasedShimAdmit? ``Array.push reason borrows? = none ∧
    papZeroErasedShimAdmit? ``Array.uget reason borrows? = none ∧
    papZeroErasedShimAdmit? ``Array.mkEmpty reason borrows? = none ∧
    papZeroErasedShimAdmit? ``ByteArray.size reason borrows? = none ∧
    papZeroErasedShimAdmit? ``ByteArray.uget reason borrows? = none ∧
    papZeroErasedShimAdmit? ``ByteArray.get! reason borrows? = none ∧
    papZeroErasedShimAdmit? ``panicCore reason borrows? = none :=
  ⟨papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide)⟩

/-- `ptrEq`, zero-arity `ByteArray.empty`, and `Unit`-parameter `System.Platform.getNumBits` are excluded. -/
theorem papZeroErasedShim_excludes_ptrEq_and_zero_unit (reason : InitReason)
    (borrows? : Option (List Bool)) :
    papZeroErasedShimAdmit? ``ptrAddrUnsafe reason borrows? = none ∧
    papZeroErasedShimAdmit? ``ByteArray.empty reason borrows? = none ∧
    papZeroErasedShimAdmit? ``System.Platform.getNumBits reason borrows? = none :=
  ⟨papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide)⟩

/-- `IO.*`, `IO.FS.*`, and unadmitted extern constants are never shim `pap` targets. -/
theorem papZeroErasedShim_excludes_io_and_extern (reason : InitReason)
    (borrows? : Option (List Bool)) :
    papZeroErasedShimAdmit? ``IO.eprintln reason borrows? = none ∧
    papZeroErasedShimAdmit? ``IO.println reason borrows? = none ∧
    papZeroErasedShimAdmit? ``IO.FS.realPath reason borrows? = none ∧
    papZeroErasedShimAdmit? ``IO.FS.readBinFile reason borrows? = none ∧
    papZeroErasedShimAdmit? ``Nat.gcd reason borrows? = none ∧
    papZeroErasedShimAdmit? ``Lean.Expr.data reason borrows? = none :=
  ⟨papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide),
   papZeroErasedShimAdmit?_none_of_not_contains _ _ _ (by decide)⟩

/-- Positive admission for core zero-erased `Nat` / `UInt64` / `USize` shims. -/
theorem papZeroErasedShim_admits_nat_core :
    papZeroErasedShimAdmit? ``Nat.decEq (.runtimeTable "lean_nat_dec_eq") (some [true, true]) =
      some "lean_native_rt_nat_dec_eq" ∧
    papZeroErasedShimAdmit? ``Nat.add (.runtimeTable "lean_nat_add") (some [true, true]) =
      some "lean_native_rt_nat_add" ∧
    papZeroErasedShimAdmit? ``UInt64.ofNat (.runtimeTable "lean_uint64_of_nat") (some [true]) =
      some "lean_native_rt_uint64_of_nat" ∧
    papZeroErasedShimAdmit? ``USize.ofNat (.runtimeTable "lean_usize_of_nat") (some [true]) =
      some "lean_native_rt_usize_of_nat" := by
  decide

/-- Any `.unit` (erased) parameter is rejected by `papShimParamTysOk`. -/
theorem papShimParamTysOk_rejects_unit (paramTys : List LNIRType) (h : LNIRType.unit ∈ paramTys) :
    papShimParamTysOk paramTys = false := by
  unfold papShimParamTysOk
  rw [Bool.and_eq_false_iff]
  right
  rw [List.all_eq_false]
  exact ⟨.unit, h, by simp⟩

/-- Zero-arity shim signatures are rejected by `papShimParamTysOk`. -/
theorem papShimParamTysOk_rejects_nil : papShimParamTysOk [] = false := rfl

/-! ## `ByteArray` parameter exclusion across `BoxedWrapper` -/

/-- Fuel exhaustion in `isByteArrayParamExpr` fails closed (`true`). -/
theorem isByteArrayParamExpr_zero (env : Environment) (e : Expr) :
    isByteArrayParamExpr env 0 e = true := rfl

/-- `ByteArray` itself is always detected as a `ByteArray` parameter. -/
theorem isByteArrayParamExpr_byteArray (env : Environment) (fuel : Nat) :
    isByteArrayParamExpr env (fuel + 1) (.const ``ByteArray []) = true := by
  simp [isByteArrayParamExpr, Expr.consumeMData, Expr.headBeta,
    Expr.isHeadBetaTargetFn, Expr.getAppFn]

/-- When neither mono nor kernel signature is available, `papTargetNoBaParam` fails closed. -/
theorem papTargetNoBaParam_none_none (env : Environment) (arity : Nat) :
    papTargetNoBaParam env arity none none = false := rfl

/-- Any `ByteArray` parameter in the mono signature is rejected across `BoxedWrapper`. -/
theorem papTargetNoBaParam_mono_ba_rejected (env : Environment) (arity : Nat)
    (mps : List Expr) (kds? : Option (List Expr))
    (h : Expr.const ``ByteArray [] ∈ mps) :
    papTargetNoBaParam env arity (some mps) kds? = false := by
  have hany : mps.any (isByteArrayParamExpr env 8) = true :=
    List.any_eq_true.mpr ⟨.const ``ByteArray [], h, isByteArrayParamExpr_byteArray env 7⟩
  cases kds? <;> simp [papTargetNoBaParam, hany]

/-- Any `ByteArray` parameter in the kernel signature is rejected across `BoxedWrapper`. -/
theorem papTargetNoBaParam_kernel_ba_rejected (env : Environment) (arity : Nat)
    (mps? : Option (List Expr)) (kds : List Expr)
    (h : Expr.const ``ByteArray [] ∈ kds) :
    papTargetNoBaParam env arity mps? (some kds) = false := by
  have hany : kds.any (isByteArrayParamExpr env 8) = true :=
    List.any_eq_true.mpr ⟨.const ``ByteArray [], h, isByteArrayParamExpr_byteArray env 7⟩
  cases mps? <;> simp [papTargetNoBaParam, hany]

/-- Mono/impure parameter count mismatch fails closed in `papTargetNoBaParam`. -/
theorem papTargetNoBaParam_arity_mismatch_rejected (env : Environment) (arity : Nat)
    (mps : List Expr) (kds? : Option (List Expr)) (hne : mps.length ≠ arity) :
    papTargetNoBaParam env arity (some mps) kds? = false := by
  have hbeq : (mps.length == arity) = false := beq_false_of_ne hne
  cases kds? <;> simp [papTargetNoBaParam, hbeq]

/-! ## `allowClosures = false` non-interference -/

/-- When `allowClosures = false`, `collectLibRootCallees` is bit-for-bit `collectFapCallees`. -/
theorem collectLibRootCallees_closures_off (c : Code .impure) :
    collectLibRootCallees false c = collectFapCallees [] c := rfl

/-- `stripBoxedSuffix` removes trailing `._boxed` and preserves other names. -/
theorem stripBoxedSuffix_boxed (f : Lean.Name) :
    stripBoxedSuffix (.str f "_boxed") = f := rfl

/-! ## Arity and saturation bounds -/

/-- Every admitted 3-tier `pap` entry has `0 < arity ∧ arity ≤ 65535`. -/
theorem papTargetEntryWithExt?_arity_bounds (localNames libNames shimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (fn : Lean.Name) (e : Lean.Name × Nat × Nat)
    (h : papTargetEntryWithExt? localNames libNames shimNames arityOf fn = some e) :
    0 < e.2.2 ∧ e.2.2 ≤ 65535 := by
  rcases papTargetEntryWithExt?_inv localNames libNames shimNames arityOf fn e h with
    ⟨-, -, -, a, -, -, hpos, hle, rfl⟩
  exact ⟨hpos, hle⟩

/-- Zero-arity targets never produce a `pap` entry. -/
theorem papTargetEntryWithExt?_zero_arity_rejected (localNames libNames shimNames : List Lean.Name)
    (fn : Lean.Name) :
    papTargetEntryWithExt? localNames libNames shimNames (fun _ => some 0) fn = none := by
  unfold papTargetEntryWithExt? papTargetEntryWithExtAt?
  cases papTargetFunIdAt? localNames.length localNames libNames shimNames fn with
  | none => rfl
  | some _ => rfl

/-- Targets with arity above `65535` never produce a `pap` entry. -/
theorem papTargetEntryWithExt?_over_max_arity_rejected (localNames libNames shimNames : List Lean.Name)
    (fn : Lean.Name) (a : Nat) (h : 65535 < a) :
    papTargetEntryWithExt? localNames libNames shimNames (fun _ => some a) fn = none := by
  unfold papTargetEntryWithExt? papTargetEntryWithExtAt?
  cases papTargetFunIdAt? localNames.length localNames libNames shimNames fn with
  | none => rfl
  | some _ =>
    have hf : (decide (0 < a) && decide (a ≤ 65535)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
    simp [hf]

/-- Saturated `pap` (`args.length = arity`) of any admitted 3-tier target stays rejected. -/
theorem papLib_saturated_rejected (ctx : RealBridgeCtx) (st : RealBridgeState) (fn : Lean.Name)
    (args : List (Lean.Compiler.LCNF.Arg .impure)) (x : Lean.FVarId) (ty : LNIRType) (funId : Nat)
    (hp : ctx.findPapTarget? fn = some (funId, args.length)) :
    ∀ r, lowerPapPure ctx st fn args x ty ≠ .ok r :=
  lowerPapPure_saturated_rejected ctx st fn args x ty funId hp

end LeanNative.Proofs.H3.PapLibBridge
