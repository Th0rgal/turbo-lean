import LeanNative.Proofs.H3.ArraySoundness
import LeanNative.IR.BridgeHelpers.TypesAndSigs

/-!
# H3.2-A1 array runtime tests

Kernel-checked facts (`decide` / `rfl`) on table closure, `lean.h` signatures, representation,
ILP32 index rejection, `copy_expand_array` capacity overflow fail-closed, `lowerImpureType`
regression (`Array UInt64 ↦ .objPtr`), copy-on-write & overwritten-slot `decRef` on concrete
heaps, and `#guard` checks on the R1 evaluator, the five seeded non-trivial mutants and emitted C
forwarders.
-/

namespace LeanNative.Tests.H3ArrayTests

open LeanNative.IR LeanNative.Runtime LeanNative.Semantics LeanNative.Proofs.H3.ArraySoundness
open LeanNative.Proofs.H3.Nat (maxSmallNat_lp64)

/-! ## Table & ABI -/

theorem table_size : ArrSym.all.length = 16 := arrSym_count

theorem push_hit :
    arrayRuntimeTable .x86_64 "lean_array_push" = some (ArrSym.push.entry .x86_64) :=
  arrayRuntimeTable_sym .x86_64 .push

theorem fgetBorrowed_hit :
    arrayRuntimeTable .x86_64 "lean_array_fget_borrowed" =
      some (ArrSym.fgetBorrowed.entry .x86_64) :=
  arrayRuntimeTable_sym .x86_64 .fgetBorrowed

theorem shim_not_key : arrayRuntimeTable .x86_64 ArrSym.push.shim = none := by decide

/-- The substrate table is untouched: array symbols are still absent there. -/
theorem substrate_unchanged : inRuntimeTable "lean_array_push" = false := by decide

theorem sig_fset : ArrSym.fset.sig = ⟨[.owned, .borrowed, .owned], .owned⟩ := rfl

theorem sig_fget : ArrSym.fget.sig = ⟨[.borrowed, .borrowed], .owned⟩ := rfl

theorem sig_fgetBorrowed : ArrSym.fgetBorrowed.sig = ⟨[.borrowed, .borrowed], .owned⟩ := rfl

theorem sig_getBorrowed :
    ArrSym.getBorrowed.sig = ⟨[.borrowed, .borrowed, .borrowed], .owned⟩ := rfl

theorem sig_copyExpand : ArrSym.copyExpand.sig = ⟨[.owned, .scalar .bool], .owned⟩ := rfl

/-! ## `lowerImpureType` regression (`docs/H3_RUNTIME_OBJECTS.md:357,397`) -/

-- `Array UInt64` lowers to `.objPtr` (boxed object array), never `.sarray`; `ByteArray` and
-- `FloatArray` stay `.sarray`.
#guard lowerImpureType (Lean.mkApp (Lean.mkConst ``Array [Lean.Level.zero]) (Lean.mkConst ``UInt64)) ==
  .objPtr
#guard lowerImpureType (Lean.mkConst ``ByteArray) == .sarray .i8
#guard lowerImpureType (Lean.mkConst ``FloatArray) == .sarray .f64

/-! ## Representation & ILP32 index validation -/

/-- A scalar-array tag or a missing capacity is not an array (fail closed). -/
theorem arr?_rejects_tag : (HeapObj.mk 1 248 [] [.u64 0]).arr? = none := by decide

theorem arr?_rejects_overfull : (HeapObj.mk 1 arrTag [.u64 1, .u64 3] [.u64 1]).arr? = none := by
  decide

/-- ILP32 (`wasm32`) rejects `2^31` as a small-Nat index; LP64 (`x86_64`) accepts it. -/
theorem idxOf_ilp32_rejects_2p31 :
    idxOf .wasm32 (.u64 (tagSmallWord (2 ^ 31))) = none :=
  idxOf_wasm32_rejects_2p31

theorem idxOf_lp64_accepts_2p31 :
    idxOf .x86_64 (.u64 (tagSmallWord (2 ^ 31))) = some (2 ^ 31) := by
  decide

/-! ## Concrete heap: `h₁` = `#[e]` with capacity `1`, `h₂` = the same array shared -/

private def h₀ : Nat × HeapState := HeapState.empty.allocHeapCtor 0 [] []

private def h₁ : Nat × HeapState := h₀.2.allocArr [.objPtr h₀.1] 1

private def h₂ : HeapState := match h₁.2.incRefObj h₁.1 1 with
  | .ok st => st
  | .error _ => h₁.2

private def hOverflow : Nat × HeapState :=
  HeapState.empty.allocArr [] (UInt64.ofNat (2 ^ 63 - 1))

private def i₀ : Val := .u64 (tagSmallWord 0)

theorem h₁_reads : h₁.2.readArr h₁.1 = .ok ([.objPtr h₀.1], 1) :=
  (readArr_allocArr _ (by decide)).1

theorem h₂_shared : h₂.getObjRefCount h₁.1 = 2 := by decide

theorem getSize_h₁ : ArrSym.getSize.sem .x86_64 [.objPtr h₁.1] h₁.2 =
    .ok (.u64 (tagSmallWord 1), h₁.2) := by
  have := rt_getSize .x86_64 h₁_reads (by rw [maxSmallNat_lp64 _ rfl]; simp)
  simpa using this

/-- `fset` on an exclusive array reuses the object and releases the uniquely owned overwritten
element (`rc 1 → 0`). -/
theorem fset_excl_inplace_releases_elem :
    (ArrSym.fset.sem .x86_64 [.objPtr h₁.1, i₀, .u64 5] h₁.2).toOption.map (·.1) =
      some (.objPtr h₁.1) ∧
    rcAfter (ArrSym.fset.sem .x86_64 [.objPtr h₁.1, i₀, .u64 5] h₁.2) h₀.1 = some 0 := by
  decide

/-- `fset` on a shared array allocates; the source still holds `e` and keeps `rc e = 1`. -/
theorem fset_shared_copies :
    (ArrSym.fset.sem .x86_64 [.objPtr h₁.1, i₀, .u64 5] h₂).toOption.map (·.1) = some (.objPtr 3) ∧
      arrAfter (ArrSym.fset.sem .x86_64 [.objPtr h₁.1, i₀, .u64 5] h₂) h₁.1 =
        some ([.objPtr h₀.1], 1) ∧
      rcAfter (ArrSym.fset.sem .x86_64 [.objPtr h₁.1, i₀, .u64 5] h₂) h₀.1 = some 1 ∧
      rcAfter (ArrSym.fset.sem .x86_64 [.objPtr h₁.1, i₀, .u64 5] h₂) h₁.1 = some 1 := by
  decide

/-- Exclusive `push` on a full array copies with `expand` (`(1 + 1) * 2 = 4`), frees the old
shell and transfers the element without changing its count. -/
theorem push_full_expands :
    arrAfter (ArrSym.push.sem .x86_64 [.objPtr h₁.1, .u64 9] h₁.2) 3 =
        some ([.objPtr h₀.1, .u64 9], 4) ∧
      rcAfter (ArrSym.push.sem .x86_64 [.objPtr h₁.1, .u64 9] h₁.2) h₁.1 = some 0 ∧
      rcAfter (ArrSym.push.sem .x86_64 [.objPtr h₁.1, .u64 9] h₁.2) h₀.1 = some 1 := by
  decide

/-- Shared `copy_expand` increments the element and decrements the source once. -/
theorem copyExpand_shared_incs :
    rcAfter (ArrSym.copyExpand.sem .x86_64 [.objPtr h₁.1, .bool false] h₂) h₀.1 = some 2 ∧
      rcAfter (ArrSym.copyExpand.sem .x86_64 [.objPtr h₁.1, .bool false] h₂) h₁.1 = some 1 := by
  decide

/-- `copy_expand` with `expand = true` fails closed with `.arithmeticOverflow` when `(c + 1) * 2`
wraps `UInt64`. -/
theorem copyExpand_overflow_fails_closed :
    ArrSym.copyExpand.sem .x86_64 [.objPtr hOverflow.1, .bool true] hOverflow.2 =
      .error (.arithmeticOverflow "lean_copy_expand_array: capacity overflow") := rfl

theorem fget_oob :
    ArrSym.fget.sem .x86_64 [.objPtr h₁.1, .u64 (tagSmallWord 1)] h₁.2 = .error (.outOfBounds 1 1) :=
  rt_fget_oob .x86_64 h₁_reads (idxOf_box .x86_64 (by rw [maxSmallNat_lp64 _ rfl]; omega)) (by decide)

theorem fgetBorrowed_inbounds :
    ArrSym.fgetBorrowed.sem .x86_64 [.objPtr h₁.1, i₀] h₁.2 = .ok (.objPtr h₀.1, h₁.2) := rfl

theorem getBorrowed_oob_incs_default :
    rcAfter (ArrSym.getBorrowed.sem .x86_64 [.objPtr h₀.1, .objPtr h₁.1, .u64 (tagSmallWord 7)] h₁.2) h₀.1 =
      some 2 := by
  decide

/-- `set` out of bounds is `lean_array_set_panic`: drop `v`, return the array unchanged. -/
theorem set_oob_returns_array :
    ArrSym.set.sem .x86_64 [.objPtr h₁.1, .u64 (tagSmallWord 7), .u64 5] h₁.2 =
      .ok (.objPtr h₁.1, h₁.2) := rfl

/-- `set` out of bounds drops an owned object value `v` (`lean_dec(v)`). -/
theorem set_oob_drops_obj :
    rcAfter (ArrSym.set.sem .x86_64 [.objPtr h₁.1, .u64 (tagSmallWord 7), .objPtr h₀.1] h₁.2) h₀.1 =
      some 0 := by
  decide

theorem fset_bad_arity : (ArrSym.fset.sem .x86_64 [] h₁.2).toBool = false := by decide

/-! ## `#guard`: R1 evaluator, mutants, emitted C -/

#guard (evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8 (VarEnv.empty.bind 0 (.u64 7))
    HeapState.empty
    (.letBind 1 .objPtr (lowerArrCall .mkEmpty []) <|
     .letBind 2 .objPtr (lowerArrCall .push [1, 0]) <|
     .letBind 3 .taggedPtr (lowerArrCall .fget [2, 4]) (.ret 3))
    |>.toBool) == false

#guard match evalCodeRt (withArrays .x86_64 leanRuntimeTable) 8
    ((VarEnv.empty.bind 0 (.u64 7)).bind 9 i₀) HeapState.empty
    (.letBind 1 .objPtr (lowerArrCall .mkEmpty []) <|
     .letBind 2 .objPtr (lowerArrCall .push [1, 0]) <|
     .letBind 3 .taggedPtr (lowerArrCall .fget [2, 9]) (.ret 3)) with
  | .ok (.u64 7, _) => true
  | _ => false

#guard arrAfter (mutantFsetNoCow .x86_64 [.objPtr h₁.1, i₀, .u64 5] h₂) h₁.1 != some ([.objPtr h₀.1], 1)
#guard rcAfter (mutantFgetNoInc .x86_64 [.objPtr h₁.1, i₀] h₁.2) h₀.1 ==
  (rcAfter (ArrSym.fget.sem .x86_64 [.objPtr h₁.1, i₀] h₁.2) h₀.1).map (· - 1)
#guard (mutantPushNoGrow [.objPtr h₁.1, .u64 9] h₁.2).toBool == false
#guard rcAfter (mutantCopyNoInc [.objPtr h₁.1, .bool false] h₂) h₀.1 == some 1
#guard rcAfter (mutantFsetNoDec .x86_64 [.objPtr h₁.1, i₀, .u64 5] h₁.2) h₀.1 == some 1

#guard ArrSym.push.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_array_push(lean_obj_arg a0, lean_obj_arg a1) " ++
  "{ return lean_array_push(a0, a1); }"

#guard ArrSym.fget.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_array_fget(b_lean_obj_arg a0, b_lean_obj_arg a1) " ++
  "{ return lean_array_fget(a0, a1); }"

#guard ArrSym.fgetBorrowed.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_array_fget_borrowed(b_lean_obj_arg a0, b_lean_obj_arg a1) " ++
  "{ return lean_array_fget_borrowed(a0, a1); }"

#guard ArrSym.getBorrowed.cDef ==
  "LEAN_EXPORT lean_obj_res lean_native_rt_array_get_borrowed(b_lean_obj_arg a0, b_lean_obj_arg a1, b_lean_obj_arg a2) " ++
  "{ return lean_array_get_borrowed(a0, a1, a2); }"

end LeanNative.Tests.H3ArrayTests
