import LeanNative.Proofs.H3.AccelCertSoundness

/-!
# H3.5 Step 2 accelerator rewrite tests

Kernel-checked (`decide`) acceptance of honest accelerator claims and rejection of tampered
certificates (out-of-range index, swapped rule, truncated or extended sequence, forged target),
plus end-to-end refinement witnesses obtained from `checkClaim_sound`.
-/

namespace LeanNative.Tests.H3AccelRewriteTests

open LeanNative.IR LeanNative.Semantics LeanNative.Proofs
open LeanNative.Transform.Accel LeanNative.Proofs.H3.AccelCertSoundness

private abbrev x : ScalarExpr := .var 0
private abbrev k (n : UInt64) : ScalarExpr := .constU64 n
private abbrev bin (op : BinOp) (a b : ScalarExpr) : ScalarExpr := .binOp op a b

theorem catalog_size : accelCatalog.length = 36 := by decide

/-- Indices used by the tests, resolved by name so a catalog reorder cannot silently shift them. -/
theorem idx_values :
    accelIdx "add_zero_r" = 0 ∧ accelIdx "mul_one_r" = 3 ∧ accelIdx "mul_8_shl" = 14 ∧
    accelIdx "add_assoc_const" = 22 ∧ accelIdx "const_fold" = 28 ∧
    accelIdx "select_same" = 31 ∧ accelIdx "deep_local" = 34 := by decide

/-! ## Honest claims (accepted) -/

/-- `(x * 1) + 0 ⟶ x` by `add_zero_r` then `mul_one_r`. -/
def claimIdChain : AccelClaim := ⟨bin .add (bin .mul x (k 1)) (k 0), x, ⟨[0, 3]⟩⟩

/-- `x * 8 ⟶ x << 3` (strength reduction). -/
def claimMul8 : AccelClaim := ⟨bin .mul x (k 8), bin .shl x (k 3), ⟨[14]⟩⟩

/-- `(x + 3) + 4 ⟶ x + 7` (constant reassociation). -/
def claimAssoc : AccelClaim := ⟨bin .add (bin .add x (k 3)) (k 4), bin .add x (k 7), ⟨[22]⟩⟩

/-- `select c y y ⟶ y`. -/
def claimSelSame : AccelClaim := ⟨.select (.var 1) x x, x, ⟨[31]⟩⟩

/-- Deep: `select c (x*1) (2+3) ⟶ select c x 5` in one bottom-up pass. -/
def claimDeep : AccelClaim :=
  ⟨.select (.var 1) (bin .mul x (k 1)) (bin .add (k 2) (k 3)), .select (.var 1) x (k 5), ⟨[34]⟩⟩

theorem accept_idChain : checkClaim claimIdChain = true := by decide
theorem accept_mul8 : checkClaim claimMul8 = true := by decide
theorem accept_assoc : checkClaim claimAssoc = true := by decide
theorem accept_selSame : checkClaim claimSelSame = true := by decide
theorem accept_deep : checkClaim claimDeep = true := by decide

/-- Non-vacuity of the end-to-end theorem: concrete refinements produced by the checker. -/
theorem idChain_refines : ExprRefines (.scalar claimIdChain.src) (.scalar x) :=
  checkClaim_sound _ accept_idChain
theorem assoc_refines : ExprRefines (.scalar claimAssoc.src) (.scalar claimAssoc.tgt) :=
  checkClaim_sound _ accept_assoc
theorem deep_refines : ExprRefines (.scalar claimDeep.src) (.scalar claimDeep.tgt) :=
  checkClaim_sound _ accept_deep

/-- Wiring witness: the accepted certificate is also accepted by the Step 1 replay. -/
theorem idChain_step1 :
    replayCert accelRules claimIdChain.cert (.scalar claimIdChain.src) = some (.scalar x) :=
  checkClaim_replayCert _ accept_idChain

/-! ## Tampered certificates (rejected) -/

/-- Out-of-range index. -/
theorem reject_oob : checkClaim { claimIdChain with cert := ⟨[0, 36]⟩ } = false :=
  checkClaim_false_of_oob _ 36 (by decide) (by decide)

/-- Steps swapped: `mul_one_r` does not fire on the outer `+ 0`. -/
theorem reject_swapped : checkClaim { claimIdChain with cert := ⟨[3, 0]⟩ } = false := by decide

/-- Truncated sequence: stops at `x * 1`, not the claimed `x`. -/
theorem reject_truncated : checkClaim { claimIdChain with cert := ⟨[0]⟩ } = false := by decide

/-- Extended sequence: the extra step does not fire on `x`. -/
theorem reject_extended : checkClaim { claimIdChain with cert := ⟨[0, 3, 0]⟩ } = false := by decide

/-- Wrong strength reduction: `x * 8` is not `x << 2`. -/
theorem reject_forged_shift : checkClaim { claimMul8 with tgt := bin .shl x (k 2) } = false := by
  decide

/-- Forged reassociation constant: `(x + 3) + 4` is not `x + 12`. -/
theorem reject_forged_assoc : checkClaim { claimAssoc with tgt := bin .add x (k 12) } = false := by
  decide

/-- Wrong rule family: `x * 8` claimed by `const_fold`, which does not fire on a variable. -/
theorem reject_wrong_rule : checkClaim { claimMul8 with cert := ⟨[28]⟩ } = false := by decide

/-- `select c y z` with `y ≠ z` is not collapsed. -/
theorem reject_select_distinct :
    checkClaim ⟨.select (.var 1) x (.var 2), x, ⟨[31]⟩⟩ = false := by decide

/-- Empty certificate accepts only the identity claim. -/
theorem reject_empty : checkClaim { claimMul8 with cert := ⟨[]⟩ } = false := by decide
theorem accept_empty_refl : checkClaim ⟨x, x, ⟨[]⟩⟩ = true := by decide

/-- Fail-closed acceptance keeps the source on a tampered claim. -/
theorem acceptClaim_tampered :
    acceptClaim { claimMul8 with tgt := bin .shl x (k 2) } = claimMul8.src := by decide

end LeanNative.Tests.H3AccelRewriteTests
