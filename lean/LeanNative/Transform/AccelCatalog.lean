import LeanNative.Proofs.H3.AccelRuleSoundness
import LeanNative.Proofs.RewriteCert

/-!
# H3.5 Step 2: verified accelerator rewrite catalog and strict certificate checker

`accelCatalog` is the trusted rule table an untrusted accelerator indexes into. Every entry is an
`AccelRule`: a strict matcher (`none` = does not fire) bundled with its per-rule soundness lemma
from `LeanNative.Proofs.H3.AccelRuleSoundness`. The table is lifted to the Step 1 alphabet
(`accelRules : List VerifiedExprRule`), so `replayCert accelRules` and `applyRewriteCertCode
accelRules` from `LeanNative.Proofs.RewriteCert` run on it unchanged.

`checkClaim` is the strict checker for an accelerator claim `src ⟶ tgt` with a `RewriteCert`:
every step index must be in range, every named rule must fire, and the final expression must equal
the claimed `tgt`. Its soundness and its agreement with the Step 1 replay are in
`LeanNative.Proofs.H3.AccelCertSoundness`.
-/

namespace LeanNative.Transform.Accel

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Proofs
open LeanNative.Proofs.H3.AccelRuleSoundness

/-- A strict scalar rewrite rule with its soundness obligation. -/
structure AccelRule where
  name  : String
  step  : ScalarExpr → Option ScalarExpr
  sound : ∀ e e', step e = some e' → ExprRefines (.scalar e) (.scalar e')

/-- Total form of a rule on `LNIRExpr`: rewrite a scalar when the rule fires, else keep it. -/
def AccelRule.applyExpr (r : AccelRule) : LNIRExpr → LNIRExpr
  | .scalar s => .scalar ((r.step s).getD s)
  | other => other

/-- Lift to the Step 1 rule alphabet. -/
def AccelRule.toVerified (r : AccelRule) : VerifiedExprRule where
  name := r.name
  apply := r.applyExpr
  sound := by
    intro e
    cases e with
    | scalar s =>
      cases h : r.step s with
      | none => simp only [AccelRule.applyExpr, h, Option.getD_none]; exact ExprRefines.refl _
      | some s' => simp only [AccelRule.applyExpr, h, Option.getD_some]; exact r.sound s s' h
    | _ => exact ExprRefines.refl _

/-- First rule of `rs` that fires on `e`. -/
def firstMatch : List AccelRule → ScalarExpr → Option ScalarExpr
  | [], _ => none
  | r :: rs, e => (r.step e).or (firstMatch rs e)

theorem firstMatch_sound (rs : List AccelRule) (e e' : ScalarExpr)
    (h : firstMatch rs e = some e') : ExprRefines (.scalar e) (.scalar e') := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    simp only [firstMatch] at h
    cases hr : r.step e with
    | none => rw [hr, Option.none_or] at h; exact ih h
    | some s => rw [hr, Option.some_or] at h; cases h; exact r.sound e _ hr

/-! ## Catalog entries -/

def addZeroR : AccelRule := ⟨"add_zero_r", idR .add 0, idR_sound .add 0 evalBinOp_add_zero⟩
def addZeroL : AccelRule := ⟨"add_zero_l", idL .add 0, idL_sound .add 0 evalBinOp_zero_add⟩
def subZero : AccelRule := ⟨"sub_zero", idR .sub 0, idR_sound .sub 0 evalBinOp_sub_zero⟩
def mulOneR : AccelRule := ⟨"mul_one_r", idR .mul 1, idR_sound .mul 1 evalBinOp_mul_one⟩
def mulOneL : AccelRule := ⟨"mul_one_l", idL .mul 1, idL_sound .mul 1 evalBinOp_one_mul⟩
def divOne : AccelRule := ⟨"div_one", idR .div 1, idR_sound .div 1 evalBinOp_div_one⟩
def xorZeroR : AccelRule := ⟨"xor_zero_r", idR .bitXor 0, idR_sound .bitXor 0 evalBinOp_xor_zero⟩
def xorZeroL : AccelRule := ⟨"xor_zero_l", idL .bitXor 0, idL_sound .bitXor 0 evalBinOp_zero_xor⟩
def orZeroR : AccelRule := ⟨"or_zero_r", idR .bitOr 0, idR_sound .bitOr 0 evalBinOp_or_zero⟩
def orZeroL : AccelRule := ⟨"or_zero_l", idL .bitOr 0, idL_sound .bitOr 0 evalBinOp_zero_or⟩
def shlZero : AccelRule := ⟨"shl_zero", idR .shl 0, idR_sound .shl 0 evalBinOp_shl_zero⟩
def shrZero : AccelRule := ⟨"shr_zero", idR .shr 0, idR_sound .shr 0 evalBinOp_shr_zero⟩

def mulTwo : AccelRule :=
  ⟨"mul_2_shl", reduceR .mul 2 .shl 1, reduceR_sound .mul 2 .shl 1 evalBinOp_mul_two⟩
def mulFour : AccelRule :=
  ⟨"mul_4_shl", reduceR .mul 4 .shl 2, reduceR_sound .mul 4 .shl 2 evalBinOp_mul_four⟩
def mulEight : AccelRule :=
  ⟨"mul_8_shl", reduceR .mul 8 .shl 3, reduceR_sound .mul 8 .shl 3 evalBinOp_mul_eight⟩
def mulSixteen : AccelRule :=
  ⟨"mul_16_shl", reduceR .mul 16 .shl 4, reduceR_sound .mul 16 .shl 4 evalBinOp_mul_sixteen⟩
def mulThirtyTwo : AccelRule :=
  ⟨"mul_32_shl", reduceR .mul 32 .shl 5, reduceR_sound .mul 32 .shl 5 evalBinOp_mul_thirtytwo⟩
def divTwo : AccelRule :=
  ⟨"div_2_shr", reduceR .div 2 .shr 1, reduceR_sound .div 2 .shr 1 evalBinOp_div_two⟩
def divFour : AccelRule :=
  ⟨"div_4_shr", reduceR .div 4 .shr 2, reduceR_sound .div 4 .shr 2 evalBinOp_div_four⟩
def divEight : AccelRule :=
  ⟨"div_8_shr", reduceR .div 8 .shr 3, reduceR_sound .div 8 .shr 3 evalBinOp_div_eight⟩

def mulZero : AccelRule :=
  ⟨"mul_zero", absorbR .mul 0 0, absorbR_sound .mul 0 0 evalBinOp_mul_zero_absorb⟩
def andZero : AccelRule :=
  ⟨"and_zero", absorbR .bitAnd 0 0, absorbR_sound .bitAnd 0 0 evalBinOp_and_zero_absorb⟩

def addAssoc : AccelRule :=
  ⟨"add_assoc_const", assocR .add (· + ·), assocR_sound .add _ evalBinOp_add_assoc_const⟩
def andAssoc : AccelRule :=
  ⟨"and_assoc_const", assocR .bitAnd (· &&& ·), assocR_sound .bitAnd _ evalBinOp_and_assoc_const⟩
def orAssoc : AccelRule :=
  ⟨"or_assoc_const", assocR .bitOr (· ||| ·), assocR_sound .bitOr _ evalBinOp_or_assoc_const⟩
def xorAssoc : AccelRule :=
  ⟨"xor_assoc_const", assocR .bitXor (· ^^^ ·), assocR_sound .bitXor _ evalBinOp_xor_assoc_const⟩

def andSelf : AccelRule := ⟨"and_self", idem .bitAnd, idem_sound .bitAnd evalBinOp_and_self⟩
def orSelf : AccelRule := ⟨"or_self", idem .bitOr, idem_sound .bitOr evalBinOp_or_self⟩

def foldConst : AccelRule := ⟨"const_fold", constFold, constFold_sound⟩
def selTrue : AccelRule := ⟨"select_true", selectTrue, selectTrue_sound⟩
def selFalse : AccelRule := ⟨"select_false", selectFalse, selectFalse_sound⟩
def selSame : AccelRule := ⟨"select_same", selectSame, selectSame_sound⟩
def fmaUnfuse : AccelRule := ⟨"fma_split", fmaSplit, fmaSplit_sound⟩
def notNotElim : AccelRule := ⟨"not_not", notNot, notNot_sound⟩

/-- Local (top-of-tree) rules, in catalog order. -/
def localCatalog : List AccelRule :=
  [ addZeroR, addZeroL, subZero, mulOneR, mulOneL, divOne, xorZeroR, xorZeroL, orZeroR, orZeroL
  , shlZero, shrZero, mulTwo, mulFour, mulEight, mulSixteen, mulThirtyTwo, divTwo, divFour
  , divEight, mulZero, andZero, addAssoc, andAssoc, orAssoc, xorAssoc, andSelf, orSelf
  , foldConst, selTrue, selFalse, selSame, fmaUnfuse, notNotElim ]

/-- Deep rule: one bottom-up pass of the first matching local rule at every node. -/
def deepLocal : AccelRule :=
  ⟨"deep_local", deep (firstMatch localCatalog),
    deep_sound _ (firstMatch_sound localCatalog)⟩

/-- Deep constant folding only. -/
def deepFold : AccelRule := ⟨"deep_const_fold", deep constFold, deep_sound _ constFold_sound⟩

/-- Trusted accelerator catalog: certificate step `i` names `accelCatalog[i]`. -/
def accelCatalog : List AccelRule := localCatalog ++ [deepLocal, deepFold]

/-- The catalog in the Step 1 `RewriteCert` alphabet. -/
def accelRules : List VerifiedExprRule := accelCatalog.map AccelRule.toVerified

/-- Catalog index of a rule name (`accelCatalog.length` when absent, which the checker rejects). -/
def accelIdx (name : String) : Nat := accelCatalog.findIdx (·.name == name)

/-! ## Strict checker -/

/-- Strict replay: `none` on an out-of-range index or on a named rule that does not fire. -/
def strictSteps (cat : List AccelRule) : List Nat → ScalarExpr → Option ScalarExpr
  | [], e => some e
  | i :: is, e =>
    match cat[i]? with
    | none => none
    | some r =>
      match r.step e with
      | none => none
      | some e' => strictSteps cat is e'

/-- An untrusted accelerator claim: `src` rewrites to `tgt`, justified by `cert`. -/
structure AccelClaim where
  src  : ScalarExpr
  tgt  : ScalarExpr
  cert : RewriteCert
  deriving Repr, BEq, DecidableEq

/-- Strict checker: the certificate replays on `src` with every step firing and reaches `tgt`. -/
def checkClaimIn (cat : List AccelRule) (c : AccelClaim) : Bool :=
  decide (strictSteps cat c.cert.steps c.src = some c.tgt)

/-- Strict checker over the trusted catalog. -/
def checkClaim (c : AccelClaim) : Bool := checkClaimIn accelCatalog c

/-- Fail-closed acceptance: the claimed target when the checker accepts, else the source. -/
def acceptClaim (c : AccelClaim) : ScalarExpr := if checkClaim c then c.tgt else c.src

/-- Fail-closed code lift: rewrite every `letBind` RHS with `c.cert` only when `checkClaim c`
accepts the claim; a rejected claim yields `none`. -/
def applyCheckedClaimCode (c : AccelClaim) (code : LNIRCode) : Option LNIRCode :=
  if checkClaim c then some (applyRewriteCertCode accelRules c.cert code) else none

/-! ## Certified accelerator pass runner (H3.5 Step 3) -/

/-- Untrusted accelerator search: for a scalar site it may propose a target and a certificate. -/
abbrev AccelProposer := ScalarExpr → Option (ScalarExpr × RewriteCert)

/-- Gate one proposal through `checkClaim`. The claim's source is the site itself, never a value
supplied by the proposer; a rejected or absent proposal keeps the site. -/
def gateProposal (p : AccelProposer) (s : ScalarExpr) : ScalarExpr :=
  match p s with
  | some (tgt, cert) => acceptClaim ⟨s, tgt, cert⟩
  | none => s

/-- Certified accelerator pass: gate every scalar `letBind` RHS and every `customScalar` kernel
body, recursing into `ite` branches, `seqFor` loop bodies and all continuations. -/
def runAccelCode (p : AccelProposer) : LNIRCode → LNIRCode
  | .letBind d ty (.scalar s) k => .letBind d ty (.scalar (gateProposal p s)) (runAccelCode p k)
  | .letBind d ty v k => .letBind d ty v (runAccelCode p k)
  | .rawStore pv iv vv ty k => .rawStore pv iv vv ty (runAccelCode p k)
  | .incRef o c k => .incRef o c (runAccelCode p k)
  | .decRef o c k => .decRef o c (runAccelCode p k)
  | .ite c t e => .ite c (runAccelCode p t) (runAccelCode p e)
  | .seqFor iv lv hv av ai aty s k => .seqFor iv lv hv av ai aty (runAccelCode p s) (runAccelCode p k)
  | .parFor o l ins ty (.customScalar iv vs b) k =>
    .parFor o l ins ty (.customScalar iv vs (gateProposal p b)) (runAccelCode p k)
  | .parFor o l ins ty kern k => .parFor o l ins ty kern (runAccelCode p k)
  | .ret v => .ret v
  | .unreachable => .unreachable

end LeanNative.Transform.Accel
