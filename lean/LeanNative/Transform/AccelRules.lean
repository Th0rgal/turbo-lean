import LeanNative.IR.AST
import LeanNative.Proofs.PeepholeProofs

/-!
# H3.5 Step 2: accelerator rewrite-rule matchers

Strict, context-free `ScalarExpr` rewrites that an untrusted accelerator may *name* in a
`RewriteCert`. Each matcher returns `none` when it does not fire, so the strict checker in
`LeanNative.Transform.AccelCatalog` rejects a certificate step that names a rule which does not
apply. Rules come in small parametric families (identity, strength reduction, absorption,
reassociation, folding, branch folding); each family has one local soundness lemma in
`LeanNative.Proofs.H3.AccelRuleSoundness`. No matcher does a joint case split over operators.
-/

namespace LeanNative.Transform.Accel

open LeanNative.IR

/-- View `x op c` with a `UInt64` literal on the right. -/
def viewR : ScalarExpr → Option (BinOp × ScalarExpr × UInt64)
  | .binOp op x (.constU64 c) => some (op, x, c)
  | _ => none

/-- View `c op x` with a `UInt64` literal on the left. -/
def viewL : ScalarExpr → Option (BinOp × UInt64 × ScalarExpr)
  | .binOp op (.constU64 c) x => some (op, c, x)
  | _ => none

/-- `x op c ⟶ x`. -/
def idR (op : BinOp) (c : UInt64) (e : ScalarExpr) : Option ScalarExpr :=
  (viewR e).bind fun (o, x, k) => if o = op ∧ k = c then some x else none

/-- `c op x ⟶ x`. -/
def idL (op : BinOp) (c : UInt64) (e : ScalarExpr) : Option ScalarExpr :=
  (viewL e).bind fun (o, k, x) => if o = op ∧ k = c then some x else none

/-- `x op c ⟶ x op' k` (strength reduction, e.g. `x * 8 ⟶ x <<< 3`). -/
def reduceR (op : BinOp) (c : UInt64) (op' : BinOp) (k : UInt64) (e : ScalarExpr) :
    Option ScalarExpr :=
  (viewR e).bind fun (o, x, j) => if o = op ∧ j = c then some (.binOp op' x (.constU64 k)) else none

/-- `x op c ⟶ r` (absorbing constant, e.g. `x * 0 ⟶ 0`). -/
def absorbR (op : BinOp) (c r : UInt64) (e : ScalarExpr) : Option ScalarExpr :=
  (viewR e).bind fun (o, _, k) => if o = op ∧ k = c then some (.constU64 r) else none

/-- `(x op c₁) op c₂ ⟶ x op (c₁ ⋆ c₂)` (constant reassociation). -/
def assocR (op : BinOp) (comb : UInt64 → UInt64 → UInt64) (e : ScalarExpr) :
    Option ScalarExpr :=
  (viewR e).bind fun (o, y, c₂) =>
    (viewR y).bind fun (o', x, c₁) =>
      if o = op ∧ o' = op then some (.binOp op x (.constU64 (comb c₁ c₂))) else none

/-- `x op x ⟶ x`. -/
def idem (op : BinOp) : ScalarExpr → Option ScalarExpr
  | .binOp o x y => if o = op ∧ x = y then some x else none
  | _ => none

/-- `a op b ⟶ fold(a op b)` on two `UInt64` literals; `none` when the operator does not fold
(e.g. `.sar`, checked 256-bit ops), so the rule is strict. -/
def constFold : ScalarExpr → Option ScalarExpr
  | .binOp op (.constU64 a) (.constU64 b) =>
    let r := LeanNative.Proofs.rewriteConstFoldBinOp op a b
    if r ≠ .binOp op (.constU64 a) (.constU64 b) then some r else none
  | _ => none

/-- `select true t f ⟶ t`. -/
def selectTrue : ScalarExpr → Option ScalarExpr
  | .select c t _ => if c = .constBool true then some t else none
  | _ => none

/-- `select false t f ⟶ f`. -/
def selectFalse : ScalarExpr → Option ScalarExpr
  | .select c _ f => if c = .constBool false then some f else none
  | _ => none

/-- `select c t t ⟶ t`. -/
def selectSame : ScalarExpr → Option ScalarExpr
  | .select _ t f => if t = f then some t else none
  | _ => none

/-- `fma a b c ⟶ a * b + c`. -/
def fmaSplit : ScalarExpr → Option ScalarExpr
  | .fma a b c => some (.binOp .add (.binOp .mul a b) c)
  | _ => none

/-- `~~~(~~~x) ⟶ x`. -/
def notNot : ScalarExpr → Option ScalarExpr
  | .unaryOp o (.unaryOp o' x) => if o = .not ∧ o' = .not then some x else none
  | _ => none

/-- Bottom-up rewrite with `f` at every node (children first, then the node). -/
def deepRewrite (f : ScalarExpr → Option ScalarExpr) : ScalarExpr → ScalarExpr
  | .binOp op a b =>
    let e := ScalarExpr.binOp op (deepRewrite f a) (deepRewrite f b); (f e).getD e
  | .unaryOp op a => let e := ScalarExpr.unaryOp op (deepRewrite f a); (f e).getD e
  | .select c t e =>
    let s := ScalarExpr.select (deepRewrite f c) (deepRewrite f t) (deepRewrite f e); (f s).getD s
  | .fma a b c =>
    let e := ScalarExpr.fma (deepRewrite f a) (deepRewrite f b) (deepRewrite f c); (f e).getD e
  | e => (f e).getD e

/-- Strict deep rule: fires iff `deepRewrite f` changes the expression. -/
def deep (f : ScalarExpr → Option ScalarExpr) (e : ScalarExpr) : Option ScalarExpr :=
  let e' := deepRewrite f e
  if e' = e then none else some e'

end LeanNative.Transform.Accel
