import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.H3.BoxedStruct

/-!
# H3.2-S1b (Slice 21) tests: multi-field polymorphic record boxed rule

Kills quorum mutants M1–M7 (0 `unsafe def`):
- M1: `CheckerOps m` (≥2 relevant fields, `m : Type → Type` bound) is boxed, NOT a hidden closure,
  and lowers via the Stage 1D bridge when only passed/returned without closure projection.
- M2: 1-field wrapper of a function type (`WrapFn α`) stays a hidden closure (both closed and
  under a loose binder) and stays rejected without `allowClosures`.
- M3: single-constructor recursive inductive (`RecBox α`) stays a hidden closure / rejected.
- M4: single-constructor indexed inductive (`IdxBox α n`, `IdxWrap α n`) stays a hidden closure /
  rejected.
- M5: 2-field struct with 1 `Prop` field leaving only 1 relevant field (`PropWrap α`,
  `QuantPropWrap α`, `PredWrap α P`), plus 0-field structs (`ZeroPoly α`, `PUnit`, `Empty`), all
  stay hidden closures / rejected.
- M6: closure-typed field projection of an admitted record (`ops.whnf`) still requires
  `allowClosures` (Stage 1D), while non-closure field projection (`p.n`) lowers without it.
- M7: `defnInfo`/`abbrev` aliases to `Type`/`Prop` (`abbrev Tag := Type`, `abbrev MyProp := Prop`,
  `abbrev MyTyFn := Nat → Type`, `abbrev MyPropPred α := α = α`) and `opaqueInfo` fields are NOT
  counted as relevant, so a 2-field struct combining one such field with a closure stays a hidden
  closure (matching Lean's `hasTrivialImpureStructure?` unboxing it into a closure).
-/

namespace LeanNative.Tests.H3BoxedStructTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR

/-! ### Fixture types (M1–M6) -/

/-- M1: multi-field polymorphic record parameterized by a monad `m : Type → Type`. -/
structure CheckerOps (m : Type → Type) where
  whnf : Nat → m Nat
  isDefEq : Nat → Nat → m Bool

/-- M1: multi-field polymorphic data record parameterized by `α : Type`. -/
structure PolyPages (α : Type) where
  pages : Array (Array α)
  runs : Array Nat
  n : Nat

/-- M2: single-field wrapper of a function type (unboxed by Lean to a closure!). -/
structure WrapFn (α : Type) where
  run : α → α

/-- M3: single-constructor recursive inductive. -/
inductive RecBox (α : Type) where
  | mk (f : α → α) (next : Option (RecBox α))

/-- M4a: single-constructor indexed inductive with 2 fields. -/
inductive IdxBox (α : Type) : Nat → Type where
  | mk (f : α → α) (g : α → α) : IdxBox α 0

/-- M4b: single-constructor indexed inductive with 1 closure field (unboxed by Lean!). -/
inductive IdxWrap (α : Type) : Nat → Type where
  | mk (f : α → α) : IdxWrap α 0

/-- M5a: 2-field struct whose 2nd field is a `Prop` (leaving 1 relevant field -> unboxed!). -/
structure PropWrap (α : Type) where
  run : α → α
  ok : α = α

/-- M5b: 2-field struct whose 2nd field is a universally quantified `Prop`. -/
structure QuantPropWrap (α : Type) where
  run : α → α
  ok : ∀ x : α, x = x

/-- M5c: 2-field struct whose 2nd field uses a `Prop`-valued predicate parameter. -/
structure PredWrap (α : Type) (P : α → Prop) where
  run : α → α
  ok : ∀ x : α, P x

/-- M5d: `Type`-valued polymorphic structure with 0 relevant fields. -/
structure ZeroPoly (α : Type) : Type where
  ok : α = α

/-- M7a: `abbrev` aliasing `Type` (erased by Lean's compiler!). -/
abbrev Tag := Type

/-- M7a: 2-field struct with 1 `Tag` (`Type`) field + 1 closure field -> unboxed by Lean to closure! -/
structure SneakyTag (m : Type → Type) where
  tag : Tag
  f : m Nat → m Nat

/-- M7b: `abbrev` aliasing `Prop` (erased by Lean's compiler!). -/
abbrev MyProp := Prop

/-- M7b: 2-field struct with 1 `MyProp` (`Prop`) field + 1 closure field -> unboxed by Lean! -/
structure SneakyProp (m : Type → Type) where
  p : MyProp
  f : m Nat → m Nat

/-- M7c: `abbrev` aliasing a type former `Nat → Type` (erased by Lean's compiler!). -/
abbrev MyTyFn := Nat → Type

structure SneakyTyFn (m : Type → Type) where
  t : MyTyFn
  f : m Nat → m Nat

/-- M7d: `abbrev` aliasing a `Prop` expression (`α = α`). -/
abbrev MyPropPred (α : Type) := α = α

structure SneakyPropPred (α : Type) where
  h : MyPropPred α
  f : α → α

/-- M7e: `opaque` type alias (fail-closed: opaque definitions are never unfolded or counted). -/
opaque OpaqueTag : Type 1 := Type

structure SneakyOpaque (m : Type → Type) where
  t : OpaqueTag
  f : m Nat → m Nat

/-- M7 positive: `abbrev` aliasing a genuine `Type`-valued inductive (`Nat`) IS counted after unfolding. -/
abbrev NatAlias := Nat

structure GoodAliasOps (m : Type → Type) where
  n : NatAlias
  f : Nat → m Nat

/-! ### Compiled fixture declarations -/

/-- M1 positive: passing and returning `CheckerOps m` (no closure projection). -/
def passCheckerOps (m : Type → Type) (ops : CheckerOps m) (_k : UInt64) : CheckerOps m := ops

/-- M1 positive: non-closure field projection of an admitted polymorphic multi-field record. -/
def pagesCount (α : Type) (p : PolyPages α) : Nat := p.n

/-- M2 negative: single-field closure wrapper must stay rejected without `allowClosures`. -/
def passWrapFn (α : Type) (w : WrapFn α) : WrapFn α := w

/-- M3 negative: recursive single-constructor inductive must stay rejected. -/
def passRecBox (α : Type) (r : RecBox α) : RecBox α := r

/-- M4 negative: indexed single-constructor inductive must stay rejected. -/
def passIdxBox (α : Type) (x : IdxBox α 0) : IdxBox α 0 := x

/-- M4 negative: indexed single-field closure wrapper must stay rejected. -/
def passIdxWrap (α : Type) (x : IdxWrap α 0) : IdxWrap α 0 := x

/-- M5 negative: 2-field struct with 1 `Prop` field (only 1 relevant field) must stay rejected. -/
def passPropWrap (α : Type) (w : PropWrap α) : PropWrap α := w

/-- M5 negative: quantified `Prop` 2nd field must stay rejected. -/
def passQuantPropWrap (α : Type) (w : QuantPropWrap α) : QuantPropWrap α := w

/-- M5 negative: predicate-parameter `Prop` 2nd field must stay rejected. -/
def passPredWrap (α : Type) (P : α → Prop) (w : PredWrap α P) : PredWrap α P := w

/-- M5 negative: 0-relevant-field polymorphic struct must stay rejected. -/
def passZeroPoly (α : Type) (z : ZeroPoly α) : ZeroPoly α := z

/-- M6: closure-typed field projection `ops.whnf` of an admitted `CheckerOps m` record. -/
def projectWhnf (m : Type → Type) (ops : CheckerOps m) : Nat → m Nat := ops.whnf

/-- M6: applying a projected closure field `ops.whnf x` of an admitted `CheckerOps m` record. -/
def callWhnf (m : Type → Type) (ops : CheckerOps m) (x : Nat) : m Nat := ops.whnf x

/-- M7 negatives: aliased-`Type`/`Prop`/opaque 2-field structs must stay rejected. -/
def passSneakyTag (m : Type → Type) (s : SneakyTag m) : SneakyTag m := s
def passSneakyProp (m : Type → Type) (s : SneakyProp m) : SneakyProp m := s
def passSneakyTyFn (m : Type → Type) (s : SneakyTyFn m) : SneakyTyFn m := s
def passSneakyPropPred (α : Type) (s : SneakyPropPred α) : SneakyPropPred α := s
def passSneakyOpaque (m : Type → Type) (s : SneakyOpaque m) : SneakyOpaque m := s

/-- M7 positive: 2-field struct with a genuine `Nat` alias + closure field stays boxed. -/
def passGoodAliasOps (m : Type → Type) (s : GoodAliasOps m) (_k : UInt64) : GoodAliasOps m := s

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3BoxedStructTests: {msg}"

private def sigClass (n : Name) (allowClosures allowBoxed : Bool) : CoreM (Option Bool) := do
  pure (stage1DSignatureClass (← getEnv) .x86_64 (← getConstInfo n).type allowClosures allowBoxed)

private def lower (n : Name) (allowRcAdt : Bool) (allowClosures := false) :
    CoreM (Except String LNIRDecl) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try
    pure (.ok (← ingestImpureDeclViaReal d #[n, n ++ `_redArg] .x86_64 allowRcAdt allowClosures))
  catch e => pure (.error (← e.toMessageData.toString))

/-! ### M1–M5: Direct predicate & compiler `hasTrivialStructure?` checks -/

#eval show CoreM Unit from do
  let env ← getEnv
  -- Confirm agreement with Lean 4's compiler `hasTrivialStructure?` / `hasTrivialImpureStructure?`:
  expect ((← hasTrivialStructure? ``CheckerOps).isNone) "Lean never unboxes CheckerOps"
  expect ((← hasTrivialImpureStructure? ``CheckerOps).isNone) "Lean impure never unboxes CheckerOps"
  expect ((← hasTrivialStructure? ``PolyPages).isNone) "Lean never unboxes PolyPages"
  expect ((← hasTrivialStructure? ``WrapFn).isSome) "Lean unboxes 1-field WrapFn"
  expect ((← hasTrivialStructure? ``PropWrap).isSome) "Lean unboxes 2-field PropWrap (1 Prop)"
  expect ((← hasTrivialStructure? ``QuantPropWrap).isSome) "Lean unboxes QuantPropWrap (1 ∀ Prop)"
  expect ((← hasTrivialStructure? ``PredWrap).isSome) "Lean unboxes PredWrap (1 P Prop)"
  expect ((← hasTrivialStructure? ``IdxWrap).isSome) "Lean unboxes indexed 1-field IdxWrap"
  expect ((← hasTrivialImpureStructure? ``SneakyTag).isSome) "M7: Lean unboxes SneakyTag (Tag := Type)"
  expect ((← hasTrivialImpureStructure? ``SneakyProp).isSome) "M7: Lean unboxes SneakyProp (MyProp := Prop)"
  expect ((← hasTrivialImpureStructure? ``SneakyTyFn).isSome) "M7: Lean unboxes SneakyTyFn (Nat → Type)"
  expect ((← hasTrivialImpureStructure? ``SneakyPropPred).isSome) "M7: Lean unboxes SneakyPropPred (α = α)"
  expect ((← hasTrivialImpureStructure? ``GoodAliasOps).isNone) "M7+: Lean never unboxes GoodAliasOps"

  -- M1: CheckerOps #0 and PolyPages #0 are boxed, NOT hidden closures.
  let opsLoose := mkApp (mkConst ``CheckerOps) (.bvar 0)
  let pagesLoose := mkApp (mkConst ``PolyPages) (.bvar 0)
  expect (!isHiddenClosureTypeExpr env opsLoose) "M1: CheckerOps #0 is not a hidden closure"
  expect (isBoxedSigSlotExpr env opsLoose) "M1: CheckerOps #0 is a boxed sig slot"
  expect (!isHiddenClosureTypeExpr env pagesLoose) "M1: PolyPages #0 is not a hidden closure"
  expect (isBoxedSigSlotExpr env pagesLoose) "M1: PolyPages #0 is a boxed sig slot"

  -- M2: 1-field closure wrapper stays a hidden closure (both closed and under loose bvar).
  let wrapLoose := mkApp (mkConst ``WrapFn) (.bvar 0)
  let wrapClosed := mkApp (mkConst ``WrapFn) (mkConst ``Nat)
  expect (isHiddenClosureTypeExpr env wrapLoose) "M2: WrapFn #0 stays a hidden closure"
  expect (!isBoxedSigSlotExpr env wrapLoose) "M2: WrapFn #0 is not boxed"
  expect (isHiddenClosureTypeExpr env wrapClosed) "M2: WrapFn Nat stays a hidden closure"
  expect (!isBoxedSigSlotExpr env wrapClosed) "M2: WrapFn Nat is not boxed"

  -- M3: single-constructor recursive inductive stays a hidden closure.
  let recLoose := mkApp (mkConst ``RecBox) (.bvar 0)
  let recClosed := mkApp (mkConst ``RecBox) (mkConst ``Nat)
  expect (isHiddenClosureTypeExpr env recLoose) "M3: RecBox #0 stays a hidden closure"
  expect (!isBoxedSigSlotExpr env recLoose) "M3: RecBox #0 is not boxed"
  expect (isHiddenClosureTypeExpr env recClosed) "M3: RecBox Nat stays a hidden closure"
  expect (!isBoxedSigSlotExpr env recClosed) "M3: RecBox Nat is not boxed"

  -- M4: single-constructor indexed inductives stay hidden closures.
  let idxLoose := mkApp2 (mkConst ``IdxBox) (.bvar 0) (mkNatLit 0)
  let idxWrapLoose := mkApp2 (mkConst ``IdxWrap) (.bvar 0) (mkNatLit 0)
  let idxWrapClosed := mkApp2 (mkConst ``IdxWrap) (mkConst ``Nat) (mkNatLit 0)
  expect (isHiddenClosureTypeExpr env idxLoose) "M4: IdxBox #0 0 stays a hidden closure"
  expect (!isBoxedSigSlotExpr env idxLoose) "M4: IdxBox #0 0 is not boxed"
  expect (isHiddenClosureTypeExpr env idxWrapLoose) "M4: IdxWrap #0 0 stays a hidden closure"
  expect (isHiddenClosureTypeExpr env idxWrapClosed) "M4: IdxWrap Nat 0 stays a hidden closure"

  -- M5: 2-field structs with 1 Prop field, plus 0-field PUnit / Empty / ZeroPoly, stay hidden closures.
  let propWrapLoose := mkApp (mkConst ``PropWrap) (.bvar 0)
  let quantWrapLoose := mkApp (mkConst ``QuantPropWrap) (.bvar 0)
  let predWrapLoose := mkApp2 (mkConst ``PredWrap) (.bvar 1) (.bvar 0)
  let zeroPolyLoose := mkApp (mkConst ``ZeroPoly) (.bvar 0)
  expect (isHiddenClosureTypeExpr env propWrapLoose) "M5: PropWrap #0 stays a hidden closure"
  expect (!isBoxedSigSlotExpr env propWrapLoose) "M5: PropWrap #0 is not boxed"
  expect (isHiddenClosureTypeExpr env quantWrapLoose) "M5: QuantPropWrap #0 stays a hidden closure"
  expect (!isBoxedSigSlotExpr env quantWrapLoose) "M5: QuantPropWrap #0 is not boxed"
  expect (isHiddenClosureTypeExpr env predWrapLoose) "M5: PredWrap #1 #0 stays a hidden closure"
  expect (!isBoxedSigSlotExpr env predWrapLoose) "M5: PredWrap #1 #0 is not boxed"
  expect (isHiddenClosureTypeExpr env zeroPolyLoose) "M5: ZeroPoly #0 stays a hidden closure"
  expect (!isBoxedSigSlotExpr env zeroPolyLoose) "M5: ZeroPoly #0 is not boxed"
  expect (isHiddenClosureTypeExpr env (mkConst ``PUnit [1])) "M5: PUnit stays fail-closed"
  expect (!isBoxedSigSlotExpr env (mkConst ``PUnit [1])) "M5: PUnit is not boxed"
  expect (isHiddenClosureTypeExpr env (mkConst ``Empty)) "M5: Empty stays fail-closed"
  expect (!isBoxedSigSlotExpr env (mkConst ``Empty)) "M5: Empty is not boxed"

  -- Unchanged edge cases: defs unfolding to ∀, bound head `m α`, fuel exhaustion.
  expect (isHiddenClosureTypeExpr env (mkApp (mkConst ``IO) (mkConst ``Nat))) "IO Nat stays closure"
  expect (isHiddenClosureTypeExpr env (mkApp (.bvar 0) (mkConst ``Nat))) "m Nat stays closure"
  expect (isHiddenClosureTypeExprAux env 0 opsLoose) "fuel=0 stays fail-closed"

  -- M7: `defnInfo` aliases to `Type`/`Prop`/type-formers and `opaqueInfo` fields stay hidden closures!
  for (label, expr) in [
    ("SneakyTag", mkApp (mkConst ``SneakyTag) (.bvar 0)),
    ("SneakyProp", mkApp (mkConst ``SneakyProp) (.bvar 0)),
    ("SneakyTyFn", mkApp (mkConst ``SneakyTyFn) (.bvar 0)),
    ("SneakyPropPred", mkApp (mkConst ``SneakyPropPred) (.bvar 0)),
    ("SneakyOpaque", mkApp (mkConst ``SneakyOpaque) (.bvar 0))
  ] do
    expect (isHiddenClosureTypeExpr env expr) s!"M7: {label} #0 must stay a hidden closure"
    expect (!isBoxedSigSlotExpr env expr) s!"M7: {label} #0 must NOT be a boxed sig slot"
  let goodAliasLoose := mkApp (mkConst ``GoodAliasOps) (.bvar 0)
  expect (!isHiddenClosureTypeExpr env goodAliasLoose) "M7+: GoodAliasOps #0 is boxed, not a closure"
  expect (isBoxedSigSlotExpr env goodAliasLoose) "M7+: GoodAliasOps #0 is a boxed sig slot"

/-! ### M1–M6: Signature classification & real LCNF bridge lowering checks -/

#eval show CoreM Unit from do
  -- M1: passCheckerOps and pagesCount qualify with allowBoxed and lower without allowClosures!
  expect ((← sigClass ``passCheckerOps false true) == some true) "M1: passCheckerOps qualifies with allowBoxed"
  expect ((← sigClass ``passCheckerOps false false) == none) "M1: passCheckerOps stays off without allowBoxed"
  match ← lower ``passCheckerOps true false with
  | .ok d =>
    expect (d.retTy == .objPtr || d.retTy == .taggedPtr) s!"M1: passCheckerOps returns boxed: {reprStr d.retTy}"
  | .error m => throwError "M1: passCheckerOps rejected under Stage 1D: {m}"

  expect ((← sigClass ``pagesCount false true) == some true) "M1: pagesCount qualifies with allowBoxed"
  match ← lower ``pagesCount true false with
  | .ok _ => pure ()
  | .error m => throwError "M1: pagesCount rejected under Stage 1D: {m}"

  -- M2–M5, M7: all negative fixtures must stay rejected by both signature classification and bridge!
  for n in [``passWrapFn, ``passRecBox, ``passIdxBox, ``passIdxWrap,
            ``passPropWrap, ``passQuantPropWrap, ``passPredWrap, ``passZeroPoly,
            ``passSneakyTag, ``passSneakyProp, ``passSneakyTyFn,
            ``passSneakyPropPred, ``passSneakyOpaque] do
    expect ((← sigClass n false true) == none) s!"{n} must stay rejected without allowClosures"
    match ← lower n true false with
    | .ok _ => throwError "{n} must stay rejected by ingestImpureDeclViaReal (allowClosures=false)"
    | .error _ => pure ()

  -- M7 positive: `passGoodAliasOps` qualifies with allowBoxed and lowers without allowClosures.
  expect ((← sigClass ``passGoodAliasOps false true) == some true)
    "M7+: passGoodAliasOps qualifies with allowBoxed"
  match ← lower ``passGoodAliasOps true false with
  | .ok _ => pure ()
  | .error m => throwError "M7+: passGoodAliasOps rejected under Stage 1D: {m}"

  -- M6: closure-typed field projection of an admitted record still requires `allowClosures`!
  expect ((← sigClass ``projectWhnf false true) == none)
    "M6: projectWhnf return `Nat → m Nat` must fail without allowClosures"
  expect ((← sigClass ``callWhnf false true) == none)
    "M6: callWhnf return `m Nat` must fail without allowClosures"
  match ← lower ``projectWhnf true false with
  | .ok _ => throwError "M6: projectWhnf must stay rejected when allowClosures=false"
  | .error _ => pure ()
  match ← lower ``callWhnf true false with
  | .ok _ => throwError "M6: callWhnf must stay rejected when allowClosures=false"
  | .error _ => pure ()

end LeanNative.Tests.H3BoxedStructTests
