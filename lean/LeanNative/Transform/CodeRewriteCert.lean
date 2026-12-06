import LeanNative.IR.Types
import LeanNative.IR.AST
import LeanNative.Semantics.Refinement

/-!
# H3.5-P1a (Phase 3 Slice 1): Certified Code-Level `CodeRewriteCert`

Implements a certificate-carrying code-level optimization pass for `LNIRCode`:
- **`CodeRule`**: strictly the 3 `CodeRefines`-provable rules under exact `HeapState` equality:
  1. `incMerge`: `incRef v c1 (incRef v c2 k) ⟶ incRef v (c1 + c2) k` (same variable `v`)
  2. `immElide`: inside `letBind v ty rhs body` where `isStaticImmBinding ty rhs = true`
     (fieldless `allocCtor tag [] []` or narrow immediate scalar binding — NEVER `boxScalar`,
     NEVER `objPtr` params, NEVER `.call` results), drop unshadowed `incRef v` / `decRef v`
  3. `ctorProjFwd`: inside `letBind c ty (.allocCtor tag objs scalars) body`, forward unshadowed
     `ctorGetObj c idx` / `ctorGetScalar c idx _` to `.scalar (.var fv)` before any rebind of
     `c`/`fv`, `decRef c`, mutating ctor call (`oset`/`sset`/`setTag`/`del_obj`), or unknown call
- **`CodeRewriteCert`**: steps ONLY (`List (List Nat × Nat)` = `(path, ruleId)` pairs), NEVER a
  target program!
- **`replayCodeCert`**: replays every step through its exact verified rule & side-condition checker,
  returning `none` (fail-closed) on any out-of-range rule index, invalid path, or failed side
  condition.
- **`codeRewriteCertPassWith`**: runs an untrusted proposer, replays its emitted `CodeRewriteCert`
  via `replayCodeCert`, checks exact equality against the proposed output, and falls back to `src`
  fail-closed on any discrepancy.
-/

namespace LeanNative.Transform.CodeRewriteCert

open LeanNative.IR
open LeanNative.Semantics

/-- Closed rule alphabet for H3.5-P1a/P1b certified `LNIRCode` rewrites. -/
inductive CodeRule where
  | incMerge
  | immElide
  | ctorProjFwd
  | pairCancel
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Path from root `LNIRCode` to a target sub-block (`0` = primary child / `then` / loop body,
    `1` = `else` / `seqFor` continuation). -/
abbrev CodePath := List Nat

/-- Certificate step: `(path, ruleId)` — steps ONLY, never a target program. -/
abbrev CodeRewriteStep := CodePath × Nat

/-- Code-level rewrite certificate: an ordered list of `(path, ruleId)` steps. -/
abbrev CodeRewriteCert := List CodeRewriteStep

/-- A kernel-verified single-site `LNIRCode` rewrite rule carrying its exact `CodeRefines` proof. -/
structure VerifiedCodeRule where
  rule  : CodeRule
  name  : String
  apply : LNIRCode → Option LNIRCode
  sound : ∀ c c', apply c = some c' → CodeRefines c c'

/-! ## Rule 0: `incMerge` — merge adjacent `incRef` on the same variable -/

/-- `incMerge`: `incRef v c1 (incRef v c2 k) ⟶ incRef v (c1 + c2) k` (same variable `v`). -/
def applyIncMerge : LNIRCode → Option LNIRCode
  | .incRef v c1 (.incRef w c2 k) =>
    if v == w then some (.incRef v (c1 + c2) k) else none
  | _ => none

/-! ## Rule 1: `immElide` — static-binding immediate RC elision -/

/-- Narrow immediate `LNIRType`s whose runtime representation in both `Eval.lean` and `lean.h` is
    always a non-owning immediate scalar (never heap-allocated, never `u64`/`usize`/`f64` boxes). -/
def isNarrowImmType : LNIRType → Bool
  | .i1 | .i8 | .i16 | .i32 | .unit => true
  | _ => false

/-- `ScalarExpr` forms whose `evalScalarExpr` output is syntactically guaranteed to be a non-heap
    immediate (`Val.bool` / `Val.u64` / `Val.u256`), never passing through an arbitrary `Val` from
    `env` (excludes `.var`, `.select`, and identity-passthrough ops like `+ 0` / `* 1`). -/
def isPureImmScalarExpr : ScalarExpr → Bool
  | .constU64 _ | .constBool _ | .unaryOp _ _ => true
  | .binOp .eq _ _ | .binOp .lt _ _ | .binOp .le _ _ => true
  | _ => false

/-- Static-binding immediate-value predicate (H3.5-P1a, M4-safe):
    - fieldless constructor `allocCtor tag [] []` (immediate `lean_box(tag)` in both `Eval` and `lean.h`),
    - pure immediate `ScalarExpr` bound at a narrow immediate type (`i1`/`i8`/`i16`/`i32`/`unit`),
    - `isExclusive _` bound at a narrow immediate type (`Bool`).
    NEVER admits `boxScalar _ .u64`/`.usize`/`.f64`, `objPtr` parameters, or `.call` results! -/
def isStaticImmBinding (ty : LNIRType) : LNIRExpr → Bool
  | .allocCtor _ [] [] => true
  | .scalar se => isNarrowImmType ty && isPureImmScalarExpr se
  | .isExclusive _ => isNarrowImmType ty
  | _ => false

/-- Elide all unshadowed `incRef v` / `decRef v` instructions inside `code`, returning `(code', changed)`. -/
def elideImmRcIn (v : VarId) : LNIRCode → LNIRCode × Bool
  | .incRef w c k =>
    let (k', ch) := elideImmRcIn v k
    if w == v then (k', true) else (.incRef w c k', ch)
  | .decRef w c k =>
    let (k', ch) := elideImmRcIn v k
    if w == v then (k', true) else (.decRef w c k', ch)
  | .letBind dst ty rhs k =>
    if dst == v then (.letBind dst ty rhs k, false)
    else
      let (k', ch) := elideImmRcIn v k
      (.letBind dst ty rhs k', ch)
  | .rawStore p i val ety k =>
    let (k', ch) := elideImmRcIn v k
    (.rawStore p i val ety k', ch)
  | .ite c t e =>
    let (t', ch1) := elideImmRcIn v t
    let (e', ch2) := elideImmRcIn v e
    (.ite c t' e', ch1 || ch2)
  | .seqFor idx lo hi acc ini ty body k =>
    let (body', ch1) :=
      if idx == v || acc == v then (body, false) else elideImmRcIn v body
    let (k', ch2) :=
      if acc == v then (k, false) else elideImmRcIn v k
    (.seqFor idx lo hi acc ini ty body' k', ch1 || ch2)
  | .parFor out len ins ety kern k =>
    if out == v then (.parFor out len ins ety kern k, false)
    else
      let (k', ch) := elideImmRcIn v k
      (.parFor out len ins ety kern k', ch)
  | .ret x => (.ret x, false)
  | .unreachable => (.unreachable, false)

/-- `immElide`: at `letBind v ty rhs body` with `isStaticImmBinding ty rhs = true`, drop all
    unshadowed `incRef v` / `decRef v` in `body` (failing closed with `none` if none fire). -/
def applyImmElide : LNIRCode → Option LNIRCode
  | .letBind v ty rhs body =>
    if isStaticImmBinding ty rhs then
      let (body', changed) := elideImmRcIn v body
      if changed then some (.letBind v ty rhs body') else none
    else none
  | _ => none

/-! ## Rule 2: `ctorProjFwd` — forward projections of a freshly allocated constructor -/

/-- Whether `e` is guaranteed not to mutate or free any existing `HeapObj` in `HeapState`.
    Explicitly returns `false` on `lean_native_ctor_set`, `lean_native_ctor_set_scalar`,
    `lean_native_ctor_set_tag`, `lean_native_del_obj`, and ALL non-builtin `.call`s. -/
def isReadOnlyForCtorFwd : LNIRExpr → Bool
  | .call fnName _ _ isExt =>
    !isExt &&
      (fnName == "lean_native_box_u64" ||
       fnName == "lean_native_unbox_u64" ||
       fnName == "lean_native_ensure_exclusive" ||
       fnName == "lean_native_sarray_len" ||
       fnName == "lean_mark_mt" ||
       fnName == "lean_native_ctor_tag" ||
       fnName == "lean_native_dec_box")
  | _ => true

/-- Single-expression projection forwarding step for `ctorProjFwd`. -/
def fwdCtorProjRhs (c : VarId) (objs scalars shadowed : List VarId) (rhs : LNIRExpr) :
    LNIRExpr × Bool :=
  match rhs with
  | .ctorGetObj cv idx =>
    if cv == c then
      match objs[idx]? with
      | some fv => if shadowed.contains fv then (rhs, false) else (.scalar (.var fv), true)
      | none => (rhs, false)
    else (rhs, false)
  | .ctorGetScalar cv idx _ =>
    if cv == c then
      match scalars[idx]? with
      | some fv => if shadowed.contains fv then (rhs, false) else (.scalar (.var fv), true)
      | none => (rhs, false)
    else (rhs, false)
  | _ => (rhs, false)

/-- Forward unshadowed `ctorGetObj c idx` / `ctorGetScalar c idx _` inside `code` to `.scalar (.var fv)`,
    tracking `shadowed` variables (rebound since the `allocCtor` site) and stopping cleanly at any
    rebind of `c`, `decRef c`, mutating/unknown `.call`, or loop. -/
def fwdCtorProjIn (c : VarId) (objs scalars shadowed : List VarId) : LNIRCode → LNIRCode × Bool
  | .letBind dst ty rhs k =>
    let (rhs', fwdHere) := fwdCtorProjRhs c objs scalars shadowed rhs
    if dst == c || !isReadOnlyForCtorFwd rhs then
      (.letBind dst ty rhs' k, fwdHere)
    else
      let (k', ch) := fwdCtorProjIn c objs scalars (dst :: shadowed) k
      (.letBind dst ty rhs' k', fwdHere || ch)
  | .incRef w cnt k =>
    let (k', ch) := fwdCtorProjIn c objs scalars shadowed k
    (.incRef w cnt k', ch)
  | .decRef w cnt k =>
    if w == c then (.decRef w cnt k, false)
    else
      let (k', ch) := fwdCtorProjIn c objs scalars shadowed k
      (.decRef w cnt k', ch)
  | .rawStore p i val ety k =>
    let (k', ch) := fwdCtorProjIn c objs scalars shadowed k
    (.rawStore p i val ety k', ch)
  | .ite cond t e =>
    let (t', ch1) := fwdCtorProjIn c objs scalars shadowed t
    let (e', ch2) := fwdCtorProjIn c objs scalars shadowed e
    (.ite cond t' e', ch1 || ch2)
  | .seqFor idx lo hi acc ini ty body k =>
    (.seqFor idx lo hi acc ini ty body k, false)
  | .parFor out len ins ety kern k =>
    (.parFor out len ins ety kern k, false)
  | .ret x => (.ret x, false)
  | .unreachable => (.unreachable, false)

/-- `ctorProjFwd`: at `letBind c ty (.allocCtor tag objs scalars) body` (non-fieldless), forward
    valid unshadowed `ctorGetObj c idx` / `ctorGetScalar c idx _` reads before any mutation/rebind
    (failing closed with `none` if none fire). -/
def applyCtorProjFwd : LNIRCode → Option LNIRCode
  | .letBind c ty (.allocCtor tag objs scalars) body =>
    if objs.isEmpty && scalars.isEmpty then none
    else
      let (body', changed) := fwdCtorProjIn c objs scalars [c] body
      if changed then some (.letBind c ty (.allocCtor tag objs scalars) body') else none
  | _ => none

/-! ## Rule 3: `pairCancel` — certified `incRef v c1 (W (decRef v c2 k))` cancellation -/

/-- Strictly RC-oblivious / read-only `LNIRExpr` forms permitted inside the `pairCancel` window `W`.
    Explicitly rejects `isExclusive`, `sarrayEnsureExclusive`, `sarrayDataPtr`, `sarraySet`,
    `storageStore`, and ALL `.call` expressions (any of which can observe refcounts, mutate heap
    objects/buffers, or invoke arbitrary external/callee code). -/
def isSafeRcPairWindowExpr : LNIRExpr → Bool
  | .scalar _
  | .constU256 _
  | .mulDivDown _ _ _
  | .mulDivUp _ _ _
  | .sarrayLen _
  | .sarrayGet _ _ _
  | .rawLoad _ _ _
  | .storageLoad _ _
  | .allocCtor _ _ _
  | .ctorGetObj _ _
  | .ctorGetScalar _ _ _
  | .boxScalar _ _
  | .unboxScalar _ _
  | .mkTuple _
  | .projTuple _ _ => true
  | .isExclusive _
  | .sarrayEnsureExclusive _ _
  | .sarrayDataPtr _ _
  | .sarraySet _ _ _ _
  | .storageStore _ _ _
  | .call _ _ _ _ => false

/-- Walk a strictly safe window `W` starting after `incRef v c1` to locate the first matching
    `decRef v c2 k` (`0 < c2 ≤ c1`). Permits only:
    - `letBind dst ty rhs k` with `dst ≠ v` and `isSafeRcPairWindowExpr rhs = true`, and
    - `incRef w c' k` with `w ≠ v`.
    Fails closed (`none`) on ANY other `decRef y` (could alias `v` and trigger deallocation!),
    any rebind of `v`, any unsafe expression (`isExclusive`, `sarrayEnsureExclusive`, `.call`, …),
    or any control-flow/store node (`rawStore`, `ite`, `seqFor`, `parFor`, `ret`, `unreachable`). -/
def cancelDecInWindow (v : VarId) (c1 : Nat) : LNIRCode → Option (LNIRCode × Nat)
  | .decRef w c2 k =>
    if w == v && c2 > 0 && c2 ≤ c1 then some (k, c2) else none
  | .letBind dst ty rhs k =>
    if dst == v || !isSafeRcPairWindowExpr rhs then none
    else
      match cancelDecInWindow v c1 k with
      | none => none
      | some (k', c2) => some (.letBind dst ty rhs k', c2)
  | .incRef w cnt k =>
    if w == v then none
    else
      match cancelDecInWindow v c1 k with
      | none => none
      | some (k', c2) => some (.incRef w cnt k', c2)
  | .rawStore _ _ _ _ _ => none
  | .ite _ _ _ => none
  | .seqFor _ _ _ _ _ _ _ _ => none
  | .parFor _ _ _ _ _ _ => none
  | .ret _ => none
  | .unreachable => none

/-- `pairCancel` (H3.5-P1b): cancel a balanced or partial `incRef v c1 (W (decRef v c2 k))` pair
    across a strictly RC-oblivious window `W` (`0 < c2 ≤ c1`), dropping both when `c1 == c2` or
    retaining `incRef v (c1 - c2)` when `c1 > c2`. Proved sound under `CodeRefinesRc`
    (`HeapState.RcEquiv` / `HeapRcSim`) in `RcPairCancelSoundness.lean`. -/
def applyPairCancel : LNIRCode → Option LNIRCode
  | .incRef v c1 body =>
    if c1 == 0 then none
    else
      match cancelDecInWindow v c1 body with
      | none => none
      | some (body', c2) =>
        if c1 == c2 then some body'
        else some (.incRef v (c1 - c2) body')
  | _ => none

/-- Dispatch a `CodeRule` to its exact side-condition-checked single-site rewriter. -/
def applyCodeRule : CodeRule → LNIRCode → Option LNIRCode
  | .incMerge => applyIncMerge
  | .immElide => applyImmElide
  | .ctorProjFwd => applyCtorProjFwd
  | .pairCancel => applyPairCancel

/-- Canonical H3.5-P1a rule catalog order under exact `CodeRefines` (`0 = incMerge`, `1 = immElide`,
    `2 = ctorProjFwd`). -/
def defaultCodeRuleCatalog : List CodeRule :=
  [.incMerge, .immElide, .ctorProjFwd]

/-- Extended H3.5-P1b rule catalog order under `CodeRefinesRc` (`0 = incMerge`, `1 = immElide`,
    `2 = ctorProjFwd`, `3 = pairCancel`). -/
def defaultCodeRuleCatalogRc : List CodeRule :=
  [.incMerge, .immElide, .ctorProjFwd, .pairCancel]

/-! ## Path Navigation & Certificate Replay -/

/-- Apply a single-site rewriter `f` at `path` inside `code`, failing closed (`none`) if the path
    does not match the tree structure or `f` returns `none`. -/
def applyAtPath : CodePath → (LNIRCode → Option LNIRCode) → LNIRCode → Option LNIRCode
  | [], f, code => f code
  | 0 :: rest, f, .letBind d ty rhs k =>
    (applyAtPath rest f k).map (.letBind d ty rhs)
  | 0 :: rest, f, .rawStore p i v ety k =>
    (applyAtPath rest f k).map (.rawStore p i v ety)
  | 0 :: rest, f, .incRef v c k =>
    (applyAtPath rest f k).map (.incRef v c)
  | 0 :: rest, f, .decRef v c k =>
    (applyAtPath rest f k).map (.decRef v c)
  | 0 :: rest, f, .ite c t e =>
    (applyAtPath rest f t).map (fun t' => .ite c t' e)
  | 1 :: rest, f, .ite c t e =>
    (applyAtPath rest f e).map (fun e' => .ite c t e')
  | 0 :: rest, f, .seqFor idx lo hi acc ini ty body k =>
    (applyAtPath rest f body).map (fun b' => .seqFor idx lo hi acc ini ty b' k)
  | 1 :: rest, f, .seqFor idx lo hi acc ini ty body k =>
    (applyAtPath rest f k).map (fun k' => .seqFor idx lo hi acc ini ty body k')
  | 0 :: rest, f, .parFor out len ins ety kern k =>
    (applyAtPath rest f k).map (.parFor out len ins ety kern)
  | _ :: _, _, _ => none

/-- Replay a `CodeRewriteCert` (`List (CodePath × Nat)`) step by step against `rules : List VerifiedCodeRule`.
    Every step re-runs `rule.apply` at `path`; any out-of-range rule index, invalid path, or failed
    side condition returns `none` immediately (fail-closed). -/
def replayCodeCert (rules : List VerifiedCodeRule) : CodeRewriteCert → LNIRCode → Option LNIRCode
  | [], code => some code
  | (path, ruleId) :: rest, code =>
    match rules[ruleId]? with
    | none => none
    | some r =>
      match applyAtPath path r.apply code with
      | none => none
      | some code' => replayCodeCert rules rest code'

/-- Pure executable replay against a `List CodeRule` catalog (matches `replayCodeCert` on verified rules). -/
def replayCodeCertCatalog (cat : List CodeRule) : CodeRewriteCert → LNIRCode → Option LNIRCode
  | [], code => some code
  | (path, ruleId) :: rest, code =>
    match cat[ruleId]? with
    | none => none
    | some r =>
      match applyAtPath path (applyCodeRule r) code with
      | none => none
      | some code' => replayCodeCertCatalog cat rest code'

/-! ## Untrusted Proposer & Certified Pass Driver -/

/-- Untrusted bottom-up proposer collecting `(path, ruleId)` steps for `defaultCodeRuleCatalog`.
    The proposer is completely untrusted: its output is only accepted if `replayCodeCert` replays
    the certificate from `src` to the exact proposed `LNIRCode`. -/
def proposeStepsAt (pathRev : CodePath) (code : LNIRCode) : LNIRCode × CodeRewriteCert :=
  -- Step 1: recurse into children first (so inner merges/elisions happen cleanly)
  let (c1, childCert) := match code with
    | .letBind d ty rhs k =>
      let (k', cert) := proposeStepsAt (0 :: pathRev) k
      (.letBind d ty rhs k', cert)
    | .rawStore p i v ety k =>
      let (k', cert) := proposeStepsAt (0 :: pathRev) k
      (.rawStore p i v ety k', cert)
    | .incRef v cnt k =>
      let (k', cert) := proposeStepsAt (0 :: pathRev) k
      (.incRef v cnt k', cert)
    | .decRef v cnt k =>
      let (k', cert) := proposeStepsAt (0 :: pathRev) k
      (.decRef v cnt k', cert)
    | .ite cond t e =>
      let (t', certT) := proposeStepsAt (0 :: pathRev) t
      let (e', certE) := proposeStepsAt (1 :: pathRev) e
      (.ite cond t' e', certT ++ certE)
    | .seqFor idx lo hi acc ini ty body k =>
      let (b', certB) := proposeStepsAt (0 :: pathRev) body
      let (k', certK) := proposeStepsAt (1 :: pathRev) k
      (.seqFor idx lo hi acc ini ty b' k', certB ++ certK)
    | .parFor out len ins ety kern k =>
      let (k', cert) := proposeStepsAt (0 :: pathRev) k
      (.parFor out len ins ety kern k', cert)
    | .ret x => (.ret x, [])
    | .unreachable => (.unreachable, [])
  -- Step 2: try each rule in catalog order at this node (`pathRev.reverse`)
  let p := pathRev.reverse
  let (c2, s0) := match applyIncMerge c1 with
    | some c' => (c', [(p, 0)])
    | none => (c1, [])
  let (c3, s1) := match applyImmElide c2 with
    | some c' => (c', [(p, 1)])
    | none => (c2, [])
  let (c4, s2) := match applyCtorProjFwd c3 with
    | some c' => (c', [(p, 2)])
    | none => (c3, [])
  (c4, childCert ++ s0 ++ s1 ++ s2)

/-- Untrusted top-level proposer: returns `(proposedCode, cert)` for `src`. -/
def proposeCodeRewrite (src : LNIRCode) : LNIRCode × CodeRewriteCert :=
  proposeStepsAt [] src

/-- Check an untrusted proposal `(proposed, cert)` against `rules` by replaying `cert` from `src`
    and requiring exact equality with `proposed` (using `BEq` / `DecidableEq` on `LNIRCode`). -/
def checkCodeProposal (rules : List VerifiedCodeRule) (src proposed : LNIRCode)
    (cert : CodeRewriteCert) : Bool :=
  match replayCodeCert rules cert src with
  | some replayed => replayed == proposed
  | none => false

/-- Certified pass driver: runs an arbitrary (untrusted) `proposer`, verifies the emitted
    `CodeRewriteCert` via `replayCodeCert` and equality check against `proposed`, and returns
    `(proposed, some cert)` ONLY when verified; otherwise returns `(src, none)` fail-closed! -/
def codeRewriteCertPassWith (rules : List VerifiedCodeRule)
    (proposer : LNIRCode → LNIRCode × CodeRewriteCert) (src : LNIRCode) :
    LNIRCode × Option CodeRewriteCert :=
  let (proposed, cert) := proposer src
  match replayCodeCert rules cert src with
  | some replayed =>
    if replayed == proposed then (replayed, some cert) else (src, none)
  | none => (src, none)

/-- Pure catalog-based check for runtime/CLI measurement (uses `defaultCodeRuleCatalog`). -/
def runCodeRewriteCertCatalog (src : LNIRCode) : LNIRCode × CodeRewriteCert :=
  let (proposed, cert) := proposeCodeRewrite src
  match replayCodeCertCatalog defaultCodeRuleCatalog cert src with
  | some replayed =>
    if replayed == proposed then (replayed, cert) else (src, [])
  | none => (src, [])

/-- Count firing sites per rule (`incMerge`, `immElide`, `ctorProjFwd`) in a verified certificate. -/
def countCertRuleFirings (cert : CodeRewriteCert) : Nat × Nat × Nat :=
  cert.foldl (fun (n0, n1, n2) (_, rid) =>
    match rid with
    | 0 => (n0 + 1, n1, n2)
    | 1 => (n0, n1 + 1, n2)
    | 2 => (n0, n1, n2 + 1)
    | _ => (n0, n1, n2)) (0, 0, 0)

/-- Untrusted bottom-up proposer collecting `(path, ruleId)` steps for `defaultCodeRuleCatalogRc`
    (rules `0 = incMerge`, `1 = immElide`, `2 = ctorProjFwd`, `3 = pairCancel`). -/
def proposeStepsRcAt (pathRev : CodePath) (code : LNIRCode) : LNIRCode × CodeRewriteCert :=
  let (c1, childCert) := match code with
    | .letBind d ty rhs k =>
      let (k', cert) := proposeStepsRcAt (0 :: pathRev) k
      (.letBind d ty rhs k', cert)
    | .rawStore p i v ety k =>
      let (k', cert) := proposeStepsRcAt (0 :: pathRev) k
      (.rawStore p i v ety k', cert)
    | .incRef v cnt k =>
      let (k', cert) := proposeStepsRcAt (0 :: pathRev) k
      (.incRef v cnt k', cert)
    | .decRef v cnt k =>
      let (k', cert) := proposeStepsRcAt (0 :: pathRev) k
      (.decRef v cnt k', cert)
    | .ite cond t e =>
      let (t', certT) := proposeStepsRcAt (0 :: pathRev) t
      let (e', certE) := proposeStepsRcAt (1 :: pathRev) e
      (.ite cond t' e', certT ++ certE)
    | .seqFor idx lo hi acc ini ty body k =>
      let (b', certB) := proposeStepsRcAt (0 :: pathRev) body
      let (k', certK) := proposeStepsRcAt (1 :: pathRev) k
      (.seqFor idx lo hi acc ini ty b' k', certB ++ certK)
    | .parFor out len ins ety kern k =>
      let (k', cert) := proposeStepsRcAt (0 :: pathRev) k
      (.parFor out len ins ety kern k', cert)
    | .ret x => (.ret x, [])
    | .unreachable => (.unreachable, [])
  let p := pathRev.reverse
  let (c2, s0) := match applyIncMerge c1 with
    | some c' => (c', [(p, 0)])
    | none => (c1, [])
  let (c3, s1) := match applyImmElide c2 with
    | some c' => (c', [(p, 1)])
    | none => (c2, [])
  let (c4, s2) := match applyCtorProjFwd c3 with
    | some c' => (c', [(p, 2)])
    | none => (c3, [])
  let (c5, s3) := match applyPairCancel c4 with
    | some c' => (c', [(p, 3)])
    | none => (c4, [])
  (c5, childCert ++ s0 ++ s1 ++ s2 ++ s3)

/-- Untrusted top-level H3.5-P1b proposer for `defaultCodeRuleCatalogRc`. -/
def proposeCodeRewriteRc (src : LNIRCode) : LNIRCode × CodeRewriteCert :=
  proposeStepsRcAt [] src

/-- Pure 4-rule catalog check for runtime/CLI measurement (`defaultCodeRuleCatalogRc`). -/
def runCodeRewriteCertCatalogRc (src : LNIRCode) : LNIRCode × CodeRewriteCert :=
  let (proposed, cert) := proposeCodeRewriteRc src
  match replayCodeCertCatalog defaultCodeRuleCatalogRc cert src with
  | some replayed =>
    if replayed == proposed then (replayed, cert) else (src, [])
  | none => (src, [])

/-- Count firing sites per rule (`incMerge`, `immElide`, `ctorProjFwd`, `pairCancel`) in a
    verified H3.5-P1b certificate. -/
def countCertRuleFiringsRc (cert : CodeRewriteCert) : Nat × Nat × Nat × Nat :=
  cert.foldl (fun (n0, n1, n2, n3) (_, rid) =>
    match rid with
    | 0 => (n0 + 1, n1, n2, n3)
    | 1 => (n0, n1 + 1, n2, n3)
    | 2 => (n0, n1, n2 + 1, n3)
    | 3 => (n0, n1, n2, n3 + 1)
    | _ => (n0, n1, n2, n3)) (0, 0, 0, 0)

end LeanNative.Transform.CodeRewriteCert
