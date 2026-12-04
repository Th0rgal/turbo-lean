import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.ToImpureType
import LeanNative.IR.RealLCNFBridge
import LeanNative.IR.RealLCNFSemantics
import LeanNative.Semantics.Eval

/-!
# H3.2-C12-SHARED bridge tests: C1.2 `sproj` in a catch-all `.default` branch

A heap `cases` whose earlier `.ctorAlt`s rule out some constructors may reach a catch-all
`.default` whose body reads a C1.2 scalar slot. The bridge (and `RealLCNFSemantics` in lockstep)
assumes the first remaining constructor only when every remaining constructor has a C1.2 layout of
the same shape, and otherwise fails closed with the existing C1.2 error. Each quorum mutant M1–M6
is killed below by a check on a declaration lowered in this file, by value/heap parity or by a
lowering verdict.
-/

namespace LeanNative.Tests.H3SharedDefaultTests

open Lean
open Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

private def fv (n : Nat) : FVarId := { name := .num `x n }

private def mkParam (n : Nat) (ty : Expr) : Param .impure :=
  { fvarId := fv n, binderName := .num `p n, type := ty, borrow := false }

private def mkLet (n : Nat) (ty : Expr) (val : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv n, binderName := .num `v n, type := ty, value := val }

private def mkDecl (name : Name) (params : Array (Param .impure)) (retTy : Expr)
    (body : Code .impure) : Decl .impure :=
  { name := name, levelParams := [], type := retTy, params := params, value := .code body,
    inlineAttr? := none }

private def evalLoweredDecl (fuel : Nat) (d : LNIRDecl) (args : List Val) :
    Except UBError (Val × HeapState) :=
  let venv := (d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty
  evalCode fuel venv HeapState.empty d.body

/-- Lowering and source evaluation agree on value and heap, and the value is `expected`. -/
private def parity (ctx : RealBridgeCtx) (decl : Decl .impure) (args : List Val) (expected : Val) : Bool :=
  match lowerRealLCNFDecl 64 ctx decl, evalRealLCNFDecl 64 ctx decl args with
  | .ok lnir, .ok (vSrc, hSrc) =>
    match evalLoweredDecl 64 lnir args with
    | .ok (vTgt, hTgt) => vSrc == expected && vTgt == expected && hSrc == hTgt
    | .error _ => false
  | _, _ => false

private def lowers (ctx : RealBridgeCtx) (decl : Decl .impure) : Bool :=
  (lowerRealLCNFDecl 64 ctx decl).isOk

private def c12Err : String :=
  "[lean-native] Unsupported scalar projection: constructor of the heap object is not statically known (C1.2)"

private def failsC12 (ctx : RealBridgeCtx) (decl : Decl .impure) : Bool :=
  match lowerRealLCNFDecl 64 ctx decl with
  | .error e => e == c12Err
  | .ok _ => false

/-! ## The type `T`: `T.a` (one object, one `u64` scalar), `T.b` and `T.c` (one `u64` scalar each) -/

private def specA : RcCtorLayoutSpec :=
  { ctorName := `T.a, cidx := 0, objSlots := 1, usizeSlots := 0, scalarSlots := [(some 0, .i64)] }
private def specB : RcCtorLayoutSpec :=
  { ctorName := `T.b, cidx := 1, objSlots := 0, usizeSlots := 0, scalarSlots := [(some 0, .i64)] }
private def specC : RcCtorLayoutSpec :=
  { ctorName := `T.c, cidx := 2, objSlots := 0, usizeSlots := 0, scalarSlots := [(some 0, .i64)] }
/-- `T.c` with a different shape: two scalars, the read one at byte offset `8`. -/
private def specCWide : RcCtorLayoutSpec :=
  { ctorName := `T.c, cidx := 2, objSlots := 0, usizeSlots := 0,
    scalarSlots := [(some 8, .i64), (some 0, .i64)] }

private def sibs : List (Name × Nat × Name) :=
  [(`T.a, 0, `T.a), (`T.a, 1, `T.b), (`T.a, 2, `T.c),
   (`T.b, 0, `T.a), (`T.b, 1, `T.b), (`T.b, 2, `T.c),
   (`T.c, 0, `T.a), (`T.c, 1, `T.b), (`T.c, 2, `T.c)]

/-- `T.b` and `T.c` share a C1.2 shape. -/
private def ctxShared : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true, ctorSiblings := sibs,
    ctorLayouts := [(`T.a, specA), (`T.b, specB), (`T.c, specC)] }

/-- `T.b` and `T.c` differ in shape (M1). -/
private def ctxWide : RealBridgeCtx :=
  { ctxShared with ctorLayouts := [(`T.a, specA), (`T.b, specB), (`T.c, specCWide)] }

/-- `T.c` has no C1.2 layout. -/
private def ctxNoC : RealBridgeCtx :=
  { ctxShared with ctorLayouts := [(`T.a, specA), (`T.b, specB)] }

private def ciA : CtorInfo := { name := `T.a, cidx := 0, size := 1, usize := 0, ssize := 8 }
private def ciB : CtorInfo := { name := `T.b, cidx := 1, size := 0, usize := 0, ssize := 8 }
private def ciC : CtorInfo := { name := `T.c, cidx := 2, size := 0, usize := 0, ssize := 8 }

private def u64 : Expr := ImpureType.uint64
private def obj : Expr := ImpureType.object

/-- `.default` body: read the `u64` scalar of the scrutinee `x9` (`sproj[0,0]`), add `x2`. -/
private def readDefault : Code .impure :=
  .let (mkLet 20 u64 (.sproj 0 0 (fv 9) rfl)) <|
  .let (mkLet 21 u64 (.fap ``UInt64.add #[.fvar (fv 20), .fvar (fv 2)] rfl)) <|
  .return (fv 21)

/-- Pass `x5` (and `x6`) to a join point whose parameter `x9` (and `x10`) has no statically known
    constructor on either side: `applyJpParamMapPure` / `bindJpParams` clear it. -/
private def viaJp (params : Array (Param .impure)) (args : Array (Arg .impure)) (body : Code .impure) :
    Code .impure :=
  .jp (FunDecl.mk (fv 30) `k params u64 body) (.jmp (fv 30) args)

/-- Build `T.b x1` (`sel = 1`) or `T.c x1` (`sel = 2`) in `x5`, pass it as `x9`, then `cases x9` with
    the alternatives `alts` (a `T.a` alternative and a catch-all `.default` reading the scalar slot). -/
private def mkSharedDecl (name : Name) (alts : Array (Alt .impure)) (sel : Nat := 1) : Decl .impure :=
  let ci := if sel == 2 then ciC else ciB
  mkDecl name #[mkParam 1 u64, mkParam 2 u64] u64 <|
    .let (mkLet 5 obj (.ctor ci #[] rfl)) <|
    .sset (fv 5) 0 0 (fv 1) u64 <|
    viaJp #[mkParam 9 obj] #[.fvar (fv 5)] <|
    .cases (Cases.mk `T u64 (fv 9) alts)

private def aAlt : Alt .impure := .ctorAlt ciA (.return (fv 2)) rfl

private def sharedDecl : Decl .impure := mkSharedDecl `test_shared_default #[aAlt, .default readDefault]
private def sharedDeclC : Decl .impure := mkSharedDecl `test_shared_default_c #[aAlt, .default readDefault] 2

/-! ## Positive: shared shape, the default reads the right slot for `T.b` and for `T.c` -/

#guard parity ctxShared sharedDecl [.u64 40, .u64 2] (.u64 42)
#guard parity ctxShared sharedDeclC [.u64 100, .u64 5] (.u64 105)

/-! ## M1: dropping the shape check would lower a default whose siblings disagree -/

#guard failsC12 ctxWide sharedDecl
#guard failsC12 ctxNoC sharedDecl
#guard (RealBridgeCtx.sharedDefaultCtor? ctxShared none [`T.a]) == some `T.b
#guard (RealBridgeCtx.sharedDefaultCtor? ctxWide none [`T.a]) == none
#guard (RealBridgeCtx.sharedDefaultCtor? ctxNoC none [`T.a]) == none

/-! ## M4: an empty remainder is rejected, a known constructor is never overwritten -/

#guard (RealBridgeCtx.sharedDefaultCtor? ctxShared none [`T.a, `T.b, `T.c]) == none
#guard (RealBridgeCtx.sharedDefaultCtor? ctxShared none []) == none
#guard (RealBridgeCtx.sharedDefaultCtor? ctxShared (some `T.b) [`T.a]) == none

/-- All three constructors ruled out: the default is unreachable, and its slot read fails closed. -/
private def allExclDecl : Decl .impure :=
  mkSharedDecl `test_all_excl
    #[aAlt, .ctorAlt ciB (.return (fv 2)) rfl, .ctorAlt ciC (.return (fv 2)) rfl, .default readDefault]
#guard failsC12 ctxShared allExclDecl

/-- A known constructor (`T.b`, set by an enclosing single `ctorAlt`) is kept: the inner default
    reads `T.b`'s slot even though the inner `T.a`-exclusion alone would also pick `T.b`. Under
    `ctxWide`, overwriting `T.b` with a shared pick is impossible (the pick is `none`), so the known
    constructor still resolves the slot. -/
private def knownDecl : Decl .impure :=
  mkDecl `test_known #[mkParam 1 u64, mkParam 2 u64] u64 <|
    .let (mkLet 5 obj (.ctor ciB #[] rfl)) <|
    .sset (fv 5) 0 0 (fv 1) u64 <|
    viaJp #[mkParam 9 obj] #[.fvar (fv 5)] <|
    .cases (Cases.mk `T u64 (fv 9) #[.ctorAlt ciB
      (.cases (Cases.mk `T u64 (fv 9) #[aAlt, .default readDefault])) rfl])
#guard parity ctxShared knownDecl [.u64 7, .u64 1] (.u64 8)
#guard parity ctxWide knownDecl [.u64 7, .u64 1] (.u64 8)

/-! ## M2: the exclusions of one branch do not leak into a sibling branch

`x9` (`T.b`) and `x10` (`T.c`) have unknown constructors. In the `T.b` branch of `cases x9`, an inner
`cases x10` rules out `T.c` for `x10` on its "no" path. The outer `.default` then runs
`cases x10 [T.a, default]`: only `T.a` is ruled out for `x10` there, so `{T.b, T.c}` remain and, since
their shapes differ in `ctxWide`, the slot read fails closed. Without restoring `excluded` after the
`T.b` branch, the leaked `T.c` exclusion leaves only `T.b` and the read is wrongly admitted. -/

private def leakDecl : Decl .impure :=
  mkDecl `test_leak #[mkParam 1 u64, mkParam 2 u64] u64 <|
    .let (mkLet 5 obj (.ctor ciB #[] rfl)) <|
    .let (mkLet 6 obj (.ctor ciC #[] rfl)) <|
    .sset (fv 6) 0 0 (fv 1) u64 <|
    viaJp #[mkParam 9 obj, mkParam 10 obj] #[.fvar (fv 5), .fvar (fv 6)] <|
    .cases (Cases.mk `T u64 (fv 9) #[
      .ctorAlt ciA (.return (fv 2)) rfl,
      .ctorAlt ciB
        (.cases (Cases.mk `T u64 (fv 10) #[.ctorAlt ciC (.return (fv 1)) rfl,
          .default (.return (fv 2))])) rfl,
      .default
        (.cases (Cases.mk `T u64 (fv 10) #[aAlt,
          .default (.let (mkLet 20 u64 (.sproj 0 0 (fv 10) rfl)) (.return (fv 20)))]))])

#guard failsC12 ctxWide leakDecl
-- With a shared `T.b`/`T.c` shape the same read is admitted, and reads `x10`'s slot.
#guard lowers ctxShared leakDecl

/-! ## M3: only a `.ctorAlt` on a heap scrutinee records an exclusion

(`Alt.alt` exists only in the pure phase, so an impure `cases` never carries one.) A `cases` on a
Bool or scalar has no heap discriminant (`discr? = none`), so its failed tests rule nothing out. -/

private def ciTrue : CtorInfo := { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }

/-- A Bool scrutinee carries no heap discriminant: a `.ctorAlt` on it records no exclusion. -/
private def boolDecl : Decl .impure :=
  mkDecl `test_bool #[mkParam 1 u64, mkParam 2 u64, mkParam 3 ImpureType.uint8] u64 <|
    .let (mkLet 5 obj (.ctor ciB #[] rfl)) <|
    .sset (fv 5) 0 0 (fv 1) u64 <|
    viaJp #[mkParam 9 obj] #[.fvar (fv 5)] <|
    .cases (Cases.mk ``Bool u64 (fv 3) #[.ctorAlt ciTrue (.return (fv 2)) rfl, .default readDefault])
#guard failsC12 ctxShared boolDecl

/-- The ruled-out constructors at the end of lowering (`excluded` of the final bridge state). -/
private def endExcluded (ctx : RealBridgeCtx) (decl : Decl .impure) : Option (List (VarId × List Name)) :=
  match lowerRealLCNFDeclWithState 64 ctx decl with
  | .ok (_, st) => some st.excluded
  | .error _ => none

/-- A scalar `cases` on a `UInt8` with a failed `.ctorAlt` test, then a catch-all. -/
private def scalarDecl : Decl .impure :=
  mkDecl `test_scalar_cases #[mkParam 2 u64, mkParam 3 ImpureType.uint8] u64 <|
    .cases (Cases.mk ``Bool u64 (fv 3) #[.ctorAlt ciTrue (.return (fv 2)) rfl, .default (.return (fv 2))])

/-- The same failed test on a heap scrutinee does record its exclusion (the positive control). -/
private def heapExclDecl : Decl .impure :=
  mkDecl `test_heap_excl #[mkParam 2 u64, mkParam 9 obj] u64 <|
    .cases (Cases.mk `T u64 (fv 9) #[aAlt, .default (.return (fv 2))])

-- The generated code cannot differ (a later `sproj` on a scalar fails anyway), so the state is
-- checked: a Bool/scalar `cases` leaves no exclusion behind, a heap `cases` leaves exactly `[T.a]`.
#guard endExcluded ctxShared scalarDecl == some []
#guard endExcluded ctxShared boolDecl == none
#guard (endExcluded ctxShared heapExclDecl).map (·.map Prod.snd) == some [[`T.a]]

/-! ## M5: the source semantics assigns the shared constructor on `.default`

Without `withCtor` the source `sproj` would have no constructor and fail (no silent fallback): the
parity checks above would then fail on the source side. Directly: -/

#guard (match evalRealLCNFDecl 64 ctxShared sharedDecl [.u64 40, .u64 2] with
  | .ok (v, _) => v == .u64 42 | .error _ => false)

/-- The source `sproj` on an unknown constructor is an error, not a read at the raw offset. -/
private def unknownDecl : Decl .impure :=
  mkDecl `test_unknown #[mkParam 1 u64, mkParam 2 u64] u64 <|
    .let (mkLet 5 obj (.ctor ciB #[] rfl)) <|
    .sset (fv 5) 0 0 (fv 1) u64 <|
    viaJp #[mkParam 9 obj] #[.fvar (fv 5)] <|
    .cases (Cases.mk `T u64 (fv 9) #[.default readDefault])
#guard (evalRealLCNFDecl 64 ctxShared unknownDecl [.u64 40, .u64 2]).isOk == false
#guard failsC12 ctxShared unknownDecl

/-! ## M6: `Name.num` / `Name.str` share the hash slot `sproj[2,0]` on the real environment

`Name.str p s` and `Name.num p n` both have two object fields and one 8-byte hash scalar at byte
offset `0`; `Name.anonymous` is nullary. Matching `Name.anonymous` first and reading the hash in the
catch-all must read slot `0` of whichever constructor is present. -/

private def nameCtx : CoreM RealBridgeCtx := do
  let env ← getEnv
  let mut sib : List (Name × Nat × Name) := []
  let some (.inductInfo iv) := env.find? ``Lean.Name | throwError "no Name"
  for (s, i) in iv.ctors.zipIdx do
    for seed in iv.ctors do sib := sib ++ [(seed, i, s)]
  let spec (n : Name) (cidx : Nat) : RcCtorLayoutSpec :=
    { ctorName := n, cidx := cidx, objSlots := 2, usizeSlots := 0, scalarSlots := [(some 0, .i64)] }
  pure { arch := .x86_64, allowStage1DHeap := true, ctorSiblings := sib,
         ctorLayouts := [(``Name.str, spec ``Name.str 1), (``Name.num, spec ``Name.num 2)],
         nullaryCtors := [(``Name.anonymous, 0)] }

private def ciAnon : CtorInfo := { name := ``Name.anonymous, cidx := 0, size := 0, usize := 0, ssize := 0 }
private def ciStr : CtorInfo := { name := ``Name.str, cidx := 1, size := 2, usize := 0, ssize := 8 }
private def ciNum : CtorInfo := { name := ``Name.num, cidx := 2, size := 2, usize := 0, ssize := 8 }

/-- Build `Name.str`/`Name.num` (`sel`) with hash `x1`, match `anonymous`, read the hash in `.default`. -/
private def nameDecl (sel : Nat) : Decl .impure :=
  let ci := if sel == 2 then ciNum else ciStr
  mkDecl `test_name_hash #[mkParam 1 u64, mkParam 2 u64] u64 <|
    .let (mkLet 3 obj (.lit (.nat 3))) <|
    .let (mkLet 4 obj (.lit (.nat 4))) <|
    .let (mkLet 5 obj (.ctor ci #[.fvar (fv 3), .fvar (fv 4)] rfl)) <|
    .sset (fv 5) 2 0 (fv 1) u64 <|
    viaJp #[mkParam 9 obj] #[.fvar (fv 5)] <|
    .cases (Cases.mk ``Name u64 (fv 9) #[.ctorAlt ciAnon (.return (fv 2)) rfl,
      .default
        (.let (mkLet 20 u64 (.sproj 2 0 (fv 9) rfl)) <|
         .let (mkLet 21 u64 (.fap ``UInt64.add #[.fvar (fv 20), .fvar (fv 2)] rfl)) <|
         .dec (fv 9) 1 true false none (.return (fv 21)) rfl)])

/-- Read the hash at byte offset `8` (another slot): killed by parity. -/
private def mutOff : LNIRCode → LNIRCode
  | .letBind d ty (.ctorGetScalar o _ sty) k => .letBind d ty (.ctorGetScalar o 1 sty) k
  | .letBind d ty v k => .letBind d ty v (mutOff k)
  | .ite c t e => .ite c (mutOff t) (mutOff e)
  | c => c

#eval show CoreM Unit from do
  let ctx ← nameCtx
  for sel in [1, 2] do
    unless parity ctx (nameDecl sel) [.u64 0xABCD, .u64 1] (.u64 0xABCE) do
      throwError "H3SharedDefaultTests: Name hash parity failed (sel {sel})"
    -- the mutated read diverges from the source
    match lowerRealLCNFDecl 64 ctx (nameDecl sel), evalRealLCNFDecl 64 ctx (nameDecl sel) [.u64 0xABCD, .u64 1] with
    | .ok lnir, .ok src =>
      match evalLoweredDecl 64 { lnir with body := mutOff lnir.body } [.u64 0xABCD, .u64 1] with
      | .ok tgt => if src == tgt then throwError "H3SharedDefaultTests: M6 mutant survived (sel {sel})"
      | .error _ => pure ()
    | _, _ => throwError "H3SharedDefaultTests: Name decl did not lower/evaluate (sel {sel})"
  -- `Name.str` / `Name.num` shapes really agree on the hash slot in the real environment.
  let env ← getEnv
  let some (.ctorInfo cs) := env.find? ``Name.str | throwError "no Name.str"
  let some (.ctorInfo cn) := env.find? ``Name.num | throwError "no Name.num"
  unless cs.numFields == 2 && cn.numFields == 2 do throwError "H3SharedDefaultTests: Name field count"

end LeanNative.Tests.H3SharedDefaultTests
