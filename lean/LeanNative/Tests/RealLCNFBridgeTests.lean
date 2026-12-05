import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.ToImpureType
import LeanNative.IR.RealLCNFBridge
import LeanNative.IR.RealLCNFSemantics
import LeanNative.IR.BridgeHelpers
import LeanNative.IR.Bridge
import LeanNative.Transform.EqSat
import LeanNative.Semantics.Eval
import LeanNative.Proofs.RealLCNFBridgeProofs
import LeanNative.Proofs.SymbolicTV
import LeanNative.Proofs.CertChecker
import LeanNative.Backend.LLVM
import LeanNative.Runtime.String
import LeanNative.Proofs.H3.NatBridge
import LeanNative.Proofs.H3.ArrayBridge
import LeanNative.Proofs.H3.ClosureBridge
import LeanNative.Proofs.H3.ArrayBridgeA2
import LeanNative.Proofs.H3.ClosureBridgeC1b
import LeanNative.IR.BoxedWrapper

namespace LeanNative.Tests.RealLCNFBridgeTests

open Lean
open Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

private def fv (n : Nat) : FVarId := { name := .num `x n }

private def mkParam (n : Nat) (ty : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := fv n, binderName := .num `p n, type := ty, borrow := borrow }

private def mkLet (n : Nat) (ty : Expr) (val : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv n, binderName := .num `v n, type := ty, value := val }

private def mkDecl (name : Name) (params : Array (Param .impure)) (retTy : Expr)
    (body : Code .impure) : Decl .impure :=
  { name := name
    levelParams := []
    type := retTy
    params := params
    value := .code body
    inlineAttr? := none }

private def evalLoweredDecl (fuel : Nat) (d : LNIRDecl) (args : List Val)
    (hst : HeapState := HeapState.empty) : Except UBError (Val × HeapState) :=
  let venv := (d.params.zip args).foldl (fun acc (p, val) => acc.bind p.id val) VarEnv.empty
  evalCode fuel venv hst d.body

private def checkDeclParity (fuel : Nat) (ctx : RealBridgeCtx) (decl : Decl .impure)
    (args : List Val) (expected : Val) : Bool :=
  match lowerRealLCNFDecl fuel ctx decl, evalRealLCNFDecl fuel ctx decl args with
  | .ok lnir, .ok (vSrc, hstSrc) =>
    match evalLoweredDecl fuel lnir args with
    | .ok (vTgt, hstTgt) => vSrc == expected && vTgt == expected && hstSrc == hstTgt
    | .error _ => false
  | _, _ => false

/-- Test 1: 8-bit arithmetic wraparound, division-by-zero total semantics, and narrow cast. -/
private def u8ArithDecl : Decl .impure :=
  let u8 := ImpureType.uint8
  let u32 := ImpureType.uint32
  mkDecl `test_u8_arith #[mkParam 1 u8, mkParam 2 u8] u32 <|
    .let (mkLet 3 u8 (.fap ``UInt8.add #[.fvar (fv 1), .fvar (fv 2)] rfl)) <|
    .let (mkLet 4 u8 (.lit (.uint8 0))) <|
    .let (mkLet 5 u8 (.fap ``UInt8.div #[.fvar (fv 3), .fvar (fv 4)] rfl)) <|
    .let (mkLet 6 u8 (.fap ``UInt8.add #[.fvar (fv 3), .fvar (fv 5)] rfl)) <|
    .let (mkLet 7 u32 (.fap ``UInt8.toUInt32 #[.fvar (fv 6)] rfl)) <|
    .return (fv 7)

#guard checkDeclParity 32 { arch := .x86_64 } u8ArithDecl [.u64 250, .u64 10] (.u64 4)

/-- Test 2: Boolean `cases` branch ordering (`Bool` tag 0 = false, tag 1 = true) + non-recursive `jp`/`jmp`. -/
private def boolJpDecl : Decl .impure :=
  let u64 := ImpureType.uint64
  let bTy := mkConst ``Bool
  let jpDecl : FunDecl .impure :=
    FunDecl.mk (fv 10) `jp_merge #[mkParam 11 u64] u64 <|
      .let (mkLet 12 u64 (.lit (.uint64 7))) <|
      .let (mkLet 13 u64 (.fap ``UInt64.add #[.fvar (fv 11), .fvar (fv 12)] rfl)) <|
      .return (fv 13)
  let falseBr : Code .impure :=
    .let (mkLet 20 u64 (.lit (.uint64 100))) <|
    .jmp (fv 10) #[.fvar (fv 20)]
  let trueBr : Code .impure :=
    .let (mkLet 21 u64 (.lit (.uint64 200))) <|
    .jmp (fv 10) #[.fvar (fv 21)]
  mkDecl `test_bool_jp #[mkParam 1 u64, mkParam 2 u64] u64 <|
    .jp jpDecl <|
    .let (mkLet 3 bTy (.fap `UInt64.blt #[.fvar (fv 1), .fvar (fv 2)] rfl)) <|
    .cases (Cases.mk ``Bool u64 (fv 3) #[
      .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } falseBr rfl,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } trueBr rfl
    ])

#guard checkDeclParity 32 { arch := .x86_64 } boolJpDecl [.u64 3, .u64 9] (.u64 207)
#guard checkDeclParity 32 { arch := .x86_64 } boolJpDecl [.u64 9, .u64 3] (.u64 107)

/-- Test 3: Stage 1D heap ADT constructor allocation, `oset`, `setTag`, `cases` tag dispatch, and `dec` cleanup. -/
private def objBoxSpec0 : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `ObjBox.left, cidx := 0, objSlots := 1, usizeSlots := 0, scalarSlots := [] }

private def objBoxSpec1 : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `ObjBox.right, cidx := 1, objSlots := 1, usizeSlots := 0, scalarSlots := [] }

private def objHeapCtx : RealBridgeCtx :=
  { arch := .x86_64
    allowStage1DHeap := true
    ctorLayouts := [(`ObjBox.left, objBoxSpec0), (`ObjBox.right, objBoxSpec1)] }

private def objHeapLifecycleDecl : Decl .impure :=
  let obj := ImpureType.object
  let u64 := ImpureType.uint64
  let ci0 : CtorInfo := { name := `ObjBox.left, cidx := 0, size := 1, usize := 0, ssize := 0 }
  let ci1 : CtorInfo := { name := `ObjBox.right, cidx := 1, size := 1, usize := 0, ssize := 0 }
  let branch0 : Code .impure :=
    .let (mkLet 10 u64 (.lit (.uint64 11))) <|
    .dec (fv 4) 1 true false none (.return (fv 10)) rfl
  let branch1 : Code .impure :=
    .let (mkLet 11 obj (.oproj 0 (fv 4) rfl)) <|
    .let (mkLet 12 u64 (.unbox (fv 11) rfl)) <|
    .dec (fv 4) 1 true false none (.return (fv 12)) rfl
  mkDecl `test_obj_heap_lifecycle #[mkParam 1 u64, mkParam 2 u64] u64 <|
    .let (mkLet 3 obj (.box u64 (fv 1) rfl)) <|
    .let (mkLet 4 obj (.ctor ci0 #[.fvar (fv 3)] rfl)) <|
    .let (mkLet 5 obj (.box u64 (fv 2) rfl)) <|
    .oset (fv 4) 0 (.fvar (fv 5))
      (.setTag (fv 4) 1
        (.cases (Cases.mk `ObjBox u64 (fv 4) #[
          .ctorAlt ci0 branch0 rfl,
          .ctorAlt ci1 branch1 rfl,
          .default branch0
        ])) rfl) rfl

#guard checkDeclParity 32 objHeapCtx objHeapLifecycleDecl [.u64 42, .u64 99] (.u64 99)

/-- Test 4: Flat tuple (`Prod UInt64 UInt64`) construction and projection parity. -/
private def prodDecl : Decl .impure :=
  let u64 := ImpureType.uint64
  let prodTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt64) (mkConst ``UInt64)
  let prodCi : CtorInfo := { name := ``Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }
  mkDecl `test_prod_tuple #[mkParam 1 u64, mkParam 2 u64] u64 <|
    .let (mkLet 3 prodTy (.ctor prodCi #[.erased, .erased, .fvar (fv 1), .fvar (fv 2)] rfl)) <|
    .let (mkLet 4 u64 (.oproj 0 (fv 3) rfl)) <|
    .let (mkLet 5 u64 (.oproj 1 (fv 3) rfl)) <|
    .let (mkLet 6 u64 (.fap ``UInt64.sub #[.fvar (fv 4), .fvar (fv 5)] rfl)) <|
    .return (fv 6)

#guard checkDeclParity 32 { arch := .x86_64 } prodDecl [.u64 55, .u64 13] (.u64 42)

/-- Test 5: Fail-closed rejection on recursive join points and unsupported `@[extern]` declarations. -/
private def recJpDecl : Decl .impure :=
  let u64 := ImpureType.uint64
  let jpDecl : FunDecl .impure :=
    FunDecl.mk (fv 10) `jp_loop #[mkParam 11 u64] u64 (.jmp (fv 10) #[.fvar (fv 11)])
  mkDecl `test_rec_jp #[mkParam 1 u64] u64 <|
    .jp jpDecl (.jmp (fv 10) #[.fvar (fv 1)])

#guard (lowerRealLCNFDecl 32 { arch := .x86_64 } recJpDecl).isOk == false

/-! ### L1: explicit requests fail closed

An explicitly requested declaration whose constant kind carries compiled code (a computable
`defnInfo`/`opaqueInfo`) but that the Stage 1B ingest cannot lower raises a named
`Unsupported` error instead of being dropped silently — the "imported declarations are
outside" wording for an imported name, "no impure LCNF form" for a local one. A request
that names NO environment constant at all (a CLI typo) throws "Unknown constant". A local
`opaque` is NOT a refusal case: Lean compiles it (an impure LCNF `code` form over its
`Inhabited` default; `params=0 value=code`, measured on this branch), so it lowers like any
computable def. A constant with no compiled code (a theorem, a `noncomputable def`) is
skipped silently. Red evidence for the older cases lives in revisions that accepted
`UInt64.add` and the LOCAL type-alias case below as EMPTY modules; the unknown-constant
case read the same way before its fix (`ingestModuleDecls #[typo]` returned an empty
module, measured on this branch). The `#eval` block below is the durable regression for
all of these. -/

private theorem l1NonCodeProbe : True := trivial

/-- A local `def` with a compiled-code kind but no runtime code: `defnInfo`, computable,
    and the LCNF pipeline compiles no impure form for a `Type`-valued definition
    (measured on this branch). -/
private def l1TypeAliasProbe : Type := UInt64

/-- A local `opaque`: `opaqueInfo` IS compiled code (Lean implements it through its
    `Inhabited` default), so the ingest lowers it — not private, because the module-level
    helper filter drops private names and would turn this into a filter test instead. -/
opaque l1OpaqueProbe : UInt64

/-- A local `noncomputable def`: `defnInfo`, but `Lean.isNoncomputable` — no code is
    generated, so an explicit request is skipped like a theorem. -/
private noncomputable def l1NoncompProbe : UInt64 := Classical.choice ⟨42⟩

private def expectIngestThrows (names : Array Lean.Name) (tag expected : String) :
    Lean.CoreM Unit := do
  let threw ← try
    let _ ← ingestModuleDecls names tag .x86_64 false
    pure false
  catch e =>
    let msg ← e.toMessageData.toString
    unless (msg.splitOn expected).length > 1 do
      Lean.throwError s!"wrong rejection ({tag}): {msg}"
    pure true
  unless threw do
    Lean.throwError s!"ingestModuleDecls accepted an explicit request it must refuse ({tag})"

#eval show Lean.CoreM Unit from do
  -- imported computable def: its home module may well have an impure form; this ingest
  -- sees only the current module's, so the request fails closed with the real reason
  expectIngestThrows #[``UInt64.add] "l1_f4_imported" "imported declarations are outside"
  -- local declaration with a compiled-code kind but no impure LCNF form
  expectIngestThrows #[``l1TypeAliasProbe] "l1_f4_local" "no impure LCNF form"
  -- a name that resolves to no constant at all (a CLI typo) fails closed by name
  expectIngestThrows #[`LeanNative.Tests.l1NoSuchConstantProbe] "l1_f5_unknown" "Unknown constant"
  -- a local `opaque` has compiled code AND an impure LCNF form, so it lowers (one decl)
  let mOp ← ingestModuleDecls #[``l1OpaqueProbe] "l1_f5_opaque" .x86_64 false
  unless mOp.decls.length == 1 do
    Lean.throwError s!"opaque did not lower to one declaration: {mOp.decls.map (·.name)}"
  -- a constant with no compiled code stays silently skipped
  let m ← ingestModuleDecls #[``l1NonCodeProbe] "l1_f4_noncode" .x86_64 false
  unless m.decls.isEmpty do
    Lean.throwError "non-code constant unexpectedly lowered"
  -- a `noncomputable def` carries no compiled code: skipped the same way
  let mNc ← ingestModuleDecls #[``l1NoncompProbe] "l1_f5_noncomp" .x86_64 false
  unless mNc.decls.isEmpty do
    Lean.throwError "noncomputable def unexpectedly lowered"

/-! ### H1-WIRE: source-semantics jp unfolding

The module ingest accepts call cycles (`validateIngestedModule`; its in-file recursive
regression module passes the gate, and the scalar frontend suite lowers direct and
mutual recursion end to end), so the retired `Tests/H1RecursionDriverTests.lean` left
one behavior needing an executable gate here (review 074ffbc0, F2): the
`LowerRefines.lean` port note rests on `evalRealLCNFDecl` UNFOLDING a terminating
recursive join point once per jump. Recursion VALUE coverage (self and mutual, through
the call environments and the lowered bodies) lives in `Tests/RealLCNFRecTests.lean`. -/

/-! The source semantics runs the recursive join points the lowerer rejects (Test 5):
`evalRealLCNFDecl` unfolds once per jump, spending fuel. -/

private def isFuelExhausted : Except UBError (Val × HeapState) → Bool
  | .error .fuelExhausted => true
  | _ => false

-- The non-terminating loop of Test 5's fixture spends all its fuel, never a partial `.ok`.
#guard isFuelExhausted (evalRealLCNFDecl 64 { arch := .x86_64 } recJpDecl [.u64 3])

/-- `jp loop (y acc) := if y == 0 then acc else jmp loop (y - 1) (acc + 2)` then
    `jmp loop x x`: a TERMINATING recursive join point. -/
private def countLoopDecl : Decl .impure :=
  let u64 := ImpureType.uint64
  let bTy := mkConst ``Bool
  let step : Code .impure :=
    .let (mkLet 15 u64 (.lit (.uint64 1))) <|
    .let (mkLet 16 u64 (.fap ``UInt64.sub #[.fvar (fv 11), .fvar (fv 15)] rfl)) <|
    .let (mkLet 17 u64 (.lit (.uint64 2))) <|
    .let (mkLet 18 u64 (.fap ``UInt64.add #[.fvar (fv 12), .fvar (fv 17)] rfl)) <|
    .jmp (fv 10) #[.fvar (fv 16), .fvar (fv 18)]
  let body : Code .impure :=
    .let (mkLet 14 u64 (.lit (.uint64 0))) <|
    .let (mkLet 13 bTy (.fap ``UInt64.decEq #[.fvar (fv 11), .fvar (fv 14)] rfl)) <|
    .cases (Cases.mk ``Bool u64 (fv 13) #[
      .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } step rfl,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }
        (.return (fv 12)) rfl
    ])
  let jpLoop : FunDecl .impure :=
    FunDecl.mk (fv 10) `jp_count #[mkParam 11 u64, mkParam 12 u64] u64 body
  mkDecl `h1_wire_count #[mkParam 1 u64] u64 <|
    .jp jpLoop (.jmp (fv 10) #[.fvar (fv 1), .fvar (fv 1)])

-- Three unfoldings of the terminating loop give `3 + 2 * 3 = 9` on an untouched heap.
#guard match evalRealLCNFDecl 64 { arch := .x86_64 } countLoopDecl [.u64 3] with
  | .ok (v, st) => v == .u64 9 && st == HeapState.empty
  | .error _ => false

-- Too little fuel for the same loop fails with `fuelExhausted`, never a partial `.ok`.
#guard isFuelExhausted (evalRealLCNFDecl 8 { arch := .x86_64 } countLoopDecl [.u64 3])

-- The lowerer still rejects the terminating loop: unfolding stays semantics-side.
#guard (lowerRealLCNFDecl 32 { arch := .x86_64 } countLoopDecl).isOk == false

private def evalDeclProduces (fuel : Nat) (d : LNIRDecl) (args : List Val) (expected : Val) : Bool :=
  match evalLoweredDecl fuel d args with
  | .ok (v, hst) => v == expected && hst == HeapState.empty
  | .error _ => false

/-- Test 6: Regression against branch-local `letBind` shadowing outer parameters in
    `flattenInlinedHelperBody` and `normalizeAndInlineLocalDefs`. -/
private def shadowedIteDecl : LNIRDecl :=
  { name := "test_shadowed_ite"
    params := [{ id := 0, name := "cond", ty := .i1 }, { id := 1, name := "x", ty := .i64 }]
    retTy := .i64
    body := .ite 0 (.letBind 1 .i64 (.scalar (.constU64 999)) (.ret 1)) (.ret 1) }

#guard evalDeclProduces 16 shadowedIteDecl [.bool false, .u64 42] (.u64 42)
#guard evalDeclProduces 16 (flattenInlinedHelperBody shadowedIteDecl) [.bool false, .u64 42] (.u64 42)
#guard evalDeclProduces 16 (flattenInlinedHelperBody shadowedIteDecl) [.bool true, .u64 42] (.u64 999)

private def shadowedTupleIteDecl : LNIRDecl :=
  { name := "test_shadowed_tuple_ite"
    params := [{ id := 0, name := "cond", ty := .i1 }, { id := 1, name := "x", ty := .i64 }]
    retTy := .tuple [.i64, .i64]
    body := .ite 0
      (.letBind 1 .i64 (.scalar (.constU64 999))
        (.letBind 2 (.tuple [.i64, .i64]) (.mkTuple [1, 1]) (.ret 2)))
      (.letBind 3 (.tuple [.i64, .i64]) (.mkTuple [1, 1]) (.ret 3)) }

#guard evalDeclProduces 16 (flattenInlinedHelperBody shadowedTupleIteDecl) [.bool false, .u64 42]
  (.tuple [.u64 42, .u64 42])
#guard evalDeclProduces 16 (flattenInlinedHelperBody shadowedTupleIteDecl) [.bool true, .u64 42]
  (.tuple [.u64 999, .u64 999])

private def shadowedInlineMod : LNIRModule :=
  normalizeAndInlineLocalDefs
    { moduleName := "shadowed_inline_mod"
      decls := [
        shadowedIteDecl,
        { name := "caller"
          params := [{ id := 0, name := "c", ty := .i1 }, { id := 1, name := "y", ty := .i64 }]
          retTy := .i64
          body := .letBind 2 .i64 (.call "test_shadowed_ite" [0, 1] .i64 false) (.ret 2) }
      ] }

#guard
  match shadowedInlineMod.decls.find? (·.name == "caller") with
  | some d =>
    evalDeclProduces 16 d [.bool false, .u64 42] (.u64 42) &&
    evalDeclProduces 16 d [.bool true, .u64 42] (.u64 999)
  | none => false

/-! Test 7 (P2 slice 1): join-point chains, the `lit10` / `keyAt` shape. Each join point compares its
    argument and jumps to the next one on two branches, so inlining every jump doubles the lowered
    code per level. The driver lowers a body once (`lowerRealLCNFDeclWithState`) and rejects,
    without lowering, a declaration whose jp-inlined size exceeds `jpExpansionBudget`. -/

/-- `n` nested join points over a `UInt64` argument: join point `j` (innermost `j = 0` returns)
    jumps twice to join point `j - 1`. -/
private def jpChainDecl (n : Nat) : Decl .impure :=
  let u64 := ImpureType.uint64
  let bTy := mkConst ``Bool
  let ciF : CtorInfo := { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
  let ciT : CtorInfo := { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }
  -- join point `j` uses fvars `1000 + 10 * j + {0..5}`
  let jpOf (j : Nat) : FunDecl .impure :=
    let b := 1000 + 10 * j
    let body : Code .impure :=
      if j == 0 then
        .let (mkLet (b + 2) u64 (.lit (.uint64 1))) <|
        .let (mkLet (b + 3) u64 (.fap ``UInt64.add #[.fvar (fv (b + 1)), .fvar (fv (b + 2))] rfl)) <|
        .return (fv (b + 3))
      else
        let next := fv (1000 + 10 * (j - 1))
        .let (mkLet (b + 2) bTy (.fap `UInt64.blt #[.fvar (fv (b + 1)), .fvar (fv 2)] rfl)) <|
        .cases (Cases.mk ``Bool u64 (fv (b + 2)) #[
          .ctorAlt ciF (.let (mkLet (b + 3) u64 (.lit (.uint64 3))) <|
            .let (mkLet (b + 4) u64 (.fap ``UInt64.add #[.fvar (fv (b + 1)), .fvar (fv (b + 3))] rfl)) <|
            .jmp next #[.fvar (fv (b + 4))]) rfl,
          .ctorAlt ciT (.let (mkLet (b + 5) u64 (.fap ``UInt64.add #[.fvar (fv (b + 1)), .fvar (fv (b + 1))] rfl)) <|
            .jmp next #[.fvar (fv (b + 5))]) rfl])
    FunDecl.mk (fv (1000 + 10 * j)) (.num `jp j) #[mkParam (1000 + 10 * j + 1) u64] u64 body
  let entry : Code .impure := .jmp (fv (1000 + 10 * (n - 1))) #[.fvar (fv 1)]
  let body := (List.range n).foldr (fun j k => .jp (jpOf j) k) entry
  mkDecl `test_jp_chain #[mkParam 1 u64, mkParam 2 u64] u64 body

/-- Reference run of join point `j` of `jpChainDecl` on `(x, lim)`; the entry jumps to `j = n - 1`. -/
private def jpChainRef : Nat → UInt64 → UInt64 → UInt64
  | 0, x, _ => x + 1
  | j + 1, x, lim => jpChainRef j (if x < lim then x + x else x + 3) lim

/-- jp-inlined size of join point `j`'s body: 3 nodes for `j = 0`, then `2 * prev + 7`. -/
private def jpBodySize : Nat → Nat
  | 0 => 3
  | j + 1 => 2 * jpBodySize j + 7

-- `jpExpandedSize` is exact (entry jump + `n` jp nodes) and linear-time, even where the expansion is
-- astronomically large.
#guard (List.range 12).all fun n =>
  match jpChainDecl (n + 1) with
  | { value := .code c, .. } => jpExpandedSize {} c == jpBodySize n + 1 + (n + 1)
  | _ => false
#guard match jpChainDecl 40 with
  | { value := .code c, .. } => jpExpandedSize {} c == jpBodySize 39 + 41
  | _ => false
#guard jpBodySize 12 < jpExpansionBudget && jpExpansionBudget < jpBodySize 39

-- The proved lowering agrees with the reference semantics on a shallow chain …
#guard checkDeclParity 4096 { arch := .x86_64 } (jpChainDecl 4) [.u64 1, .u64 10]
  (.u64 (jpChainRef 3 1 10))
#guard checkDeclParity 4096 { arch := .x86_64 } (jpChainDecl 4) [.u64 7, .u64 6]
  (.u64 (jpChainRef 3 7 6))
-- … and the driver's single lowering returns exactly `lowerRealLCNFDecl`'s declaration.
#guard
  match lowerRealLCNFDeclWithState 4096 { arch := .x86_64 } (jpChainDecl 4) "c4",
        lowerRealLCNFDecl 4096 { arch := .x86_64 } (jpChainDecl 4) "c4" with
  | .ok (d1, _), .ok d2 => d1 == d2
  | _, _ => false

/-- Driver run on a `n`-deep chain: `none` if it lowers, `some reason` if it is rejected. -/
private def ingestJpChain (n : Nat) : Lean.CoreM (Option String) := do
  try
    let _ ← ingestImpureDeclViaReal (jpChainDecl n)
    return none
  catch e => return some (← e.toMessageData.toString)

-- A 6-deep chain lowers through the driver; a 40-deep one (≈ 2^40 inlined nodes, `keyAt`-like) is
-- rejected by the expansion guard before lowering. Without the guard the second call never returns.
#eval show Lean.CoreM Unit from do
  if let some r ← ingestJpChain 6 then
    Lean.throwError s!"6-deep join-point chain should lower, got: {r}"
  match ← ingestJpChain 40 with
  | none => Lean.throwError "40-deep join-point chain must be rejected by the expansion guard"
  | some r =>
    unless (r.splitOn "Unsupported join-point expansion").length > 1 do
      Lean.throwError s!"40-deep join-point chain rejected for the wrong reason: {r}"

/-! ## H3.2-S1: string literals

`let x := "s"` lowers in-IR to one `.i64` constant per byte of `strLitBytes s` (UTF-8 + NUL), their
tuple, and `.allocCtor strLitTag [] [tup]`; the source evaluator allocates the same object. The parity
check compares the result *and* the whole heap, so the payload bytes and tag are both observed. -/

/-- A closed string constant (an `_closed`-style decl): `let x := s; return x`. -/
private def strLitDecl (s : String) : Decl .impure :=
  mkDecl `test_str_lit #[] (mkConst ``String) <|
    .let (mkLet 1 (mkConst ``String) (.lit (.str s))) <|
    .return (fv 1)

/-- Two literals in one body, returning the second: two disjoint allocations. -/
private def strLitPairDecl : Decl .impure :=
  mkDecl `test_str_lit_pair #[] (mkConst ``String) <|
    .let (mkLet 1 (mkConst ``String) (.lit (.str "hello"))) <|
    .let (mkLet 2 (mkConst ``String) (.lit (.str "wörld"))) <|
    .return (fv 2)

/-- Source and lowered runs agree on value and heap; returns the source result. -/
private def strParity (decl : Decl .impure) : Option (Val × HeapState) :=
  match lowerRealLCNFDecl 64 { arch := .x86_64 } decl, evalRealLCNFDecl 64 { arch := .x86_64 } decl [] with
  | .ok lnir, .ok src =>
    match evalLoweredDecl 64 lnir [] with
    | .ok tgt => if src == tgt then some src else none
    | .error _ => none
  | _, _ => none

#guard (strParity (strLitDecl "abc")).isSome
#guard (strParity (strLitDecl "")).isSome
#guard (strParity (strLitDecl "héllo ✓")).isSome
#guard (strParity strLitPairDecl).isSome
-- The source object is the runtime literal semantics `strLitSem` (K4) on the empty heap.
#guard strParity (strLitDecl "abc") == some (LeanNative.Runtime.strLitSem "abc" HeapState.empty)
-- The payload is UTF-8 + NUL: `é` and `✓` are multi-byte.
#guard strLitBytes "é✓" == [0xC3, 0xA9, 0xE2, 0x9C, 0x93, 0]
#guard strLitBytes "" == [0]

/-! Mutants of the lowered body, each killed by heap parity against the source. -/

/-- Rewrite every `allocCtor` tag. -/
private def mutTag : LNIRCode → LNIRCode
  | .letBind d ty (.allocCtor _ os ss) k => .letBind d ty (.allocCtor (strLitTag + 1) os ss) (mutTag k)
  | .letBind d ty v k => .letBind d ty v (mutTag k)
  | c => c

/-- Drop the last tuple field (the NUL byte). -/
private def mutDropNul : LNIRCode → LNIRCode
  | .letBind d ty (.mkTuple fs) k => .letBind d ty (.mkTuple fs.dropLast) (mutDropNul k)
  | .letBind d ty v k => .letBind d ty v (mutDropNul k)
  | c => c

/-- Change the first byte constant. -/
private def mutFirstByte : LNIRCode → LNIRCode
  | .letBind d ty (.scalar (.constU64 b)) k => .letBind d ty (.scalar (.constU64 (b + 1))) k
  | .letBind d ty v k => .letBind d ty v (mutFirstByte k)
  | c => c

/-- `true` iff the mutated lowering is observably different from the source run. -/
private def strMutantKilled (mutate : LNIRCode → LNIRCode) (decl : Decl .impure) : Bool :=
  match lowerRealLCNFDecl 64 { arch := .x86_64 } decl, evalRealLCNFDecl 64 { arch := .x86_64 } decl [] with
  | .ok lnir, .ok src =>
    match evalLoweredDecl 64 { lnir with body := mutate lnir.body } [] with
    | .ok tgt => !(src == tgt)
    | .error _ => true
  | _, _ => false

#guard strMutantKilled mutTag (strLitDecl "abc")
#guard strMutantKilled mutDropNul (strLitDecl "abc")
#guard strMutantKilled mutFirstByte (strLitDecl "abc")
#guard strMutantKilled mutDropNul (strLitDecl "")
-- Sanity: the identity "mutant" is not killed.
#guard !strMutantKilled id (strLitDecl "abc")

-- Known limit (docs/H3_RUNTIME_OBJECTS.md §6.1): the LLVM backend does not yet emit the string object
-- (tag 249 > the leaf gate's 244), so a lowered literal is refused there, fail-closed.
#guard match lowerRealLCNFDecl 64 { arch := .x86_64 } (strLitDecl "ab") with
  | .ok d => LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] d == some "rc_adt" &&
             LeanNative.Backend.LLVM.findUnsupportedRcAdtLLVMInDecl [] d == some "allocCtor"
  | .error _ => false

-- H3.2-S1 CertChecker registry guards: StrLit theorems are registered under `LeanNative.Proofs.H3.StrLit.`,
-- not `LeanNative.Proofs.`.
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.StrLit.lowerRealLCNFDecl_sound_str"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.StrLit.lowerRealLCNFDecl_sound_str_oracle"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.StrLit.lowerRealLCNFDecl_sound_str_empty"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.lowerRealLCNFDecl_sound_str"

/-! ## H3.2-N1: `Nat` literals and `Nat` callees -/

-- The H3.2-N1 theorems are registered under their real namespaces, and nowhere else.
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.NatBridge.lowerRealLCNFDecl_sound_nat"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.NatBridge.lowerRealLCNFDecl_sound_nat_rt"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.NatBridge.funcsRel_nat"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.lowerLetBigNatLit_sound"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.lowerRealLCNFDecl_sound_nat"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.PeepholeProofs.lowerRealLCNFDecl_sound_nat"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.PeepholeProofs.lowerLetBigNatLit_sound"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.NatBridge.lowerRealLCNFDecl_sound"

-- Small literals at a heap type are tagged words; scalar literals are unchanged; big ones are
-- rejected by the scalar path (the let step allocates them) and every internal-object Nat is gated.
#guard match lowerLitValuePure (.nat 5) .objPtr .x86_64 true with
  | .ok (.scalar (.constU64 w)) => w == LeanNative.Runtime.tagSmallWord 5 && w == 11
  | _ => false
#guard match lowerLitValuePure (.nat 5) .taggedPtr .x86_64 true with
  | .ok (.scalar (.constU64 w)) => w == 11
  | _ => false
#guard match lowerLitValuePure (.nat 5) .i64 .x86_64 true with
  | .ok (.scalar (.constU64 w)) => w == 5
  | _ => false
#guard match lowerLitValuePure (.nat 5) .objPtr .x86_64 false with
  | .error _ => true
  | _ => false
#guard match lowerLitValuePure (.nat (2 ^ 70)) .objPtr .x86_64 true with
  | .error _ => true
  | _ => false
#guard isBigNatLit .x86_64 .objPtr (2 ^ 70)
#guard isBigNatLit .x86_64 .objPtr (LeanNative.Runtime.maxSmallNat .x86_64 + 1)
#guard !isBigNatLit .x86_64 .objPtr (LeanNative.Runtime.maxSmallNat .x86_64)
#guard !isBigNatLit .x86_64 .i64 (2 ^ 70)

-- The source and the lowered evaluator agree on the small-literal word.
#guard match evalLit .x86_64 (.nat 5) .objPtr true with
  | .ok (.u64 w) => w == 11
  | _ => false

-- Big literal limbs: one `.i64` constant per limb, then the tag-250 allocation.
#guard (allocConstWordsPure {} (LeanNative.Runtime.natToLimbs (2 ^ 70))).1.length == 2
#guard match wrapConstWordsPure (allocConstWordsPure {} [7, 9]).1 (.ret 0) with
  | .letBind _ .i64 (.scalar (.constU64 7)) (.letBind _ .i64 (.scalar (.constU64 9)) (.ret 0)) => true
  | _ => false

-- The shim table: every admitted `Nat` op/conversion has a non-extern, non-builtin shim with its
-- reference semantics; unsupported names stay fail-closed.
#guard LeanNative.Runtime.natRuntimeCalleeShim? ``Nat.add == some "lean_native_rt_nat_add"
#guard LeanNative.Runtime.natRuntimeCalleeShim? ``Nat.decEq == some "lean_native_rt_nat_dec_eq"
#guard (LeanNative.Runtime.natRuntimeCalleeShim? ``UInt64.ofNat).isSome
#guard LeanNative.Runtime.natRuntimeCalleeShim? ``Nat.shiftLeft == some "lean_native_rt_nat_shiftl"
#guard LeanNative.Runtime.natRuntimeCalleeShim? ``Nat.xor == some "lean_native_rt_nat_lxor"
#guard LeanNative.Runtime.natRuntimeCalleeShim? ``Nat.pow == none
#guard LeanNative.Runtime.natRuntimeCalleeShim? ``Nat.gcd == none
#guard (LeanNative.Runtime.natBridgeFuncTable .x86_64 "lean_native_rt_nat_add").isSome
#guard (LeanNative.Runtime.natBridgeFuncTable .x86_64 "lean_nat_add").isNone
#guard LeanNative.Runtime.NatRtSym.all.all fun r => !LeanNative.Semantics.builtinCallNames.contains r.shim

-- Reference semantics through the shim table: 2 + 3 = 5 as tagged words.
#guard match LeanNative.Runtime.natBridgeFuncTable .x86_64 "lean_native_rt_nat_add" with
  | some f => match f [.u64 (LeanNative.Runtime.tagSmallWord 2), .u64 (LeanNative.Runtime.tagSmallWord 3)] { buffers := [], nextId := 0 } with
    | .ok (.u64 w, _) => w == LeanNative.Runtime.tagSmallWord 5
    | _ => false
  | none => false

/-! ## H3.2-A1: `Array` runtime shims with erased arguments dropped

An admitted `Array` operation is a local callee `fn ↦ lean_native_rt_<stem>` in `erasedDropCallees`:
the lowered call and the source semantics both pass only the runtime (`.fvar`) arguments. Parity
runs the source under `arrRuntimeCalleeSem?` and the lowered body under `arrBridgeFuncTable`. -/

#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_arr"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_arr_rt"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.funcsRel_arr"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_nat_arr"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.NatBridge.lowerRealLCNFDecl_sound_arr"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.lowerRealLCNFDecl_sound_arr"

-- The table: admitted names map to their `ArrSym` shim; everything else stays fail-closed.
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.size == some "lean_native_rt_array_get_size"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.push == some "lean_native_rt_array_push"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.set! == some "lean_native_rt_array_set"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.getInternalBorrowed == some "lean_native_rt_array_fget_borrowed"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``ptrAddrUnsafe == none
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.get!Internal == none
#guard LeanNative.Runtime.arrLCNFTable.all fun (n, _) => (LeanNative.Runtime.natRuntimeCalleeShim? n).isNone
#guard LeanNative.Runtime.ArrSym.all.all fun r => !LeanNative.Semantics.builtinCallNames.contains r.shim
#guard (LeanNative.Runtime.arrBridgeFuncTable .x86_64 "lean_array_get_size").isNone
#guard (LeanNative.Runtime.arrBridgeFuncTable .x86_64 "lean_native_rt_array_get_size").isSome
-- H3.2-BA: the `ByteArray` read shims are disjoint from the `Nat`/`Array` shims and the builtins.
#guard LeanNative.Runtime.baLCNFTable.all fun (n, _) =>
  (LeanNative.Runtime.natRuntimeCalleeShim? n).isNone && (LeanNative.Runtime.arrRuntimeCalleeShim? n).isNone
#guard LeanNative.Runtime.BaSym.all.all fun r => !LeanNative.Semantics.builtinCallNames.contains r.shim
#guard LeanNative.Runtime.BaSym.all.all fun r =>
  !(LeanNative.Runtime.ArrSym.all.map LeanNative.Runtime.ArrSym.shim).contains r.shim

private def arrCtx : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true
    localCallees := [(``Array.size, "lean_native_rt_array_get_size"),
      (``Array.push, "lean_native_rt_array_push"),
      (``Array.getInternalBorrowed, "lean_native_rt_array_fget_borrowed")]
    erasedDropCallees := [``Array.size, ``Array.push, ``Array.getInternalBorrowed] }

/-- The same context without the erased-argument tag (mutant: the drop is removed). -/
private def arrCtxNoDrop : RealBridgeCtx := { arrCtx with erasedDropCallees := [] }

/-- `Array.size ◾ xs` and `Array.push ◾ xs v` with the erased type argument in front. -/
private def arrSizeDecl : Decl .impure :=
  let obj := ImpureType.object
  let tob := ImpureType.tobject
  mkDecl `test_arr_size #[mkParam 1 obj, mkParam 2 tob] tob <|
    .let (mkLet 3 obj (.fap ``Array.push #[.erased, .fvar (fv 1), .fvar (fv 2)] rfl)) <|
    .let (mkLet 4 tob (.fap ``Array.size #[.erased, .fvar (fv 3)] rfl)) <|
    .dec (fv 4) 1 true false none (.return (fv 4)) rfl

/-- `Array.getInternalBorrowed ◾ xs i ◾`: erased arguments on both sides of the runtime ones. -/
private def arrGetDecl : Decl .impure :=
  let obj := ImpureType.object
  let tob := ImpureType.tobject
  mkDecl `test_arr_get #[mkParam 1 obj (borrow := true), mkParam 2 tob] tob <|
    .let (mkLet 3 tob (.fap ``Array.getInternalBorrowed #[.erased, .fvar (fv 1), .fvar (fv 2), .erased] rfl)) <|
    .return (fv 3)

private def arrHeap : Nat × HeapState :=
  HeapState.empty.allocArr [.u64 (LeanNative.Runtime.tagSmallWord 7), .u64 (LeanNative.Runtime.tagSmallWord 9)] 4

private def checkArrParity (ctx : RealBridgeCtx) (decl : Decl .impure) (args : List Val)
    (expected : Val) : Bool :=
  let funcsS := LeanNative.Runtime.arrRuntimeCalleeSem? ctx.arch
  let funcsT := LeanNative.Runtime.arrBridgeFuncTable ctx.arch
  match lowerRealLCNFDecl 64 ctx decl, evalRealLCNFDecl 64 ctx decl args arrHeap.2 funcsS with
  | .ok lnir, .ok (vSrc, hstSrc) =>
    match evalDeclWith 64 funcsT lnir args arrHeap.2 with
    | .ok (vTgt, hstTgt) => vSrc == expected && vTgt == expected && hstSrc == hstTgt
    | .error _ => false
  | _, _ => false

private def srcRejects (ctx : RealBridgeCtx) (decl : Decl .impure) (args : List Val) : Bool :=
  match evalRealLCNFDecl 64 ctx decl args arrHeap.2 (LeanNative.Runtime.arrRuntimeCalleeSem? ctx.arch) with
  | .error _ => true
  | .ok _ => false

-- Parity: push grows the array to size 3 (`lean_box 3` = 7); `fget_borrowed` reads element 1.
#guard checkArrParity arrCtx arrSizeDecl [.objPtr arrHeap.1, .u64 1] (.u64 (LeanNative.Runtime.tagSmallWord 3))
#guard checkArrParity arrCtx arrGetDecl [.objPtr arrHeap.1, .u64 (LeanNative.Runtime.tagSmallWord 1)]
  (.u64 (LeanNative.Runtime.tagSmallWord 9))
-- Out of bounds stays an error on both sides (no parity claim, the source rejects).
#guard srcRejects arrCtx arrGetDecl [.objPtr arrHeap.1, .u64 (LeanNative.Runtime.tagSmallWord 5)]

-- The lowered calls carry the exact runtime arity: no erased placeholder reaches the shim.
private partial def callArities : LNIRCode → List (String × Nat)
  | .letBind _ _ (.call f as _) k => (f, as.length) :: callArities k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => callArities k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => callArities k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => callArities t ++ callArities e
  | _ => []

#guard match lowerRealLCNFDecl 64 arrCtx arrSizeDecl with
  | .ok d => callArities d.body == [("lean_native_rt_array_push", 2), ("lean_native_rt_array_get_size", 1)]
  | .error _ => false
#guard match lowerRealLCNFDecl 64 arrCtx arrGetDecl with
  | .ok d => callArities d.body == [("lean_native_rt_array_fget_borrowed", 2)]
  | .error _ => false

-- Mutant (erased-arg drop removed): the erased placeholders reach `ArrSym.sem`, which rejects the
-- wrong arity, so the parity check is killed.
#guard !checkArrParity arrCtxNoDrop arrSizeDecl [.objPtr arrHeap.1, .u64 1] (.u64 (LeanNative.Runtime.tagSmallWord 3))
#guard !checkArrParity arrCtxNoDrop arrGetDecl [.objPtr arrHeap.1, .u64 (LeanNative.Runtime.tagSmallWord 1)]
  (.u64 (LeanNative.Runtime.tagSmallWord 9))

-- Mutant (shim table): `Array.size` bound to the `push` shim is killed by parity.
private def arrCtxBadShim : RealBridgeCtx :=
  { arrCtx with localCallees := [(``Array.size, "lean_native_rt_array_push"),
      (``Array.push, "lean_native_rt_array_push")] }
#guard !checkArrParity arrCtxBadShim arrSizeDecl [.objPtr arrHeap.1, .u64 1] (.u64 (LeanNative.Runtime.tagSmallWord 3))

-- Mutant (non-builtin invariant): a shim colliding with a builtin call name would be resolved by
-- the builtin path, not the table; every `ArrSym` shim is outside `builtinCallNames`.
#guard !(LeanNative.Runtime.ArrSym.all.any fun r => LeanNative.Semantics.builtinCallNames.contains r.shim)
private def shimsAvoidBuiltins (shims : List String) : Bool :=
  shims.all fun s => !LeanNative.Semantics.builtinCallNames.contains s
#guard shimsAvoidBuiltins (LeanNative.Runtime.ArrSym.all.map LeanNative.Runtime.ArrSym.shim)
#guard !shimsAvoidBuiltins (LeanNative.Runtime.ArrSym.all.map LeanNative.Runtime.ArrSym.shim ++
  [LeanNative.Semantics.builtinCallNames.headD "lean_native_rt_array_get_size"])

-- `ptrAddrUnsafe` and the non-admitted ops are not local callees: their calls stay rejected.
private def ptrAddrDecl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_ptr_addr #[mkParam 1 obj] ImpureType.usize <|
    .let (mkLet 2 ImpureType.usize (.fap ``ptrAddrUnsafe #[.erased, .fvar (fv 1)] rfl)) <|
    .return (fv 2)
#guard (lowerRealLCNFDecl 64 arrCtx ptrAddrDecl).isOk == false


-- The LLVM backend stays fail-closed on the shims.
#guard match lowerRealLCNFDecl 64 arrCtx arrGetDecl with
  | .ok d => (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] d).isSome
  | .error _ => false

/-! ## H3.2-A2: raw `size_t` and allocation `Array` shims

`Array.mkEmpty`/`emptyWithCapacity`, `usize`, `uget`, `ugetBorrowed`, `uset`, `replicate` and `pop`
join `arrLCNFTable`; the erased arguments are dropped and the runtime ones (capacity, raw index,
`(n, v)`) are kept in `lean.h` order. Mutants M1-M6 are killed below. -/

#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridgeA2.lowerRealLCNFDecl_sound_nat_arr_a2"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.lowerArrA2Call_sound"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.localCallArgs_arr_length"

#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.mkEmpty == some "lean_native_rt_mk_empty_array_with_capacity"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.emptyWithCapacity == some "lean_native_rt_mk_empty_array_with_capacity"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.usize == some "lean_native_rt_array_size"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.uget == some "lean_native_rt_array_uget"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.ugetBorrowed == some "lean_native_rt_array_uget_borrowed"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.uset == some "lean_native_rt_array_uset"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.replicate == some "lean_native_rt_mk_array"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.pop == some "lean_native_rt_array_pop"
#guard LeanNative.Runtime.arrRuntimeCalleeShim? ``Array.size == some "lean_native_rt_array_get_size"
#guard LeanNative.Runtime.arrLCNFTable.length == 20

private def a2Names : List Name :=
  [``Array.mkEmpty, ``Array.emptyWithCapacity, ``Array.usize, ``Array.uget, ``Array.ugetBorrowed,
    ``Array.uset, ``Array.replicate, ``Array.pop]

private def a2Ctx : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true
    localCallees := a2Names.filterMap fun n => (LeanNative.Runtime.arrRuntimeCalleeShim? n).map (n, ·)
    erasedDropCallees := a2Names }

private def a2CtxNoDrop : RealBridgeCtx := { a2Ctx with erasedDropCallees := [] }

private def a2Heap : Nat × HeapState :=
  HeapState.empty.allocArr [.u64 (LeanNative.Runtime.tagSmallWord 7), .u64 (LeanNative.Runtime.tagSmallWord 9)] 4

private def checkA2Parity (ctx : RealBridgeCtx) (decl : Decl .impure) (args : List Val)
    (ok : Val → HeapState → Bool) : Bool :=
  let funcsS := LeanNative.Proofs.H3.ArrayBridge.natArrCalleeSem? ctx.arch
  let funcsT := LeanNative.Proofs.H3.ArrayBridge.natArrBridgeFuncTable ctx.arch
  match lowerRealLCNFDecl 64 ctx decl, evalRealLCNFDecl 64 ctx decl args a2Heap.2 funcsS with
  | .ok lnir, .ok (vSrc, hstSrc) =>
    match evalDeclWith 64 funcsT lnir args a2Heap.2 with
    | .ok (vTgt, hstTgt) => vSrc == vTgt && hstSrc == hstTgt && ok vSrc hstSrc
    | .error _ => false
  | _, _ => false

private def lowersWith (ctx : RealBridgeCtx) (decl : Decl .impure) : Option (List (String × Nat)) :=
  match lowerRealLCNFDecl 64 ctx decl with
  | .ok d => some (callArities d.body)
  | .error _ => none

private def a2Arr (st : HeapState) (v : Val) : Option (List Val × UInt64) :=
  match v with
  | .objPtr id => (st.readArr id).toOption
  | _ => none

/-- `Array.uget ◾ xs i ◾` (raw `size_t` index). -/
private def a2UgetDecl : Decl .impure :=
  mkDecl `test_a2_uget #[mkParam 1 ImpureType.object (borrow := true), mkParam 2 ImpureType.usize] ImpureType.tobject <|
    .let (mkLet 3 ImpureType.tobject (.fap ``Array.uget #[.erased, .fvar (fv 1), .fvar (fv 2), .erased] rfl)) <|
    .return (fv 3)

/-- `Array.ugetBorrowed ◾ xs i ◾`. -/
private def a2UgetBDecl : Decl .impure :=
  mkDecl `test_a2_ugetb #[mkParam 1 ImpureType.object (borrow := true), mkParam 2 ImpureType.usize] ImpureType.tobject <|
    .let (mkLet 3 ImpureType.tobject (.fap ``Array.ugetBorrowed #[.erased, .fvar (fv 1), .fvar (fv 2), .erased] rfl)) <|
    .return (fv 3)

/-- `Array.uset ◾ xs i v ◾`. -/
private def a2UsetDecl : Decl .impure :=
  mkDecl `test_a2_uset #[mkParam 1 ImpureType.object, mkParam 2 ImpureType.usize, mkParam 4 ImpureType.tobject] ImpureType.object <|
    .let (mkLet 3 ImpureType.object (.fap ``Array.uset #[.erased, .fvar (fv 1), .fvar (fv 2), .fvar (fv 4), .erased] rfl)) <|
    .return (fv 3)

/-- `Array.usize ◾ xs` (raw `size_t` result). -/
private def a2UsizeDecl : Decl .impure :=
  mkDecl `test_a2_usize #[mkParam 1 ImpureType.object (borrow := true)] ImpureType.usize <|
    .let (mkLet 2 ImpureType.usize (.fap ``Array.usize #[.erased, .fvar (fv 1)] rfl)) <|
    .return (fv 2)

/-- `Array.replicate ◾ n v`. -/
private def a2ReplDecl : Decl .impure :=
  mkDecl `test_a2_repl #[mkParam 1 ImpureType.tobject, mkParam 2 ImpureType.tobject] ImpureType.object <|
    .let (mkLet 3 ImpureType.object (.fap ``Array.replicate #[.erased, .fvar (fv 1), .fvar (fv 2)] rfl)) <|
    .return (fv 3)

/-- `Array.mkEmpty ◾ c` and `Array.emptyWithCapacity ◾ c`. -/
private def a2MkEmptyDecl (fn : Name) : Decl .impure :=
  mkDecl `test_a2_mkempty #[mkParam 1 ImpureType.tobject (borrow := true)] ImpureType.object <|
    .let (mkLet 2 ImpureType.object (.fap fn #[.erased, .fvar (fv 1)] rfl)) <|
    .return (fv 2)

/-- `Array.pop ◾ xs`. -/
private def a2PopDecl : Decl .impure :=
  mkDecl `test_a2_pop #[mkParam 1 ImpureType.object] ImpureType.object <|
    .let (mkLet 2 ImpureType.object (.fap ``Array.pop #[.erased, .fvar (fv 1)] rfl)) <|
    .return (fv 2)

private def tw (n : Nat) : Val := .u64 (LeanNative.Runtime.tagSmallWord n)

-- Parity on every A2 entry.
#guard checkA2Parity a2Ctx a2UgetDecl [.objPtr a2Heap.1, .u64 1] fun v _ => v == tw 9
#guard checkA2Parity a2Ctx a2UgetBDecl [.objPtr a2Heap.1, .u64 0] fun v _ => v == tw 7
#guard checkA2Parity a2Ctx a2UsizeDecl [.objPtr a2Heap.1] fun v _ => v == .u64 2
#guard checkA2Parity a2Ctx a2UsetDecl [.objPtr a2Heap.1, .u64 1, tw 4] fun v st =>
  a2Arr st v == some ([tw 7, tw 4], 4)
#guard checkA2Parity a2Ctx a2ReplDecl [tw 3, tw 5] fun v st => a2Arr st v == some ([tw 5, tw 5, tw 5], 3)
#guard checkA2Parity a2Ctx (a2MkEmptyDecl ``Array.mkEmpty) [tw 8] fun v st => a2Arr st v == some ([], 8)
#guard checkA2Parity a2Ctx (a2MkEmptyDecl ``Array.emptyWithCapacity) [tw 16] fun v st => a2Arr st v == some ([], 16)
#guard checkA2Parity a2Ctx a2PopDecl [.objPtr a2Heap.1] fun v st => a2Arr st v == some ([tw 7], 4)

-- Exact `lean.h` arities: erased args dropped, capacity / index / `(n, v)` kept.
#guard lowersWith a2Ctx a2UgetDecl == some [("lean_native_rt_array_uget", 2)]
#guard lowersWith a2Ctx a2UgetBDecl == some [("lean_native_rt_array_uget_borrowed", 2)]
#guard lowersWith a2Ctx a2UsetDecl == some [("lean_native_rt_array_uset", 3)]
#guard lowersWith a2Ctx a2UsizeDecl == some [("lean_native_rt_array_size", 1)]
#guard lowersWith a2Ctx a2ReplDecl == some [("lean_native_rt_mk_array", 2)]
#guard lowersWith a2Ctx (a2MkEmptyDecl ``Array.mkEmpty) == some [("lean_native_rt_mk_empty_array_with_capacity", 1)]
#guard lowersWith a2Ctx a2PopDecl == some [("lean_native_rt_array_pop", 1)]

-- M1 (boxed `size_t` index): a tagged-`Nat` index word reads a different slot than the raw index,
-- and a boxed object index is rejected.
#guard !checkA2Parity a2Ctx a2UgetDecl [.objPtr a2Heap.1, tw 1] fun v _ => v == tw 9
#guard match (LeanNative.Runtime.ArrSym.uget.sem .x86_64 [.objPtr a2Heap.1, .objPtr a2Heap.1] a2Heap.2) with
  | .error _ => true | .ok _ => false
#guard (LeanNative.Proofs.H3.ArrayBridgeA2.mutantUgetBoxed .x86_64 [.objPtr a2Heap.1, .u64 1] a2Heap.2).toOption.map (·.1) !=
  (LeanNative.Runtime.ArrSym.uget.sem .x86_64 [.objPtr a2Heap.1, .u64 1] a2Heap.2).toOption.map (·.1)
#guard LeanNative.Runtime.ArrSym.uget.sig.args == [.borrowed, .scalar .usize]
#guard LeanNative.Runtime.ArrSym.uset.sig.args == [.owned, .scalar .usize, .owned]

-- M2 (swapped `replicate (n, v)`): the swapped argument order is a different array.
private def a2ReplSwappedDecl : Decl .impure :=
  mkDecl `test_a2_repl_sw #[mkParam 1 ImpureType.tobject, mkParam 2 ImpureType.tobject] ImpureType.object <|
    .let (mkLet 3 ImpureType.object (.fap ``Array.replicate #[.erased, .fvar (fv 2), .fvar (fv 1)] rfl)) <|
    .return (fv 3)
#guard !checkA2Parity a2Ctx a2ReplSwappedDecl [tw 3, tw 5] fun v st => a2Arr st v == some ([tw 5, tw 5, tw 5], 3)
#guard (LeanNative.Proofs.H3.ArrayBridgeA2.mutantReplicateSwapped .x86_64 [tw 3, tw 5] a2Heap.2).toOption.map (·.1) !=
  (LeanNative.Runtime.ArrSym.mkArray.sem .x86_64 [tw 3, tw 5] a2Heap.2).toOption.map (·.1) ||
  (match LeanNative.Proofs.H3.ArrayBridgeA2.mutantReplicateSwapped .x86_64 [tw 3, tw 5] a2Heap.2,
      LeanNative.Runtime.ArrSym.mkArray.sem .x86_64 [tw 3, tw 5] a2Heap.2 with
    | .ok (v₁, s₁), .ok (v₂, s₂) => a2Arr s₁ v₁ != a2Arr s₂ v₂
    | _, _ => true)

-- M3 (RC): `ugetBorrowed` adds no reference while `uget` adds one; shared `uset` copies.
private def a2ObjHeap : HeapState :=
  let (leaf, st₁) := HeapState.empty.allocHeapCtor 0 [] []
  let (_, st₂) := st₁.allocArr [.objPtr leaf] 4
  st₂
private def a2RcAfter (r : Except UBError (Val × HeapState)) (id : Nat) : Option Nat :=
  match r with | .ok (_, st) => some (st.getObjRefCount id) | .error _ => none
#guard a2RcAfter (LeanNative.Runtime.ArrSym.ugetBorrowed.sem .x86_64 [.objPtr 2, .u64 0] a2ObjHeap) 1 == some 1
#guard a2RcAfter (LeanNative.Runtime.ArrSym.uget.sem .x86_64 [.objPtr 2, .u64 0] a2ObjHeap) 1 == some 2
#guard a2RcAfter (LeanNative.Proofs.H3.ArrayBridgeA2.mutantUgetBorrowedInc .x86_64 [.objPtr 2, .u64 0] a2ObjHeap) 1 != some 1
private def a2Shared : HeapState := a2Heap.2.setObjRc a2Heap.1 2
#guard match LeanNative.Runtime.ArrSym.uset.sem .x86_64 [.objPtr a2Heap.1, .u64 0, tw 1] a2Shared with
  | .ok (.objPtr r, st) => r != a2Heap.1 && (st.readArr a2Heap.1).toOption == some ([tw 7, tw 9], 4)
  | _ => false
#guard match LeanNative.Proofs.H3.ArrayBridgeA2.mutantUsetNoCow [.objPtr a2Heap.1, .u64 0, tw 1] a2Shared with
  | .ok (_, st) => (st.readArr a2Heap.1).toOption != some ([tw 7, tw 9], 4)
  | _ => false
#guard match LeanNative.Runtime.ArrSym.pop.sem .x86_64 [.objPtr a2Heap.1] a2Shared with
  | .ok (.objPtr r, st) => r != a2Heap.1 && (st.readArr a2Heap.1).toOption == some ([tw 7, tw 9], 4)
  | _ => false

-- M4: `ptrAddrUnsafe` and the excluded names stay fail-closed.
#guard (LeanNative.Runtime.arrRuntimeArity? ``ptrAddrUnsafe).isNone
#guard (lowerRealLCNFDecl 64 a2Ctx ptrAddrDecl).isOk == false
#guard [``ptrAddrUnsafe, ``Array.get!Internal].all
  fun n => (LeanNative.Runtime.arrRuntimeCalleeShim? n).isNone

-- M5 (capacity dropped): the arity gate rejects a capacity-less call; the 0-ary `lean_mk_empty_array`
-- is a different entry.
#guard !LeanNative.Runtime.arrCallArityOk ``Array.mkEmpty 0
#guard !LeanNative.Runtime.arrCallArityOk ``Array.emptyWithCapacity 0
#guard LeanNative.Runtime.arrCallArityOk ``Array.mkEmpty 1
#guard LeanNative.Runtime.ArrSym.mkEmpty.sig.args.length == 0
#guard LeanNative.Runtime.ArrSym.mkEmptyCap.sig.args.length == 1
#guard match LeanNative.Runtime.ArrSym.mkEmptyCap.sem .x86_64 [] a2Heap.2 with
  | .error _ => true | .ok _ => false

-- M6 (erased arg left in place): without the drop the arities mismatch and parity is killed; the
-- gate rejects the erased-inclusive count.
#guard !checkA2Parity a2CtxNoDrop a2UgetDecl [.objPtr a2Heap.1, .u64 1] fun v _ => v == tw 9
#guard !checkA2Parity a2CtxNoDrop a2UsetDecl [.objPtr a2Heap.1, .u64 1, tw 4] fun _ _ => true
#guard !checkA2Parity a2CtxNoDrop a2ReplDecl [tw 3, tw 5] fun _ _ => true
#guard !LeanNative.Runtime.arrCallArityOk ``Array.uget 4
#guard !LeanNative.Runtime.arrCallArityOk ``Array.uset 5
#guard !LeanNative.Runtime.arrCallArityOk ``Array.replicate 3
#guard LeanNative.Runtime.arrCallArityOk ``Array.uset 3

-- The LLVM backend stays fail-closed on the A2 shims.
#guard [a2UgetDecl, a2UsetDecl, a2ReplDecl, a2PopDecl, a2UsizeDecl].all fun decl =>
  match lowerRealLCNFDecl 64 a2Ctx decl with
  | .ok d => (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] d).isSome
  | .error _ => false

/-! ## H3.2-C1a: closure application and partial application

With `allowClosures`, `let x := f a₁ … aₙ` on a closure variable lowers to `lean_apply_n` and
`let x := pap g a₁ … aₙ` to `lean_alloc_closure` plus one `lean_closure_set` per argument, through
the shims of the synthetic callees. Erased arguments are boxed as `lean_box(0)`, never dropped.
Parity runs the source under `closureCalleeSem?` and the lowered body under `closureBridgeFuncTable`. -/

#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureBridge.lowerRealLCNFDecl_sound_closure"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureBridge.lowerRealLCNFDecl_sound_closure_rt"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureBridge.funcsRel_closure"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureBridge.lowerRealLCNFDecl_sound_nat_arr_closure"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.lowerClosureApply_sound"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.lowerPap_sound"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ArrayBridge.lowerRealLCNFDecl_sound_closure"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureBridge.lowerRealLCNFDecl_sound"
#guard !LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.lowerRealLCNFDecl_sound_closure"

-- The synthetic callees name their entries; `lean_apply_17` does not exist.
#guard LeanNative.Proofs.H3.ClosureBridge.closureCalleeShim? closureAllocCallee == some "lean_native_rt_alloc_closure"
#guard LeanNative.Proofs.H3.ClosureBridge.closureCalleeShim? closureSetCallee == some "lean_native_rt_closure_set"
#guard LeanNative.Proofs.H3.ClosureBridge.closureCalleeShim? (closureApplyCallee 2) == some "lean_native_rt_apply_2"
#guard LeanNative.Proofs.H3.ClosureBridge.closureCalleeShim? (closureApplyCallee 17) == none
#guard LeanNative.Proofs.H3.ClosureBridge.closureCalleeShim? (closureApplyCallee 0) == none
#guard LeanNative.Runtime.ClosureRtSym.all.all fun r => !LeanNative.Semantics.builtinCallNames.contains r.shim

private def closCallees : List (Lean.Name × String) :=
  [(closureAllocCallee, "lean_native_rt_alloc_closure"), (closureSetCallee, "lean_native_rt_closure_set")] ++
    (List.range 16).map fun i => (closureApplyCallee (i + 1), s!"lean_native_rt_apply_{i + 1}")

/-- `test_f3` (a local declaration of arity 3) is closure function `7`. -/
private def closCtx : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true, allowClosures := true
    localCallees := closCallees, papTargets := [(`test_f3, 7, 3)] }

/-- The boxed entry of `test_f3` returns its arguments, so the result shows each slot. -/
private def closFns : LeanNative.Runtime.ClosureFnTable := fun i =>
  if i == 7 then some { funId := 7, sym := "test_f3___boxed", arity := 3, sem := fun as st => .ok (.tuple as, st) }
  else none

private def closSrc (fns : LeanNative.Runtime.ClosureFnTable) := LeanNative.Proofs.H3.ClosureBridge.closureCalleeSem? 16 fns
private def closTgt (fns : LeanNative.Runtime.ClosureFnTable) :=
  LeanNative.Proofs.H3.ClosureBridge.closureBridgeFuncTable 16 fns

/-- `pap test_f3 x ◾` then apply the closure to `x`: `lean_apply_1` saturates to `[x, box 0, x]`. -/
private def papDecl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_pap #[mkParam 1 obj] obj <|
    .let (mkLet 2 obj (.pap `test_f3 #[.fvar (fv 1), .erased] rfl)) <|
    .let (mkLet 3 obj (.fvar (fv 2) #[.fvar (fv 1)])) <|
    .return (fv 3)

/-- `f ◾ x` on a closure parameter `f` with one fixed slot: `lean_apply_2` with the erased boxed. -/
private def apply2Decl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_apply2 #[mkParam 1 obj, mkParam 2 obj] obj <|
    .let (mkLet 3 obj (.fvar (fv 1) #[.erased, .fvar (fv 2)])) <|
    .return (fv 3)

private def xv : Val := .u64 (LeanNative.Runtime.tagSmallWord 5)

/-- A closure of `test_f3` with one fixed slot `11`. -/
private def closHeap : Nat × HeapState :=
  match LeanNative.Runtime.allocClosureWithFixed HeapState.empty 7 3 [.u64 11] with
  | .ok p => p
  | .error _ => (0, HeapState.empty)

private def checkClosParityWith (lower : LNIRCode → LNIRCode) (ctx : RealBridgeCtx) (decl : Decl .impure)
    (args : List Val) (hst : HeapState) (expected : Val) : Bool :=
  match lowerRealLCNFDecl 64 ctx decl, evalRealLCNFDecl 64 ctx decl args hst (closSrc closFns) with
  | .ok lnir, .ok (vSrc, hstSrc) =>
    match evalDeclWith 64 (closTgt closFns) { lnir with body := lower lnir.body } args hst with
    | .ok (vTgt, hstTgt) => vSrc == expected && vTgt == expected && hstSrc == hstTgt
    | .error _ => false
  | _, _ => false

private def checkClosParity := checkClosParityWith id

-- Parity: the erased argument reaches the function as `lean_box(0)` (the model `0`) in its slot.
#guard checkClosParity closCtx papDecl [xv] HeapState.empty (.tuple [xv, .u64 0, xv])
#guard checkClosParity closCtx apply2Decl [.objPtr closHeap.1, xv] closHeap.2 (.tuple [.u64 11, .u64 0, xv])

-- The lowered calls: `lean_box(0)` then `alloc_closure(fun, arity, n)`, one `closure_set` per
-- argument, and `apply_n` with the closure plus every argument, erased ones included.
#guard match lowerRealLCNFDecl 64 closCtx papDecl with
  | .ok d => callArities d.body == [("lean_native_box_u64", 1), ("lean_native_rt_alloc_closure", 3),
      ("lean_native_rt_closure_set", 3), ("lean_native_rt_closure_set", 3), ("lean_native_rt_apply_1", 2)]
  | .error _ => false
#guard match lowerRealLCNFDecl 64 closCtx apply2Decl with
  | .ok d => callArities d.body == [("lean_native_box_u64", 1), ("lean_native_rt_apply_2", 3)]
  | .error _ => false

/-- Mutant (drop erased): remove the `lean_box(0)` bindings and their variables from the calls,
    re-targeting `apply_n` to `apply_{n-1}` and `alloc_closure` keeps its count. -/
private partial def dropErased (boxed : List VarId) : LNIRCode → LNIRCode
  | .letBind z _ (.scalar (.constU64 0)) (.letBind b _ (.call "lean_native_box_u64" [z'] _ _) k) =>
    if z == z' then dropErased (b :: boxed) k else
      .letBind z .i64 (.scalar (.constU64 0)) (dropErased boxed (.letBind b .objPtr (.call "lean_native_box_u64" [z'] .objPtr false) k))
  | .letBind dst ty (.call f as r e) k =>
    let as' := as.filter (fun a => !boxed.contains a)
    let f' := if f.startsWith "lean_native_rt_apply_" && as'.length < as.length then
      s!"lean_native_rt_apply_{as'.length - 1}" else f
    if f == "lean_native_rt_closure_set" && as'.length < as.length then dropErased boxed k
    else .letBind dst ty (.call f' as' r e) (dropErased boxed k)
  | .letBind dst ty v k => .letBind dst ty v (dropErased boxed k)
  | c => c

#guard !checkClosParityWith (dropErased []) closCtx apply2Decl [.objPtr closHeap.1, xv] closHeap.2
  (.tuple [.u64 11, .u64 0, xv])
#guard !checkClosParityWith (dropErased []) closCtx papDecl [xv] HeapState.empty (.tuple [xv, .u64 0, xv])
-- `rtApplyK` rejects the dropped arity.
#guard match (LeanNative.Runtime.ClosureRtSym.apply2.sem 16 closFns) [.objPtr closHeap.1, xv] closHeap.2 with
  | .error _ => true
  | .ok _ => false

/-- Mutant (pap lowering): drop every `closure_set`, leaving the fixed slots uninitialized. -/
private partial def dropSets : LNIRCode → LNIRCode
  | .letBind _ _ (.call "lean_native_rt_closure_set" _ _ _) k => dropSets k
  | .letBind dst ty v k => .letBind dst ty v (dropSets k)
  | c => c
#guard !checkClosParityWith dropSets closCtx papDecl [xv] HeapState.empty (.tuple [xv, .u64 0, xv])

/-- Mutant (pap lowering): the wrong arity in the pap target table is killed by parity. -/
private def closCtxBadArity : RealBridgeCtx := { closCtx with papTargets := [(`test_f3, 7, 4)] }
#guard !checkClosParity closCtxBadArity papDecl [xv] HeapState.empty (.tuple [xv, .u64 0, xv])

/-- Mutant (builtin collision): `apply_2` bound to the builtin `lean_native_box_u64` is intercepted by
    the builtin path, not the shim table, and parity is killed. -/
private def closCtxBuiltin : RealBridgeCtx :=
  { closCtx with localCallees := closCtx.localCallees.map fun (n, s) =>
      if n == closureApplyCallee 2 then (n, "lean_native_box_u64") else (n, s) }
private def closSrcBuiltin : Lean.Name → Option FnSem := fun n =>
  if n == closureApplyCallee 2 then some (LeanNative.Runtime.ClosureRtSym.apply2.sem 16 closFns) else closSrc closFns n
#guard match lowerRealLCNFDecl 64 closCtxBuiltin apply2Decl,
    evalRealLCNFDecl 64 closCtxBuiltin apply2Decl [.objPtr closHeap.1, xv] closHeap.2 closSrcBuiltin with
  | .ok lnir, .ok (vSrc, _) =>
    match evalDeclWith 64 (fun s => if s == "lean_native_box_u64" then some (LeanNative.Runtime.ClosureRtSym.apply2.sem 16 closFns)
        else closTgt closFns s) lnir [.objPtr closHeap.1, xv] closHeap.2 with
    | .ok (vTgt, _) => vTgt != vSrc
    | .error _ => true
  | _, _ => false

-- Fail closed: without `allowClosures`, an unknown (external) target, a saturated pap, or 17 args.
private def closCtxOff : RealBridgeCtx := { closCtx with allowClosures := false }
#guard (lowerRealLCNFDecl 64 closCtxOff papDecl).isOk == false
#guard (lowerRealLCNFDecl 64 closCtxOff apply2Decl).isOk == false

private def papExtDecl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_pap_ext #[mkParam 1 obj] obj <|
    .let (mkLet 2 obj (.pap ``Nat.add #[.fvar (fv 1)] rfl)) <|
    .return (fv 2)
#guard (lowerRealLCNFDecl 64 closCtx papExtDecl).isOk == false

private def papSatDecl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_pap_sat #[mkParam 1 obj] obj <|
    .let (mkLet 2 obj (.pap `test_f3 #[.fvar (fv 1), .fvar (fv 1), .fvar (fv 1)] rfl)) <|
    .return (fv 2)
#guard (lowerRealLCNFDecl 64 closCtx papSatDecl).isOk == false

private def apply17Decl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_apply17 #[mkParam 1 obj, mkParam 2 obj] obj <|
    .let (mkLet 3 obj (.fvar (fv 1) (Array.replicate 17 (.fvar (fv 2))))) <|
    .return (fv 3)
#guard (lowerRealLCNFDecl 64 closCtx apply17Decl).isOk == false

-- The LLVM backend stays fail-closed on the closure shims.
#guard match lowerRealLCNFDecl 64 closCtx papDecl with
  | .ok d => (LeanNative.Backend.LLVM.findUnsupportedLLVMCallInDecl [] d).isSome
  | .error _ => false

/-! ## H3.2-C1b: empty `pap` and local `pap F._boxed`

An empty `pap` (`num_fixed = 0`) of a positive-arity target lowers to `lean_alloc_closure(funId, k, 0)`;
a saturated `pap` and a zero-arity target stay rejected. `pap F._boxed` of a local `F` reuses `F`'s
`funId` and arity, and the closure code is the LNIR wrapper `closureBoxedSym funId`. -/

#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureBridgeC1b.lowerPapPure_empty_ok"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureBridgeC1b.lowerPapPure_saturated_rejected"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.H3.ClosureBridgeC1b.external_boxed_rejected"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.boxedWrapperBody_decRef_nodup"
#guard LeanNative.Proofs.isRegisteredTheorem "LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.mkBoxedWrapperDecl_params_length"

/-- `pap test_f3` with no argument, then apply it to three arguments. -/
private def papEmptyDecl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_pap_empty #[mkParam 1 obj] obj <|
    .let (mkLet 2 obj (.pap `test_f3 #[] rfl)) <|
    .let (mkLet 3 obj (.fvar (fv 2) #[.fvar (fv 1), .fvar (fv 1), .fvar (fv 1)])) <|
    .return (fv 3)

#guard checkClosParity closCtx papEmptyDecl [xv] HeapState.empty (.tuple [xv, xv, xv])
#guard match lowerRealLCNFDecl 64 closCtx papEmptyDecl with
  | .ok d => callArities d.body == [("lean_native_rt_alloc_closure", 3), ("lean_native_rt_apply_3", 4)]
  | .error _ => false

-- M1: a saturated `pap` (`n = arity`) and a zero-arity target stay rejected.
#guard (lowerRealLCNFDecl 64 closCtx papSatDecl).isOk == false
private def closCtxZero : RealBridgeCtx := { closCtx with papTargets := [(`test_f3, 7, 0)] }
#guard (lowerRealLCNFDecl 64 closCtxZero papEmptyDecl).isOk == false
#guard match LeanNative.Runtime.allocClosureRaw HeapState.empty 7 3 3 with
  | .error _ => true | .ok _ => false
#guard match LeanNative.Runtime.allocClosureRaw HeapState.empty 7 3 0 with
  | .ok _ => true | .error _ => false

/-! ### `pap F._boxed`: target resolution (M4, M5, M7) -/

private def c1bLocals : List Lean.Name := [`test_g, `test_f3, `test_h]
private def c1bArity : Lean.Name → Option Nat := fun n =>
  if n == `test_f3 then some 3 else if n == `test_g then some 2 else if n == `test_h then some 1 else none

-- `F._boxed` gets `F`'s own funId (its index) and arity; no funId is allocated or shifted.
#guard papTargetEntry? c1bLocals c1bArity `test_f3._boxed == some (`test_f3._boxed, 1, 3)
#guard papTargetEntry? c1bLocals c1bArity `test_f3 == some (`test_f3, 1, 3)
#guard papTargetEntry? c1bLocals c1bArity `test_h._boxed == some (`test_h._boxed, 2, 1)
#guard papTargetEntry? c1bLocals c1bArity `test_g == some (`test_g, 0, 2)
-- M7: external `._boxed` targets stay unknown.
#guard papTargetEntry? c1bLocals c1bArity `UInt64.ofNat._boxed == none
#guard papTargetEntry? c1bLocals c1bArity `Nat.decEq._boxed == none
#guard papTargetEntry? c1bLocals c1bArity ``Nat.add == none

/-- The `papTargets` the context builder produces for `c1bLocals`. -/
private def c1bTargets (fns : List Lean.Name) : List (Lean.Name × Nat × Nat) :=
  fns.filterMap (papTargetEntry? c1bLocals c1bArity)

/-- M5 mutant: allocate a fresh funId for each `._boxed` alias after the locals. -/
private def c1bTargetsFresh (fns : List Lean.Name) : List (Lean.Name × Nat × Nat) :=
  (fns.zip (List.range fns.length)).filterMap fun (fn, i) =>
    (papTargetEntry? c1bLocals c1bArity fn).map fun (n, f, a) =>
      if papTargetBase? c1bLocals fn != some fn then (n, c1bLocals.length + i, a) else (n, f, a)

/-- M5 mutant: off-by-one funId. -/
private def c1bTargetsShift (fns : List Lean.Name) : List (Lean.Name × Nat × Nat) :=
  (c1bTargets fns).map fun (n, f, a) => (n, f + 1, a)

/-- The pap of `test_f3._boxed` must name the same closure code as `test_f3`. -/
private def sameCode (tgts : List (Lean.Name × Nat × Nat)) : Bool :=
  (tgts.find? (·.1 == `test_f3._boxed)).map (·.2) == (tgts.find? (·.1 == `test_f3)).map (·.2) &&
  (tgts.find? (·.1 == `test_f3)).map (·.2.1) == some (c1bLocals.idxOf `test_f3)

#guard sameCode (c1bTargets [`test_f3._boxed, `test_f3])
#guard !sameCode (c1bTargetsFresh [`test_f3._boxed, `test_f3])
#guard !sameCode (c1bTargetsShift [`test_f3._boxed, `test_f3])

/-- `pap test_f3._boxed x` in a context whose targets come from `papTargetEntry?`. -/
private def papBoxedDecl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_pap_boxed #[mkParam 1 obj] obj <|
    .let (mkLet 2 obj (.pap `test_f3._boxed #[.fvar (fv 1)] rfl)) <|
    .let (mkLet 3 obj (.fvar (fv 2) #[.fvar (fv 1), .fvar (fv 1)])) <|
    .return (fv 3)

private def closCtxBoxed : RealBridgeCtx :=
  { closCtx with papTargets := [(`test_f3._boxed, 7, 3), (`test_f3, 7, 3)] }
#guard checkClosParity closCtxBoxed papBoxedDecl [xv] HeapState.empty (.tuple [xv, xv, xv])
#guard match lowerRealLCNFDecl 64 closCtxBoxed papBoxedDecl with
  | .ok d => callArities d.body == [("lean_native_rt_alloc_closure", 3), ("lean_native_rt_closure_set", 3),
      ("lean_native_rt_apply_2", 3)]
  | .error _ => false
-- M4: a wrong funId for the alias changes the closure code and is killed by parity.
private def closCtxBoxedBad : RealBridgeCtx :=
  { closCtx with papTargets := [(`test_f3._boxed, 8, 3), (`test_f3, 7, 3)] }
#guard !checkClosParity closCtxBoxedBad papBoxedDecl [xv] HeapState.empty (.tuple [xv, xv, xv])
-- M7: without an entry, `pap UInt64.ofNat._boxed` fails closed.
private def papBoxedExtDecl : Decl .impure :=
  let obj := ImpureType.object
  mkDecl `test_pap_boxed_ext #[] obj <|
    .let (mkLet 2 obj (.pap `UInt64.ofNat._boxed #[] rfl)) <|
    .return (fv 2)
#guard (lowerRealLCNFDecl 64 closCtxBoxed papBoxedExtDecl).isOk == false

/-! ### The wrapper body (M2, M3, M4, M6) -/

/-- `F (a : @& Obj) (b : Obj) (◾ : erased obj) (c : UInt64) (d : UInt8) : UInt64`. -/
private def wPs : List WParam :=
  [⟨.objPtr, true⟩, ⟨.objPtr, false⟩, ⟨.objPtr, false⟩, ⟨.i64, false⟩, ⟨.i8, false⟩]

private def wDecl : LNIRDecl := mkBoxedWrapperDecl 7 "l_F" wPs .i64

-- M6: arity counts the erased parameter; M4: the entry name is the funId's boxed symbol.
#guard wDecl.params.length == 5
#guard wDecl.name == LeanNative.Runtime.closureBoxedSym 7
#guard LeanNative.Runtime.decodeClosureBoxedSym? wDecl.name == some 7
#guard wDecl.name != "l_F"
-- M3: a `UInt64` result is heap boxed (`objPtr`), a `UInt8` one tagged.
#guard wDecl.retTy == .objPtr
#guard (mkBoxedWrapperDecl 7 "l_F" wPs .i8).retTy == .taggedPtr
#guard boxedTyOf .usize == .objPtr && boxedTyOf .f64 == .objPtr && boxedTyOf .f32 == .objPtr
#guard boxedTyOf .i1 == .taggedPtr && boxedTyOf .i32 == .taggedPtr
-- M2: released exactly once each: the `UInt64` box (var 3) then the borrowed `a` (var 0).
#guard LeanNative.Proofs.RealLCNFBridge.BoxedWrapper.decRefVars wDecl.body == [3, 0]
#guard mkBoxedWrapperDecl? 7 "l_F" [] .i64 == none

/-- Run the wrapper with `F` recording its arguments. -/
private def wFuncs (fSym : String) : String → Option FnSem := fun s =>
  if s == fSym then some (fun as st => .ok (.u64 (as.length.toUInt64 * 100), st)) else none

/-- Heap with the three object arguments and the `UInt64` box allocated (rc 1 each). -/
private def wHeap : List Nat × HeapState :=
  let (a, st) := HeapState.empty.allocHeapCtor 0 [] []
  let (b, st) := st.allocHeapCtor 0 [] []
  let (e, st) := st.allocHeapCtor 0 [] []
  let (c, st) := st.allocHeapCtor 0 [] [.u64 9]
  ([a, b, e, c], st)

private def wArgs : List Val :=
  match wHeap.1 with
  | [a, b, e, c] => [.objPtr a, .objPtr b, .objPtr e, .objPtr c, .u64 (LeanNative.Runtime.tagSmallWord 3)]
  | _ => []

/-- Reference counts of `[a, b, ◾, c]` after the wrapper ran: `a` and the box freed, `b`/`◾` owned by `F`. -/
private def wRcs (d : LNIRDecl) : Option (Val × List Nat) :=
  match evalDeclWith 64 (wFuncs "l_F") d wArgs wHeap.2 with
  | .ok (v, st) => some (v, wHeap.1.map st.getObjRefCount)
  | .error _ => none

#guard wRcs wDecl == some (.u64 500, [0, 1, 1, 0])

/-- M2 mutant: skip the release of the borrowed argument. -/
private def wSkipDec : LNIRDecl :=
  mkBoxedWrapperDecl 7 "l_F" (wPs.map fun p => { p with borrow := false }) .i64
#guard wRcs wSkipDec != wRcs wDecl

/-- M2 mutant: release the borrowed argument twice. -/
private def wDoubleDec : LNIRDecl :=
  { wDecl with body := .decRef 0 1 wDecl.body }
#guard wRcs wDoubleDec != wRcs wDecl

/-- M3 mutant: treat `UInt64` as tagged (no box release). -/
private def wTagged : LNIRDecl :=
  { wDecl with body := match wDecl.body with
    | .letBind a b c (.letBind d e f (.letBind g h i (.letBind j k l (.decRef _ _ rest)))) =>
      .letBind a b c (.letBind d e f (.letBind g h i (.letBind j k l rest)))
    | b => b }
#guard wRcs wTagged != wRcs wDecl

/-- M6 mutant: drop the erased parameter from the call. -/
private def wDropErased : LNIRDecl :=
  mkBoxedWrapperDecl 7 "l_F" (wPs.eraseIdx 2) .i64
#guard wDropErased.params.length != wDecl.params.length
#guard (match evalDeclWith 64 (wFuncs "l_F") wDropErased wArgs wHeap.2 with
  | .ok (v, _) => v != .u64 500 | .error _ => true)

/-- M4 mutant: the closure entry calls the boxed symbol itself instead of unboxed `F`. -/
private def wSelf : LNIRDecl := mkBoxedWrapperDecl 7 (LeanNative.Runtime.closureBoxedSym 7) wPs .i64
#guard wRcs wSelf == none

/-! ## H3.1-C1: single-constructor Stage 1D records with opaque object fields

`Rec.mk (name : String) (n : Nat) (tag : UInt64)`: one constructor, two object slots (`String`,
`Nat`) and one 8-byte scalar slot. Built by `allocCtor`, read by `.oproj` / `.sproj`, updated
by `.sset`, and dispatched by a single-alternative `cases`. Parity compares value and heap. -/

private def recSpec : RealLCNFBridge.RcCtorLayoutSpec :=
  { ctorName := `Rec.mk, cidx := 0, objSlots := 2, usizeSlots := 0, scalarSlots := [(some 0, .i64)] }

private def recCtx : RealBridgeCtx :=
  { arch := .x86_64, allowStage1DHeap := true, ctorLayouts := [(`Rec.mk, recSpec)] }

private def recCi : CtorInfo := { name := `Rec.mk, cidx := 0, size := 2, usize := 0, ssize := 8 }

/-- `Rec.mk "ab" 5 x`, then `.sset` the tag to `y`, a single-alt `cases`, `.sproj` the tag and
    `.oproj` the `Nat` field, returning `tag + unbox n` (`unbox` keeps the slot word). -/
private def recDecl : Decl .impure :=
  let obj := ImpureType.object
  let tob := ImpureType.tobject
  let u64 := ImpureType.uint64
  let alt : Code .impure :=
    .let (mkLet 7 u64 (.sproj 2 0 (fv 5) rfl)) <|
    .let (mkLet 8 tob (.oproj 1 (fv 5) rfl)) <|
    .let (mkLet 9 u64 (.unbox (fv 8) rfl)) <|
    .let (mkLet 10 u64 (.fap ``UInt64.add #[.fvar (fv 7), .fvar (fv 9)] rfl)) <|
    .dec (fv 5) 1 true false none (.return (fv 10)) rfl
  mkDecl `test_rec_record #[mkParam 1 u64, mkParam 2 u64] u64 <|
    .let (mkLet 3 (mkConst ``String) (.lit (.str "ab"))) <|
    .let (mkLet 4 tob (.lit (.nat 5))) <|
    .let (mkLet 5 obj (.ctor recCi #[.fvar (fv 3), .fvar (fv 4)] rfl)) <|
    .sset (fv 5) 2 0 (fv 2) u64
      (.cases (Cases.mk `Rec u64 (fv 5) #[.ctorAlt recCi alt rfl])) rfl

-- The `Nat` slot holds the tagged word of `5` (`2 * 5 + 1 = 11`); `unbox` reads the slot word.
#guard checkDeclParity 64 recCtx recDecl [.u64 1, .u64 37] (.u64 48)
#guard checkDeclParity 64 recCtx recDecl [.u64 1, .u64 0] (.u64 11)

-- `allocCtor` arity: the lowered allocation has exactly `objSlots` object arguments.
private partial def allocArities : LNIRCode → List (Nat × Nat)
  | .letBind _ _ (.allocCtor t os _) k => (t, os.length) :: allocArities k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => allocArities k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => allocArities k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => allocArities t ++ allocArities e
  | _ => []

#guard match lowerRealLCNFDecl 64 recCtx recDecl with
  | .ok d => (allocArities d.body).contains (0, recSpec.objSlots)
  | .error _ => false

-- Fail-closed: an object-argument count that differs from the layout is rejected.
private def recBadArityDecl : Decl .impure :=
  let u64 := ImpureType.uint64
  mkDecl `test_rec_bad_arity #[mkParam 1 u64] u64 <|
    .let (mkLet 3 (mkConst ``String) (.lit (.str "ab"))) <|
    .let (mkLet 5 ImpureType.object (.ctor recCi #[.fvar (fv 3)] rfl)) <|
    .dec (fv 5) 1 true false none (.return (fv 1)) rfl

#guard (lowerRealLCNFDecl 64 recCtx recBadArityDecl).isOk == false

/-! Mutants of the lowered record body, each killed by value/heap parity. -/

/-- Read scalar slot `1` instead of `0`. -/
private def mutScalarSlot : LNIRCode → LNIRCode
  | .letBind d ty (.ctorGetScalar o _ sty) k => .letBind d ty (.ctorGetScalar o 1 sty) k
  | .letBind d ty v k => .letBind d ty v (mutScalarSlot k)
  | c => c

/-- Read object field `0` (the `String`) where `1` (the `Nat`) is read. -/
private def mutObjField : LNIRCode → LNIRCode
  | .letBind d ty (.ctorGetObj o 1) k => .letBind d ty (.ctorGetObj o 0) k
  | .letBind d ty v k => .letBind d ty v (mutObjField k)
  | c => c

/-- Drop the `.sset` (the `lean_native_ctor_set_scalar` call). -/
private def mutDropSset : LNIRCode → LNIRCode
  | .letBind _ _ (.call "lean_native_ctor_set_scalar" _ _ _) k => k
  | .letBind d ty v k => .letBind d ty v (mutDropSset k)
  | c => c

/-- Swap the two object arguments of the allocation. -/
private def mutSwapObjs : LNIRCode → LNIRCode
  | .letBind d ty (.allocCtor t [a, b] ss) k => .letBind d ty (.allocCtor t [b, a] ss) k
  | .letBind d ty v k => .letBind d ty v (mutSwapObjs k)
  | c => c

private def recMutantKilled (mutate : LNIRCode → LNIRCode) (args : List Val) : Bool :=
  match lowerRealLCNFDecl 64 recCtx recDecl, evalRealLCNFDecl 64 recCtx recDecl args with
  | .ok lnir, .ok src =>
    match evalLoweredDecl 64 { lnir with body := mutate lnir.body } args with
    | .ok tgt => !(src == tgt)
    | .error _ => true
  | _, _ => false

#guard recMutantKilled mutScalarSlot [.u64 1, .u64 37]
#guard recMutantKilled mutObjField [.u64 1, .u64 37]
#guard recMutantKilled mutDropSset [.u64 1, .u64 37]
#guard recMutantKilled mutSwapObjs [.u64 1, .u64 37]
#guard !recMutantKilled id [.u64 1, .u64 37]

/-! Classification of single-constructor types (`isSupportedStage1DHeapAdtExpr`) and of opaque
    object fields (`isStage1DOpaqueObjFieldExpr`) on real environment types. -/

structure C1Pair where
  name : String
  n : Nat
  tag : UInt64

structure C1OneData where
  x : UInt64
  h : x < 10

structure C1OneDataNat where
  x : Nat
  h : x < 10

structure C1Wrap where
  s : String

structure C1Unit where

/-- `(heap?, opaque?)` of a type in the elaborated environment. -/
private def classifyC1 (e : Expr) : Lean.CoreM (Bool × Bool) := do
  let env ← getEnv
  return (isSupportedStage1DHeapAdtExpr env .x86_64 e, isStage1DOpaqueObjFieldExpr env e)

private def subtypeOf (t : Expr) : Expr :=
  mkApp2 (mkConst ``Subtype [1]) t (.lam `x t (mkConst ``True) .default)

#eval show Lean.CoreM Unit from do
  let pair := mkConst ``LeanNative.Tests.RealLCNFBridgeTests.C1Pair
  let cases : List (String × Expr × Bool × Bool) := [
    -- a two-data-field record with `String`/`Nat`/scalar fields is a heap record and an object
    ("C1Pair", pair, true, true),
    ("String", mkConst ``String, false, true),
    ("Nat", mkConst ``Nat, false, true),
    ("List Nat", mkApp (mkConst ``List [0]) (mkConst ``Nat), true, true),
    -- trivial structures Lean unboxes to their one relevant field
    ("Char", mkConst ``Char, false, false),
    ("Fin 3", mkApp (mkConst ``Fin) (mkNatLit 3), false, true),
    ("Subtype UInt64", subtypeOf (mkConst ``UInt64), false, false),
    ("Subtype Nat", subtypeOf (mkConst ``Nat), false, true),
    ("C1OneData", mkConst ``LeanNative.Tests.RealLCNFBridgeTests.C1OneData, false, false),
    ("C1OneDataNat", mkConst ``LeanNative.Tests.RealLCNFBridgeTests.C1OneDataNat, false, true),
    ("C1Wrap", mkConst ``LeanNative.Tests.RealLCNFBridgeTests.C1Wrap, false, true),
    ("C1Unit", mkConst ``LeanNative.Tests.RealLCNFBridgeTests.C1Unit, false, false),
    -- a partially applied type former is never a field type
    ("List", mkConst ``List [0], false, false),
    ("Prop", mkSort 0, false, false)]
  for (n, e, heap, opq) in cases do
    let got ← classifyC1 e
    unless got == (heap, opq) do
      Lean.throwError s!"C1 classification of {n}: expected {(heap, opq)}, got {got}"

-- The relevant-field count drops the proof field of `C1OneData` (one data field), so the
-- single-constructor gate never treats it as a two-field record.
#eval show Lean.CoreM Unit from do
  let env ← getEnv
  let some (.ctorInfo cv) := env.find? ``LeanNative.Tests.RealLCNFBridgeTests.C1OneData.mk
    | Lean.throwError "C1OneData.mk missing"
  match relevantCtorFieldTypes? env [] [] cv with
  | some [_] => pure ()
  | r => Lean.throwError s!"C1OneData relevant fields: {r.map (·.length)}"
  let some (.ctorInfo cp) := env.find? ``LeanNative.Tests.RealLCNFBridgeTests.C1Pair.mk
    | Lean.throwError "C1Pair.mk missing"
  match relevantCtorFieldTypes? env [] [] cp with
  | some [_, _, _] => pure ()
  | r => Lean.throwError s!"C1Pair relevant fields: {r.map (·.length)}"

/-! H3.1 Slice 5: `Bool` record fields, records with more than 8 fields, `.sproj` on a record
    parameter, compiler-synthesised aux declarations, and the scalar-tuple / slice guardrails. -/

structure S5Flag where
  name : String
  flag : Bool
  n : UInt64

@[noinline] def s5FlagMk (s : String) (n : UInt64) : S5Flag := ⟨s, n > 3, n * 2⟩
@[noinline] def s5FlagGet (r : S5Flag) : UInt64 := if r.flag then r.n else 1

structure S5Wide where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
  a4 : UInt64
  a5 : UInt64
  a6 : UInt64
  a7 : UInt64
  a8 : UInt64
  a9 : UInt64

@[noinline] def s5WideMk (x : UInt64) : S5Wide := ⟨x, x+1, x+2, x+3, x+4, x+5, x+6, x+7, x+8, x+9⟩
@[noinline] def s5WideSum (w : S5Wide) : UInt64 := w.a0 + w.a5 + w.a9

structure S5TooWide where
  b0 : UInt64
  b1 : UInt64
  b2 : UInt64
  b3 : UInt64
  b4 : UInt64
  b5 : UInt64
  b6 : UInt64
  b7 : UInt64
  b8 : UInt64
  b9 : UInt64
  b10 : UInt64
  b11 : UInt64
  b12 : UInt64
  b13 : UInt64
  b14 : UInt64
  b15 : UInt64
  b16 : UInt64
  b17 : UInt64
  b18 : UInt64
  b19 : UInt64
  b20 : UInt64
  b21 : UInt64
  b22 : UInt64
  b23 : UInt64
  b24 : UInt64
  b25 : UInt64
  b26 : UInt64
  b27 : UInt64
  b28 : UInt64
  b29 : UInt64
  b30 : UInt64
  b31 : UInt64
  b32 : UInt64

structure S5Signed where
  s : String
  i : Int8

@[noinline] def s5OptHeadD {α : Type} (d : α) (xs : List α) (k : UInt64) : Option α :=
  match xs with
  | [] => if k == 0 then none else some d
  | x :: _ => some x

@[noinline] def s5PairSwap (p : UInt64 × UInt64) : UInt64 × UInt64 := (p.2, p.1)
@[noinline] def s5BaFirst (b : @& ByteArray) : UInt64 :=
  if h : 0 < b.size then (b.get 0 h).toUInt64 else 0

private def s5Ingest (n : Name) : Lean.CoreM LNIRDecl := do
  let some d ← getLocalImpureDecl? n | Lean.throwError s!"no impure LCNF for {n}"
  ingestImpureDeclViaReal d #[] .x86_64 true

/-- Run the lowered constructor `mk` on `k` (a `String` parameter, if any, gets a dangling object
    id that is never read), then the lowered reader `get` on the result. -/
private def s5Run (mk get : LNIRDecl) (k : UInt64) : Option Val := do
  let env := match mk.params with
    | [p] => VarEnv.empty.bind p.id (.u64 k)
    | [s, p] => (VarEnv.empty.bind s.id (.objPtr 0)).bind p.id (.u64 k)
    | _ => VarEnv.empty
  let (o, st) ← (evalCode 4096 env .empty mk.body).toOption
  let p ← get.params.head?
  let (r, _) ← (evalCode 4096 (VarEnv.empty.bind p.id o) st get.body).toOption
  return r

private def u64Pair : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt64) (mkConst ``UInt64)
private def strNatPair : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``Nat)

-- Classification: `Bool` fields, > 8 fields and boxed `Prod`s are records; a scalar `Prod`, a record
-- of more than 32 fields and one with a signed field are not.
#eval show Lean.CoreM Unit from do
  let env ← getEnv
  let cases : List (String × Expr × Bool) := [
    ("S5Flag", mkConst ``S5Flag, true),
    ("S5Wide", mkConst ``S5Wide, true),
    ("Prod String Nat", strNatPair, true),
    ("Prod UInt64 UInt64", u64Pair, false),
    ("S5TooWide", mkConst ``S5TooWide, false),
    ("S5Signed", mkConst ``S5Signed, false)]
  for (n, e, want) in cases do
    unless isSupportedStage1DHeapAdtExpr env .x86_64 e == want do
      Lean.throwError s!"Slice 5 classification of {n}: expected {want}"
  unless lowerImpureType u64Pair (some env) matches .tuple [.i64, .i64] do
    Lean.throwError "Prod UInt64 UInt64 must lower to a scalar tuple"

-- A record with a `Bool` field: the flag lands in an `i8` scalar slot that `.sproj` reads back.
#eval show Lean.CoreM Unit from do
  let mk ← s5Ingest ``s5FlagMk
  let get ← s5Ingest ``s5FlagGet
  unless s5Run mk get 5 == some (.u64 10) && s5Run mk get 2 == some (.u64 1) do
    Lean.throwError s!"S5Flag round trip: {reprStr (s5Run mk get 5)} {reprStr (s5Run mk get 2)}"

-- A 10-field record lowers and its fields round-trip (`5 + 10 + 14 + 19 = 44` for `x = 10`).
#eval show Lean.CoreM Unit from do
  let mk ← s5Ingest ``s5WideMk
  let get ← s5Ingest ``s5WideSum
  unless s5Run mk get 10 == some (.u64 44) do
    Lean.throwError s!"S5Wide round trip: {reprStr (s5Run mk get 10)}"

-- `.sproj` on a record parameter with no enclosing `cases`: the parameter is seeded with its
-- constructor, which is what lets `s5WideSum`/`s5FlagGet` lower above.
#eval show Lean.CoreM Unit from do
  for (n, c) in [(``s5WideSum, ``S5Wide.mk), (``s5FlagGet, ``S5Flag.mk)] do
    let some d ← getLocalImpureDecl? n | Lean.throwError s!"no {n}"
    let seeds ← collectRecordParamCtorsM d .x86_64
    unless seeds.map (·.2) == [c] do
      Lean.throwError s!"{n} seeds {seeds.map (·.2)}"

-- A compiler-synthesised `_redArg` over `Option`/`List` qualifies (it has no kernel constant) and
-- lowers with boxed parameters and return.
#eval show Lean.CoreM Unit from do
  let n := Name.str ``s5OptHeadD "_redArg"
  let some d ← getLocalImpureDecl? n | Lean.throwError "no _redArg"
  unless (← getEnv).find? n |>.isNone do Lean.throwError "_redArg unexpectedly has a kernel constant"
  unless ← declQualifiesForStage1DHeapM d .x86_64 do Lean.throwError "_redArg should be Stage 1D"
  let ld ← s5Ingest n
  unless ld.params.map (·.ty) == [.taggedPtr, .taggedPtr, .i64] && ld.retTy == .taggedPtr do
    Lean.throwError s!"_redArg signature {reprStr (ld.params.map (·.ty))} → {reprStr ld.retTy}"

-- Guardrails: a scalar pair stays a Stage 1B `.tuple`, and a `ByteArray` declaration never becomes
-- Stage 1D (its parameter keeps `.sarray`).
#eval show Lean.CoreM Unit from do
  let some dp ← getLocalImpureDecl? ``s5PairSwap | Lean.throwError "no s5PairSwap"
  if ← declQualifiesForStage1DHeapM dp .x86_64 then Lean.throwError "s5PairSwap must stay Stage 1B"
  let lp ← s5Ingest ``s5PairSwap
  unless lp.params.map (·.ty) == [.tuple [.i64, .i64]] do
    Lean.throwError s!"s5PairSwap params {reprStr (lp.params.map (·.ty))}"
  let some db ← getLocalImpureDecl? ``s5BaFirst | Lean.throwError "no s5BaFirst"
  if ← declQualifiesForStage1DHeapM db .x86_64 then Lean.throwError "s5BaFirst must stay Stage 1B"

-- H3.2-BA-SIG (Slice 27): a Stage 1D `ByteArray` stays the boxed `lean_object *` it receives
-- (hosted targets); outside Stage 1D and on freestanding embedded targets it recovers `.sarray .i8`.
#guard recoverParamType true .objPtr (some (.sarray .i8)) == .objPtr
#guard recoverParamType false .objPtr (some (.sarray .i8)) == .sarray .i8
#guard recoverParamType true .objPtr (some (.sarray .i8)) true == .sarray .i8
#guard recoverParamType true .objPtr (some (.sarray .f64)) == .sarray .f64
#guard recoverParamType false .objPtr (some (.tuple [.i64, .i64])) == .tuple [.i64, .i64]
#guard recoverParamType true .objPtr (some (.tuple [.i64, .i64])) == .objPtr
#guard stage1DQualifies none true == false
#guard stage1DQualifies (some false) false == false
#guard stage1DQualifies (some false) true && stage1DQualifies (some true) false
#guard recordParamSeedable true false && !recordParamSeedable true true && !recordParamSeedable false false

/-! Killed mutants of the Slice 5 guardrails: each property holds for the real helper and fails
    for its mutant. -/

/-- The scalar `Prod` guard: `Prod UInt64 UInt64` is not a boxed record, `Prod String Nat` is. -/
private def prodGuardHolds (boxed : Environment → Expr → Bool) : Lean.CoreM Bool := do
  let env ← getEnv
  return !boxed env u64Pair && boxed env strNatPair

#eval show Lean.CoreM Unit from do
  unless ← prodGuardHolds stage1DRecordBoxed do Lean.throwError "prod guard"
  if ← prodGuardHolds (fun _ _ => true) then Lean.throwError "prod-guard mutant survived"

/-- `.sarray` preservation: a `FloatArray` slice parameter keeps its type even in a Stage 1D
    declaration, and a `ByteArray` one does outside Stage 1D (H3.2-BA-SIG, Slice 27: a Stage 1D
    `ByteArray` on a hosted target is the boxed object). -/
private def sarrayKept (recover : Bool → LNIRType → Option LNIRType → LNIRType) : Bool :=
  [true, false].all (fun s1d => recover s1d .objPtr (some (.sarray .f64)) == .sarray .f64) &&
    recover false .objPtr (some (.sarray .i8)) == .sarray .i8

#guard sarrayKept recoverParamType
#guard !sarrayKept fun s1d raw env? => if s1d then raw else recoverParamType s1d raw env?

/-- The trivial-wrapper guard: a type Lean unboxes is never seeded as a record parameter. -/
private def seedGuardHolds (seed : Bool → Bool → Bool) : Bool :=
  !seed true true && seed true false && !seed false false

#guard seedGuardHolds recordParamSeedable
#guard !seedGuardHolds fun heap _ => heap

end LeanNative.Tests.RealLCNFBridgeTests
