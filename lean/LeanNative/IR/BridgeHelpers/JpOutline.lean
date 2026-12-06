import Lean
import LeanNative.IR.BridgeHelpers.RealBridgeCtxAndSlices

/-!
# H3.4-JP-OUTLINE (Slice 40C-2): Pre-Bridge LCNF Join-Point Outlining (Option A)

Outlines join points (`.jp d k`) into private module helpers (`D.__jp_<idx>`) ONLY when
`jpExpandedSize {} c > jpExpansionBudget` (`100000`), keeping every below-budget declaration
bit-for-bit untouched.

Enforces all 6 quorum conditions (C1–C6):
- **Trigger guard**: when `jpExpandedSize {} c ≤ budget`, returns `(c, [])` unchanged.
- **C1 (synthetic callee registration)**: each helper `D.__jp_<idx>` (params `fvs ++ runtimeParams`)
  is registered in `ctx.localCallees`, `ctx.erasedDropCallees`, and `ctx.calleeParamAbi` with its
  exact `(isPtrAbi, borrow)` ABI, and checked for `ByteArray` slice/heap consistency.
- **C2 (jump-closed & acyclic scope)**: pre-flight SCC cycle check rejects any direct or mutual
  `.jp` jump cycle; rejects any `.jp` defined inside or referenced from a `.fun`; clears
  un-outlined outer join points when entering an outlined helper body so escaping jumps fail closed.
- **C3 (Stage 1D/flag inheritance + helper-ID `knownFVarCtors`)**: helpers inherit the caller's
  exact `arch`, `allowStage1DHeap`, `allowClosures`, hosted/non-exported/non-foreign status, and
  seed `knownFVarCtors` strictly on helper parameter `FVarId`s from the unique lexical `.jp` site.
- **C4 (tail-only ownership transfer)**: every `.jmp d.fvarId args` in `k` is rewritten strictly to
  tail-position `let _r := .fap D.__jp_<idx> (fvs ++ runtimeArgs); return _r` (after materializing
  any `.erased` argument at an `obj`/`tobj` slot; non-object erased args fail closed).
- **C5 (deterministic naming & ordering)**: deterministic `D.__jp_<idx>` / `<mangled>__jp_<idx>`
  naming by traversal index, deterministic scope-order `fvs`, deterministic synthetic `FVarId`s.
-/

namespace LeanNative.IR.JpOutline

open Lean
open Lean.Compiler.LCNF
open LeanNative.IR

/-- Deterministic suffix identifying JP-outlined private helper symbols. -/
def jpHelperMarker : String := "__jp_"

/-- Pure list-level substring check (kernel-provable). -/
def listHasSubstr : List Char → List Char → Bool
  | [], needle => needle.isEmpty
  | c :: rest, needle => needle.isPrefixOf (c :: rest) || listHasSubstr rest needle

/-- Whether a lowered LNIR symbol name is a JP-outlined private helper. -/
def isJpHelperSymbol (sym : String) : Bool :=
  listHasSubstr sym.toList jpHelperMarker.toList

/-- Deterministic Lean `Name` for the `idx`-th outlined join-point helper of `declName`. -/
def jpHelperName (declName : Lean.Name) (idx : Nat) : Lean.Name :=
  Lean.Name.str declName s!"{jpHelperMarker}{idx}"

/-- Deterministic mangled LNIR symbol for the `idx`-th outlined join-point helper. -/
def jpHelperSymbol (mangledDeclSym : String) (idx : Nat) : String :=
  s!"{mangledDeclSym}{jpHelperMarker}{idx}"

/-- Fail-closed error reasons for pre-bridge JP outlining. -/
inductive JpOutlineError where
  | recursiveJpCycle (jp : Lean.FVarId)
  | funReferencesJp
  | outerJpEscape (jp : Lean.FVarId)
  | unboundFreeVar (fv : Lean.FVarId)
  | jpArityMismatch (jp : Lean.FVarId) (expected got : Nat)
  | erasedArgMismatch (jp : Lean.FVarId) (paramIdx : Nat)
  | erasedParamUsedInBody (jp : Lean.FVarId) (param : Lean.FVarId)
  | duplicateParamFVar (jp : Lean.FVarId) (fv : Lean.FVarId)
  | stillOverBudget (name : Lean.Name) (expanded budget : Nat)
  deriving Repr, Inhabited, BEq

/-- Single-line diagnostic message for `JpOutlineError`. -/
def JpOutlineError.describe : JpOutlineError → String
  | .recursiveJpCycle jp =>
    s!"[lean-native] JP outline rejected: recursive join-point cycle involving `{jp.name}`"
  | .funReferencesJp =>
    "[lean-native] JP outline rejected: join point defined inside or referenced from nested `.fun`"
  | .outerJpEscape jp =>
    s!"[lean-native] JP outline rejected: jump to un-outlined outer join point `{jp.name}` escapes scope"
  | .unboundFreeVar fv =>
    s!"[lean-native] JP outline rejected: unbound free variable `{fv.name}` in join-point body"
  | .jpArityMismatch jp expected got =>
    s!"[lean-native] JP outline rejected: jump to `{jp.name}` arity mismatch (expected {expected}, got {got})"
  | .erasedArgMismatch jp idx =>
    s!"[lean-native] JP outline rejected: `.erased` argument at non-object parameter {idx} of `{jp.name}`"
  | .erasedParamUsedInBody jp p =>
    s!"[lean-native] JP outline rejected: dropped erased/void parameter `{p.name}` is referenced in `{jp.name}` body"
  | .duplicateParamFVar jp fv =>
    s!"[lean-native] JP outline rejected: join-point parameter `{fv.name}` shadows captured free variable in `{jp.name}`"
  | .stillOverBudget nm exp bud =>
    s!"[lean-native] JP outline rejected: `{nm}` remains over budget after outlining ({exp} > {bud})"

/-- Collect ALL operand `FVarId`s referenced in `LetValue .impure` (including `.pap` arguments). -/
def collectLetValueFVarsFull (acc : List Lean.FVarId) (lv : LetValue .impure) : List Lean.FVarId :=
  let add (xs : List Lean.FVarId) (id : Lean.FVarId) :=
    if xs.contains id then xs else xs ++ [id]
  let addArg (xs : List Lean.FVarId) : Arg .impure → List Lean.FVarId
    | .fvar id => add xs id
    | _ => xs
  match lv with
  | .lit _ | .erased => acc
  | .fvar id args => args.foldl addArg (add acc id)
  | .ctor _ args _ | .fap _ args _ | .pap _ args _ => args.foldl addArg acc
  | .reuse slot _ _ args _ => args.foldl addArg (add acc slot)
  | .oproj _ id _ | .uproj _ id _ | .sproj _ _ id _ | .box _ id _ | .unbox id _
  | .isShared id _ | .reset _ id _ => add acc id

/-- Default structural recursion fuel for pure AST traversals (exceeds any admissible AST depth). -/
def defaultOutlineFuel : Nat := 65536

/-- Total fuel-bounded version of `jpExpandedSize` (kernel-reducible). -/
def jpExpandedSizeAux : Nat → List (Lean.FVarId × Nat) →
    (Code .impure ⊕ List (Alt .impure)) → Nat
  | 0, _, _ => 0
  | _ + 1, _, .inr [] => 0
  | fuel + 1, jps, .inr (alt :: rest) =>
    jpExpandedSizeAux fuel jps (.inl alt.getCode) + jpExpandedSizeAux fuel jps (.inr rest)
  | fuel + 1, jps, .inl c =>
    match c with
    | .let _ k | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
    | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
      jpExpandedSizeAux fuel jps (.inl k) + 1
    | .fun d k _ =>
      jpExpandedSizeAux fuel jps (.inl d.value) + jpExpandedSizeAux fuel jps (.inl k) + 1
    | .jp d k =>
      let dSz := jpExpandedSizeAux fuel jps (.inl d.value)
      jpExpandedSizeAux fuel ((d.fvarId, dSz) :: jps) (.inl k) + 1
    | .jmp f _ =>
      ((jps.find? (fun (id, _) => id == f)).map Prod.snd |>.getD 0) + 1
    | .cases cs =>
      jpExpandedSizeAux fuel jps (.inr cs.alts.toList) + 1
    | .return _ | .unreach _ => 1

def jpExpandedSizePure (jps : List (Lean.FVarId × Nat)) (c : Code .impure)
    (fuel : Nat := defaultOutlineFuel) : Nat :=
  jpExpandedSizeAux fuel jps (.inl c)

/-- Collect free operand `FVarId`s in `Code .impure` (total, kernel-reducible). -/
def collectFreeFVarsAux : Nat → List Lean.FVarId → List Lean.FVarId →
    (Code .impure ⊕ List (Alt .impure)) → List Lean.FVarId
  | 0, _, acc, _ => acc
  | _ + 1, _, acc, .inr [] => acc
  | fuel + 1, bound, acc, .inr (alt :: rest) =>
    let bAlt := match alt with
      | .alt _ ps _ _ => ps.toList.map (·.fvarId) ++ bound
      | _ => bound
    let acc1 := collectFreeFVarsAux fuel bAlt acc (.inl alt.getCode)
    collectFreeFVarsAux fuel bound acc1 (.inr rest)
  | fuel + 1, bound, acc, .inl code =>
    match code with
    | .let decl k =>
      let acc1 := (collectLetValueFVarsFull [] decl.value).foldl
        (fun xs id => if bound.contains id || xs.contains id then xs else xs ++ [id]) acc
      collectFreeFVarsAux fuel (decl.fvarId :: bound) acc1 (.inl k)
    | .jp decl k =>
      let boundJp := decl.params.toList.map (·.fvarId) ++ (decl.fvarId :: bound)
      let acc1 := collectFreeFVarsAux fuel boundJp acc (.inl decl.value)
      collectFreeFVarsAux fuel (decl.fvarId :: bound) acc1 (.inl k)
    | .fun decl k _ =>
      let boundFn := decl.params.toList.map (·.fvarId) ++ (decl.fvarId :: bound)
      let acc1 := collectFreeFVarsAux fuel boundFn acc (.inl decl.value)
      collectFreeFVarsAux fuel (decl.fvarId :: bound) acc1 (.inl k)
    | .jmp _ args =>
      args.toList.foldl (fun xs a => match a with
        | .fvar id => if bound.contains id || xs.contains id then xs else xs ++ [id]
        | _ => xs) acc
    | .inc id _ _ _ k _ | .dec id _ _ _ _ k _ | .del id k _ | .setTag id _ k _ =>
      let acc1 := if bound.contains id || acc.contains id then acc else acc ++ [id]
      collectFreeFVarsAux fuel bound acc1 (.inl k)
    | .oset id _ y k _ =>
      let acc1 := if bound.contains id || acc.contains id then acc else acc ++ [id]
      let acc2 := match y with
        | .fvar z => if bound.contains z || acc1.contains z then acc1 else acc1 ++ [z]
        | _ => acc1
      collectFreeFVarsAux fuel bound acc2 (.inl k)
    | .uset id _ y k _ | .sset id _ _ y _ k _ =>
      let acc1 := if bound.contains id || acc.contains id then acc else acc ++ [id]
      let acc2 := if bound.contains y || acc1.contains y then acc1 else acc1 ++ [y]
      collectFreeFVarsAux fuel bound acc2 (.inl k)
    | .cases c =>
      let acc1 := if bound.contains c.discr || acc.contains c.discr then acc else acc ++ [c.discr]
      collectFreeFVarsAux fuel bound acc1 (.inr c.alts.toList)
    | .return id =>
      if bound.contains id || acc.contains id then acc else acc ++ [id]
    | .unreach _ => acc

def collectFreeFVarsFull (bound : List Lean.FVarId) (acc : List Lean.FVarId)
    (code : Code .impure) (fuel : Nat := defaultOutlineFuel) : List Lean.FVarId :=
  collectFreeFVarsAux fuel bound acc (.inl code)

/-- Collect all `.jmp` target `FVarId`s occurring anywhere inside `code` (total, deduplicated). -/
def collectJmpTargetsAux : Nat → List Lean.FVarId →
    (Code .impure ⊕ List (Alt .impure)) → List Lean.FVarId
  | 0, acc, _ => acc
  | _ + 1, acc, .inr [] => acc
  | fuel + 1, acc, .inr (alt :: rest) =>
    collectJmpTargetsAux fuel (collectJmpTargetsAux fuel acc (.inl alt.getCode)) (.inr rest)
  | fuel + 1, acc, .inl code =>
    match code with
    | .jmp j _ => if acc.contains j then acc else acc ++ [j]
    | .let _ k | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
    | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
      collectJmpTargetsAux fuel acc (.inl k)
    | .jp d k | .fun d k _ =>
      collectJmpTargetsAux fuel (collectJmpTargetsAux fuel acc (.inl d.value)) (.inl k)
    | .cases cs =>
      collectJmpTargetsAux fuel acc (.inr cs.alts.toList)
    | .return _ | .unreach _ => acc

def collectJmpTargets (acc : List Lean.FVarId) (code : Code .impure)
    (fuel : Nat := defaultOutlineFuel) : List Lean.FVarId :=
  collectJmpTargetsAux fuel acc (.inl code)

/-- Build the `.jp → .jp` jump adjacency list across `code` (total). -/
def collectJpJumpGraphAux : Nat → List (Lean.FVarId × List Lean.FVarId) →
    (Code .impure ⊕ List (Alt .impure)) → List (Lean.FVarId × List Lean.FVarId)
  | 0, acc, _ => acc
  | _ + 1, acc, .inr [] => acc
  | fuel + 1, acc, .inr (alt :: rest) =>
    collectJpJumpGraphAux fuel (collectJpJumpGraphAux fuel acc (.inl alt.getCode)) (.inr rest)
  | fuel + 1, acc, .inl code =>
    match code with
    | .jp d k =>
      let targets := collectJmpTargets [] d.value
      let acc1 := acc ++ [(d.fvarId, targets)]
      let acc2 := collectJpJumpGraphAux fuel acc1 (.inl d.value)
      collectJpJumpGraphAux fuel acc2 (.inl k)
    | .let _ k | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
    | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
      collectJpJumpGraphAux fuel acc (.inl k)
    | .fun d k _ =>
      collectJpJumpGraphAux fuel (collectJpJumpGraphAux fuel acc (.inl d.value)) (.inl k)
    | .cases cs =>
      collectJpJumpGraphAux fuel acc (.inr cs.alts.toList)
    | .jmp .. | .return _ | .unreach _ => acc

def collectJpJumpGraph (acc : List (Lean.FVarId × List Lean.FVarId))
    (code : Code .impure) (fuel : Nat := defaultOutlineFuel) : List (Lean.FVarId × List Lean.FVarId) :=
  collectJpJumpGraphAux fuel acc (.inl code)

/-- Pure fuel-bounded graph reachability (`src →+ dst`) over an explicit edge list. -/
def jpGraphReachesAux (edges : List (Lean.FVarId × List Lean.FVarId)) (dst : Lean.FVarId) :
    Nat → List Lean.FVarId → List Lean.FVarId → Bool
  | 0, _, _ => false
  | fuel + 1, visited, frontier =>
    match frontier with
    | [] => false
    | cur :: rest =>
      if cur == dst then true
      else if visited.contains cur then
        jpGraphReachesAux edges dst fuel visited rest
      else
        let nexts := (edges.find? (fun (k, _) => k == cur)).map Prod.snd |>.getD []
        jpGraphReachesAux edges dst fuel (cur :: visited) (nexts ++ rest)

/-- Exact SCC/cycle detector on the `.jp → .jp` jump graph: returns `some jp` iff some join point
    `jp` can reach itself via ≥ 1 `.jmp` edge (catching both direct self-loops and multi-node
    mutual `.jp` cycles). -/
def findJpCycle? (code : Code .impure) (astFuel : Nat := defaultOutlineFuel) : Option Lean.FVarId :=
  let edges := collectJpJumpGraph [] code astFuel
  let fuel := edges.length * (edges.length + 1) + edges.length + 4
  edges.findSome? fun (jp, nexts) =>
    if jpGraphReachesAux edges jp fuel [] nexts then some jp else none

/-- C2 check (total): true iff any `.fun` body defines a `.jp` or contains a `.jmp`. -/
def hasFunJpInteractionAux : Nat → Bool → (Code .impure ⊕ List (Alt .impure)) → Bool
  | 0, _, _ => true
  | _ + 1, _, .inr [] => false
  | fuel + 1, inFun, .inr (alt :: rest) =>
    hasFunJpInteractionAux fuel inFun (.inl alt.getCode) ||
    hasFunJpInteractionAux fuel inFun (.inr rest)
  | fuel + 1, inFun, .inl code =>
    match code with
    | .jp d k =>
      inFun || hasFunJpInteractionAux fuel inFun (.inl d.value) ||
      hasFunJpInteractionAux fuel inFun (.inl k)
    | .jmp .. => inFun
    | .fun d k _ =>
      hasFunJpInteractionAux fuel true (.inl d.value) ||
      hasFunJpInteractionAux fuel inFun (.inl k)
    | .let _ k | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
    | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
      hasFunJpInteractionAux fuel inFun (.inl k)
    | .cases cs =>
      hasFunJpInteractionAux fuel inFun (.inr cs.alts.toList)
    | .return _ | .unreach _ => false

def hasFunJpInteraction (inFun : Bool) (code : Code .impure)
    (fuel : Nat := defaultOutlineFuel) : Bool :=
  hasFunJpInteractionAux fuel inFun (.inl code)

/-- True iff `e` is an erased or `lcVoid` impure parameter type dropped from helper signatures
    (pure structural match, kernel-reducible without extern `Expr.beq`). -/
def isErasedOrVoidParamType : Lean.Expr → Bool
  | .mdata _ inner => isErasedOrVoidParamType inner
  | .const n [] => n == ``lcErased || n == ``lcVoid
  | _ => false

/-- Pure structural check for impure heap-object types (`obj` / `tobj`), kernel-reducible. -/
def isImpureObjTypePure : Lean.Expr → Bool
  | .mdata _ inner => isImpureObjTypePure inner
  | .const n [] => n == `obj || n == `tobj
  | _ => false

/-- Descriptor of one outlined private join-point helper (C1, C3, C5). -/
structure OutlinedJpHelper where
  index        : Nat
  decl         : Decl .impure
  symbol       : String
  paramTypes   : List (Lean.FVarId × LNIRType)
  knownCtors   : List (Lean.FVarId × Lean.Name)
  monoParamTys : List (Lean.FVarId × Lean.Expr)
  paramAbi     : List (Bool × Bool)
  deriving Inhabited

/-- Entry tracked top-down for each already-outlined enclosing join point. -/
structure OutlinedJpEntry where
  helperName : Lean.Name
  fvs        : Array Lean.FVarId
  jpParams   : Array (Param .impure)
  retType    : Lean.Expr

/-- Pure association-list lookup (kernel-reducible, no extern hashing). -/
def assocLookup {α : Type} (xs : List (Lean.FVarId × α)) (k : Lean.FVarId) : Option α :=
  (xs.find? (fun p => p.1 == k)).map Prod.snd

def assocInsert {α : Type} (xs : List (Lean.FVarId × α)) (k : Lean.FVarId) (v : α) :
    List (Lean.FVarId × α) :=
  (k, v) :: xs.filter (fun p => p.1 != k)

def assocErase {α : Type} (xs : List (Lean.FVarId × α)) (k : Lean.FVarId) :
    List (Lean.FVarId × α) :=
  xs.filter (fun p => p.1 != k)

/-- Lexical scope tracked during the single-pass top-down outline traversal (kernel-reducible). -/
structure OutlineScope where
  varTypes    : List (Lean.FVarId × Lean.Expr) := []
  varBorrows  : List (Lean.FVarId × Bool) := []
  varNames    : List (Lean.FVarId × Lean.Name) := []
  varOrder    : List Lean.FVarId := []
  knownCtors  : List (Lean.FVarId × Lean.Name) := []
  monoTypes   : List (Lean.FVarId × Lean.Expr) := []
  deriving Inhabited

def OutlineScope.pushVar (sc : OutlineScope) (fv : Lean.FVarId) (nm : Lean.Name)
    (ty : Lean.Expr) (borrow : Bool) : OutlineScope :=
  let ord := if sc.varOrder.contains fv then sc.varOrder else sc.varOrder ++ [fv]
  { sc with
    varTypes := assocInsert sc.varTypes fv ty
    varBorrows := assocInsert sc.varBorrows fv borrow
    varNames := assocInsert sc.varNames fv nm
    varOrder := ord }

def OutlineScope.pushParams (sc : OutlineScope) (ps : Array (Param .impure)) :
    OutlineScope :=
  ps.toList.foldl (fun s p => s.pushVar p.fvarId p.binderName p.type p.borrow) sc

structure OutlineState where
  nextHelperIdx : Nat := 0
  nextFreshVar  : Nat := 0
  helpers       : Array OutlinedJpHelper := #[]
  deriving Inhabited

def freshOutlineFVar (st : OutlineState) : Lean.FVarId × OutlineState :=
  let id := Lean.FVarId.mk (Lean.Name.mkStr2 "_jp_outline" s!"r_{st.nextFreshVar}")
  (id, { st with nextFreshVar := st.nextFreshVar + 1 })

def rewriteJmpArgsList (jpId : Lean.FVarId) (idx : Nat)
    (st : OutlineState) (erasedBinds : List (Lean.FVarId × Lean.Expr))
    (callArgs : List (Arg .impure)) :
    List (Param .impure) → List (Arg .impure) →
    Except JpOutlineError (List (Lean.FVarId × Lean.Expr) × List (Arg .impure) × OutlineState)
  | [], [] => .ok (erasedBinds, callArgs, st)
  | p :: ps, a :: as_ =>
    if isErasedOrVoidParamType p.type then
      rewriteJmpArgsList jpId (idx + 1) st erasedBinds callArgs ps as_
    else
      match a with
      | .fvar x =>
        rewriteJmpArgsList jpId (idx + 1) st erasedBinds (callArgs ++ [.fvar x]) ps as_
      | .erased =>
        if isImpureObjTypePure p.type then
          let (ev, st1) := freshOutlineFVar st
          rewriteJmpArgsList jpId (idx + 1) st1 (erasedBinds ++ [(ev, p.type)])
            (callArgs ++ [.fvar ev]) ps as_
        else
          .error (.erasedArgMismatch jpId idx)
  | ps, as_ => .error (.jpArityMismatch jpId (idx + ps.length) (idx + as_.length))

/-- Rewrite one `.jmp j args` to strictly tail-position `let _r := .fap helper args; return _r`
    (C4), dropping erased/void parameter slots and materializing `.erased` arguments at `obj`/`tobj`
    positions while rejecting non-object `.erased` arguments fail-closed. -/
def rewriteJmpToTailFap (jpId : Lean.FVarId) (entry : OutlinedJpEntry)
    (args : Array (Arg .impure)) (st : OutlineState) :
    Except JpOutlineError (Code .impure × OutlineState) :=
  if args.size != entry.jpParams.size then
    .error (.jpArityMismatch jpId entry.jpParams.size args.size)
  else
    match rewriteJmpArgsList jpId 0 st [] (entry.fvs.toList.map Arg.fvar)
        entry.jpParams.toList args.toList with
    | .error e => .error e
    | .ok (erasedBinds, callArgs, stCur) =>
      let (retFv, stEnd) := freshOutlineFVar stCur
      let callDecl : LetDecl .impure := {
        fvarId := retFv
        binderName := `_jp_res
        type := entry.retType
        value := .fap entry.helperName callArgs.toArray
      }
      let tailCode : Code .impure := .let callDecl (.return retFv)
      let wrapped := erasedBinds.foldr (fun (ev, ty) acc =>
        .let { fvarId := ev, binderName := `_jp_erased, type := ty, value := .erased } acc) tailCode
      .ok (wrapped, stEnd)

/-- Single-pass top-down JP outlining traversal (total fuel-bounded, C1–C5).
    When a `.jp d k` is encountered:
    1. Outlines `d.value` with `unoutlinedJps := {}` (C2: any jump inside `d.value` to a
       non-outlined outer `jp` fails closed with `.outerJpEscape`).
    2. Captures free variables of the rewritten body in deterministic `scope.varOrder`.
    3. Emits deterministic helper `declName.__jp_<idx>` with params `fvs ++ runtimeParams(d.params)`.
    4. Continues into `k` with `d.fvarId` mapped to the emitted helper in `outlined`. -/
def outlineStepAux
    (declName : Lean.Name) (mangledSym : String) (retType : Lean.Expr)
    (callerParamTypeMap : List (Lean.FVarId × LNIRType))
    (origKnownCtors : List (Lean.FVarId × Lean.Name))
    (origMonoTypes : List (Lean.FVarId × Lean.Expr))
    (lowerTy : Lean.Expr → LNIRType)
    (fuel : Nat)
    (sc : OutlineScope)
    (outlined : List (Lean.FVarId × OutlinedJpEntry))
    (unoutlinedJps : List Lean.FVarId)
    (st : OutlineState)
    (target : Code .impure ⊕ (Lean.FVarId × List (Alt .impure))) :
    Except JpOutlineError ((Code .impure ⊕ List (Alt .impure)) × OutlineState) :=
  match fuel with
  | 0 => .error (.stillOverBudget declName defaultOutlineFuel defaultOutlineFuel)
  | fuel + 1 =>
    match target with
    | .inr (_, []) => .ok (.inr [], st)
    | .inr (discr, alt :: rest) =>
      let altRes : Except JpOutlineError (Alt .impure × OutlineState) :=
        match alt with
        | .ctorAlt info body _ =>
          let scAlt := { sc with knownCtors := assocInsert sc.knownCtors discr info.name }
          match outlineStepAux declName mangledSym retType callerParamTypeMap
              origKnownCtors origMonoTypes lowerTy fuel scAlt outlined unoutlinedJps st (.inl body) with
          | .ok (.inl body', st1) => .ok (Alt.ctorAlt info body', st1)
          | .ok _ => .error (.stillOverBudget declName 0 0)
          | .error e => .error e
        | .alt ctorName ps body _ =>
          let scAlt := sc.pushParams ps
          match outlineStepAux declName mangledSym retType callerParamTypeMap
              origKnownCtors origMonoTypes lowerTy fuel scAlt outlined unoutlinedJps st (.inl body) with
          | .ok (.inl body', st1) => .ok (Alt.alt ctorName ps body', st1)
          | .ok _ => .error (.stillOverBudget declName 0 0)
          | .error e => .error e
        | .default body =>
          match outlineStepAux declName mangledSym retType callerParamTypeMap
              origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st (.inl body) with
          | .ok (.inl body', st1) => .ok (Alt.default body', st1)
          | .ok _ => .error (.stillOverBudget declName 0 0)
          | .error e => .error e
      match altRes with
      | .error e => .error e
      | .ok (alt', st1) =>
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st1 (.inr (discr, rest)) with
        | .ok (.inr rest', st2) => .ok (.inr (alt' :: rest'), st2)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
    | .inl code =>
      match code with
      | .let ld k =>
        let sc1 := sc.pushVar ld.fvarId ld.binderName ld.type false
        let sc2 := match ld.value with
          | .ctor info _ _ => { sc1 with knownCtors := assocInsert sc1.knownCtors ld.fvarId info.name }
          | _ => sc1
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc2 outlined unoutlinedJps st (.inl k) with
        | .ok (.inl k', st1) => .ok (.inl (.let ld k'), st1)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .inc x n c p k _ =>
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st (.inl k) with
        | .ok (.inl k', st1) => .ok (.inl (.inc x n c p k'), st1)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .dec x n c p opt k _ =>
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st (.inl k) with
        | .ok (.inl k', st1) => .ok (.inl (.dec x n c p opt k'), st1)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .del x k _ =>
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st (.inl k) with
        | .ok (.inl k', st1) => .ok (.inl (.del x k'), st1)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .oset x i y k _ =>
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st (.inl k) with
        | .ok (.inl k', st1) => .ok (.inl (.oset x i y k'), st1)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .uset x i y k _ =>
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st (.inl k) with
        | .ok (.inl k', st1) => .ok (.inl (.uset x i y k'), st1)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .sset x i off y ty k _ =>
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st (.inl k) with
        | .ok (.inl k', st1) => .ok (.inl (.sset x i off y ty k'), st1)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .setTag x cidx k _ =>
        let sc1 := { sc with knownCtors := assocErase sc.knownCtors x, monoTypes := assocErase sc.monoTypes x }
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc1 outlined unoutlinedJps st (.inl k) with
        | .ok (.inl k', st1) => .ok (.inl (.setTag x cidx k'), st1)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .fun fd k _ =>
        let sc1 := sc.pushVar fd.fvarId fd.binderName fd.type false
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc1 outlined unoutlinedJps st (.inl k) with
        | .ok (.inl k', st1) => .ok (.inl (.fun fd k'), st1)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .cases cs =>
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st (.inr (cs.discr, cs.alts.toList)) with
        | .ok (.inr newAlts, stCur) =>
          .ok (.inl (.cases (Cases.mk cs.typeName cs.resultType cs.discr newAlts.toArray)), stCur)
        | .ok _ => .error (.stillOverBudget declName 0 0)
        | .error e => .error e
      | .jmp j args =>
        match assocLookup outlined j with
        | some entry =>
          match rewriteJmpToTailFap j entry args st with
          | .ok (rew, st1) => .ok (.inl rew, st1)
          | .error e => .error e
        | none =>
          if unoutlinedJps.contains j then
            .ok (.inl (.jmp j args), st)
          else
            .error (.outerJpEscape j)
      | .return x => .ok (.inl (.return x), st)
      | .unreach ty => .ok (.inl (.unreach ty), st)
      | .jp d k =>
        let scBody := sc.pushParams d.params
        match outlineStepAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy fuel scBody outlined [] st (.inl d.value) with
        | .error e => .error e
        | .ok (.inr _, _) => .error (.stillOverBudget declName 0 0)
        | .ok (.inl body', st1) =>
          let rawFreeInBody := collectFreeFVarsFull [] [] body' (fuel + 1)
          match d.params.toList.find? (fun p => isErasedOrVoidParamType p.type && rawFreeInBody.contains p.fvarId) with
          | some badP => .error (.erasedParamUsedInBody d.fvarId badP.fvarId)
          | none =>
            let paramBound := d.params.toList.map (·.fvarId)
            let freeList := collectFreeFVarsFull paramBound [] body' (fuel + 1)
            match freeList.find? (fun fv => (assocLookup sc.varTypes fv).isNone) with
            | some unb => .error (.unboundFreeVar unb)
            | none =>
              match d.params.toList.find? (fun p => freeList.contains p.fvarId) with
              | some dupP => .error (.duplicateParamFVar d.fvarId dupP.fvarId)
              | none =>
                let fvsList : List Lean.FVarId :=
                  sc.varOrder.filter fun fv => freeList.contains fv
                let fvs : Array Lean.FVarId := fvsList.toArray
                let fvParamsList : List (Param .impure) := fvsList.map fun fv => {
                  fvarId := fv
                  binderName := (assocLookup sc.varNames fv).getD `fv
                  type := (assocLookup sc.varTypes fv).getD Lean.Compiler.LCNF.ImpureType.object
                  borrow := (assocLookup sc.varBorrows fv).getD false
                }
                let runtimeParamsList : List (Param .impure) :=
                  d.params.toList.filter fun p => !isErasedOrVoidParamType p.type
                let helperParamsList := fvParamsList ++ runtimeParamsList
                let idx := st1.nextHelperIdx
                let hName := jpHelperName declName idx
                let hSym := jpHelperSymbol mangledSym idx
                let helperDecl : Decl .impure := {
                  name := hName
                  levelParams := []
                  type := retType
                  params := helperParamsList.toArray
                  value := .code body'
                  inlineAttr? := none
                }
                let helperParamTypes : List (Lean.FVarId × LNIRType) :=
                  helperParamsList.map fun p =>
                    let ty := match callerParamTypeMap.find? (fun (fv, _) => fv == p.fvarId) with
                      | some (_, cTy) => cTy
                      | none => lowerTy p.type
                    (p.fvarId, ty)
                let helperParamAbi : List (Bool × Bool) :=
                  (helperParamsList.zip helperParamTypes).map fun (p, (_, ty)) =>
                    (RealLCNFBridge.isPtrSlotType ty, p.borrow)
                let fvKnownCtors : List (Lean.FVarId × Lean.Name) :=
                  fvParamsList.filterMap fun p =>
                    (assocLookup sc.knownCtors p.fvarId <|> assocLookup origKnownCtors p.fvarId).map
                      fun cn => (p.fvarId, cn)
                let rtKnownCtors : List (Lean.FVarId × Lean.Name) :=
                  runtimeParamsList.filterMap fun p =>
                    (assocLookup origKnownCtors p.fvarId).map fun cn => (p.fvarId, cn)
                let hMonoTys : List (Lean.FVarId × Lean.Expr) :=
                  helperParamsList.filterMap fun p =>
                    (assocLookup sc.monoTypes p.fvarId <|> assocLookup origMonoTypes p.fvarId).map
                      fun mt => (p.fvarId, mt)
                let helper : OutlinedJpHelper := {
                  index := idx
                  decl := helperDecl
                  symbol := hSym
                  paramTypes := helperParamTypes
                  knownCtors := fvKnownCtors ++ rtKnownCtors
                  monoParamTys := hMonoTys
                  paramAbi := helperParamAbi
                }
                let st2 : OutlineState := {
                  st1 with
                  nextHelperIdx := idx + 1
                  helpers := st1.helpers.push helper
                }
                let entry : OutlinedJpEntry := {
                  helperName := hName
                  fvs := fvs
                  jpParams := d.params
                  retType := retType
                }
                outlineStepAux declName mangledSym retType callerParamTypeMap
                  origKnownCtors origMonoTypes lowerTy fuel sc
                  (assocInsert outlined d.fvarId entry) unoutlinedJps st2 (.inl k)

def outlineCodeAux
    (declName : Lean.Name) (mangledSym : String) (retType : Lean.Expr)
    (callerParamTypeMap : List (Lean.FVarId × LNIRType))
    (origKnownCtors : List (Lean.FVarId × Lean.Name))
    (origMonoTypes : List (Lean.FVarId × Lean.Expr))
    (lowerTy : Lean.Expr → LNIRType)
    (sc : OutlineScope)
    (outlined : List (Lean.FVarId × OutlinedJpEntry))
    (unoutlinedJps : List Lean.FVarId)
    (st : OutlineState)
    (code : Code .impure)
    (fuel : Nat := defaultOutlineFuel) :
    Except JpOutlineError (Code .impure × OutlineState) :=
  match outlineStepAux declName mangledSym retType callerParamTypeMap
      origKnownCtors origMonoTypes lowerTy fuel sc outlined unoutlinedJps st (.inl code) with
  | .ok (.inl res, stEnd) => .ok (res, stEnd)
  | .ok (.inr _, _) => .error (.stillOverBudget declName 0 0)
  | .error e => .error e

def checkHelpersWithinBudget (budget : Nat) (fuel : Nat := defaultOutlineFuel) :
    List OutlinedJpHelper → Except JpOutlineError Unit
  | [] => .ok ()
  | h :: hs =>
    match h.decl.value with
    | .code hc =>
      let hExp := jpExpandedSizePure [] hc fuel
      if hExp > budget then .error (.stillOverBudget h.decl.name hExp budget)
      else checkHelpersWithinBudget budget fuel hs
    | .extern _ => checkHelpersWithinBudget budget fuel hs

/-- Pure pre-bridge join-point outliner (Option A, C1–C5).
    - Below or at `budget` (`jpExpandedSizePure [] c fuel ≤ budget`): returns `.ok (c, [])` unchanged!
    - Above `budget`: enforces C2 pre-flight cycle & `.fun` checks, outlines join points top-down
      into deterministic helpers `D.__jp_<idx>`, and verifies the rewritten main body and every
      helper body are within `budget`. -/
def jpOutlineCodePure
    (declName : Lean.Name) (mangledSym : String)
    (declParams : Array (Param .impure)) (retType : Lean.Expr)
    (callerParamTypeMap : List (Lean.FVarId × LNIRType))
    (origKnownCtors : List (Lean.FVarId × Lean.Name))
    (origMonoTypes : List (Lean.FVarId × Lean.Expr))
    (lowerTy : Lean.Expr → LNIRType)
    (code : Code .impure)
    (budget : Nat := jpExpansionBudget)
    (fuel : Nat := defaultOutlineFuel) :
    Except JpOutlineError (Code .impure × List OutlinedJpHelper) :=
  if jpExpandedSizePure [] code fuel ≤ budget then
    .ok (code, [])
  else match findJpCycle? code fuel with
    | some cyc => .error (.recursiveJpCycle cyc)
    | none =>
      if hasFunJpInteraction false code fuel then
        .error .funReferencesJp
      else
        let sc0 : OutlineScope :=
          ({ knownCtors := origKnownCtors, monoTypes := origMonoTypes } : OutlineScope).pushParams declParams
        match outlineCodeAux declName mangledSym retType callerParamTypeMap
            origKnownCtors origMonoTypes lowerTy sc0 [] [] {} code fuel with
        | .error e => .error e
        | .ok (mainCode, stEnd) =>
          let mainExp := jpExpandedSizePure [] mainCode fuel
          if mainExp > budget then
            .error (.stillOverBudget declName mainExp budget)
          else
            let hs := stEnd.helpers.toList
            match checkHelpersWithinBudget budget fuel hs with
            | .error e => .error e
            | .ok () => .ok (mainCode, hs)

/-- Check a target list against un-outlined outer join points (structural, kernel-provable). -/
def checkNoOuterEscape (outer : List Lean.FVarId) : List Lean.FVarId → Except JpOutlineError Unit
  | [] => .ok ()
  | t :: ts =>
    if outer.contains t then .error (.outerJpEscape t)
    else checkNoOuterEscape outer ts

/-- Pure helper for checking C2 scope-escape isolation on a single candidate body against a list of
    un-outlined outer join points (useful for direct proofs & unit tests). -/
def checkSingleJpOutlineScope (code : Code .impure) (unoutlinedOuter : List Lean.FVarId)
    (fuel : Nat := defaultOutlineFuel) :
    Except JpOutlineError Unit :=
  match findJpCycle? code fuel with
  | some cyc => .error (.recursiveJpCycle cyc)
  | none =>
    if hasFunJpInteraction false code fuel then
      .error .funReferencesJp
    else
      checkNoOuterEscape unoutlinedOuter (collectJmpTargets [] code fuel)

/-- Collect type `Expr`s occurring in a `Code .impure` block for `buildRealBridgeCtxM`. -/
private partial def collectJpCodeTypeExprs (acc : List Lean.Expr) (c : Code .impure) : List Lean.Expr :=
  let add (xs : List Lean.Expr) (e : Lean.Expr) := if xs.contains e then xs else xs ++ [e]
  match c with
  | .let d k => collectJpCodeTypeExprs (add acc d.type) k
  | .fun d k _ | .jp d k =>
    let acc1 := d.params.foldl (fun a p => add a p.type) (add acc d.type)
    collectJpCodeTypeExprs (collectJpCodeTypeExprs acc1 d.value) k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectJpCodeTypeExprs acc k
  | .cases cs =>
    cs.alts.foldl (fun a alt =>
      let a1 := match alt with
        | .alt _ ps _ _ => ps.foldl (fun b p => add b p.type) a
        | _ => a
      collectJpCodeTypeExprs a1 alt.getCode) (add acc cs.resultType)
  | .jmp .. | .return _ | .unreach _ => acc

/-- Collect constructor names and callee names occurring in a `Code .impure` block. -/
private partial def collectJpCodeCtorsAndCallees (ctors callees : List Lean.Name)
    (c : Code .impure) : List Lean.Name × List Lean.Name :=
  let add (xs : List Lean.Name) (n : Lean.Name) := if xs.contains n then xs else xs ++ [n]
  match c with
  | .let d k =>
    let (ct1, ca1) := match d.value with
      | .ctor info _ _ => (add ctors info.name, callees)
      | .reuse _ info _ _ _ => (add ctors info.name, callees)
      | .fap fn _ _ | .pap fn _ _ => (ctors, add callees fn)
      | _ => (ctors, callees)
    collectJpCodeCtorsAndCallees ct1 ca1 k
  | .fun d k _ | .jp d k =>
    let (ct1, ca1) := collectJpCodeCtorsAndCallees ctors callees d.value
    collectJpCodeCtorsAndCallees ct1 ca1 k
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectJpCodeCtorsAndCallees ctors callees k
  | .cases cs =>
    cs.alts.foldl (fun (ct, ca) alt =>
      let ct' := match alt with
        | .ctorAlt info _ _ => add ct info.name
        | .alt ctorName _ _ _ => add ct ctorName
        | .default _ => ct
      collectJpCodeCtorsAndCallees ct' ca alt.getCode) (ctors, callees)
  | .jmp .. | .return _ | .unreach _ => (ctors, callees)

/-- Extend a `RealBridgeCtx` with all synthetic JP-outlined helper registrations (C1:
    `localCallees`, `erasedDropCallees`, and `calleeParamAbi`). -/
def extendCtxWithJpHelpers (ctx : RealLCNFBridge.RealBridgeCtx) (helpers : List OutlinedJpHelper) :
    RealLCNFBridge.RealBridgeCtx :=
  let synLocalCallees := helpers.map fun h => (h.decl.name, h.symbol)
  let synErasedDrop := helpers.map fun h => h.decl.name
  let synParamAbi := helpers.map fun h => (h.decl.name, h.paramAbi)
  { ctx with
    localCallees := ctx.localCallees ++ synLocalCallees
    erasedDropCallees := ctx.erasedDropCallees ++ synErasedDrop
    calleeParamAbi := ctx.calleeParamAbi ++ synParamAbi }

/-- Structural helper lowering a list of outlined JP helpers. -/
def lowerOutlinedHelpersList (fuel : Nat) (ctxExt : RealLCNFBridge.RealBridgeCtx) :
    List OutlinedJpHelper → Except String (List LNIRDecl)
  | [] => .ok []
  | h :: hs =>
    let hCtx : RealLCNFBridge.RealBridgeCtx := {
      ctxExt with
      paramTypeMap := h.paramTypes
      knownFVarCtors := h.knownCtors
    }
    match RealLCNFBridge.lowerRealLCNFDecl fuel hCtx h.decl h.symbol with
    | .error e => .error e
    | .ok hd =>
      match lowerOutlinedHelpersList fuel ctxExt hs with
      | .error e => .error e
      | .ok rest => .ok (hd :: rest)

/-- Pure functional lowering of a declaration with JP outlining (used by proofs and tests):
    runs `jpOutlineCodePure`, registers all synthetic helpers in `ctx`, and lowers the rewritten
    main declaration plus every helper declaration through `RealLCNFBridge.lowerRealLCNFDecl`. -/
def lowerJpOutlinedModulePure (fuel : Nat) (ctx : RealLCNFBridge.RealBridgeCtx)
    (decl : Decl .impure) (mangledSym : String := decl.name.toString)
    (budget : Nat := jpExpansionBudget) (astFuel : Nat := defaultOutlineFuel) :
    Except String (LNIRDecl × List LNIRDecl) :=
  match decl.value with
  | .extern _ =>
    .error s!"[lean-native] Unsupported extern declaration `{decl.name}`"
  | .code c =>
    let lowerTy (e : Lean.Expr) : LNIRType := RealLCNFBridge.lowerGroundImpureTypeWith ctx e
    match jpOutlineCodePure decl.name mangledSym decl.params decl.type
        ctx.paramTypeMap [] [] lowerTy c budget astFuel with
    | .error e => .error e.describe
    | .ok (mainCode, helpers) =>
      let ctxExt := extendCtxWithJpHelpers ctx helpers
      match lowerOutlinedHelpersList fuel ctxExt helpers with
      | .error e => .error e
      | .ok helperDecls =>
        let mainDecl : Decl .impure := { decl with value := .code mainCode }
        match RealLCNFBridge.lowerRealLCNFDecl fuel ctxExt mainDecl mangledSym with
        | .error e => .error e
        | .ok md => .ok (md, helperDecls)

/-- Exponential diamond join-point chain generator (`2^n` inlined LCNF nodes, `O(n)` AST size):
    `jp j_0 (x_0 : UInt64) := return (x_0 + 1)`
    `jp j_{k+1} (x_{k+1} : UInt64) := cases (x_{k+1} == 0) | false => jmp j_k (x_{k+1}+1) | true => jmp j_k (x_{k+1}+2)`
    `jmp j_{n-1} a` (for `n ≥ 1`), or `return a` for `n = 0`. -/
def jpChainDecl (n : Nat) (declName : Lean.Name := `jpChain) : Decl .impure :=
  let u64Ty := Lean.Compiler.LCNF.ImpureType.uint64
  let boolTy := Lean.mkConst ``Bool
  let aFv := Lean.FVarId.mk (Lean.Name.mkSimple "a")
  let aParam : Param .impure := { fvarId := aFv, binderName := `a, type := u64Ty, borrow := false }
  let mkAdd1 (pfx : String) (xFv : Lean.FVarId) (delta : Nat) (k : Lean.FVarId → Code .impure) :
      Code .impure :=
    let cFv := Lean.FVarId.mk (Lean.Name.mkSimple s!"{pfx}_c")
    let rFv := Lean.FVarId.mk (Lean.Name.mkSimple s!"{pfx}_r")
    .let { fvarId := cFv, binderName := `c, type := u64Ty, value := .lit (.uint64 delta.toUInt64) }
      (.let { fvarId := rFv, binderName := `r, type := u64Ty,
              value := .fap ``UInt64.add #[.fvar xFv, .fvar cFv] }
        (k rFv))
  let body : Code .impure :=
    match n with
    | 0 => .return aFv
    | m + 1 =>
      let j0Fv := Lean.FVarId.mk (Lean.Name.mkSimple "j0")
      let p0Fv := Lean.FVarId.mk (Lean.Name.mkSimple "p0")
      let j0Decl : FunDecl .impure :=
        FunDecl.mk j0Fv `j0 #[{ fvarId := p0Fv, binderName := `p0, type := u64Ty, borrow := false }]
          u64Ty (mkAdd1 "s0" p0Fv 1 .return)
      let rec buildChain (idx : Nat) (prevJp : Lean.FVarId) (rem : Nat) : Code .impure :=
        match rem with
        | 0 => .jmp prevJp #[.fvar aFv]
        | r + 1 =>
          let jFv := Lean.FVarId.mk (Lean.Name.mkSimple s!"j{idx}")
          let pFv := Lean.FVarId.mk (Lean.Name.mkSimple s!"p{idx}")
          let zFv := Lean.FVarId.mk (Lean.Name.mkSimple s!"z{idx}")
          let eqFv := Lean.FVarId.mk (Lean.Name.mkSimple s!"eq{idx}")
          let altFalse := mkAdd1 s!"f{idx}" pFv 1 (fun rv => .jmp prevJp #[.fvar rv])
          let altTrue := mkAdd1 s!"t{idx}" pFv 2 (fun rv => .jmp prevJp #[.fvar rv])
          let jBody : Code .impure :=
            .let { fvarId := zFv, binderName := `z, type := u64Ty, value := .lit (.uint64 0) }
              (.let { fvarId := eqFv, binderName := `eq, type := boolTy,
                      value := .fap ``UInt64.decEq #[.fvar pFv, .fvar zFv] }
                (.cases (Cases.mk ``Bool u64Ty eqFv #[
                  .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } altFalse rfl,
                  .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } altTrue rfl
                ])))
          let jDecl : FunDecl .impure :=
            FunDecl.mk jFv (Lean.Name.mkSimple s!"j{idx}")
              #[{ fvarId := pFv, binderName := Lean.Name.mkSimple s!"p{idx}", type := u64Ty, borrow := false }]
              u64Ty jBody
          .jp jDecl (buildChain (idx + 1) jFv r)
      .jp j0Decl (buildChain 1 j0Fv m)
  { name := declName, levelParams := [], type := u64Ty, params := #[aParam], value := .code body, inlineAttr? := none }

/-- Collect caller's mono parameter types + propagated mono types for C3 helper seeding. -/
private def collectCallerMonoTypesM (decl : Decl .impure) (code : Code .impure)
    (isStage1DHeap : Bool) :
    Lean.CoreM (Std.HashMap Lean.FVarId Lean.Expr × Std.HashMap Lean.FVarId Lean.Name) := do
  if !isStage1DHeap then
    return ({}, collectFVarCtors code)
  let env ← getEnv
  let mut monoTypes : Std.HashMap Lean.FVarId Lean.Expr := {}
  let mut seed : Std.HashMap Lean.FVarId Lean.Name := {}
  if let some md ← Lean.Compiler.LCNF.getMonoDecl? decl.name then
    if md.params.size == decl.params.size &&
        (decl.params.toList.zip md.params.toList).all (fun (p, mp) => p.fvarId == mp.fvarId) then
      for (p, mp) in decl.params.toList.zip md.params.toList do
        if !mp.type.hasLooseBVars then
          monoTypes := monoTypes.insert p.fvarId mp.type
        if isImpureClosureObjType p.type then
          if let some ctorName ← singleCtorBoxedCtorM mp.type then
            seed := seed.insert p.fvarId ctorName
  let (mono1, seed1) ← propagateSingleCtorCodeM env monoTypes seed seed code
  let known1 := collectFVarCtors code seed1
  if known1.size > seed1.size then
    let (mono2, seed2) ← propagateSingleCtorCodeM env mono1 known1 known1 code
    return (mono2, collectFVarCtors code seed2)
  else
    return (mono1, known1)

/-- Seed and propagate `knownFVarCtors` for one outlined helper using ONLY its own parameter
    `FVarId`s (C3). -/
private def collectHelperKnownCtorsM (h : OutlinedJpHelper) (hCode : Code .impure)
    (isStage1DHeap : Bool) : Lean.CoreM (Std.HashMap Lean.FVarId Lean.Name) := do
  if !isStage1DHeap then
    return collectFVarCtors hCode
  let env ← getEnv
  let mono0 : Std.HashMap Lean.FVarId Lean.Expr :=
    h.monoParamTys.foldl (fun m (fv, ty) => m.insert fv ty) {}
  let seed0 : Std.HashMap Lean.FVarId Lean.Name :=
    h.knownCtors.foldl (fun m (fv, cn) => m.insert fv cn) {}
  let (mono1, seed1) ← propagateSingleCtorCodeM env mono0 seed0 seed0 hCode
  let known1 := collectFVarCtors hCode seed1
  if known1.size > seed1.size then
    let (_, seed2) ← propagateSingleCtorCodeM env mono1 known1 known1 hCode
    return collectFVarCtors hCode seed2
  else
    return known1

/-- Check whether `decl`'s pre-normalized body exceeds `jpExpansionBudget`. -/
def declExceedsJpBudget (decl : Decl .impure) (budget : Nat := jpExpansionBudget) : Bool :=
  match decl.value with
  | .extern _ => false
  | .code rawC0 =>
    let rawC := PanicNullaryFusion.fusePanicNullaryCode {} (PtrEqFusion.fusePtrEqCode rawC0)
    jpExpandedSizePure [] rawC > budget

/-- Full `CoreM` ingestion for an over-budget declaration via Option A JP outlining (C1–C5).
    Returns `(mainDecl, jpHelperDecls)` through the existing private-helper channel. -/
def ingestJpOutlinedDeclViaReal (decl : Decl .impure)
    (localDeclNames : Array Lean.Name := #[]) (arch : TargetArch := .x86_64)
    (allowRcAdt : Bool := false) (allowClosures : Bool := false)
    (libDeclNames : Array Lean.Name := #[]) (libCopy : Bool := false)
    (papLocalBase : Nat := localDeclNames.size)
    (papLibNames? : Option (Array Lean.Name) := none)
    (budget : Nat := jpExpansionBudget) :
    Lean.CoreM (LNIRDecl × List LNIRDecl) := do
  let env ← getEnv
  if ← declUsesSignedScalarLocally decl then
    Lean.throwError s!"[lean-native] Unsupported signed integer type (`Int*` / `ISize`) in `{decl.name}`"
  let metaInfo0 := getLCNFDeclMetadata env decl.name
  let metaInfo := if libCopy then libCopyMetadata metaInfo0 else metaInfo0
  if libCopy && !LeanNative.Runtime.libCalleeAdmit metaInfo.initReason then
    Lean.throwError (s!"[lean-native] Library callee `{decl.name}` is not compiled from its Lean body " ++
      s!"({metaInfo.initReason.tag})")
  if metaInfo.isExtern then
    Lean.throwError s!"[lean-native] Unsupported extern declaration `{decl.name}` in Stage 1B"
  if metaInfo.hasForeignImpl then
    Lean.throwError s!"[lean-native] Unsupported declaration `{decl.name}` with a foreign implementation ({metaInfo.initReason.tag}) in Stage 1B"
  let isExported := !libCopy && (Lean.getExportNameFor? env decl.name).isSome
  let isStage1DHeap ← if allowRcAdt && !isExported then
      declQualifiesForStage1DHeapM decl arch (allowClosures && allowRcAdt) (allowBoxed := true) (ignoreExport := libCopy)
    else pure false
  let closuresOn := allowClosures && isStage1DHeap
  checkEnvConstSignatureM env decl.name arch isExported isStage1DHeap closuresOn (allowBoxed := true)
  let initSt : BridgeState := {
    mangledSymbol := metaInfo.mangledSymbol, isSimpleGround := metaInfo.isSimpleGround,
    selfDeclName := decl.name, localDeclNames := if libCopy then #[] else localDeclNames,
    papLocalBase := if libCopy then papLocalBase else localDeclNames.size,
    papLibNames? := papLibNames?,
    libDeclNames := libDeclNames, arch := arch,
    allowStage1DHeap := isStage1DHeap, allowClosures := closuresOn }
  let action : BridgeM (LNIRDecl × List LNIRDecl) := do
    let envParamTys ← collectDeclExplicitParamTypesM env decl.name
    let mut paramTypeMap : List (Lean.FVarId × LNIRType) := []
    let mut embeddedExportSliceFVars : Lean.FVarIdSet := {}
    let mut normParams : Array (Param .impure) := #[]
    let mut pIdx : Nat := 0
    for p in decl.params do
      let rawPTy ← lowerBridgeType p.type
      let pTy := recoverParamType isStage1DHeap rawPTy envParamTys[pIdx]? arch.isFreestandingEmbedded
      let forceEmbeddedBorrow := isSupportedSliceType pTy && isExported && arch.isFreestandingEmbedded
      if isSupportedSliceType pTy && !p.borrow && !forceEmbeddedBorrow then
        Lean.throwError s!"[lean-native] Non-borrowed slice parameter `{p.binderName}` in `{decl.name}` requires borrow (@&)"
      if forceEmbeddedBorrow then
        embeddedExportSliceFVars := embeddedExportSliceFVars.insert p.fvarId
      normParams := normParams.push (if forceEmbeddedBorrow then { p with borrow := true } else p)
      checkBridgeType s!"parameter `{p.binderName}` of `{decl.name}`" p.type pTy true (!isExported || arch.isFreestandingEmbedded)
      let _ ← internFVar p.fvarId pTy true
      paramTypeMap := paramTypeMap ++ [(p.fvarId, pTy)]
      pIdx := pIdx + 1
    let retTy ← lowerBridgeType decl.type
    checkBridgeType s!"return type of `{decl.name}`" decl.type retTy true
    match decl.value with
    | .extern _ =>
      Lean.throwError s!"[lean-native] Unsupported extern declaration `{decl.name}` in Stage 1B"
    | .code rawC0 =>
      let rawC := PanicNullaryFusion.fusePanicNullaryCode {} (PtrEqFusion.fusePtrEqCode rawC0)
      let baSliceFVars : Lean.FVarIdSet := paramTypeMap.foldl (fun acc (fv, ty) =>
        if ty == .sarray .i8 then acc.insert fv else acc) {}
      let rawC1 := if !arch.isWasm && !baSliceFVars.isEmpty then
        normalizeSliceByteArrayIsEmpty baSliceFVars rawC
      else rawC
      let c ← if arch.isFreestandingEmbedded then
        normalizeEmbeddedSliceGetBang {} embeddedExportSliceFVars rawC1
      else pure rawC1
      let declNorm : Decl .impure := { decl with params := normParams, value := .code c }
      checkImpureLetTypesM c
      checkPanicDefaultsM {} c
      let (origMonoTypes, origKnownCtors) ← collectCallerMonoTypesM declNorm c isStage1DHeap
      let lowerTy (e : Lean.Expr) : LNIRType := lowerImpureType e (some env)
      let (mainCode, helpers) ← match jpOutlineCodePure declNorm.name metaInfo.mangledSymbol
          declNorm.params declNorm.type paramTypeMap origKnownCtors.toList origMonoTypes.toList lowerTy c budget with
        | .ok res => pure res
        | .error err => Lean.throwError err.describe
      -- Lower each outlined helper with C1 registration + C3 exact flag/knownFVarCtors inheritance.
      let mut helperLNIRs : List LNIRDecl := []
      for h in helpers do
        -- C1/ByteArray slice invariant check on helper params
        for (p, (_, ty)) in h.decl.params.toList.zip h.paramTypes do
          if isSupportedSliceType ty && !p.borrow then
            Lean.throwError s!"[lean-native] Outlined JP helper `{h.decl.name}` has non-borrowed slice param `{p.binderName}`"
          checkBridgeType s!"parameter `{p.binderName}` of `{h.decl.name}`" p.type ty true true
        let .code hBody := h.decl.value
          | Lean.throwError s!"[lean-native] Outlined JP helper `{h.decl.name}` has no code body"
        let hKnownCtors ← collectHelperKnownCtorsM h hBody isStage1DHeap
        let hTypeExprs := h.decl.type :: (h.decl.params.toList.map (·.type) ++ collectJpCodeTypeExprs [] hBody)
        let (hCtors, hCallees) := collectJpCodeCtorsAndCallees [] [] hBody
        let hCtx0 ← buildRealBridgeCtxM hTypeExprs (hCtors ++ hKnownCtors.toList.map Prod.snd)
          hCallees h.paramTypes hKnownCtors.toList
        let hCtx := extendCtxWithJpHelpers hCtx0 helpers
        checkLocalCalleeBaClassificationM env h.decl.name arch allowRcAdt allowClosures isStage1DHeap
          hCtx.localCallees libDeclNames h.paramTypes hBody
        let hFuel := codeAstFuel hBody + h.decl.params.size + 64
        match RealLCNFBridge.lowerRealLCNFDeclWithState hFuel hCtx h.decl h.symbol with
        | .ok (hd, _) =>
          let hBaseRet := match inferReturnedType hd.body with | some (LNIRType.tuple fs) => LNIRType.tuple fs | _ => hd.retTy
          let hdOut : LNIRDecl := { hd with
            retTy := hBaseRet
            isGpuCand := hd.params.all (fun p => p.ty.isGpuCompatible) && hBaseRet.isGpuCompatible }
          helperLNIRs := helperLNIRs ++ [hdOut]
        | .error msg => Lean.throwError msg
      -- Lower the rewritten main declaration with all synthetic helpers registered.
      let mainDecl : Decl .impure := { declNorm with value := .code mainCode }
      let mainKnownCtors ← collectKnownFVarCtorsM mainDecl mainCode isStage1DHeap
      let mTypeExprs := mainDecl.type :: (mainDecl.params.toList.map (·.type) ++ collectJpCodeTypeExprs [] mainCode)
      let (mCtors, mCallees) := collectJpCodeCtorsAndCallees [] [] mainCode
      let mCtx0 ← buildRealBridgeCtxM mTypeExprs (mCtors ++ mainKnownCtors.toList.map Prod.snd)
        mCallees paramTypeMap mainKnownCtors.toList
      let mCtx := extendCtxWithJpHelpers mCtx0 helpers
      checkLocalCalleeBaClassificationM env mainDecl.name arch allowRcAdt allowClosures isStage1DHeap
        mCtx.localCallees libDeclNames paramTypeMap mainCode
      let mFuel := codeAstFuel mainCode + mainDecl.params.size + 64
      match RealLCNFBridge.lowerRealLCNFDeclWithState mFuel mCtx mainDecl metaInfo.mangledSymbol with
      | .ok (d, rstEnd) =>
        let (nextAfter, endVarTypes) := (rstEnd.nextVarId, rstEnd.varTypes)
        modify fun s => {
          s with
          varTypes := endVarTypes.foldl (fun m v t => m.insert v t) s.varTypes
          nextVarId := max s.nextVarId (nextAfter + 4) }
        let compressedCand ← compressScalarCode d.body
        let candRetTy := match inferReturnedType compressedCand with | some (LNIRType.tuple fs) => LNIRType.tuple fs | _ => d.retTy
        let baseRetTy := match inferReturnedType d.body with | some (LNIRType.tuple fs) => LNIRType.tuple fs | _ => d.retTy
        let baseDecl : LNIRDecl := { d with retTy := baseRetTy }
        let candDecl : LNIRDecl := { d with body := compressedCand, retTy := candRetTy }
        let useCompressed :=
          compressedCand != d.body && (LeanNative.Proofs.validateTranslationDecl baseDecl candDecl 64).passed
        let finalBody := if useCompressed then compressedCand else d.body
        let effRetTy := if useCompressed then candRetTy else baseRetTy
        let effAssurance :=
          if useCompressed then AssuranceLevel.combine d.assurance .translationValidated else d.assurance
        let dOut : LNIRDecl := { d with
          body := finalBody
          retTy := effRetTy
          assurance := effAssurance
          isGpuCand := d.params.all (fun p => p.ty.isGpuCompatible) && effRetTy.isGpuCompatible }
        let dFinal ← attachBaseDeclFactsM mainDecl.name dOut
        return (dFinal, helperLNIRs)
      | .error msg => Lean.throwError msg
  Prod.fst <$> action.run initSt

end LeanNative.IR.JpOutline
