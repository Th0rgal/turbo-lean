import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.ToImpureType
import LeanNative.Runtime.PtrEq

/-!
# H3.2-P1 (Slice 13b): `ptrAddrUnsafe` pointer-equality fusion (ingest pre-pass)

`fusePtrEqCode` rewrites, everywhere in a `Code .impure`, the adjacent triple

```
let p1 := ptrAddrUnsafe ◾ a
let p2 := ptrAddrUnsafe ◾ b
let eq := USize.decEq p1 p2
k
```

into `let eq := ptrEqCallee a b; k`, **only** when `p1` and `p2` are consumed by that `decEq`
alone: neither occurs in `k` (`Code.collectUsed`), `b` is not `p1`, and `p1 ≠ p2`. Anything else
(an escaping address, a `toUInt64` consumer, a different arity, a non-`decEq` consumer, a
non-adjacent comparison) is left unchanged, so its bare `ptrAddrUnsafe` is still rejected by the
bridge (`unsupported erased runtime argument in pure core`).

This pre-pass is **trusted** (H3.2-P1 trust boundary, `docs/H3_RUNTIME_OBJECTS.md`): the LNIR value
model has no pointer addresses, so the correspondence "`lean_ptr_addr(a) == lean_ptr_addr(b)` is
`ptrEqSem a b`" is argued, not proved. What is proved (`Proofs/H3/PtrEqBridge.lean`) is the
recogniser (`fuseTriple?`: exact pattern, escape rejected) and the soundness of lowering the
rewritten code against `ptrEqSem`. The protected bridge files are unchanged.
-/

namespace LeanNative.IR.PtrEqFusion

open Lean Lean.Compiler.LCNF
open LeanNative.Runtime

/-- `x` occurs (free) in `k`. -/
def usedIn (x : FVarId) (k : Code .impure) : Bool :=
  (k.collectUsed {}).contains x

/-- `a` of `ptrAddrUnsafe ◾ a` (exactly two arguments, the first erased). -/
def ptrAddrOf? : LetValue .impure → Option FVarId
  | .fap f args _ =>
    if f == ``ptrAddrUnsafe then
      match args.toList with
      | [.erased, .fvar a] => some a
      | _ => none
    else none
  | _ => none

/-- `(x, y)` of `USize.decEq x y` (exactly two variable arguments). -/
def decEqOf? : LetValue .impure → Option (FVarId × FVarId)
  | .fap f args _ =>
    if f == ``USize.decEq then
      match args.toList with
      | [.fvar x, .fvar y] => some (x, y)
      | _ => none
    else none
  | _ => none

/-- The fused let for an admitted triple `d1; d2; d3; k`, or `none` (left unchanged). -/
def fuseTriple? (d1 d2 d3 : LetDecl .impure) (k : Code .impure) : Option (LetDecl .impure) :=
  match ptrAddrOf? d1.value, ptrAddrOf? d2.value, decEqOf? d3.value with
  | some a, some b, some (x, y) =>
    if x == d1.fvarId && y == d2.fvarId && d1.fvarId != d2.fvarId && b != d1.fvarId &&
        !usedIn d1.fvarId k && !usedIn d2.fvarId k then
      some { d3 with value := .fap ptrEqCallee #[.fvar a, .fvar b] }
    else none
  | _, _, _ => none

/-- H3.2 Batch 2B (Slice 38, C8): kernel-reducible check whether a `.box ty _` type expression
    is a heap-width scalar (`UInt64`, `USize`, `Float`, `Float32`) whose escape allocates a fresh
    heap box (so `ptrAddrUnsafe` equality would compare distinct temporary box pointers). -/
def isHeapWidthBoxType (e : Lean.Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .const n _ =>
    n == ``UInt64 || n == ``USize || n == ``Float || n == ``Float32 ||
    n == `uint64 || n == `usize || n == `float || n == `float32
  | _ => false

/-- H3.2 Batch 2B (Slice 38, C8): `fuseTriple?` additionally rejecting operands that are (or
    alias) a heap-width `.box` binder (`heapBoxVars`). -/
def fuseTripleChecked? (heapBoxVars : List FVarId) (d1 d2 d3 : LetDecl .impure)
    (k : Code .impure) : Option (LetDecl .impure) :=
  match ptrAddrOf? d1.value, ptrAddrOf? d2.value with
  | some a, some b =>
    if heapBoxVars.contains a || heapBoxVars.contains b then none
    else fuseTriple? d1 d2 d3 k
  | _, _ => none

private def addUniqueFVar (xs : List FVarId) (x : FVarId) : List FVarId :=
  if xs.contains x then xs else x :: xs

/-- Collect `(jpFVar, paramFVars)` declarations across `c` for join-point alias propagation. -/
private partial def collectJpParams (acc : List (FVarId × List FVarId)) :
    Code .impure → List (FVarId × List FVarId)
  | .let _ k | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectJpParams acc k
  | .jp d k =>
    let acc1 := (d.fvarId, d.params.toList.map (·.fvarId)) :: acc
    collectJpParams (collectJpParams acc1 d.value) k
  | .fun d k _ => collectJpParams (collectJpParams acc d.value) k
  | .cases cs => cs.alts.foldl (fun a alt => collectJpParams a alt.getCode) acc
  | .jmp .. | .return _ | .unreach _ => acc

/-- One pass collecting variables bound by a heap-width `.box`, `.fvar` aliases of them, and
    join-point parameters receiving them via `.jmp`. -/
private partial def collectHeapBoxVarsStep (jps : List (FVarId × List FVarId))
    (acc : List FVarId) : Code .impure → List FVarId
  | .let d k =>
    let acc1 := match d.value with
      | .box ty _ _ => if isHeapWidthBoxType ty then addUniqueFVar acc d.fvarId else acc
      | .fvar y args => if args.isEmpty && acc.contains y then addUniqueFVar acc d.fvarId else acc
      | _ => acc
    collectHeapBoxVarsStep jps acc1 k
  | .jp d k | .fun d k _ =>
    let acc1 := collectHeapBoxVarsStep jps acc d.value
    collectHeapBoxVarsStep jps acc1 k
  | .cases cs => cs.alts.foldl (fun a alt => collectHeapBoxVarsStep jps a alt.getCode) acc
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ =>
    collectHeapBoxVarsStep jps acc k
  | .jmp j args =>
    match jps.find? (fun (jf, _) => jf == j) with
    | some (_, ps) =>
      (ps.zip args.toList).foldl (fun a (pf, arg) =>
        match arg with
        | .fvar y => if a.contains y then addUniqueFVar a pf else a
        | _ => a) acc
    | none => acc
  | .return _ | .unreach _ => acc

/-- Fixed-point collection of all `FVarId`s in `c` that are (or alias through `.fvar`/`jmp`) a
    heap-width `.box` binder (bounded fuel to terminate linearly on any code). -/
def collectHeapBoxVars (c : Code .impure) : List FVarId :=
  let jps := collectJpParams [] c
  let rec go (fuel : Nat) (cur : List FVarId) : List FVarId :=
    match fuel with
    | 0 => cur
    | fuel + 1 =>
      let next := collectHeapBoxVarsStep jps cur c
      if next.length == cur.length then next else go fuel next
  go 16 []

mutual
/-- Fuse every admitted triple in `c` (innermost continuations first), rejecting any operand in
    `heapBoxVars` (C8). -/
partial def fusePtrEqCodeWith (heapBoxVars : List FVarId) (c : Code .impure) : Code .impure :=
  match c with
  | .let d1 k1 =>
    match k1 with
    | .let d2 (.let d3 k) =>
      -- Only a triple-shaped prefix recurses past `d3`; every other let recurses once, so the
      -- pass is linear in the code size (no re-traversal of `k`).
      if (ptrAddrOf? d1.value).isSome && (ptrAddrOf? d2.value).isSome && (decEqOf? d3.value).isSome then
        let k' := fusePtrEqCodeWith heapBoxVars k
        match fuseTripleChecked? heapBoxVars d1 d2 d3 k' with
        | some d => .let d k'
        | none => .let d1 (.let d2 (.let d3 k'))
      else .let d1 (fusePtrEqCodeWith heapBoxVars k1)
    | _ => .let d1 (fusePtrEqCodeWith heapBoxVars k1)
  | .jp d k => .jp (fusePtrEqFunWith heapBoxVars d) (fusePtrEqCodeWith heapBoxVars k)
  | .cases cs =>
    .cases ⟨cs.typeName, cs.resultType, cs.discr, cs.alts.map fun alt => alt.updateCode (fusePtrEqCodeWith heapBoxVars alt.getCode)⟩
  | .inc x n chk p k _ => .inc x n chk p (fusePtrEqCodeWith heapBoxVars k)
  | .dec x n chk p o k _ => .dec x n chk p o (fusePtrEqCodeWith heapBoxVars k)
  | .del x k _ => .del x (fusePtrEqCodeWith heapBoxVars k)
  | .oset x i y k _ => .oset x i y (fusePtrEqCodeWith heapBoxVars k)
  | .uset x i y k _ => .uset x i y (fusePtrEqCodeWith heapBoxVars k)
  | .sset x i o y ty k _ => .sset x i o y ty (fusePtrEqCodeWith heapBoxVars k)
  | .setTag x i k _ => .setTag x i (fusePtrEqCodeWith heapBoxVars k)
  | .fun d k _ => .fun (fusePtrEqFunWith heapBoxVars d) (fusePtrEqCodeWith heapBoxVars k)
  | .jmp .. | .return _ | .unreach _ => c

partial def fusePtrEqFunWith (heapBoxVars : List FVarId) (d : FunDecl .impure) : FunDecl .impure :=
  match d with
  | .mk f n ps ty v => .mk f n ps ty (fusePtrEqCodeWith heapBoxVars v)
end

/-- Fuse every admitted triple in `c` (rejecting heap-width `.box` operands and their aliases). -/
def fusePtrEqCode (c : Code .impure) : Code .impure :=
  fusePtrEqCodeWith (collectHeapBoxVars c) c

/-- Fuse a function body (rejecting heap-width `.box` operands and their aliases). -/
def fusePtrEqFun (d : FunDecl .impure) : FunDecl .impure :=
  match d with
  | .mk f n ps ty v => .mk f n ps ty (fusePtrEqCode v)

/-- Fuse a declaration body (an `extern` declaration is unchanged). -/
def fusePtrEqDecl (decl : Decl .impure) : Decl .impure :=
  match decl.value with
  | .code c => { decl with value := .code (fusePtrEqCode c) }
  | .extern _ => decl

end LeanNative.IR.PtrEqFusion
