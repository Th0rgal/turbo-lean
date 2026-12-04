import Lean.Compiler.LCNF.Basic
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

mutual
/-- Fuse every admitted triple in `c` (innermost continuations first). -/
partial def fusePtrEqCode (c : Code .impure) : Code .impure :=
  match c with
  | .let d1 k1 =>
    match k1 with
    | .let d2 (.let d3 k) =>
      -- Only a triple-shaped prefix recurses past `d3`; every other let recurses once, so the
      -- pass is linear in the code size (no re-traversal of `k`).
      if (ptrAddrOf? d1.value).isSome && (ptrAddrOf? d2.value).isSome && (decEqOf? d3.value).isSome then
        let k' := fusePtrEqCode k
        match fuseTriple? d1 d2 d3 k' with
        | some d => .let d k'
        | none => .let d1 (.let d2 (.let d3 k'))
      else .let d1 (fusePtrEqCode k1)
    | _ => .let d1 (fusePtrEqCode k1)
  | .jp d k => .jp (fusePtrEqFun d) (fusePtrEqCode k)
  | .cases cs =>
    .cases ⟨cs.typeName, cs.resultType, cs.discr, cs.alts.map fun alt => alt.updateCode (fusePtrEqCode alt.getCode)⟩
  | .inc x n chk p k _ => .inc x n chk p (fusePtrEqCode k)
  | .dec x n chk p o k _ => .dec x n chk p o (fusePtrEqCode k)
  | .del x k _ => .del x (fusePtrEqCode k)
  | .oset x i y k _ => .oset x i y (fusePtrEqCode k)
  | .uset x i y k _ => .uset x i y (fusePtrEqCode k)
  | .sset x i o y ty k _ => .sset x i o y ty (fusePtrEqCode k)
  | .setTag x i k _ => .setTag x i (fusePtrEqCode k)
  | .fun d k _ => .fun (fusePtrEqFun d) (fusePtrEqCode k)
  | .jmp .. | .return _ | .unreach _ => c

partial def fusePtrEqFun (d : FunDecl .impure) : FunDecl .impure :=
  match d with
  | .mk f n ps ty v => .mk f n ps ty (fusePtrEqCode v)
end

/-- Fuse a declaration body (an `extern` declaration is unchanged). -/
def fusePtrEqDecl (decl : Decl .impure) : Decl .impure :=
  match decl.value with
  | .code c => { decl with value := .code (fusePtrEqCode c) }
  | .extern _ => decl

end LeanNative.IR.PtrEqFusion
