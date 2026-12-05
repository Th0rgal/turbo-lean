import Lean.Compiler.LCNF.Basic
import LeanNative.Runtime.PanicLowering

/-!
# H3.2-PANIC-DEFAULTS (Slice 31): nullary-default `panicCore` fusion (ingest pre-pass)

`fusePanicNullaryCode` rewrites, everywhere in a `Code .impure`,

```
let d := ctor_0[C]          -- nullary, constructor index 0, no scalar fields
...
let r := panicCore ◾ d msg
```

into `let r := panicNullaryCallee d msg` (runtime arguments only), **only** when `d` is bound in
scope by such a constructor (`panicNullaryCtorOk`). A `cidx > 0` nullary constructor, a constructor
with fields, a parameter, a projection, a call result or any other default is left unchanged, so the
`panicCore` call keeps its H3.2-PANIC default gate (`checkPanicDefaultsM`), which rejects it.

Why a rewrite is needed: `RealLCNFBridge` lowers a nullary constructor to the untagged word `cidx`
(`.u64 0`), which `lean_panic_fn_borrowed` must never `lean_inc`. The derived shim
`lean_native_rt_panic_fn_nullary` reports the message through `lean_panic_fn(lean_box(0), msg)` and
returns its borrowed default word unchanged.

This pre-pass is **trusted** (H3.2-PANIC-DEFAULTS trust boundary, `docs/H3_RUNTIME_OBJECTS.md`): the
correspondence "`panicCore ◾ d msg` with a `cidx = 0` nullary `d` is `rtPanicFnNullary [d, msg]`" is
argued, not proved. What is proved (`Proofs/H3/PanicDefaultsBridge.lean`) is the recogniser
(`fusePanicLet?`: exact shape, `cidx > 0` rejected) and the soundness of lowering the rewritten code
against `rtPanicFnNullary`. The result-type and scalar-`α` gates of the bridge (`panicRetTyOk`,
`codeUnboxes`) apply to the fused call too. The protected bridge files are unchanged.
-/

namespace LeanNative.IR.PanicNullaryFusion

open Lean Lean.Compiler.LCNF
open LeanNative.Runtime

/-- A `cidx = 0` nullary constructor value (no arguments, no fields). -/
def isNullaryZeroCtor : LetValue .impure → Bool
  | .ctor info args _ => panicNullaryCtorOk info.cidx info.size info.usize info.ssize args.size
  | _ => false

/-- The fused value of `panicCore ◾ d msg` when `d ∈ zs`, or `none` (left unchanged). -/
def fusePanicLet? (zs : FVarIdSet) : LetValue .impure → Option (LetValue .impure)
  | .fap f args _ =>
    if f == ``panicCore then
      match args.toList with
      | [.erased, .fvar d, .fvar m] =>
        if zs.contains d then some (.fap panicNullaryCallee #[.fvar d, .fvar m]) else none
      | _ => none
    else none
  | _ => none

mutual
/-- Fuse every admitted `panicCore` call in `c`; `zs` is the set of `cidx = 0` nullary binders in
    scope. -/
partial def fusePanicNullaryCode (zs : FVarIdSet) (c : Code .impure) : Code .impure :=
  match c with
  | .let d k =>
    let zs' := if isNullaryZeroCtor d.value then zs.insert d.fvarId else zs
    let d' := match fusePanicLet? zs d.value with
      | some v => { d with value := v }
      | none => d
    .let d' (fusePanicNullaryCode zs' k)
  | .jp d k => .jp (fusePanicNullaryFun zs d) (fusePanicNullaryCode zs k)
  | .cases cs =>
    .cases ⟨cs.typeName, cs.resultType, cs.discr,
      cs.alts.map fun alt => alt.updateCode (fusePanicNullaryCode zs alt.getCode)⟩
  | .inc x n chk p k _ => .inc x n chk p (fusePanicNullaryCode zs k)
  | .dec x n chk p o k _ => .dec x n chk p o (fusePanicNullaryCode zs k)
  | .del x k _ => .del x (fusePanicNullaryCode zs k)
  | .oset x i y k _ => .oset x i y (fusePanicNullaryCode zs k)
  | .uset x i y k _ => .uset x i y (fusePanicNullaryCode zs k)
  | .sset x i o y ty k _ => .sset x i o y ty (fusePanicNullaryCode zs k)
  | .setTag x i k _ => .setTag x i (fusePanicNullaryCode zs k)
  | .fun d k _ => .fun (fusePanicNullaryFun zs d) (fusePanicNullaryCode zs k)
  | .jmp .. | .return _ | .unreach _ => c

partial def fusePanicNullaryFun (zs : FVarIdSet) (d : FunDecl .impure) : FunDecl .impure :=
  match d with
  | .mk f n ps ty v => .mk f n ps ty (fusePanicNullaryCode zs v)
end

/-- Fuse a declaration body (an `extern` declaration is unchanged). -/
def fusePanicNullaryDecl (decl : Decl .impure) : Decl .impure :=
  match decl.value with
  | .code c => { decl with value := .code (fusePanicNullaryCode {} c) }
  | .extern _ => decl

end LeanNative.IR.PanicNullaryFusion
