import LeanNative.Runtime.RuntimeTable

/-!
# H3.2-P1 (Slice 13b): fused pointer equality on `ptrAddrUnsafe`

`ptrAddrUnsafe : @& α → USize` is `@[extern "lean_ptr_addr"]`; its `lean.h` body (pinned
`v4.36.0`, `lean.h:3291`) is

```
static inline size_t lean_ptr_addr(b_lean_obj_arg a) { return (size_t)a; }
```

The address itself has no meaning in the LNIR value model (heap objects are ids, not words), so
a bare `ptrAddrUnsafe` stays fail-closed. The only admitted use is the adjacent triple

```
let p1 := ptrAddrUnsafe ◾ a; let p2 := ptrAddrUnsafe ◾ b; let eq := USize.decEq p1 p2
```

with `p1`/`p2` consumed by that `decEq` alone (`LeanNative.IR.PtrEqFusion`). It is rewritten to
`let eq := ptrEqCallee a b`, a synthetic local callee (never an LCNF constant) whose shim is
`lean_native_rt_ptr_eq(b_lean_obj_arg, b_lean_obj_arg) → uint8_t`, defined as
`lean_ptr_addr(a0) == lean_ptr_addr(a1)`. Both arguments are borrowed and nothing is
reference-counted.

`ptrEqSem` is the word-equality reading of that C body in the LNIR encoding of a Lean object
word (trusted correspondence, `docs/H3_RUNTIME_OBJECTS.md` §H3.2-P1):

* `.objPtr i` / `.objPtr j`: one heap cell per id, so the addresses are equal iff `i = j`;
* `.u64 x` / `.u64 y`: a boxed scalar is its own word (`lean_box`), equal iff `x = y`;
* `.objPtr` vs `.u64`: a heap pointer is aligned (low bit `0`), a boxed scalar has low bit `1`,
  so they are never equal.

The result is the `uint8_t` `0`/`1` (`i8`, the `strU8Bool` encoding of `String.decEq`). Any
other argument shape fails closed.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- Synthetic local-callee name of the fused comparison (never an LCNF constant). -/
def ptrEqCallee : Lean.Name := `_lean_native.ptr_eq

/-- The `lean.h` symbol the shim is built from. -/
def ptrEqSym : String := "lean_ptr_addr"

/-- The non-extern shim the bridge calls. -/
def ptrEqShim : String := "lean_native_rt_ptr_eq"

/-- Shim prototype: two borrowed objects, `uint8_t` result. -/
def ptrEqSig : AbiSig := ⟨[.borrowed, .borrowed], .scalar .u8⟩

/-- The `uint8_t` `0`/`1` of a comparison. -/
def ptrEqU8 (b : Bool) : Val := .u64 (if b then 1 else 0)

/-- Reference semantics of `lean_ptr_addr(a0) == lean_ptr_addr(a1)` on the two object words; the
    heap is unchanged (both arguments borrowed). Any other shape fails closed. -/
def ptrEqSem : FnSem := fun args st =>
  match args with
  | [.objPtr i, .objPtr j] => .ok (ptrEqU8 (i == j), st)
  | [.u64 x, .u64 y] => .ok (ptrEqU8 (x == y), st)
  | [.objPtr _, .u64 _] | [.u64 _, .objPtr _] => .ok (ptrEqU8 false, st)
  | _ => .error (.typeError "ptrEq expects two Lean object words")

/-- C prototype head of the shim. -/
def ptrEqCHead : String :=
  s!"LEAN_EXPORT {ptrEqSig.ret.cName} {ptrEqShim}(" ++
    ", ".intercalate (((List.range ptrEqSig.args.length).zip ptrEqSig.args).map fun (i, m) =>
      s!"{m.cName} a{i}") ++ ")"

/-- C definition of the shim (built from the `lean.h` helper, not a plain forwarder). -/
def ptrEqCDef : String :=
  s!"{ptrEqCHead} \{ return {ptrEqSym}(a0) == {ptrEqSym}(a1); }"

/-- Shim of the fused callee (`none` = fail-closed). -/
def ptrEqCalleeShim? (n : Lean.Name) : Option String :=
  if n == ptrEqCallee then some ptrEqShim else none

/-- Reference semantics of the fused callee. -/
def ptrEqCalleeSem? (n : Lean.Name) : Option FnSem :=
  if n == ptrEqCallee then some ptrEqSem else none

/-- LNIR call table of the shim. -/
def ptrEqBridgeFuncTable (s : String) : Option FnSem :=
  if s == ptrEqShim then some ptrEqSem else none

#guard ptrEqCDef ==
  "LEAN_EXPORT uint8_t lean_native_rt_ptr_eq(b_lean_obj_arg a0, b_lean_obj_arg a1) " ++
    "{ return lean_ptr_addr(a0) == lean_ptr_addr(a1); }"

end LeanNative.Runtime
