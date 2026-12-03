import LeanNative.Runtime.CShim

/-!
# H3.2-X Slice 10b: exact `mixHash` (`lean_uint64_mix_hash`)

`mixHash : UInt64 → UInt64 → UInt64` is `@[extern "lean_uint64_mix_hash"]`. Its `lean.h`
body (pinned `v4.35.0`, `lean.h:2293`) is the MurmurHash2-style step

```
m = 0xc6a4a7935bd1e995; r = 47;
k *= m; k ^= k >> r; k ^= m; h ^= k; h *= m; return h;
```

on `uint64_t` (wrapping). `mixHashExact` is that formula verbatim (no oracle) and the shim
`lean_native_rt_uint64_mix_hash` forwards to the real symbol with two unboxed `uint64_t`
arguments (no object, no ownership). Only `mixHash` is admitted: `ByteArray.size`,
`Nat.shiftRight` and `ByteArray.empty` stay fail-closed.
-/

namespace LeanNative.Runtime

open LeanNative.IR LeanNative.Semantics

/-- `lean_uint64_mix_hash(h, k)` of `lean.h:2293`, verbatim. -/
def mixHashExact (h k : UInt64) : UInt64 :=
  let m : UInt64 := 0xc6a4a7935bd1e995
  let k1 := k * m
  let k2 := k1 ^^^ (k1 >>> 47)
  let k3 := k2 ^^^ m
  let h1 := h ^^^ k3
  h1 * m

/-- The `lean.h` symbol. -/
def mixHashSym : String := "lean_uint64_mix_hash"

/-- The non-extern forwarder the bridge calls. -/
def mixHashShim : String := "lean_native_rt_uint64_mix_hash"

/-- `lean.h` prototype: `uint64_t lean_uint64_mix_hash(uint64_t, uint64_t)`. -/
def mixHashSig : AbiSig := ⟨[.scalar .u64, .scalar .u64], .scalar .u64⟩

/-- Reference semantics on the two unboxed `UInt64` arguments; anything else fails closed. -/
def mixHashSem : FnSem := fun args st =>
  match args with
  | [.u64 h, .u64 k] => .ok (.u64 (mixHashExact h k), st)
  | _ => .error (.typeError "mixHash expects two UInt64 arguments")

/-- C forwarder line (same shape as `RtSym.cDef`). -/
def mixHashCDef : String :=
  s!"LEAN_EXPORT {mixHashSig.ret.cName} {mixHashShim}({cParams mixHashSig.args}) " ++
    s!"\{ return {mixHashSym}({cArgs mixHashSig.args.length}); }"

/-- `mixHash` is in the closed runtime table. -/
def inMixHashRuntimeTable (s : String) : Bool := s == mixHashSym

/-- Shim of an admitted `mixHash` callee (`none` = fail-closed). -/
def mixHashCalleeShim? (n : Lean.Name) : Option String :=
  if n == ``mixHash then some mixHashShim else none

/-- Reference semantics of an admitted `mixHash` callee. -/
def mixHashCalleeSem? (n : Lean.Name) : Option FnSem :=
  if n == ``mixHash then some mixHashSem else none

/-- LNIR call table of the `mixHash` shim. -/
def mixHashBridgeFuncTable (s : String) : Option FnSem :=
  if s == mixHashShim then some mixHashSem else none

/-! ### Test vectors (from `lean_uint64_mix_hash` compiled against the pinned `lean.h`) -/

#guard mixHashExact 0 0 == 3866779316627607737
#guard mixHashExact 1 2 == 16582581243253999004
#guard mixHashExact 3735928559 305419896 == 8604498346112220408
#guard mixHashExact 18446744073709551615 18446744073709551615 == 5932200832493835139
#guard mixHashExact 11 7 == 16711882385117503612

end LeanNative.Runtime
