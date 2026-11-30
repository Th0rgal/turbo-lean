import LeanNative.Runtime.NatRuntime

/-!
# H3.2-N2 `Nat` conversion runtime entries (`docs/H3_RUNTIME_OBJECTS.md` §3.1)

The four remaining `Nat` runtime entries, on top of the H3.2-N1 core:

* `lean_uint64_of_nat` (`lean.h:2267`): `n % 2^64`. The scalar fast path unboxes; the big path
  (`lean_uint64_of_big_nat`) takes the least limb, which is exactly `n % 2^64`.
* `lean_usize_of_nat` (`lean.h:2313`): `n % 2^w` with `w = wordBits arch` (`32` on ILP32, `64` on
  LP64). On LP64 this agrees with `lean_uint64_of_nat`; on ILP32 it truncates one more time.
* `lean_uint64_to_nat` (`lean.h:1644`): `encodeNat arch (w.toNat)`. A `uint64_t` above
  `maxSmallNat arch` (`2^63 - 1` on LP64, every `n ≥ 2^31` on ILP32) is boxed as `LeanMPZ`.
* `lean_usize_to_nat` (`lean.h:1635`): `encodeNat arch (w.toNat % 2^w)`.

`UInt64` is the mathematical `UInt64` (`mod 2^64`). `USize` has no architecture-independent
width in the kernel, so it is modeled as a `Fin (sizeMod arch)` word: `USize.ofNat` wraps and
`USize.toNat` reads it back, which is exactly `n % 2^w`.

All proofs live in `LeanNative.Proofs.H3.NatConvSoundness`.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## Width-`w` words (`USize` on `arch`) -/

/-- A `size_t` / `USize` word on `arch`: a residue modulo `2 ^ wordBits arch`. -/
abbrev Word (arch : TargetArch) := Fin (sizeMod arch)

theorem sizeMod_ne_zero (arch : TargetArch) : sizeMod arch ≠ 0 := by
  cases h : arch.isILP32 <;> simp [sizeMod, wordBits, h]

/-- `USize.ofNat` on `arch`: wrap `n` into `0 .. 2^w - 1`. -/
def wordOfNat (arch : TargetArch) (n : Nat) : Word arch :=
  ⟨n % sizeMod arch, Nat.mod_lt _ (Nat.pos_of_ne_zero (sizeMod_ne_zero arch))⟩

/-- `USize.toNat` on `arch`: the residue as a `Nat`. -/
def wordToNat {arch : TargetArch} (w : Word arch) : Nat := w.val

/-! ## `lean.h` conversion semantics -/

/-- `lean_uint64_of_nat` (`lean.h:2266-2267`): `n % 2^64`, scalar fast path or least GMP limb. -/
def rtUInt64OfNat (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v] => (decodeNat arch st v).map fun n => (.u64 n.toUInt64, st)
  | _ => .error (.typeError "lean_uint64_of_nat expects 1 argument")

/-- `lean_usize_of_nat` (`lean.h:2312-2313`): `n % 2^w` with `w = wordBits arch`. -/
def rtUSizeOfNat (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v] => (decodeNat arch st v).map fun n => (.u64 (wordToNat (wordOfNat arch n)).toUInt64, st)
  | _ => .error (.typeError "lean_usize_of_nat expects 1 argument")

/-- `lean_uint64_to_nat` (`lean.h:1644-1649`): box `w.toNat`, promoting past `maxSmallNat arch`. -/
def rtUInt64ToNat (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [.u64 w] => .ok (encodeNat arch st w.toNat)
  | [_] => .error (.typeError "lean_uint64_to_nat expects a uint64_t")
  | _ => .error (.typeError "lean_uint64_to_nat expects 1 argument")

/-- `lean_usize_to_nat` (`lean.h:1635-1640`): box `w.toNat % 2^w`. -/
def rtUSizeToNat (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [.u64 w] => .ok (encodeNat arch st (wordToNat (wordOfNat arch w.toNat)))
  | [_] => .error (.typeError "lean_usize_to_nat expects a size_t")
  | _ => .error (.typeError "lean_usize_to_nat expects 1 argument")

/-! ## Closed `NatConvSym` enumeration -/

/-- The four H3.2-N2 conversion entries. -/
inductive NatConvSym where
  | uint64OfNat | usizeOfNat | uint64ToNat | usizeToNat
  deriving Repr, DecidableEq, Inhabited

namespace NatConvSym

/-- The `lean.h` name without its `lean_` prefix. -/
def stem : NatConvSym → String
  | .uint64OfNat => "uint64_of_nat"
  | .usizeOfNat  => "usize_of_nat"
  | .uint64ToNat => "uint64_to_nat"
  | .usizeToNat  => "usize_to_nat"

/-- The `lean.h` entry name, e.g. `lean_uint64_of_nat`. -/
def sym (r : NatConvSym) : String := "lean_" ++ r.stem

/-- Linkable shim forwarder: `lean_<x>` ↦ `lean_native_rt_<x>`. -/
def shim (r : NatConvSym) : String := "lean_native_rt_" ++ r.stem

/-- `lean.h` (v4.35.0) ABI signature. The `*_of_nat` entries borrow their `Nat`
    (`b_lean_obj_arg`, `lean.h:2267,2313`) and return a scalar; the `*_to_nat` entries take a
    scalar and return a fresh owned `Nat`. -/
def sig : NatConvSym → AbiSig
  | .uint64OfNat => ⟨[.borrowed], .scalar .u64⟩
  | .usizeOfNat  => ⟨[.borrowed], .scalar .usize⟩
  | .uint64ToNat => ⟨[.scalar .u64], .owned⟩
  | .usizeToNat  => ⟨[.scalar .usize], .owned⟩

/-- Emission order. -/
def all : List NatConvSym := [.uint64OfNat, .usizeOfNat, .uint64ToNat, .usizeToNat]

/-- Lookup by `lean.h` symbol name. -/
def ofSym? (s : String) : Option NatConvSym := all.find? (·.sym == s)

/-- Reference semantics, parameterized by the target word width. -/
def sem (arch : TargetArch) : NatConvSym → FnSem
  | .uint64OfNat => rtUInt64OfNat arch
  | .usizeOfNat  => rtUSizeOfNat arch
  | .uint64ToNat => rtUInt64ToNat arch
  | .usizeToNat  => rtUSizeToNat arch

/-- Full `RuntimeEntry`. -/
def entry (arch : TargetArch) (r : NatConvSym) : RuntimeEntry :=
  ⟨r.sym, r.shim, r.sig, r.sem arch⟩

/-- C shim prototype head matching `CShim.lean`. -/
def cHead (r : NatConvSym) : String :=
  s!"LEAN_EXPORT {r.sig.ret.cName} {r.shim}({cParams r.sig.args})"

/-- Forwarded `lean.h` call matching `CShim.lean`. -/
def cCall (r : NatConvSym) : String := s!"{r.sym}({cArgs r.sig.args.length})"

/-- One-line C shim forwarder definition matching `CShim.lean`. -/
def cDef (r : NatConvSym) : String := s!"{r.cHead} \{ return {r.cCall}; }"

/-- JSON record matching `scripts/h3_runtime_sig_check.py`. -/
def json (r : NatConvSym) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let args := ", ".intercalate (r.sig.args.map (q ∘ ArgMode.cName))
  s!"\{\"sym\": {q r.sym}, \"shim\": {q r.shim}, \"args\": [{args}], " ++
    s!"\"ret\": {q r.sig.ret.cName}}"

end NatConvSym

/-- LNIR result type of the lowered call. -/
def NatConvSym.retTy : NatConvSym → LNIRType
  | .uint64OfNat => .i64
  | .usizeOfNat  => .usize
  | .uint64ToNat => .taggedPtr
  | .usizeToNat  => .taggedPtr

/-- Closed `RuntimeTable` of the four H3.2-N2 conversion entries. -/
def natConvRuntimeTable (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => (NatConvSym.ofSym? s).map (NatConvSym.entry arch)

/-- Decidable membership in `natConvRuntimeTable`. -/
def inNatConvRuntimeTable (s : String) : Bool := (NatConvSym.ofSym? s).isSome

/-- H3.2-N1 plus H3.2-N2: every `Nat` runtime entry, the big-`Nat` literal codec, and the base
    table. The conversion symbols are disjoint from `NatRtSym` (`natConv_disjoint_nat`). -/
def natConvRuntimeTableFull (arch : TargetArch := .x86_64) : RuntimeTable :=
  fun s => natConvRuntimeTable arch s <|> natRuntimeTableFull arch s

/-! ## The saturating mutant (`docs/H3_RUNTIME_OBJECTS.md` §3.1, G5)

`of_nat` clamping at the word maximum instead of wrapping: `min n (2^k - 1)` rather than
`n % 2^k`. It agrees with the real entry on `n < 2^k` and diverges at `2^k + 5`. -/

/-- Saturating stand-in for `lean_uint64_of_nat`. -/
def rtUInt64OfNatSaturating (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v] =>
    (decodeNat arch st v).map fun n =>
      (.u64 (min n (2 ^ 64 - 1)).toUInt64, st)
  | _ => .error (.typeError "mutant uint64_of_nat expects 1 argument")

/-- Saturating stand-in for `lean_usize_of_nat`. -/
def rtUSizeOfNatSaturating (arch : TargetArch) : FnSem := fun args st =>
  match args with
  | [v] =>
    (decodeNat arch st v).map fun n =>
      (.u64 (min n (sizeMod arch - 1)).toUInt64, st)
  | _ => .error (.typeError "mutant usize_of_nat expects 1 argument")

/-- `natConvRuntimeTableFull` with both `*_of_nat` entries replaced by their saturating mutants. -/
def mutantTableOfNatSaturating (arch : TargetArch) : RuntimeTable := fun s =>
  if s == NatConvSym.uint64OfNat.sym then
    some ⟨s, NatConvSym.uint64OfNat.shim, NatConvSym.uint64OfNat.sig, rtUInt64OfNatSaturating arch⟩
  else if s == NatConvSym.usizeOfNat.sym then
    some ⟨s, NatConvSym.usizeOfNat.shim, NatConvSym.usizeOfNat.sig, rtUSizeOfNatSaturating arch⟩
  else
    natConvRuntimeTableFull arch s

end LeanNative.Runtime
