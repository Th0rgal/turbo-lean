/-
  TurboLean.FastCheckCore: Self-Contained 256-Bit Word (`Word256`) & Pure FastCheck C-ABI Kernels.
  Zero `import Lean`, zero `LeanNative` dependency: links directly into `libturbo_spec_cabi.a`
  alongside `TurboLean.PolicyGates` and `LeanSys.Spec`.
-/
import LeanSys.Spec
import TurboLean.Blake3

namespace TurboLean.FastCheckCore

export TurboLean.Blake3 (blake3Bytes blake3Hex)

/-! ## Canonical 4-Limb 256-Bit Word (`Word256`) -/

/-- Canonical 4-limb 256-bit word `(w0, w1, w2, w3)` in little-endian limb order. -/
structure Word256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Word256

@[inline] def zero : Word256 := ⟨0, 0, 0, 0⟩
@[inline] def one : Word256 := ⟨1, 0, 0, 0⟩
@[inline] def max : Word256 :=
  ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩

@[inline] def addWithCarry (a b : Word256) : Word256 × Bool :=
  let s0 := a.w0 + b.w0
  let c0 : UInt64 := if s0 < a.w0 then 1 else 0
  let s1_a := a.w1 + b.w1
  let c1_a : Bool := s1_a < a.w1
  let s1 := s1_a + c0
  let c1_b : Bool := s1 < s1_a
  let c1 : UInt64 := if c1_a || c1_b then 1 else 0
  let s2_a := a.w2 + b.w2
  let c2_a : Bool := s2_a < a.w2
  let s2 := s2_a + c1
  let c2_b : Bool := s2 < s2_a
  let c2 : UInt64 := if c2_a || c2_b then 1 else 0
  let s3_a := a.w3 + b.w3
  let c3_a : Bool := s3_a < a.w3
  let s3 := s3_a + c2
  let c3_b : Bool := s3 < s3_a
  let overflow := c3_a || c3_b
  (⟨s0, s1, s2, s3⟩, overflow)

@[inline] def subWithBorrow (a b : Word256) : Word256 × Bool :=
  let d0 := a.w0 - b.w0
  let b0 : UInt64 := if a.w0 < b.w0 then 1 else 0
  let d1_a := a.w1 - b.w1
  let b1_a : Bool := a.w1 < b.w1
  let d1 := d1_a - b0
  let b1_b : Bool := d1_a < b0
  let b1 : UInt64 := if b1_a || b1_b then 1 else 0
  let d2_a := a.w2 - b.w2
  let b2_a : Bool := a.w2 < b.w2
  let d2 := d2_a - b1
  let b2_b : Bool := d2_a < b1
  let b2 : UInt64 := if b2_a || b2_b then 1 else 0
  let d3_a := a.w3 - b.w3
  let b3_a : Bool := a.w3 < b.w3
  let d3 := d3_a - b2
  let b3_b : Bool := d3_a < b2
  let underflow := b3_a || b3_b
  (⟨d0, d1, d2, d3⟩, underflow)

@[inline] def add (a b : Word256) : Word256 := (addWithCarry a b).1
@[inline] def sub (a b : Word256) : Word256 := (subWithBorrow a b).1

@[inline] def bitAnd (a b : Word256) : Word256 :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3⟩

@[inline] def bitOr (a b : Word256) : Word256 :=
  ⟨a.w0 ||| b.w0, a.w1 ||| b.w1, a.w2 ||| b.w2, a.w3 ||| b.w3⟩

@[inline] def bitXor (a b : Word256) : Word256 :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3⟩

@[inline] def bitNot (a : Word256) : Word256 :=
  ⟨~~~a.w0, ~~~a.w1, ~~~a.w2, ~~~a.w3⟩

@[inline] def bitMux (mask a b : Word256) : Word256 :=
  Word256.bitOr (Word256.bitAnd a mask) (Word256.bitAnd b (Word256.bitNot mask))

@[inline] def bitMaj (a b c : Word256) : Word256 :=
  Word256.bitOr (Word256.bitAnd a b) (Word256.bitOr (Word256.bitAnd b c) (Word256.bitAnd a c))

@[inline] def bitParity (a b c : Word256) : Word256 :=
  Word256.bitXor (Word256.bitXor a b) c

theorem ext {a b : Word256}
    (h0 : a.w0 = b.w0) (h1 : a.w1 = b.w1) (h2 : a.w2 = b.w2) (h3 : a.w3 = b.w3) : a = b := by
  cases a; cases b; subst h0 h1 h2 h3; rfl

end Word256

/-! ## Pure Zero-Runtime FastCheck C-ABI Kernels (`turbo_spec_*`) -/

/-- Pack a borrowed slice span `(start:32 | len:24 | kind:8)` into a single unboxed `UInt64`. -/
@[inline, export turbo_spec_pack_slice_span_u64]
def packSliceSpan (start len kind : UInt64) : UInt64 :=
  ((start &&& 0xFFFFFFFF) <<< 32) ||| ((len &&& 0xFFFFFF) <<< 8) ||| (kind &&& 0xFF)

/-- Zero-runtime C-ABI 64-bit wrapping FastCheck binary operator evaluator
    (`0=add, 1=sub, 2=mul, 3=div, 4=mod, 5=bitAnd, 6=bitOr, 7=bitXor, 8=shl, 9=shr, 10=eq, 11=lt, 12=le`). -/
@[inline, export turbo_spec_fastcheck_eval_u64_binop]
def evalU64BinopC (op : UInt8) (lhs rhs : UInt64) : UInt64 :=
  if op == 0 then lhs + rhs
  else if op == 1 then lhs - rhs
  else if op == 2 then lhs * rhs
  else if op == 3 then if rhs == 0 then 0 else lhs / rhs
  else if op == 4 then if rhs == 0 then 0 else lhs % rhs
  else if op == 5 then lhs &&& rhs
  else if op == 6 then lhs ||| rhs
  else if op == 7 then lhs ^^^ rhs
  else if op == 8 then if rhs >= 64 then 0 else lhs <<< rhs
  else if op == 9 then if rhs >= 64 then 0 else lhs >>> rhs
  else if op == 10 then if lhs == rhs then 1 else 0
  else if op == 11 then if lhs < rhs then 1 else 0
  else if op == 12 then if lhs <= rhs then 1 else 0
  else 0

/-- Zero-runtime C-ABI 64-bit FastCheck domain-hazard detector
    (`div/mod` by `0`, `shl/shr >= 64`, `add` wrapping overflow, `sub` wrapping underflow, `mul` overflow). -/
@[inline, export turbo_spec_has_domain_hazard_u64]
def hasDomainHazardU64C (op : UInt8) (lhs rhs : UInt64) : UInt8 :=
  let hazard : Bool :=
    if op == 0 then (lhs + rhs) < lhs
    else if op == 1 then lhs < rhs
    else if op == 2 then lhs != 0 && ((lhs * rhs) / lhs != rhs)
    else if op == 3 || op == 4 then rhs == 0
    else if op == 8 || op == 9 then rhs >= 64
    else false
  if hazard then 1 else 0

/-- Zero-runtime C-ABI FastCheck rewrite witness evaluation & triage step:
    returns `0` (`Unclassified` when `lhsVal == rhsVal`), `1` (`SpecTooStrong` on domain hazard),
    `2` (`ReferenceDiscrepancy` when `refDisagrees == 1` without hazard), or `3` (`CandidateBug`),
    verified by `LeanSys.Spec.verifyCounterexampleTriage`. -/
@[inline, export turbo_spec_fastcheck_rewrite_step]
def fastcheckRewriteStep (lhsVal rhsVal : UInt64) (opLhs opRhs : UInt8)
    (a b : UInt64) (refDisagrees : UInt8) : UInt8 :=
  if lhsVal == rhsVal then 0
  else
    let hasHazard : UInt8 :=
      if hasDomainHazardU64C opLhs a b == 1 || hasDomainHazardU64C opRhs a b == 1 then 1 else 0
    let effRefDis : UInt8 := if hasHazard == 0 && refDisagrees == 1 then 1 else 0
    let code : UInt8 := if hasHazard == 1 then 1 else if effRefDis == 1 then 2 else 3
    if LeanSys.Spec.verifyCounterexampleTriage 1 hasHazard effRefDis code == 1 then code else 0

/-- Zero-runtime C-ABI in-process counterexample self-certification:
    verifies both (1) the equality-constrained 64-bit witness (`x0 = x1 + 42 >= 1_000_000` at `x1 = 1_000_000`,
    triaged as `CandidateBug` `code = 3` with zero domain hazard) and (2) the 256-bit De Morgan falsification
    witness (`~(dmA0 & dmB0) != (~dmA0 & ~dmB0)` at `dmA0 = 0, dmB0 = MAX`). -/
@[inline, export turbo_spec_certify_cex_witnesses]
def certifyCexWitnesses (x1 dmA0 dmB0 : UInt64) : UInt8 :=
  let x0 := evalU64BinopC 0 x1 42
  let constrainedCexOk : Bool :=
    (x0 == x1 + 42) && !(x0 < 1000000) && (fastcheckRewriteStep x0 999999 0 0 x1 42 0 == 3)
  let lhsDm := ~~~(evalU64BinopC 5 dmA0 dmB0)
  let rhsDm := evalU64BinopC 5 (~~~dmA0) (~~~dmB0)
  let deMorganCexOk : Bool :=
    (lhsDm != rhsDm) && (fastcheckRewriteStep lhsDm rhsDm 5 5 dmA0 dmB0 0 == 3)
  if constrainedCexOk && deMorganCexOk then 1 else 0

/-- Soundness of the pure C-ABI counterexample self-certifier (`certifyCexWitnesses`):
    whenever `certifyCexWitnesses x1 dmA0 dmB0 = 1`, both witness obligations hold with
    zero false positives — the constrained 64-bit witness violates `< 1000000` with
    `CandidateBug` triage (`3`), and the De Morgan witness strictly disagrees (`lhsDm ≠ rhsDm`)
    with `CandidateBug` triage (`3`). -/
theorem certifyCounterexample_no_false_positive (x1 dmA0 dmB0 : UInt64)
    (h : certifyCexWitnesses x1 dmA0 dmB0 = 1) :
    let x0 := evalU64BinopC 0 x1 42
    let lhsDm := ~~~(evalU64BinopC 5 dmA0 dmB0)
    let rhsDm := evalU64BinopC 5 (~~~dmA0) (~~~dmB0)
    x0 = x1 + 42 ∧
    ¬ (x0 < 1000000) ∧
    fastcheckRewriteStep x0 999999 0 0 x1 42 0 = 3 ∧
    lhsDm ≠ rhsDm ∧
    fastcheckRewriteStep lhsDm rhsDm 5 5 dmA0 dmB0 0 = 3 := by
  unfold certifyCexWitnesses at h
  dsimp only at h ⊢
  split at h
  · rename_i hCond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, decide_eq_false_iff_not] at hCond
    exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2.1, hCond.2.2⟩
  · cases h

#guard packSliceSpan 10 25 3 == 0x0000000A00001903
#guard evalU64BinopC 0 1000000 42 == 1000042
#guard evalU64BinopC 1 0 1 == 0xFFFFFFFFFFFFFFFF
#guard hasDomainHazardU64C 3 42 0 == 1
#guard hasDomainHazardU64C 8 1 64 == 1
#guard hasDomainHazardU64C 0 10 20 == 0
#guard fastcheckRewriteStep 0 1 3 0 1 0 0 == 1
#guard fastcheckRewriteStep 4 3 0 0 1 2 1 == 2
#guard fastcheckRewriteStep 4 3 0 0 1 2 0 == 3
#guard certifyCexWitnesses 1000000 0 0xFFFFFFFFFFFFFFFF == 1

end TurboLean.FastCheckCore
