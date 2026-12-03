import LeanNative.Runtime.NatConvRuntime
import LeanNative.Runtime.NatLowering

/-!
# H3.2-N2 `Nat` conversion lowering (`docs/H3_RUNTIME_OBJECTS.md` §3.1)

Lowers the four `Init` conversions over `natConvRuntimeTableFull`:

* `UInt64.ofNat n`  ↦ `.call "lean_uint64_of_nat" [n] .i64 true` (`Nat.toUInt64` unfolds to `UInt64.ofNat` in LCNF; proof-erased `UInt64.ofNatLT` also maps here)
* `UInt64.toNat w`  ↦ `.call "lean_uint64_to_nat" [w] .taggedPtr true`
* `USize.ofNat n`   ↦ `.call "lean_usize_of_nat"  [n] .usize true` (proof-erased `USize.ofNatLT` / `USize.ofNat32` also map here)
* `USize.toNat w`   ↦ `.call "lean_usize_to_nat"  [w] .taggedPtr true`

`UInt64` is carried as a `.u64` word. `USize` is a `Word arch` (`Fin (2 ^ wordBits arch)`), since
the kernel's `USize` has no architecture parameter; its source value is that residue and its
lowered value is the `.u64` of it. Evaluation reuses the R1 rule `evalExprRt` / `evalCodeRt` from
`NatLowering.lean`.

All proofs live in `LeanNative.Proofs.H3.NatConvLoweringProofs`.
-/

namespace LeanNative.Runtime

open LeanNative.IR
open LeanNative.Semantics

/-! ## Source fragment -/

/-- The four H3.2-N2 conversions. -/
inductive NatConv where
  | toUInt64 | ofUInt64 | toUSize | ofUSize
  deriving Repr, DecidableEq, Inhabited

/-- Canonical `Init` LCNF constant of a conversion. `Nat.toUInt64` is an `abbrev` for
    `UInt64.ofNat` and unfolds before LCNF, so `.toUInt64` keys on ``UInt64.ofNat. -/
def NatConv.lcnfName : NatConv → Lean.Name
  | .toUInt64 => ``UInt64.ofNat
  | .ofUInt64 => ``UInt64.toNat
  | .toUSize  => ``USize.ofNat
  | .ofUSize  => ``USize.toNat

/-- Runtime entry a conversion lowers to. -/
def NatConv.toSym : NatConv → NatConvSym
  | .toUInt64 => .uint64OfNat
  | .ofUInt64 => .uint64ToNat
  | .toUSize  => .usizeOfNat
  | .ofUSize  => .usizeToNat

/-- Every H3.2-N2 conversion, in table order. -/
def NatConv.all : List NatConv := [.toUInt64, .ofUInt64, .toUSize, .ofUSize]

/-- Closed classification from `Init` LCNF constant names to `NatConvSym`.
    Includes the proof-erased / bounded `ofNat` variants (`UInt64.ofNatLT`, `USize.ofNatLT`,
    `USize.ofNat32`), which lower to the same `lean_*_of_nat` entries once proof arguments are
    erased in LCNF. -/
def natConvLCNFTable : List (Lean.Name × NatConvSym) :=
  NatConv.all.map (fun c => (c.lcnfName, c.toSym)) ++
  [ (``UInt64.ofNatLT, .uint64OfNat)
  , (``USize.ofNatLT,  .usizeOfNat)
  , (``USize.ofNat32,  .usizeOfNat)
  ]

/-- Look up the H3.2-N2 `NatConvSym` for an `Init` LCNF constant (`none` = not a conversion). -/
def natConvSymOfLCNFName? (n : Lean.Name) : Option NatConvSym :=
  (natConvLCNFTable.find? (fun p => p.1 == n)).map Prod.snd

/-- Decidable check that an LCNF constant is an admitted H3.2-N2 conversion. -/
def isSupportedNatConvLCNFName (n : Lean.Name) : Bool :=
  (natConvSymOfLCNFName? n).isSome

/-- Source right-hand side: a `Nat` literal, a `UInt64` literal, a variable, or one conversion. -/
inductive NatConvExpr where
  | natLit (n : Nat)
  | uintLit (w : UInt64)
  | var (x : VarId)
  | conv (op : NatConv) (x : VarId)
  deriving Repr, DecidableEq, Inhabited

/-- ANF code in the conversion fragment. -/
inductive NatConvCode where
  | letBind (dst : VarId) (rhs : NatConvExpr) (k : NatConvCode)
  | ret (x : VarId)
  deriving Repr, DecidableEq, Inhabited

/-- Source values. `usize` is a residue modulo `2 ^ wordBits arch`, so the same source term means
    a different number on LP64 and on ILP32 — which is what `USize.ofNat` does. -/
inductive NatConvSrcVal (arch : TargetArch) where
  | nat (n : Nat)
  | uint (w : UInt64)
  | usize (w : Word arch)
  deriving Repr, Inhabited

/-- Source environment. -/
abbrev NatConvSrcEnv (arch : TargetArch) := VarId → Option (NatConvSrcVal arch)

namespace NatConvSrcEnv

def empty (arch : TargetArch) : NatConvSrcEnv arch := fun _ => none

def bind {arch : TargetArch} (env : NatConvSrcEnv arch) (x : VarId) (v : NatConvSrcVal arch) :
    NatConvSrcEnv arch :=
  fun y => if y == x then some v else env y

end NatConvSrcEnv

/-- Pure mathematical semantics of one conversion on `arch`. -/
def evalNatConv {arch : TargetArch} :
    NatConv → NatConvSrcVal arch → Except UBError (NatConvSrcVal arch)
  | .toUInt64, .nat n => .ok (.uint n.toUInt64)
  | .ofUInt64, .uint w => .ok (.nat w.toNat)
  | .toUSize, .nat n => .ok (.usize (wordOfNat arch n))
  | .ofUSize, .usize w => .ok (.nat (wordToNat w))
  | _, _ => .error (.typeError "evalNatConv: operand has the wrong carrier")

/-- Pure mathematical evaluator for `NatConvExpr`. -/
def evalNatConvExpr {arch : TargetArch} (env : NatConvSrcEnv arch) :
    NatConvExpr → Except UBError (NatConvSrcVal arch)
  | .natLit n => .ok (.nat n)
  | .uintLit w => .ok (.uint w)
  | .var x =>
    match env x with
    | some v => .ok v
    | none => .error (.unboundVar x)
  | .conv op x =>
    match env x with
    | some v => evalNatConv op v
    | none => .error (.unboundVar x)

/-- Pure mathematical evaluator for `NatConvCode`. -/
def evalNatConvCode {arch : TargetArch} (env : NatConvSrcEnv arch) :
    NatConvCode → Except UBError (NatConvSrcVal arch)
  | .letBind dst rhs k =>
    match evalNatConvExpr env rhs with
    | .ok v => evalNatConvCode (env.bind dst v) k
    | .error err => .error err
  | .ret x =>
    match env x with
    | some v => .ok v
    | none => .error (.unboundVar x)

/-! ## Lowering -/

/-- LNIR type of a conversion expression. -/
def NatConvExpr.lnirType : NatConvExpr → LNIRType
  | .natLit _ => .taggedPtr
  | .uintLit _ => .i64
  | .var _ => .taggedPtr
  | .conv op _ => op.toSym.retTy

/-- Lower one conversion expression on `arch`. `Nat` literals reuse the H3.2-N1 literal lowering
    (tagged immediate, or `bigNatLitSym` past `maxSmallNat arch`); `UInt64` literals are raw
    `.u64` words; each conversion is an extern `.call` of its `NatConvSym`. -/
def lowerNatConvExpr (arch : TargetArch) : NatConvExpr → LNIRExpr
  | .natLit n =>
    if n ≤ maxSmallNat arch then .scalar (.constU64 (tagSmallWord n))
    else .call (bigNatLitSym n) [] .taggedPtr true
  | .uintLit w => .scalar (.constU64 w)
  | .var x => .scalar (.var x)
  | .conv op x => .call op.toSym.sym [x] op.toSym.retTy true

/-- Lower a conversion program to `LNIRCode`. -/
def lowerNatConvCode (arch : TargetArch) : NatConvCode → LNIRCode
  | .letBind dst rhs k =>
    .letBind dst rhs.lnirType (lowerNatConvExpr arch rhs) (lowerNatConvCode arch k)
  | .ret x => .ret x

/-! ## Refinement -/

/-- A source value refines to a runtime value in `st`. -/
def ValRefinesNatConvSrc (arch : TargetArch) (st : HeapState) (sv : NatConvSrcVal arch)
    (v : Val) : Prop :=
  match sv with
  | .nat n => ValRepresentsNat arch st v n
  | .uint w => v = .u64 w
  | .usize w => v = .u64 (wordToNat w).toUInt64

/-- Environment refinement. -/
def EnvRefinesNatConvSrc (arch : TargetArch) (st : HeapState)
    (senv : NatConvSrcEnv arch) (env : VarEnv) : Prop :=
  ∀ x sv, senv x = some sv → ∃ v, env x = some v ∧ ValRefinesNatConvSrc arch st sv v

/-- Forward-simulation contract for the conversion lowering. -/
def NatConvLoweringSoundSpec (arch : TargetArch) (rt : RuntimeTable)
    (lower : TargetArch → NatConvCode → LNIRCode) : Prop :=
  ∀ (fuel : Nat) (senv : NatConvSrcEnv arch) (env : VarEnv) (st : HeapState)
    (c : NatConvCode) (sv : NatConvSrcVal arch),
    HeapIdsBounded st →
    EnvRefinesNatConvSrc arch st senv env →
    evalNatConvCode senv c = .ok sv →
    ∃ v st',
      evalCodeRt rt fuel env st (lower arch c) = .ok (v, st') ∧
      ValRefinesNatConvSrc arch st' sv v ∧
      HeapExtends st st' ∧
      HeapIdsBounded st'

/-! ## Bridge callee table (H3.2-N1/N2 in the real LCNF bridge)

`buildRealBridgeCtxM` records each `Nat` operation and conversion that a declaration calls as a
`localCallees` entry `fn ↦ shim`. The lowered `.call shim … false` is non-extern, so `evalExpr` runs
the `FuncTable` entry of `shim`; `natBridgeFuncTable` maps every shim to its reference semantics. -/

/-- Non-extern shim symbol of an admitted `Nat` operation or conversion (`none` = fail-closed). -/
def natRuntimeCalleeShim? (n : Lean.Name) : Option String :=
  match natRtSymOfLCNFName? n with
  | some r => some r.shim
  | none => (natConvSymOfLCNFName? n).map NatConvSym.shim

/-- Reference semantics of an admitted `Nat` operation or conversion. -/
def natRuntimeCalleeSem? (arch : TargetArch) (n : Lean.Name) : Option FnSem :=
  match natRtSymOfLCNFName? n with
  | some r => some (r.sem arch)
  | none => (natConvSymOfLCNFName? n).map (NatConvSym.sem arch)

/-- LNIR call table of the `Nat` shims. -/
def natBridgeFuncTable (arch : TargetArch) : String → Option FnSem := fun s =>
  match NatRtSym.all.find? (·.shim == s) with
  | some r => some (r.sem arch)
  | none => (NatConvSym.all.find? (·.shim == s)).map (NatConvSym.sem arch)

end LeanNative.Runtime
