import Lean.Compiler.LCNF.Main
import LeanNative.IR.Bridge
import LeanNative.Proofs.CertChecker
import LeanNative.Proofs.H3.PapLibBridge

/-!
# H3.2-PAP-LIB (Slice 30) tests: `pap` of copied `leanBody` library targets and zero-erased shims

End-to-end lowering, boxed-wrapper emission, and killed mutants:
- M1 `IO.eprintln`: `leanBody` wrapper over unlowerable `IO` primitives fails `libClosureAccepts` -> rejected.
- M2 `IO.FS.realPath`: `externNotInTable` -> rejected.
- M3 `Array.*`: `erasedDropCallees` family -> never admitted as a shim `pap` target -> rejected.
- M4 `ByteArray` parameter across `BoxedWrapper`: rejected for both direct `ByteArray` and `abbrev` alias.
- M5 Saturated / zero-arity `pap`: rejected by `papTargetEntryWithExt?` and `lowerPapPure`.
- M6 `allowClosures = false`: non-interference (`collectLibClosureM` and `papTargets` unchanged).
-/

namespace LeanNative.Tests.H3PapLibTests

open Lean Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.Runtime

/-! ## Positive fixtures (zero-erased runtime shims & `leanBody` library `pap` targets) -/

/-- Zero-erased runtime shim `pap`: `Nat.decEq._boxed`. -/
def papNatDecEq (n : Nat) : Option ((m : Nat) → Decidable (n = m)) := some (Nat.decEq n)

/-- Zero-erased runtime shim `pap`: `Nat.add._boxed` (partially applied). -/
def papNatAdd (n : Nat) : Option (Nat → Nat) := some (Nat.add n)

/-- Zero-erased runtime shim `pap`: `UInt64.ofNat._boxed` (empty `pap`, unlifted). -/
def papUInt64OfNat (flag : Bool) : Option (Nat → UInt64) := if flag then some UInt64.ofNat else none

/-- `leanBody` library `pap` target: `Bool.decEq._boxed` (direct unapplied `pap` in `_closed` copy). -/
def papBoolDecEq (flag : Bool) : Option ((a b : Bool) → Decidable (a = b)) :=
  if flag then some Bool.decEq else none

/-- `leanBody` library `pap` target: `papBoolDecEqLam._lam_0` (direct `pap` of a `leanBody` lambda). -/
def papBoolDecEqLam (b : Bool) : Option ((c : Bool) → Decidable (b = c)) := some (Bool.decEq b)

/-- `leanBody` library `pap` target: `List.lengthTR._boxed`. -/
def papListLengthTR (flag : Bool) : Option (List Nat → Nat) :=
  if flag then some List.lengthTR else none

/-! ## Negative fixtures (killed mutants) -/

/-- M1: direct `pap IO.eprintln._boxed` (unlifted, no eta expansion). -/
def mutPapIoEprintlnDirect (flag : Bool) : Option (String → IO Unit) :=
  if flag then some IO.eprintln else none

/-- M2: `IO.FS.realPath` is `externNotInTable` -> stays rejected. -/
def mutPapIoRealPath (flag : Bool) : Option (System.FilePath → IO System.FilePath) :=
  if flag then some IO.FS.realPath else none

/-- M3: `Array.size` is in `erasedDropCallees` -> stays rejected as a `pap` target. -/
def mutPapArraySize (flag : Bool) : Option (Array Nat → Nat) :=
  if flag then some Array.size else none

/-- M4: `ByteArray` parameter across `BoxedWrapper` (both direct and `abbrev` alias, including
    non-lifted `pap` capturing a `Nat` so only Slice 30's `papTargetNoBaParamM` catches it). -/
abbrev BytesAlias := ByteArray

@[noinline] def takesBa (b : @& ByteArray) (k : Nat) : Nat := b.size + k
@[noinline] def takesBaAlias (b : @& BytesAlias) (k : Nat) : Nat := b.size + k
@[noinline] def takesNatThenBa (k : Nat) (b : @& ByteArray) : Nat := b.size + k
@[noinline] def takesNatThenBaAlias (k : Nat) (b : @& BytesAlias) : Nat := b.size + k

def mutPapLocalBa (b : @& ByteArray) : Option (Nat → Nat) := some (takesBa b)
def mutPapLocalBaAlias (b : @& BytesAlias) : Option (Nat → Nat) := some (takesBaAlias b)
def mutPapNatThenBa (k : Nat) : Option (ByteArray → Nat) := some (takesNatThenBa k)
def mutPapNatThenBaAlias (k : Nat) : Option (BytesAlias → Nat) := some (takesNatThenBaAlias k)

/-! ## Helpers -/

private def ingestE (n : Name) (locals : Array Name := #[]) (allowClosures : Bool := true)
    (papLibNames? : Option (Array Name) := none) :
    CoreM (Except String (LNIRDecl × List LNIRDecl)) := do
  let some d ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
  try .ok <$> ingestImpureDeclWithLibM d locals .x86_64 true allowClosures papLibNames?
  catch e => return .error (← e.toMessageData.toString)

private partial def calls : LNIRCode → List String
  | .letBind _ _ (.call f _ _) k => f :: calls k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => calls k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => calls k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e => calls t ++ calls e
  | _ => []

/-- Extract every `funId` literal passed as arg 0 to `lean_native_rt_alloc_closure` in `c`. -/
private partial def allocClosureFunIdsGo (consts : Std.HashMap VarId Nat) : LNIRCode → List Nat
  | .letBind dst _ (.scalar (.constU64 v)) k =>
    allocClosureFunIdsGo (consts.insert dst v.toNat) k
  | .letBind _ _ (.call f args _) k =>
    let here :=
      if f == "lean_native_rt_alloc_closure" then
        match args.head? >>= (consts[·]?) with
        | some fid => [fid]
        | none => []
      else []
    here ++ allocClosureFunIdsGo consts k
  | .letBind _ _ _ k | .incRef _ _ k | .decRef _ _ k => allocClosureFunIdsGo consts k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k => allocClosureFunIdsGo consts k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    allocClosureFunIdsGo consts t ++ allocClosureFunIdsGo consts e
  | _ => []

private def allocClosureFunIds (c : LNIRCode) : List Nat :=
  allocClosureFunIdsGo {} c

private def expect (b : Bool) (msg : String) : CoreM Unit :=
  unless b do throwError "H3PapLibTests: {msg}"

/-! ## Registered theorems -/

#guard [
    "papTargetFunId?_local_stable", "papTargetEntryWithExt?_local_eq",
    "papTargetEntryWithExt?_nil_ext", "papTargetFunIdAt?_range", "papTargetFunId?_range",
    "papTargetFunIdAt?_injective", "papTargetFunId?_injective",
    "papTargetFunIdAt?_copy_eq_root", "papTargetEntryWithExtAt?_copy_eq_root",
    "papTargetFunIdAt?_copy_ge_localBase", "papTargetFunIdAt?_shim_indep_lib",
    "papTargetEntryWithExt?_inv", "papTargetEntryWithExt?_injective",
    "papTargetEntryWithExt?_boxed_alias_lib", "papTargetEntryWithExt?_boxed_alias_shim",
    "papZeroErasedShimTable_nodup", "papZeroErasedShim_excludes_ofNatLT",
    "papZeroErasedShim_excludes_erasedDrop", "papZeroErasedShim_excludes_ptrEq_and_zero_unit",
    "papZeroErasedShim_excludes_io_and_extern", "papZeroErasedShim_admits_nat_core",
    "papShimParamTysOk_rejects_unit", "papShimParamTysOk_rejects_nil",
    "isByteArrayParamExpr_zero", "isByteArrayParamExpr_byteArray",
    "papTargetNoBaParam_none_none", "papTargetNoBaParam_mono_ba_rejected",
    "papTargetNoBaParam_kernel_ba_rejected", "papTargetNoBaParam_arity_mismatch_rejected",
    "collectLibRootCallees_closures_off", "stripBoxedSuffix_boxed",
    "papTargetEntryWithExt?_arity_bounds", "papTargetEntryWithExt?_zero_arity_rejected",
    "papTargetEntryWithExt?_over_max_arity_rejected", "papLib_saturated_rejected"
  ].all fun n => LeanNative.Proofs.isRegisteredTheorem ("LeanNative.Proofs.H3.PapLibBridge." ++ n)

/-! ## Pure `funId` and zero-erased shim guards -/

private def sampleLocals : List Name := [`locA, `locB]
private def sampleLibs : List Name := [`Bool.decEq, `Id.instMonad._lam_0]
private def sampleArity : Name → Option Nat
  | `locA => some 2
  | `locB => some 1
  | `Bool.decEq => some 2
  | `Id.instMonad._lam_0 => some 2
  | ``Nat.decEq => some 2
  | ``UInt64.ofNat => some 1
  | _ => none

-- Local targets keep `0 .. localList.length - 1` bit-for-bit.
#guard papTargetEntryWithExt? sampleLocals sampleLibs papZeroErasedShimTable sampleArity `locA ==
  some (`locA, 0, 2)
#guard papTargetEntryWithExt? sampleLocals sampleLibs papZeroErasedShimTable sampleArity `locB._boxed ==
  some (`locB._boxed, 1, 1)
-- Tier 1 (shim) gets `localList.length + shimIdx` (independent of `libList`!).
#guard papTargetEntryWithExt? sampleLocals sampleLibs papZeroErasedShimTable sampleArity ``Nat.decEq ==
  some (``Nat.decEq, 2 + papZeroErasedShimTable.idxOf ``Nat.decEq, 2)
#guard papTargetEntryWithExt? sampleLocals sampleLibs papZeroErasedShimTable sampleArity `Nat.decEq._boxed ==
  some (`Nat.decEq._boxed, 2 + papZeroErasedShimTable.idxOf ``Nat.decEq, 2)
#guard papTargetFunId? sampleLocals sampleLibs papZeroErasedShimTable ``Nat.decEq ==
  papTargetFunId? sampleLocals [] papZeroErasedShimTable ``Nat.decEq
-- Tier 2 (lib) gets `localList.length + shimList.length + libIdx`; `F` and `F._boxed` share `(funId, arity)`.
#guard papTargetEntryWithExt? sampleLocals sampleLibs papZeroErasedShimTable sampleArity `Bool.decEq ==
  some (`Bool.decEq, 2 + papZeroErasedShimTable.length + 0, 2)
#guard papTargetEntryWithExt? sampleLocals sampleLibs papZeroErasedShimTable sampleArity `Bool.decEq._boxed ==
  some (`Bool.decEq._boxed, 2 + papZeroErasedShimTable.length + 0, 2)
-- M5: zero-arity and >65535 arity rejected.
#guard papTargetEntryWithExt? sampleLocals sampleLibs papZeroErasedShimTable (fun _ => some 0) ``Nat.decEq == none
#guard papTargetEntryWithExt? sampleLocals sampleLibs papZeroErasedShimTable (fun _ => some 65536) ``Nat.decEq == none
-- M3/M1/M2: excluded families never appear in `papZeroErasedShimTable`.
#guard !papZeroErasedShimTable.contains ``Array.size
#guard !papZeroErasedShimTable.contains ``ByteArray.size
#guard !papZeroErasedShimTable.contains ``panicCore
#guard !papZeroErasedShimTable.contains ``UInt64.ofNatLT
#guard !papZeroErasedShimTable.contains ``USize.ofNatLT
#guard !papZeroErasedShimTable.contains ``ptrAddrUnsafe
#guard !papZeroErasedShimTable.contains ``IO.eprintln
#guard !papZeroErasedShimTable.contains ``IO.FS.realPath
#guard !papZeroErasedShimTable.contains ``ByteArray.empty
#guard !papZeroErasedShimTable.contains ``System.Platform.getNumBits
#guard papZeroErasedShimTable.length == 47
-- Library copy (`localNames = []`, `localBase = sampleLocals.length`) matches root `funId`s exactly.
#guard papTargetFunIdAt? sampleLocals.length [] sampleLibs papZeroErasedShimTable `Bool.decEq._boxed ==
  papTargetFunId? sampleLocals sampleLibs papZeroErasedShimTable `Bool.decEq._boxed
#guard papTargetFunIdAt? sampleLocals.length [] sampleLibs papZeroErasedShimTable `Nat.decEq._boxed ==
  papTargetFunId? sampleLocals sampleLibs papZeroErasedShimTable `Nat.decEq._boxed

/-! ## End-to-end lowering, boxed wrappers, and mutant rejection -/

#eval show CoreM Unit from do
  -- Positive: zero-erased runtime shim `pap` (`Nat.decEq._boxed`, `Nat.add._boxed`, `UInt64.ofNat._boxed`).
  for n in [``papNatDecEq, ``papNatAdd] do
    match ← ingestE n with
    | .error e => throwError "{n} rejected: {e}"
    | .ok (d, _) =>
      expect ((calls d.body).contains "lean_native_rt_alloc_closure")
        s!"{n} must allocate a closure: {calls d.body}"
  match ← ingestE ``papUInt64OfNat with
  | .error e => throwError "papUInt64OfNat rejected: {e}"
  | .ok (d, copies) =>
    let allCalls := calls d.body ++ copies.flatMap fun c => calls c.body
    expect (allCalls.contains "lean_native_rt_alloc_closure")
      s!"papUInt64OfNat (or its lifted _closed copy) must allocate a closure: {allCalls}"

  -- Positive: `leanBody` library `pap` (`papBoolDecEqLam._lam_0`, `List.lengthTR._boxed`).
  match ← ingestE ``papBoolDecEqLam with
  | .error e => throwError "papBoolDecEqLam rejected: {e}"
  | .ok (d, copies) =>
    expect ((calls d.body).contains "lean_native_rt_alloc_closure")
      s!"papBoolDecEqLam must allocate a closure: {calls d.body}"
    expect (copies.any fun c => c.name.startsWith libSymbolPrefix)
      s!"papBoolDecEqLam must copy its leanBody lambda under libSymbol: {copies.map (·.name)}"
  match ← ingestE ``papListLengthTR with
  | .error e => throwError "papListLengthTR rejected: {e}"
  | .ok (d, copies) =>
    let allCalls := calls d.body ++ copies.flatMap fun c => calls c.body
    expect (allCalls.contains "lean_native_rt_alloc_closure")
      s!"papListLengthTR must allocate a closure: {allCalls}"
    expect (copies.any fun c => c.name == libSymbol ``List.lengthTR)
      s!"papListLengthTR must copy List.lengthTR under libSymbol: {copies.map (·.name)}"

  -- Boxed wrapper emission & end-to-end `funId` agreement across root, library copies, and
  -- `boxedWrapperDeclsM` with non-empty `localDeclNames` (`size = 3`, local tier `0, 1, 2`).
  let threeLocalsShim : Array Name := #[``papNatDecEq, ``papNatAdd, ``papUInt64OfNat]
  let some dU64 ← getLocalImpureDecl? ``papUInt64OfNat | throwError "no impure decl for papUInt64OfNat"
  let some (u64LibNames, u64Copies) ← collectLibClosureM dU64 threeLocalsShim .x86_64 true
    | throwError "papUInt64OfNat lib closure failed with 3 locals"
  expect (!u64Copies.isEmpty) "papUInt64OfNat must have at least one library copy (_closed)"
  let (dU64Lowered, u64CopiesLowered) ←
    match ← ingestE ``papUInt64OfNat threeLocalsShim with
    | .ok p => pure p
    | .error e => throwError "papUInt64OfNat with 3 locals rejected: {e}"
  let u64RootFids := allocClosureFunIds dU64Lowered.body
  let u64CopyFids := u64CopiesLowered.flatMap fun c => allocClosureFunIds c.body
  let u64AllFids := u64RootFids ++ u64CopyFids
  let expectedU64Fid := threeLocalsShim.size + papZeroErasedShimTable.idxOf ``UInt64.ofNat
  expect (!u64CopyFids.isEmpty)
    s!"papUInt64OfNat library copy must emit alloc_closure with funId={expectedU64Fid}: copies={u64CopiesLowered.map (·.name)}"
  expect (u64AllFids.all (· ≥ threeLocalsShim.size))
    s!"every library/shim funId must be >= 3 (no collision with local tier 0..2): {u64AllFids}"
  expect (u64CopyFids.all (· == expectedU64Fid))
    s!"library copy funIds must equal root/wrapper funId={expectedU64Fid}: {u64CopyFids}"
  let u64ImpureCopies ← u64LibNames.toList.filterMapM libImpureDeclM
  let wsU64 ← boxedWrapperDeclsM threeLocalsShim u64LibNames u64ImpureCopies
  let expectedNatDecEqId := threeLocalsShim.size + papZeroErasedShimTable.idxOf ``Nat.decEq
  expect (wsU64.any fun w => w.name == closureBoxedSym expectedU64Fid &&
      (calls w.body).contains "lean_native_rt_uint64_of_nat")
    s!"boxedWrapperDeclsM must emit UInt64.ofNat wrapper at funId={expectedU64Fid}: {wsU64.map (·.name)}"
  expect (wsU64.any fun w => w.name == closureBoxedSym expectedNatDecEqId &&
      (calls w.body).contains "lean_native_rt_nat_dec_eq")
    s!"boxedWrapperDeclsM must emit Nat.decEq wrapper at funId={expectedNatDecEqId}: {wsU64.map (·.name)}"

  -- Same 3-local agreement check for a copied `leanBody` `pap` target (`papBoolDecEqLam` & `papListLengthTR`).
  let threeLocalsLib : Array Name := #[``papNatDecEq, ``papNatAdd, ``papBoolDecEqLam]
  let some dLam ← getLocalImpureDecl? ``papBoolDecEqLam | throwError "no impure decl for papBoolDecEqLam"
  let some (lamNames, _) ← collectLibClosureM dLam threeLocalsLib .x86_64 true
    | throwError "papBoolDecEqLam lib closure failed"
  let (dLamLowered, lamCopiesLowered) ←
    match ← ingestE ``papBoolDecEqLam threeLocalsLib with
    | .ok p => pure p
    | .error e => throwError "papBoolDecEqLam with 3 locals rejected: {e}"
  let lamFids := allocClosureFunIds dLamLowered.body ++ lamCopiesLowered.flatMap (fun c => allocClosureFunIds c.body)
  let expectedLamFid := threeLocalsLib.size + papZeroErasedShimTable.length + 0
  expect (lamFids == [expectedLamFid])
    s!"papBoolDecEqLam with 3 locals must emit funId=[{expectedLamFid}]: got {lamFids}"
  let lamImpureCopies ← lamNames.toList.filterMapM libImpureDeclM
  let wsLib ← boxedWrapperDeclsM threeLocalsLib lamNames lamImpureCopies
  expect (wsLib.any fun w => w.name == closureBoxedSym expectedLamFid &&
      (calls w.body).any (·.startsWith libSymbolPrefix))
    s!"boxedWrapperDeclsM must emit lib wrapper at funId={expectedLamFid}: {wsLib.map (·.name)}"

  let threeLocalsList : Array Name := #[``papNatDecEq, ``papNatAdd, ``papListLengthTR]
  let some dList ← getLocalImpureDecl? ``papListLengthTR | throwError "no impure decl for papListLengthTR"
  let some (listNames, _) ← collectLibClosureM dList threeLocalsList .x86_64 true
    | throwError "papListLengthTR lib closure failed"
  let (dListLowered, listCopiesLowered) ←
    match ← ingestE ``papListLengthTR threeLocalsList with
    | .ok p => pure p
    | .error e => throwError "papListLengthTR with 3 locals rejected: {e}"
  let listFids := allocClosureFunIds dListLowered.body ++ listCopiesLowered.flatMap (fun c => allocClosureFunIds c.body)
  let expectedListFid := threeLocalsList.size + papZeroErasedShimTable.length + listNames.toList.idxOf ``List.lengthTR
  expect (!listFids.isEmpty && listFids.all (· ≥ threeLocalsList.size) && listFids.contains expectedListFid)
    s!"papListLengthTR (root + copies) with 3 locals must emit funId={expectedListFid} >= 3: {listFids}"
  let listImpureCopies ← listNames.toList.filterMapM libImpureDeclM
  let wsList ← boxedWrapperDeclsM threeLocalsList listNames listImpureCopies
  expect (wsList.any fun w => w.name == closureBoxedSym expectedListFid &&
      (calls w.body).contains (libSymbol ``List.lengthTR))
    s!"boxedWrapperDeclsM must emit List.lengthTR wrapper at funId={expectedListFid}: {wsList.map (·.name)}"

  -- Multi-root module test (`size = 6` locals): distinct roots with different closures (shim `pap`
  -- vs copied `leanBody` `pap`) sharing `papLibNames? := some moduleLibNames` must emit strictly
  -- disjoint module-global `funId`s matching `boxedWrapperDeclsM` 1-for-1.
  let sixLocals : Array Name :=
    #[``papNatDecEq, ``papNatAdd, ``papUInt64OfNat, ``papBoolDecEq, ``papBoolDecEqLam, ``papListLengthTR]
  let mut moduleLibNames : Array Name := #[]
  for rootName in [``papNatAdd, ``papUInt64OfNat, ``papBoolDecEqLam, ``papListLengthTR] do
    let some dr ← getLocalImpureDecl? rootName | throwError "no impure decl for {rootName}"
    let some (rLibs, _) ← collectLibClosureM dr sixLocals .x86_64 true
      | throwError "{rootName} lib closure failed in 6-local module"
    for b in rLibs do
      if !moduleLibNames.contains b then moduleLibNames := moduleLibNames.push b
  let lowerInMod (n : Name) : CoreM (List Nat) := do
    match ← ingestE n sixLocals true (some moduleLibNames) with
    | .error e => throwError "{n} rejected in 6-local module: {e}"
    | .ok (d, copies) =>
      return (allocClosureFunIds d.body ++ copies.flatMap fun c => allocClosureFunIds c.body).eraseDups
  let addFids ← lowerInMod ``papNatAdd
  let u64ModFids ← lowerInMod ``papUInt64OfNat
  let lamModFids ← lowerInMod ``papBoolDecEqLam
  let listModFids ← lowerInMod ``papListLengthTR
  let expAddFid := sixLocals.size + papZeroErasedShimTable.idxOf ``Nat.add
  let expU64ModFid := sixLocals.size + papZeroErasedShimTable.idxOf ``UInt64.ofNat
  let expListModFid := sixLocals.size + papZeroErasedShimTable.length + moduleLibNames.toList.idxOf ``List.lengthTR
  expect (addFids == [expAddFid]) s!"6-local papNatAdd funIds mismatch: {addFids} vs [{expAddFid}]"
  expect (u64ModFids == [expU64ModFid]) s!"6-local papUInt64OfNat funIds mismatch: {u64ModFids} vs [{expU64ModFid}]"
  expect (lamModFids.length == 1 && lamModFids.all (· ≥ sixLocals.size + papZeroErasedShimTable.length))
    s!"6-local papBoolDecEqLam must land in Tier 2 >= {sixLocals.size + papZeroErasedShimTable.length}: {lamModFids}"
  expect (listModFids == [expListModFid]) s!"6-local papListLengthTR funIds mismatch: {listModFids} vs [{expListModFid}]"
  let combinedModFids := addFids ++ u64ModFids ++ lamModFids ++ listModFids
  expect (combinedModFids.eraseDups.length == combinedModFids.length)
    s!"cross-root funId collision in 6-local module: {combinedModFids}"
  expect (combinedModFids.all (· ≥ sixLocals.size))
    s!"6-local module emitted funId colliding with local tier 0..5: {combinedModFids}"
  let modImpureCopies ← moduleLibNames.toList.filterMapM libImpureDeclM
  let wsMod ← boxedWrapperDeclsM sixLocals moduleLibNames modImpureCopies
  for fid in combinedModFids do
    expect (wsMod.any fun w => w.name == closureBoxedSym fid)
      s!"boxedWrapperDeclsM missing wrapper for module funId={fid}: {wsMod.map (·.name)}"
  expect (wsMod.any fun w => w.name == closureBoxedSym expAddFid && (calls w.body).contains "lean_native_rt_nat_add")
    s!"6-local wrapper at {expAddFid} must call lean_native_rt_nat_add"
  expect (wsMod.any fun w => w.name == closureBoxedSym expU64ModFid && (calls w.body).contains "lean_native_rt_uint64_of_nat")
    s!"6-local wrapper at {expU64ModFid} must call lean_native_rt_uint64_of_nat"
  expect (wsMod.any fun w => w.name == closureBoxedSym expListModFid && (calls w.body).contains (libSymbol ``List.lengthTR))
    s!"6-local wrapper at {expListModFid} must call {libSymbol ``List.lengthTR}"

  -- M1 & M2 (Slice 37): `IO.eprintln` (calls `IO.getStderr`) and `IO.FS.realPath` now lower on
  -- hosted targets (backed by Wave A `HostedIoFsLowering` + `BoxedWrapper.dropUnitArgs`) while
  -- remaining strictly rejected on freestanding embedded targets (C4).
  for n in [``mutPapIoEprintlnDirect, ``mutPapIoRealPath] do
    match ← ingestE n with
    | .ok _ => pure ()
    | .error e => throwError "hosted Slice 37 {n} unexpectedly rejected: {e}"
    let some dn ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
    let embRes : Except String (LNIRDecl × List LNIRDecl) ←
      try .ok <$> ingestImpureDeclWithLibM dn #[] .thumbv6m true true
      catch e => pure (.error (← e.toMessageData.toString))
    match embRes with
    | .ok _ => throwError "embedded mutant {n} must stay rejected"
    | .error _ => pure ()

  -- M3: `Array.size` (`erasedDropCallees`) MUST stay rejected as a `pap` target.
  match ← ingestE ``mutPapArraySize with
  | .ok _ => throwError "mutant mutPapArraySize must be rejected"
  | .error _ => pure ()

  -- M4: `papTargetNoBaParamM` still detects direct and `abbrev` `ByteArray` params (used on
  -- freestanding embedded targets); on hosted targets (Slice 32), `ByteArray`-param `pap` targets
  -- are safely lowered via `@lean_native_dec_obj` (`m_tag ≤ 244` -> `@lean_dec_ref_cold`).
  expect (!(← papTargetNoBaParamM ``takesBa 2)) "takesBa must fail papTargetNoBaParamM"
  expect (!(← papTargetNoBaParamM ``takesBaAlias 2)) "takesBaAlias must fail papTargetNoBaParamM"
  expect (!(← papTargetNoBaParamM ``takesNatThenBa 2)) "takesNatThenBa must fail papTargetNoBaParamM"
  expect (!(← papTargetNoBaParamM ``takesNatThenBaAlias 2)) "takesNatThenBaAlias must fail papTargetNoBaParamM"
  for (n, locs) in [(``mutPapLocalBa, #[``takesBa]), (``mutPapLocalBaAlias, #[``takesBaAlias]),
      (``mutPapNatThenBa, #[``takesNatThenBa]), (``mutPapNatThenBaAlias, #[``takesNatThenBaAlias])] do
    match ← ingestE n locs with
    | .ok (d, _) =>
      expect ((calls d.body).contains "lean_native_rt_alloc_closure")
        s!"hosted Slice 32 {n} must allocate closure"
    | .error e => throwError "hosted Slice 32 {n} unexpectedly rejected: {e}"
    let some dn ← getLocalImpureDecl? n | throwError "no impure decl for {n}"
    let embRes : Except String (LNIRDecl × List LNIRDecl) ←
      try .ok <$> ingestImpureDeclWithLibM dn locs .thumbv6m true true
      catch e => pure (.error (← e.toMessageData.toString))
    match embRes with
    | .ok _ => throwError "embedded {n} must stay rejected"
    | .error _ => pure ()

  -- M6: `allowClosures = false` non-interference.
  match ← collectLibClosureM dLam #[] .x86_64 false with
  | some (names, copies) =>
    expect (names.isEmpty && copies.isEmpty)
      "allowClosures=false must not collect pap targets into lib closure"
  | none => throwError "allowClosures=false collectLibClosureM unexpectedly returned none"
  match ← ingestE ``papNatDecEq #[] false with
  | .ok _ => throwError "allowClosures=false must reject papNatDecEq"
  | .error _ => pure ()
  match ← ingestE ``papBoolDecEqLam #[] false with
  | .ok _ => throwError "allowClosures=false must reject papBoolDecEqLam"
  | .error _ => pure ()

end LeanNative.Tests.H3PapLibTests
