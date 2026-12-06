import LeanNative.IR.RealLCNFBridge
import LeanNative.Runtime.ClosureRuntime

/-!
# H3.2-C1b: local `F___boxed` wrappers and `pap F._boxed` aliases

A closure stores the code pointer of the boxed entry point of its target. For a local target `F`
with `funId` (its index in the local declaration list), that entry point is the LNIR declaration
`closureBoxedSym funId`, built here from `F`'s impure signature:

* every parameter is received boxed: a scalar one is unboxed (`unboxScalar`), and a heap-boxed one
  (`UInt64`, `USize`, `Float`, `Float32`) releases its box right after, as stock `F._boxed` does;
* `F` is called on the unboxed values, erased parameters included (arity = `sig.params.size`);
* after the call, every object parameter `F` borrows (`@&`) is released, owned ones are not;
* a scalar result is boxed at its exact width: `UInt8`/`UInt16`/`UInt32`/`Bool` as tagged
  scalars, `UInt64`/`USize`/`Float`/`Float32` as heap objects (`boxScalar` keeps the type).

`pap F._boxed` for a local `F` resolves to `F`'s own `(funId, arity)`: no `funId` is allocated for
`F._boxed`, so the `funId`s of the other declarations do not move. An external `._boxed` target
(`F` not local) has no entry and stays fail-closed.
-/

namespace LeanNative.IR.RealLCNFBridge

open LeanNative.IR
open LeanNative.Runtime

/-- How a value of an LNIR type crosses the boxed closure ABI. -/
inductive BoxCls where
  | obj
  | tagged
  | heap
  deriving DecidableEq, Repr, BEq

/-- `lean_box` for the narrow scalars, a heap box for the 8-byte (and `Float32`) scalars. -/
def boxClsOf : LNIRType → BoxCls
  | .i1 | .i8 | .i16 | .i32 => .tagged
  | .i64 | .usize | .f32 | .f64 => .heap
  | _ => .obj

/-- Types a wrapper parameter or result may have. -/
def boxedWrapperTyOk : LNIRType → Bool
  | .i1 | .i8 | .i16 | .i32 | .i64 | .usize | .f32 | .f64 | .objPtr | .taggedPtr | .unit => true
  | _ => false

/-- A parameter of the wrapped declaration: its unboxed type and whether `F` borrows it. -/
structure WParam where
  ty     : LNIRType
  borrow : Bool
  deriving Repr, BEq, Inhabited

def WParam.cls (p : WParam) : BoxCls := boxClsOf p.ty

/-- The wrapper releases this argument after the call: an object `F` borrows. -/
def WParam.decAfter (p : WParam) : Bool := p.borrow && p.cls == .obj

/-- The wrapper releases this argument's box right after unboxing it. -/
def WParam.decBox (p : WParam) : Bool := p.cls == .heap

/-- Type of the boxed value the wrapper receives or returns for an unboxed type. -/
def boxedTyOf (ty : LNIRType) : LNIRType :=
  match boxClsOf ty with
  | .obj => match ty with | .unit => .taggedPtr | _ => ty
  | .tagged => .taggedPtr
  | .heap => .objPtr

/-- Read the unboxed value of boxed parameter `i`. -/
def wrapperUnboxExpr (i : VarId) (p : WParam) : LNIRExpr :=
  match p.cls with
  | .obj => .scalar (.var i)
  | _ => .unboxScalar i p.ty

/-- Unbox parameters `i, i + 1, …` into `base + i, …`. -/
def wrapUnbox (base : Nat) : Nat → List WParam → LNIRCode → LNIRCode
  | _, [], k => k
  | i, p :: ps, k =>
    .letBind (base + i) p.ty (wrapperUnboxExpr i p)
      (if p.decBox then .decRef i 1 (wrapUnbox base (i + 1) ps k) else wrapUnbox base (i + 1) ps k)

/-- Release the borrowed object parameters `i, i + 1, …` after the call. -/
def wrapBorrowDec : Nat → List WParam → LNIRCode → LNIRCode
  | _, [], k => k
  | i, p :: ps, k => if p.decAfter then .decRef i 1 (wrapBorrowDec (i + 1) ps k) else wrapBorrowDec (i + 1) ps k

/-- Box the call result `r` into `dst`. -/
def wrapperBoxExpr (r : VarId) (retTy : LNIRType) : LNIRExpr :=
  match boxClsOf retTy with
  | .obj => .scalar (.var r)
  | _ => .boxScalar r retTy

/-- Call argument variable IDs for the wrapped call: `[n, n+1, ..., 2n-1]` by default
    (`dropUnitArgs = false`), or with `.unit` (`lcVoid`/`lcErased`) parameters filtered out
    (`dropUnitArgs = true`, Slice 37 C7) while preserving every original variable ID `n + i`. -/
def boxedWrapperCallArgs (ps : List WParam) (dropUnitArgs : Bool := false) : List VarId :=
  let n := ps.length
  if dropUnitArgs then
    ((List.range n).zip ps).filterMap fun (i, p) =>
      match p.ty with | .unit => none | _ => some (n + i)
  else
    (List.range n).map (n + ·)

/-- Body of the wrapper of `fSym` with parameters `ps` and result type `retTy`.
    With `dropUnitArgs = true` (Slice 37 C7), keeps full wrapper arity `ps.length`, original
    unboxed variable IDs `n + i`, and `wrapBorrowDec` indices, filtering only the call's argument
    list to omit `.unit` (`lcVoid`/`lcErased`) arguments. -/
def boxedWrapperBody (fSym : String) (ps : List WParam) (retTy : LNIRType)
    (dropUnitArgs : Bool := false) : LNIRCode :=
  let n := ps.length
  wrapUnbox n 0 ps
    (.letBind (2 * n) retTy (.call fSym (boxedWrapperCallArgs ps dropUnitArgs) retTy false)
      (wrapBorrowDec 0 ps
        (.letBind (2 * n + 1) (boxedTyOf retTy) (wrapperBoxExpr (2 * n) retTy) (.ret (2 * n + 1)))))

/-- The `closureBoxedSym funId` declaration wrapping `fSym`. -/
def mkBoxedWrapperDecl (funId : Nat) (fSym : String) (ps : List WParam) (retTy : LNIRType)
    (dropUnitArgs : Bool := false) : LNIRDecl where
  name := closureBoxedSym funId
  params := (List.range ps.length).zip ps |>.map fun (i, p) =>
    { id := i, name := s!"x_{i}", ty := boxedTyOf p.ty, borrow := false }
  retTy := boxedTyOf retTy
  body := boxedWrapperBody fSym ps retTy dropUnitArgs
  assurance := .tested

/-- H3.4 (Slice 41, C2): maximum closure arity whose boxed entry point takes direct `lean_object*`
    parameters (`lean_apply_1..16` / `lean_apply_n`). Boxed wrappers with `arity > 16` use stock
    `libleanshared`'s single `lean_object**` argument-array signature (`lean_apply_m`). -/
def boxedWrapperMaxDirectArity : Nat := 16

/-- True iff a `closureBoxedSym` wrapper of `arity` uses the `lean_object**` (`ptr %arg_arr`)
    argument-array ABI matching stock `libleanshared`'s `lean_apply_m` (C2). -/
def boxedWrapperUsesArgArray (arity : Nat) : Bool :=
  arity > boxedWrapperMaxDirectArity

/-- Fail-closed wrapper construction: `none` on an arity outside `1..65535`, an unsupported type,
    or (when `dropUnitArgs = true`) a `.unit` parameter with `decAfter = true`. -/
def mkBoxedWrapperDecl? (funId : Nat) (fSym : String) (ps : List WParam) (retTy : LNIRType)
    (dropUnitArgs : Bool := false) : Option LNIRDecl :=
  if 0 < ps.length && ps.length ≤ 65535 && ps.all (boxedWrapperTyOk ·.ty) &&
     (boxedWrapperTyOk retTy && (!dropUnitArgs || ps.all fun p => match p.ty with | .unit => !p.decAfter | _ => true)) then
    some (mkBoxedWrapperDecl funId fSym ps retTy dropUnitArgs)
  else none

/-- The local declaration a `pap` target names: `F` itself, or `F` for `F._boxed` when `F` is local. -/
def papTargetBase? (localNames : List Lean.Name) (fn : Lean.Name) : Option Lean.Name :=
  match fn with
  | .str f "_boxed" => if localNames.contains f then some f else if localNames.contains fn then some fn else none
  | _ => if localNames.contains fn then some fn else none

/-- `(fn, funId, arity)` for a `pap` target, from the local declaration list and the impure arity of
    its base: `F._boxed` gets `F`'s `funId` and arity. -/
def papTargetEntry? (localNames : List Lean.Name) (arityOf : Lean.Name → Option Nat) (fn : Lean.Name) :
    Option (Lean.Name × Nat × Nat) :=
  match papTargetBase? localNames fn with
  | none => none
  | some base =>
    match arityOf base with
    | none => none
    | some arity => if 0 < arity && arity ≤ 65535 then some (fn, localNames.idxOf base, arity) else none

/-- H3.2-PAP-LIB (Slice 30): strip a trailing `._boxed` component when present. -/
def stripBoxedSuffix : Lean.Name → Lean.Name
  | .str f "_boxed" => f
  | n => n

/-- H3.2-PAP-LIB (Slice 30): which tier of the closure table owns a `pap` target base. -/
inductive PapTargetTier where
  | localDecl
  | libCopy
  | rtShim
  deriving DecidableEq, Repr, BEq, Inhabited

/-- H3.2-PAP-LIB (Slice 30): disjoint, stable `funId` assignment across the three `pap` target tiers
    with an explicit tier-0 offset `localBase` (`localNames.length ≤ localBase`):
    * Tier 0 (local): `0 .. localNames.length - 1` bit-for-bit (`papTargetBase? localNames`),
    * Tier 1 (shim): `localBase + shimNames.idxOf base` (fixed canonical table, independent of any
      root's library closure size),
    * Tier 2 (lib): `localBase + shimNames.length + libNames.idxOf base`.
    Threading the module's `localBase = moduleLocalDeclNames.size` and `libNames = moduleLibDeclNames`
    into every root, library copy (`localNames = []`), and `boxedWrapperDeclsM` guarantees identical,
    collision-free module-global `funId`s across all roots and copies.
    `F` and `F._boxed` resolve to the exact same `(tier, base, funId)`. -/
def papTargetFunIdAt? (localBase : Nat) (localNames libNames shimNames : List Lean.Name)
    (fn : Lean.Name) : Option (PapTargetTier × Lean.Name × Nat) :=
  match papTargetBase? localNames fn with
  | some base => some (.localDecl, base, localNames.idxOf base)
  | none =>
    match papTargetBase? shimNames fn with
    | some base => some (.rtShim, base, localBase + shimNames.idxOf base)
    | none =>
      match papTargetBase? libNames fn with
      | some base =>
        some (.libCopy, base, localBase + shimNames.length + libNames.idxOf base)
      | none => none

/-- H3.2-PAP-LIB (Slice 30): root-specialized 3-tier `funId` assignment (`localBase = localNames.length`). -/
def papTargetFunId? (localNames libNames shimNames : List Lean.Name) (fn : Lean.Name) :
    Option (PapTargetTier × Lean.Name × Nat) :=
  papTargetFunIdAt? localNames.length localNames libNames shimNames fn

/-- H3.2-PAP-LIB (Slice 30): 3-tier `(fn, funId, arity)` entry for `ctx.papTargets` with explicit
    tier-0 offset `localBase`. Enforces `0 < arity ≤ 65535` and aliases `F` and `F._boxed` to the
    exact same `(funId, arity)`. -/
def papTargetEntryWithExtAt? (localBase : Nat) (localNames libNames shimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (fn : Lean.Name) :
    Option (Lean.Name × Nat × Nat) :=
  match papTargetFunIdAt? localBase localNames libNames shimNames fn with
  | none => none
  | some (_, base, funId) =>
    match arityOf base with
    | none => none
    | some arity => if 0 < arity && arity ≤ 65535 then some (fn, funId, arity) else none

/-- H3.2-PAP-LIB (Slice 30): root-specialized 3-tier `(fn, funId, arity)` entry
    (`localBase = localNames.length`). Agrees bit-for-bit with `papTargetEntry?` on local targets
    (and on all targets when `libNames = []` and `shimNames = []`). -/
def papTargetEntryWithExt? (localNames libNames shimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (fn : Lean.Name) :
    Option (Lean.Name × Nat × Nat) :=
  papTargetEntryWithExtAt? localNames.length localNames libNames shimNames arityOf fn

/-- H3.2-HOSTED-IO-FS (Slice 37): 4-tier closure table owner, preserving Tiers 0–2 bit-for-bit
    and appending Tier 3 (`hostedIoFsShim`) for hosted IO/FS shims with dropped `lcVoid`/`lcErased`. -/
inductive PapTargetTier4 where
  | localDecl
  | libCopy
  | rtShim
  | hostedIoFsShim
  deriving DecidableEq, Repr, BEq, Inhabited

/-- H3.2-HOSTED-IO-FS (Slice 37): 4-tier disjoint `funId` assignment with explicit `localBase`.
    * Tiers 0–2 agree bit-for-bit with `papTargetFunIdAt?`.
    * Tier 3 (`hostedIoFsShim`): `localBase + shimNames.length + libNames.length + hostedShimNames.idxOf base`. -/
def papTargetFunIdWithHostedAt? (localBase : Nat)
    (localNames libNames shimNames hostedShimNames : List Lean.Name)
    (fn : Lean.Name) : Option (PapTargetTier4 × Lean.Name × Nat) :=
  match papTargetFunIdAt? localBase localNames libNames shimNames fn with
  | some (.localDecl, base, fid) => some (.localDecl, base, fid)
  | some (.libCopy,   base, fid) => some (.libCopy,   base, fid)
  | some (.rtShim,    base, fid) => some (.rtShim,    base, fid)
  | none =>
    match papTargetBase? hostedShimNames fn with
    | some base =>
      some (.hostedIoFsShim, base,
            localBase + shimNames.length + libNames.length + hostedShimNames.idxOf base)
    | none => none

/-- H3.2-HOSTED-IO-FS (Slice 37): 4-tier `(fn, funId, arity)` entry for `ctx.papTargets`, keeping
    full impure arity (`0 < arity ≤ 65535`) and aliasing `F` and `F._boxed`. -/
def papTargetEntryWithHostedAt? (localBase : Nat)
    (localNames libNames shimNames hostedShimNames : List Lean.Name)
    (arityOf : Lean.Name → Option Nat) (fn : Lean.Name) :
    Option (Lean.Name × Nat × Nat) :=
  match papTargetFunIdWithHostedAt? localBase localNames libNames shimNames hostedShimNames fn with
  | none => none
  | some (_, base, funId) =>
    match arityOf base with
    | none => none
    | some arity => if 0 < arity && arity ≤ 65535 then some (fn, funId, arity) else none

end LeanNative.IR.RealLCNFBridge
