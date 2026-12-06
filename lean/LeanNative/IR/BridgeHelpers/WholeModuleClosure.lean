import LeanNative.IR.RealLCNFBridge
import LeanNative.IR.RealLCNFSemantics
import LeanNative.IR.BridgeHelpers.RealBridgeCtxAndSlices

/-!
# H3.6 Whole-Module `FuncsRel` Closure (`WholeModuleClosure.lean`)

Heterogeneous-context, per-entry-fuel module lowering and decidable closure checkers for
graduating closed multi-declaration groups (acyclic, self-recursive, and mutually recursive SCCs)
to kernel-checked `FuncsRel` refinement.

Design constraints honored:
1. **Per-entry `RealBridgeCtx`**: each entry carries its own `RealBridgeCtx` (`paramTypeMap`,
   `knownFVarCtors`, `calleeParamAbi`, `typeOverrides`, `retIsHeapPtr`, etc. may all differ
   across entries). Only symbol agreement on `ctx.localCallees` is required.
2. **Per-entry recorded fuel**: each entry carries its own `fuel : Nat` (populated by the driver
   with `recordedDeclFuel decl := codeAstFuel c + decl.params.size + 64`) and both source
   evaluation (`evalRealLCNFDecl e.fuel`) and lowered evaluation (`evalDeclWith d.fuel`) run at
   that entry's own recorded fuel.
3. **Symbol namespace disjointness**: `isSafeLocalSym` forbids empty symbols and any `"lean_"`
   prefix, ensuring every locally mangled symbol is disjoint from `builtinCallNames`, all 18
   H3.2 runtime-shim families, and all closure alloc/set/apply shims.
4. **Transitive trusted pre-pass exclusion**: `usesTrustedPrepass = true` is rejected both by
   `checkHetModuleCallees` and by `lowerHetModule` (raw `lowerRealLCNFDecl` only).
-/

namespace LeanNative.IR.WholeModuleClosure

open Lean
open Lean.Compiler.LCNF
open LeanNative.IR
open LeanNative.IR.RealLCNFBridge
open LeanNative.IR.RealLCNFSemantics
open LeanNative.Semantics

/-- One declaration in a heterogeneous-context whole module.
    Each entry carries its own per-declaration recorded `fuel`, its own per-declaration
    `RealBridgeCtx`, its real `Lean.Compiler.LCNF.Decl .impure`, its lowered C/LNIR symbol `sym`,
    and whether any unproved pre-pass (`PtrEqFusion`, `PanicNullaryFusion`, `JpOutline`) touched it. -/
structure HetEntry where
  fuel               : Nat
  ctx                : RealBridgeCtx
  decl               : Decl .impure
  sym                : String
  usesTrustedPrepass : Bool := false

/-- One lowered declaration paired with the exact recorded `fuel` it was lowered with. -/
structure HetLoweredDecl where
  fuel : Nat
  decl : LNIRDecl

/-- Production recorded fuel formula matching `RealBridgeCtxAndSlices.lean` (`codeAstFuel c + params + 64`). -/
def recordedDeclFuel (decl : Decl .impure) : Nat :=
  match decl.value with
  | .code c => codeAstFuel c + decl.params.size + 64
  | .extern _ => decl.params.size + 64

/-- Namespace-safety predicate for locally mangled module symbols.
    Every `builtinCallNames` entry, every H3.2 runtime shim (`lean_native_rt_*`), and every
    closure alloc/set/apply shim begins with `"lean_"`. Rejecting empty names and `"lean_"`
    prefixes guarantees collision-free composition with any base runtime-shim table. -/
def isSafeLocalSym (sym : String) : Bool :=
  !sym.isEmpty && !(sym.toList.take 5 == ['l', 'e', 'a', 'n', '_'])

/-- Pairwise distinct declaration names and pairwise distinct mangled symbols. -/
def checkHetPairwiseDistinct : List HetEntry → Bool
  | [] => true
  | e :: es =>
    es.all (fun e' => e.decl.name != e'.decl.name && e.sym != e'.sym) &&
    checkHetPairwiseDistinct es

/-- Symbol agreement for one caller against every entry in `entries`:
    - If `caller.ctx.findLocalCallee? callee.decl.name = some s`, then `s == callee.sym`.
    - No other callee name in `caller.ctx.localCallees` resolves to `callee.sym`. -/
def checkHetCallerAgrees (caller : HetEntry) (entries : List HetEntry) : Bool :=
  entries.all fun callee =>
    (match caller.ctx.findLocalCallee? callee.decl.name with
     | some s => s == callee.sym
     | none => true) &&
    caller.ctx.localCallees.all fun (fn, _) =>
      match caller.ctx.findLocalCallee? fn with
      | some s => if s == callee.sym then fn == callee.decl.name else true
      | none => true

/-- Decidable whole-module well-formedness check:
    1. Every entry has a namespace-safe symbol and `usesTrustedPrepass = false`.
    2. Entry declaration names and symbols are pairwise distinct.
    3. Every caller's `ctx.localCallees` agrees with every entry's `(decl.name, sym)`. -/
def checkHetModuleCallees (entries : List HetEntry) : Bool :=
  entries.all (fun e => isSafeLocalSym e.sym && !e.usesTrustedPrepass) &&
  checkHetPairwiseDistinct entries &&
  entries.all (fun caller => checkHetCallerAgrees caller entries)

/-- Decidable closed-graph check: every local callee recorded in every entry's `ctx.localCallees`
    is either another entry of `entries` or admitted by `baseCallees` (empty for pure closures,
    admitted H3.2 runtime shims for runtime-layered closures). -/
def checkHetClosedOver (baseCallees : Name → Bool) (entries : List HetEntry) : Bool :=
  let memberNames := entries.map (·.decl.name)
  entries.all fun e =>
    e.ctx.localCallees.all fun (fn, _) =>
      memberNames.contains fn || baseCallees fn

/-- Decidable fuel & symbol alignment check between source entries and lowered declarations. -/
def checkHetLoweredMatchesFuels : List HetEntry → List HetLoweredDecl → Bool
  | [], [] => true
  | e :: es, d :: ds =>
    (e.fuel == d.fuel) && (e.sym == d.decl.name) && checkHetLoweredMatchesFuels es ds
  | _, _ => false

/-- Heterogeneous-context whole-module lowerer: lowers each entry with its own recorded `e.fuel`
    and its own `e.ctx` via raw `lowerRealLCNFDecl`, rejecting any entry with
    `usesTrustedPrepass = true`. -/
def lowerHetModule : List HetEntry → Except String (List HetLoweredDecl)
  | [] => .ok []
  | e :: es =>
    if e.usesTrustedPrepass then
      .error s!"[lean-native] whole-module closure rejects trusted-prepass entry `{e.decl.name}`"
    else
      match lowerRealLCNFDecl e.fuel e.ctx e.decl e.sym with
      | .error err => .error err
      | .ok d =>
        match lowerHetModule es with
        | .error err => .error err
        | .ok ds => .ok ({ fuel := e.fuel, decl := d } :: ds)

/-- Heterogeneous source call table of `entries`, where each entry runs under its own recorded
    `e.fuel` and its own `e.ctx`, calling into `inner`. -/
def hetModuleFuncEnvWith (inner : Name → Option FnSem) : List HetEntry → Name → Option FnSem
  | [] => fun _ => none
  | e :: es => fun n =>
    if n == e.decl.name then
      some (fun args st => evalRealLCNFDecl e.fuel e.ctx e.decl args st inner)
    else
      hetModuleFuncEnvWith inner es n

/-- Heterogeneous LNIR call table of `ds`, where each lowered declaration runs under its own
    recorded `d.fuel`, calling into `inner`. -/
def hetModuleFuncTableWith (inner : FuncTable) : List HetLoweredDecl → FuncTable
  | [] => fun _ => none
  | d :: ds => fun s =>
    if s == d.decl.name then
      some (evalDeclWith d.fuel inner d.decl)
    else
      hetModuleFuncTableWith inner ds s

/-- Depth-indexed source call table of a heterogeneous module layered over a base callee table
    `sfBase` (depth `0` falls back to `sfBase`; depth `k + 1` runs every entry at its own `e.fuel`
    and `e.ctx` under the depth-`k` table). -/
def hetRecEnv (sfBase : Name → Option FnSem) (entries : List HetEntry) :
    Nat → Name → Option FnSem
  | 0 => sfBase
  | k + 1 => fun n =>
    (hetModuleFuncEnvWith (hetRecEnv sfBase entries k) entries n).or (sfBase n)

/-- Depth-indexed LNIR call table of a lowered heterogeneous module layered over `tfBase`. -/
def hetRecTable (tfBase : FuncTable) (ds : List HetLoweredDecl) : Nat → FuncTable
  | 0 => tfBase
  | k + 1 => fun s =>
    (hetModuleFuncTableWith (hetRecTable tfBase ds k) ds s).or (tfBase s)

end LeanNative.IR.WholeModuleClosure
