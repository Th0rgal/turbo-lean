import Lean.Compiler.NameMangling
import LeanNative.Backend.LLVM
import LeanNative.Backend.RuntimeAbiTable

/-!
# H3.4 (Slice 42, C6–C8): Hybrid Native/Stock Classification, v4.35.0 Symbol Mangling,
# Clean Linking Plan, and Multi-Module LLVM Emission

Implements the Phase 2 Exit hybrid native compilation contract (Opus 5.5 Conditions C6–C8):
1. **C6 (Package-Prefixed Symbol Mangling & Stock ABI Parity)**:
   - `lean435CSymName` maps `main ↦ "_lean_main"` and every other `declName` to
     `declName.mangle pkgPrefix` (`"lp_con_x2dleche_"` for `con-leche`, `"l_"` for `Init`/`Std`).
   - `hybridAbiParamOk` / `hybridAbiRetOk` / `codeHasUnsafeStockCtorScalar` enforce exact C ABI
     parity across every native↔stock boundary (no omitted `.unit`/erased params, no sub-word
     packed ctor scalar offsets that diverge from stock `lean_ctor_get_uint8`/`uint32`).
2. **C7 (Disjoint Classification)**:
   - Every declaration in the closure lands in **exactly one** of `nativeProved`, `nativeLowered`,
     or `stockLinked reason`.
   - `stockLinked` is hosted-only, NEVER counted as native/lowered/proved, and always includes
     policy exclusions (`unsafe`, `ptrAddrUnsafe`, `Runtime.markPersistent`, meta/elab), compiler
     auxiliaries, and nullary/closed/init constants (`initialize_*`, `_init_*`, `*_closed_*`).
3. **C8 (Clean Linking & `nm` Symbol-Resolution Receipt)**:
   - ZERO `-Wl,--allow-multiple-definition`: overridden stock symbols are weakened via
     `objcopy --weaken-symbols` so strong `T` definitions in the LNIR `.o` win unambiguously.
   - `verifyNmNativeResolution` checks that every claimed native symbol is genuinely defined (`T`)
     in the LNIR `.o` and ZERO `initialize_*` / `_init_*` / `*_closed_*` symbols are defined natively.
-/

namespace LeanNative.Driver.HybridFallback

open LeanNative.IR
open LeanNative.Backend
open LeanNative.Backend.LLVM

/-- Pure list-based substring search (reduces cleanly in the Lean kernel). -/
def strHasSubstr (haystack needle : String) : Bool :=
  let hs := haystack.toList
  let ns := needle.toList
  if ns.isEmpty then true
  else
    let rec go : List Char → Bool
      | [] => false
      | c :: cs => if ns.isPrefixOf (c :: cs) then true else go cs
    go hs

/-- C6: Lean `v4.35.0` package-prefixed C symbol name (`_lean_main` for `main`,
    otherwise `declName.mangle pkgPrefix`). -/
def lean435CSymName (pkgPrefix : String) (declName : Lean.Name) : String :=
  if declName == `main then "_lean_main"
  else declName.mangle pkgPrefix

/-- C7 & C8: true iff a C symbol belongs to Lean's module initialization or static closed-constant
    layer (`initialize_*`, `runtime_initialize_*`, `meta_initialize_*`, `_init_l_*`, `_init_lp_*`,
    `*_closed_*`, `*___init_*`). These MUST always remain `stock_linked`. -/
def isInitOrClosedSymbol (sym : String) : Bool :=
  strHasPrefix sym "initialize_" ||
  strHasPrefix sym "runtime_initialize_" ||
  strHasPrefix sym "meta_initialize_" ||
  strHasPrefix sym "_init_l_" ||
  strHasPrefix sym "_init_lp_" ||
  strHasSubstr sym "_closed_" ||
  strHasSubstr sym "___init_"

/-- C7: exact disjoint classification of every declaration in a multi-module closure. -/
inductive HybridClass where
  | nativeProved
  | nativeLowered
  | stockLinked (reason : String)
  deriving Repr, DecidableEq, Inhabited, BEq

def HybridClass.tag : HybridClass → String
  | .nativeProved => "native_proved"
  | .nativeLowered => "native_lowered"
  | .stockLinked _ => "stock_linked"

def HybridClass.isNative : HybridClass → Bool
  | .nativeProved | .nativeLowered => true
  | .stockLinked _ => false

def HybridClass.isProved : HybridClass → Bool
  | .nativeProved => true
  | .nativeLowered | .stockLinked _ => false

def HybridClass.isStockLinked : HybridClass → Bool
  | .stockLinked _ => true
  | .nativeProved | .nativeLowered => false

def HybridClass.stockReason? : HybridClass → Option String
  | .stockLinked r => some r
  | .nativeProved | .nativeLowered => none

/-- C7: mandatory stock-only policy / init / nullary pre-filter.
    Any declaration failing this check MUST be classified `.stockLinked reason` (never native). -/
def stockOnlyReason? (hosted : Bool) (isAux : Bool) (isNullary : Bool)
    (isUnsafe : Bool) (isPolicyExcluded : Bool) (cSym : String) : Option String :=
  if !hosted then some "non_hosted_target"
  else if isAux then some "compiler_aux_decl"
  else if isInitOrClosedSymbol cSym then some "init_or_closed_const"
  else if isNullary then some "nullary_constant"
  else if isUnsafe then some "policy_unsafe"
  else if isPolicyExcluded then some "policy_excluded"
  else none

/-- C7: total disjoint classifier combining `stockOnlyReason?` with lowering/LLVM eligibility.
    Guarantees every declaration lands in exactly one of `nativeProved`, `nativeLowered`, or
    `stockLinked reason`, and `stockLinked` is never counted as native or proved. -/
def classifyHybridDecl (hosted isAux isNullary isUnsafe isPolicyExcluded : Bool)
    (cSym : String) (loweredOk : Bool) (llvmGateOk : Bool) (isProvedTier : Bool)
    (fallbackReason : String) : HybridClass :=
  match stockOnlyReason? hosted isAux isNullary isUnsafe isPolicyExcluded cSym with
  | some r => .stockLinked r
  | none =>
    if !loweredOk then
      .stockLinked (if fallbackReason.isEmpty then "bridge_rejected" else fallbackReason)
    else if !llvmGateOk then
      .stockLinked (if fallbackReason.isEmpty then "llvm_gate_rejected" else fallbackReason)
    else if isProvedTier then
      .nativeProved
    else
      .nativeLowered

/-- C6: whether an LNIR parameter type has an exact 1-to-1 C ABI match with Lean `v4.35.0`
    compiled C (excluding omitted `.unit` / `lcErased` / `lcVoid`, `.tuple`, `.f32`, `.rawPtr`,
    `.storageMap`, and 256-bit integers). -/
def hybridAbiParamOk : LNIRType → Bool
  | .objPtr | .taggedPtr | .sarray _ => true
  | .i1 | .i8 | .i16 | .i32 | .i64 | .usize | .f64 => true
  | _ => false

/-- C6: whether an LNIR return type has an exact 1-to-1 C ABI match with Lean `v4.35.0` C. -/
def hybridAbiRetOk : LNIRType → Bool
  | .objPtr | .taggedPtr | .sarray _ => true
  | .i1 | .i8 | .i16 | .i32 | .i64 | .usize | .f64 => true
  | _ => false

/-- C6: conservative check for ctor scalar-slot operations (`allocCtor` with `tag ≤ 243` and
    non-empty scalar fields, `ctorGetScalar`, or `lean_native_ctor_set_scalar`).
    `LLVM.lean` places ctor scalar fields on 8-byte word boundaries (`8 * idx`), whereas stock
    Lean C packs sub-word scalars (`uint8_t`/`uint16_t`/`uint32_t`) tightly at byte offsets.
    Excluding ctor scalar-slot ops from hybrid native replacement guarantees 100% layout parity
    across every native↔stock heap object boundary. -/
def codeHasCtorScalarLayout : LNIRCode → Bool
  | .letBind _ _ (.allocCtor tag _ (_ :: _)) _ => tag ≤ 243
  | .letBind _ _ (.ctorGetScalar _ _ _) _ => true
  | .letBind _ _ (.call "lean_native_ctor_set_scalar" _ _ _) _ => true
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    codeHasCtorScalarLayout k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    codeHasCtorScalarLayout t || codeHasCtorScalarLayout e
  | .ret _ | .unreachable => false

/-- C6: short-circuiting size budget check for `LNIRCode` (`O(min(|c|, budget))`) to bound
    per-declaration LLVM emission and `-O3` compilation time cleanly. -/
def lnirCodeSizeCapped (cap : Nat) : LNIRCode → Nat
  | .ret _ | .unreachable => 1
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    if cap == 0 then 1 else 1 + lnirCodeSizeCapped (cap - 1) k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    if cap == 0 then 1
    else
      let st := lnirCodeSizeCapped (cap - 1) t
      if st >= cap then cap + 1
      else 1 + st + lnirCodeSizeCapped (cap - 1 - st) e

/-- C6: whether an `LNIRType` lowers to an LLVM `ptr` slot (`lean_object*` / `sarray` / `rawPtr`),
    as opposed to a scalar integer/float slot (`i64` / `i8` / ...). -/
def isPtrSlotType : LNIRType → Bool
  | .objPtr | .taggedPtr | .sarray _ | .rawPtr _ | .unit => true
  | _ => false

/-- C6: whether an `LNIRType` is a real heap/tagged pointer type (`objPtr` / `taggedPtr` / `sarray`),
    excluding `.unit` (which has no runtime value) and scalar integer/float slots. -/
def isRealObjPtrType : LNIRType → Bool
  | .objPtr | .taggedPtr | .sarray _ => true
  | _ => false

/-- C6: collect all `(VarId, LNIRType)` bindings in an `LNIRDecl` into an O(1) lookup `HashMap`. -/
def collectDeclVarTypesInto (acc : Std.HashMap VarId LNIRType) : LNIRCode → Std.HashMap VarId LNIRType
  | .letBind dst ty _ k => collectDeclVarTypesInto (acc.insert dst ty) k
  | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k => collectDeclVarTypesInto acc k
  | .parFor _ _ _ _ _ k => collectDeclVarTypesInto acc k
  | .ite _ t e => collectDeclVarTypesInto (collectDeclVarTypesInto acc t) e
  | .seqFor idx _ _ accVar _ ty body k =>
    let acc' := (acc.insert idx .i64).insert accVar ty
    collectDeclVarTypesInto (collectDeclVarTypesInto acc' body) k
  | .ret _ | .unreachable => acc

/-- C6: detect any raw untagged scalar-to-pointer coercion (`i64` → `ptr` via `inttoptr`) that
    would turn a raw scalar / nullary `0` into `NULL` (`0x0`) instead of `lean_box(0)` (`0x1`)
    across a native↔stock heap boundary. Checks:
    - `allocCtor` object fields (`objFields`),
    - `ctorTag`, `ctorGetObj`, `ctorGetScalar`, `unboxScalar`, `incRef`, `decRef`,
    - `letBind` assigning a scalar constant/var/select/op into a `ptr` slot,
    - `call` passing a scalar var to a `ptr`-typed parameter of a local/stock/runtime callee,
    - `ret` returning a scalar var from a `ptr`-returning declaration. -/
def codeHasScalarToPtrCoercion (varTys : Std.HashMap VarId LNIRType)
    (sigMap : Std.HashMap String (List LNIRType × LNIRType)) (retIsPtr : Bool) : LNIRCode → Bool
  | .ret v =>
    retIsPtr && !(isRealObjPtrType (varTys.getD v .i64))
  | .unreachable => false
  | .incRef objVar _ k | .decRef objVar _ k =>
    !(isRealObjPtrType (varTys.getD objVar .i64)) ||
      codeHasScalarToPtrCoercion varTys sigMap retIsPtr k
  | .rawStore _ _ _ _ k | .parFor _ _ _ _ _ k =>
    codeHasScalarToPtrCoercion varTys sigMap retIsPtr k
  | .ite _ t e =>
    codeHasScalarToPtrCoercion varTys sigMap retIsPtr t ||
      codeHasScalarToPtrCoercion varTys sigMap retIsPtr e
  | .seqFor _ _ _ _ _ _ body k =>
    codeHasScalarToPtrCoercion varTys sigMap retIsPtr body ||
      codeHasScalarToPtrCoercion varTys sigMap retIsPtr k
  | .letBind _ dstTy rhs k =>
    let badRhs := match rhs with
      | .allocCtor _ objFields _ =>
        objFields.any fun v => !(isRealObjPtrType (varTys.getD v .i64))
      | .ctorGetObj objVar _ | .ctorGetScalar objVar _ _ | .unboxScalar objVar _
      | .isExclusive objVar | .sarrayLen objVar | .sarrayDataPtr objVar _
      | .sarrayEnsureExclusive objVar _ =>
        !(isRealObjPtrType (varTys.getD objVar .i64))
      | .scalar (.var src) =>
        isRealObjPtrType dstTy && !(isRealObjPtrType (varTys.getD src .i64))
      | .scalar _ =>
        isRealObjPtrType dstTy
      | .call callee args _ _ =>
        let builtinBad :=
          if callee == "lean_native_ctor_set_obj" then
            match args with
            | [o, _, v] => !(isRealObjPtrType (varTys.getD o .i64)) || !(isRealObjPtrType (varTys.getD v .i64))
            | _ => false
          else if callee == "lean_native_ctor_tag" ||
                  callee == "lean_native_ctor_set_tag" || callee == "lean_native_ctor_set_scalar" ||
                  callee == "lean_native_inc_obj" || callee == "lean_native_dec_obj" ||
                  callee == "lean_native_del_obj" then
            match args with
            | o :: _ => !(isRealObjPtrType (varTys.getD o .i64))
            | [] => false
          else false
        let sigBad :=
          match sigMap.get? callee with
          | some (pTys, _) =>
            (pTys.zip args).any fun (pTy, aVar) =>
              isRealObjPtrType pTy && !(isRealObjPtrType (varTys.getD aVar .i64))
          | none =>
            match lookupRuntimeShimAbi? .x86_64 callee with
            | some rtAbi =>
              (rtAbi.sig.args.zip args).any fun (m, aVar) =>
                argModeLLVMType m == "ptr" && !(isRealObjPtrType (varTys.getD aVar .i64))
            | none => false
        builtinBad || sigBad
      | _ => false
    badRhs || codeHasScalarToPtrCoercion varTys sigMap retIsPtr k

/-- C6: check whether `d` contains any raw scalar-to-pointer coercion under `sigMap`. -/
def declHasScalarToPtrCoercion (sigMap : Std.HashMap String (List LNIRType × LNIRType))
    (d : LNIRDecl) : Bool :=
  let initTys : Std.HashMap VarId LNIRType :=
    d.params.foldl (fun acc p => acc.insert p.id p.ty) {}
  let varTys := collectDeclVarTypesInto initTys d.body
  codeHasScalarToPtrCoercion varTys sigMap (isRealObjPtrType d.retTy) d.body

/-- Default per-declaration LNIR node budget for hybrid native emission (`4096` nodes). -/
def hybridCodeSizeBudget : Nat := 4096

/-- C6: check whether a lowered `LNIRDecl` is ABI-compatible for direct native replacement of
    its stock Lean C function symbol `d.name`. -/
def hybridDeclAbiReason? (d : LNIRDecl) : Option String :=
  if d.params.isEmpty then some "nullary_constant"
  else if !d.params.all (fun p => hybridAbiParamOk p.ty) then some "abi_param_mismatch"
  else if !hybridAbiRetOk d.retTy then some "abi_ret_mismatch"
  else if lnirCodeSizeCapped hybridCodeSizeBudget d.body > hybridCodeSizeBudget then
    some "lnir_code_size_budget"
  else if codeHasCtorScalarLayout d.body then some "ctor_scalar_layout_abi"
  else none

/-- C8: validate a clean-linking native symbol list before weakening stock `.o` symbols:
    1. non-empty,
    2. zero `initialize_*` / `_init_*` / `*_closed_*` symbols,
    3. no duplicate symbols,
    4. every native symbol is genuinely present in `stockDefinedTextSyms`. -/
def checkCleanLinkPlan (nativeSyms : List String) (stockDefinedTextSyms : List String) :
    Except String Unit :=
  if nativeSyms.isEmpty then
    .error "clean-link plan has 0 native symbols"
  else if nativeSyms.any isInitOrClosedSymbol then
    .error "clean-link plan forbids native initialize_*/_init_*/*_closed_* symbols"
  else if nativeSyms.eraseDups.length != nativeSyms.length then
    .error "clean-link plan contains duplicate native symbols"
  else if !nativeSyms.all stockDefinedTextSyms.contains then
    .error "clean-link plan contains native symbol absent from stock text symbols"
  else
    .ok ()

/-- C8: verify `nm` symbol-resolution receipt against the LNIR `.o` defined text (`T`) symbols:
    - every claimed `nativeSyms` entry is defined in `lnirObjTextSyms`,
    - ZERO `isInitOrClosedSymbol` symbols are defined in `lnirObjTextSyms`,
    - linker flags do NOT contain `--allow-multiple-definition`. -/
def verifyNmNativeResolution (nativeSyms lnirObjTextSyms linkFlags : List String) :
    Except String Unit :=
  if linkFlags.any (fun f => strHasSubstr f "allow-multiple-definition") then
    .error "forbidden linker flag --allow-multiple-definition"
  else if lnirObjTextSyms.any isInitOrClosedSymbol then
    .error "LNIR object defines forbidden initialize_*/_init_*/*_closed_* symbol"
  else if nativeSyms.isEmpty then
    .error "native symbol list is empty"
  else if !nativeSyms.all lnirObjTextSyms.contains then
    .error "claimed native symbol missing from LNIR object text table"
  else
    .ok ()

/-- Collect every unique non-extern call callee name appearing in an `LNIRCode` block in O(N). -/
def collectCodeCalleesInto (acc : Std.HashSet String) : LNIRCode → Std.HashSet String
  | .letBind _ _ (.call callee _ _ false) k => collectCodeCalleesInto (acc.insert callee) k
  | .letBind _ _ _ k | .rawStore _ _ _ _ k | .incRef _ _ k | .decRef _ _ k | .parFor _ _ _ _ _ k =>
    collectCodeCalleesInto acc k
  | .ite _ t e | .seqFor _ _ _ _ _ _ t e =>
    collectCodeCalleesInto (collectCodeCalleesInto acc t) e
  | .ret _ | .unreachable => acc

/-- Collect every unique non-extern call callee name appearing in an `LNIRCode` block. -/
def collectCodeCallees (c : LNIRCode) : List String :=
  (collectCodeCalleesInto {} c).toList

/-- C6: rewrite non-extern call symbols inside `LNIRCode` checking `localMap` first, then
    read-only `globalMap` (avoiding copying large global symbol maps per declaration). -/
def rewriteCodeSymbols2 (localMap globalMap : Std.HashMap String String) : LNIRCode → LNIRCode
  | .letBind dst ty (.call callee args retTy false) k =>
    let callee' := match localMap.get? callee with
      | some c => c
      | none => globalMap.getD callee callee
    .letBind dst ty (.call callee' args retTy false) (rewriteCodeSymbols2 localMap globalMap k)
  | .letBind dst ty rhs k => .letBind dst ty rhs (rewriteCodeSymbols2 localMap globalMap k)
  | .rawStore pv iv vv ety k => .rawStore pv iv vv ety (rewriteCodeSymbols2 localMap globalMap k)
  | .incRef ov c k => .incRef ov c (rewriteCodeSymbols2 localMap globalMap k)
  | .decRef ov c k => .decRef ov c (rewriteCodeSymbols2 localMap globalMap k)
  | .ite cv t e => .ite cv (rewriteCodeSymbols2 localMap globalMap t) (rewriteCodeSymbols2 localMap globalMap e)
  | .seqFor idx lo hi acc ini ty body k =>
    .seqFor idx lo hi acc ini ty (rewriteCodeSymbols2 localMap globalMap body) (rewriteCodeSymbols2 localMap globalMap k)
  | .parFor out len ins ety kern k => .parFor out len ins ety kern (rewriteCodeSymbols2 localMap globalMap k)
  | .ret v => .ret v
  | .unreachable => .unreachable

/-- C6: rewrite a declaration's own symbol name and all non-extern callee symbols via `localMap`
    then read-only `globalMap`. -/
def rewriteDeclSymbols2 (localMap globalMap : Std.HashMap String String) (d : LNIRDecl) : LNIRDecl :=
  let name' := match localMap.get? d.name with
    | some c => c
    | none => globalMap.getD d.name d.name
  { d with name := name', body := rewriteCodeSymbols2 localMap globalMap d.body }

/-- C6: rewrite non-extern call symbols inside `LNIRCode` according to `symMap`
    (mapping bridge `l_*` names to exact Lean `v4.35.0` package-prefixed `lp_con_x2dleche_*`
    or `_lean_main` C symbols). -/
def rewriteCodeSymbols (symMap : Std.HashMap String String) : LNIRCode → LNIRCode :=
  rewriteCodeSymbols2 {} symMap

/-- C6: rewrite a declaration's own symbol name and all non-extern callee symbols via `symMap`. -/
def rewriteDeclSymbols (symMap : Std.HashMap String String) (d : LNIRDecl) : LNIRDecl :=
  { d with name := symMap.getD d.name d.name, body := rewriteCodeSymbols symMap d.body }

/-- Format an LLVM `declare` line for an external `stock_linked` Lean C function with exact
    parameter and return LLVM ABI types. -/
def formatStockCalleeLLVMDecl (target : TargetArch) (sym : String)
    (paramTys : List LNIRType) (retTy : LNIRType) : String :=
  let retStr := sigLLVMAttr target retTy ++ sigLLVMType target retTy
  let argStrs := paramTys.map fun pTy =>
    let rawPTy := sigLLVMType target pTy
    let pTyStr := if rawPTy == "void" then "ptr" else rawPTy
    let zAttr := sigLLVMAttr target pTy
    if zAttr.isEmpty then pTyStr else s!"{pTyStr} {zAttr.trimAscii.toString}"
  s!"declare {retStr} @{sanitizeSymbol sym}({String.intercalate ", " argStrs})"

/-- C6 + C8: emit a single combined hosted 64-bit LLVM 18/23 IR module for a multi-module hybrid
    native slice (`nativeDecls`), declaring all referenced `stock_linked` callees (`stockSigs`)
    and `RuntimeTable` shims automatically, without emitting `lean_native_abi_*` thunks. -/
def emitHybridLLVMModule (moduleName : String) (nativeDecls : List LNIRDecl)
    (stockSigs : List (String × List LNIRType × LNIRType))
    (target : TargetArch := .x86_64) (optimized : Bool := true) : String :=
  let header := String.intercalate "\n" [
    s!"; ModuleID = '{moduleName}.hybrid.{if optimized then "optimized" else "baseline"}'",
    s!"source_filename = \"{moduleName}.lean\"",
    s!"target datalayout = \"{targetDataLayout target}\"",
    s!"target triple = \"{cpuTriple target}\""
  ]
  let nativeMod : LNIRModule := { moduleName := moduleName, decls := nativeDecls }
  let nativeSigs := localScalarSigsOfModule nativeMod
  let nativeSigMap : Std.HashMap String (List LNIRType × LNIRType) :=
    nativeSigs.foldl (fun acc (nm, ps, r) => acc.insert nm (ps, r)) {}
  let nativeNameSet : Std.HashSet String :=
    nativeDecls.foldl (fun acc d => acc.insert d.name) {}
  let stockSigMap : Std.HashMap String (List LNIRType × LNIRType) :=
    stockSigs.foldl (fun acc (nm, ps, r) => acc.insert nm (ps, r)) {}
  let cDecls := closureBoxedDeclsOfModule nativeMod
  let emitted := nativeDecls.zipIdx.map fun (d, idx) =>
    let dCallees := collectCodeCallees d.body
    let dSigs := dCallees.filterMap fun nm =>
      match nativeSigMap.get? nm with
      | some (ps, r) => some (nm, ps, r)
      | none => (stockSigMap.get? nm).map fun (ps, r) => (nm, ps, r)
    emitDeclLLVMWithMeta optimized d target dSigs none cDecls s!"ln_h{idx}"
  let declStrs := emitted.map (·.1)
  let globalLines := emitted.flatMap (·.2.1)
  let shimDecls := emitted.foldl (fun (acc : List RuntimeShimAbi) (_, _, shims) =>
    shims.foldl (fun a s =>
      if runtimeShimAlreadyDeclared s || a.any (·.llvmCallee == s.llvmCallee) then a
      else a ++ [s]) acc) []
  let referencedStock : List (String × List LNIRType × LNIRType) :=
    let init : Std.HashSet String × List (String × List LNIRType × LNIRType) := ({}, [])
    let (_, rev) := nativeDecls.foldl (fun (seen, acc) d =>
      (collectCodeCallees d.body).foldl (fun (sn, ac) callee =>
        if nativeNameSet.contains callee || sn.contains callee then (sn, ac)
        else match stockSigMap.get? callee with
          | some (ps, r) => (sn.insert callee, (callee, ps, r) :: ac)
          | none => (sn, ac)) (seen, acc)) init
    rev.reverse
  let stockDeclLines := referencedStock.map fun (nm, ps, r) =>
    formatStockCalleeLLVMDecl target nm ps r
  let extraSections :=
    (if shimDecls.isEmpty then [] else [String.intercalate "\n" (shimDecls.map runtimeShimLLVMDecl)]) ++
    (if stockDeclLines.isEmpty then [] else [String.intercalate "\n" stockDeclLines]) ++
    (if globalLines.isEmpty then [] else [String.intercalate "\n" globalLines])
  let runtimeStr := emitRuntimeAndCAbiHelpers optimized target
  let footer := emitMetadataFooter target none false false
  String.intercalate "\n\n" ([header, runtimeStr] ++ extraSections ++ declStrs ++ [footer]) ++ "\n"

end LeanNative.Driver.HybridFallback
